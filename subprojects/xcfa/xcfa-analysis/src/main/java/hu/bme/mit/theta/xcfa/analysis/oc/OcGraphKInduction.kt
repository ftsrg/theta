/*
 *  Copyright 2026 Budapest University of Technology and Economics
 *
 *  Licensed under the Apache License, Version 2.0 (the "License");
 *  you may not use this file except in compliance with the License.
 *  You may obtain a copy of the License at
 *
 *      http://www.apache.org/licenses/LICENSE-2.0
 *
 *  Unless required by applicable law or agreed to in writing, software
 *  distributed under the License is distributed on an "AS IS" BASIS,
 *  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 *  See the License for the specific language governing permissions and
 *  limitations under the License.
 */
package hu.bme.mit.theta.xcfa.analysis.oc

import hu.bme.mit.theta.analysis.algorithm.oc.EventType
import hu.bme.mit.theta.analysis.algorithm.oc.OcChecker
import hu.bme.mit.theta.analysis.algorithm.oc.RelationType
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.model.Valuation
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.anytype.Exprs.Ite
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Imply
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Or
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.inttype.IntExprs.Add
import hu.bme.mit.theta.core.type.inttype.IntExprs.Geq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.solver.InterruptibleSolver
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.optimizeFurther
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import hu.bme.mit.theta.xcfa.passes.concurrency.MutexToVarPass
import hu.bme.mit.theta.xcfa.passes.loops.SpinLoopEffectPass
import hu.bme.mit.theta.xcfa.passes.memory.ReferenceElimination
import hu.bme.mit.theta.xcfa.passes.structure.AssumeFalseRemovalPass
import java.util.concurrent.TimeUnit
import java.util.concurrent.atomic.AtomicBoolean
import kotlin.time.Duration
import kotlin.time.TimeSource

/** Indices of the foreign writes of the own-state window, above those of the event graph. */
private const val FOREIGN_INDEX = 1_000_000

/**
 * The step case of k-induction on execution graphs, whose base case is the rounds of
 * [XcfaOcChecker].
 *
 * Classic k-induction looks at the last `k` steps of an error run, from an arbitrary state. Here
 * the run is a consistent execution graph, cut at a point `τ` (of a linearization of the graph, of
 * `po ∪ rf` under RC11) after which the threads enter cut locations (the targets of depth-first
 * back edges) exactly `k` times in total. The step case holds for `k` if no consistent graph of the
 * *window program* ([OcWindow]), which describes these suffixes, reaches the error with at least
 * `k` entries. Then it holds for every larger `k`, as such windows restrict to windows for `k`;
 * every cycle passes a cut, so a base case without errors within `k - 1` entries makes the program
 * safe.
 *
 * The window program:
 * - The state at `τ` is one write of an arbitrary value per shared variable (and read memory cell)
 *   by the initial thread, before everything else: a read of a write before `τ` reads the last one.
 * - Every thread instance (one per static `pthread_create`, none in a loop) starts at any location
 *   with arbitrary locals; one at its initial location waits for its start flag. A join reads the
 *   done flag of the joined thread.
 * - Each thread is its procedure times a counter of cut entries (a sink beyond `k`), so it is
 *   acyclic; each entry writes an entry marker, which the query counts. An assumption the event
 *   graph would fold into the constraints of a read becomes a branch to a sink.
 * - If write-to-read order is relaxed (TSO, [WindowState.PENDING]), each thread first runs a
 *   pending phase: code run before `τ` whose writes take effect after it (its store buffer), its
 *   reads returning arbitrary values ([PpoFragment.window]).
 * - Under any other model in positive CAT, such as RC11 ([WindowState.OWN_STATE]), a read need not
 *   read the last write before `τ` ([CatModel.downwardClosed]): each thread first writes its own
 *   state, read only by itself ([OcWindow.isOwnState]), and a read of another thread's write before
 *   `τ` reads an unordered write of an arbitrary value ([withForeignWrites]). The cut must fall
 *   between atomic units ([writeBeforeRead]).
 * - Under a model without thin air ([CatModel.noThinAir]), the writes of the state at `τ` and the
 *   start locals take only the values of the input's runs, and the variables refined from the
 *   step's counterexamples only their ranges ([stepHolds]).
 *
 * Spin reduction ([XcfaOcSpinConstraints]): a thread spins between two entries of the same cut if
 * it writes nothing in between and its live locals are equal at both. Dropping that iteration keeps
 * a consistent graph of the same violation (for SC, the ppo models and positive CAT), so the query
 * excludes such pairs.
 */
internal class OcGraphKInduction(
  xcfa: XCFA,
  private val property: XcfaProperty,
  private val parseContext: ParseContext,
  private val memoryModel: XcfaOcMemoryConsistencyModel,
  private val logger: Logger,
  /** The consistency checker of a query on the event graph of a program, see [XcfaOcChecker]. */
  private val newChecker: (program: XCFA, isolated: Set<Int>) -> OcChecker<E>,
) {

  init {
    check(memoryModel.model.window != null) { "Graph k-induction is not sound under $memoryModel." }
  }

  private val model = memoryModel.model

  private val state = model.window!!

  /** Spin iterations are ruled out in the window graphs ([XcfaOcSpinConstraints]). */
  private val spinReduction = SpinLoopEffectPass.ENABLED

  /** The program of the rounds before unrolling, without the spin loop effects. */
  private val loopProgram: XCFA by lazy {
    xcfa.optimizeFurther(
      ProcedurePassManager(
        listOf(
          ReferenceElimination(parseContext),
          AssumeFalseRemovalPass(property),
          MutexToVarPass(),
        )
      )
    )
  }

  /**
   * Whether the step case holds for [k]: no consistent window graph reaches the error. Null if the
   * window encoding does not apply or the solver gives no answer within [budget].
   */
  fun stepHolds(k: Int, budget: Duration): Boolean? {
    val deadline = TimeSource.Monotonic.markNow() + budget
    var ranged = setOf<VarDecl<*>>()
    while (true) {
      val (holds, refinement) = query(k, -deadline.elapsedNow(), ranged)
      // a counterexample may use values outside the ranges of the shared variables it writes at
      // `τ`; once those are used, the ranges of the start locals are added too
      if (holds != false || refinement.isEmpty() || deadline.hasPassedNow()) return holds
      ranged = ranged + refinement
      logger.info("k-induction: refining ranges of ${refinement.joinToString { it.name }}")
    }
  }

  /**
   * The step query for [k] whose state at `τ` keeps the variables in [ranged] within their ranges,
   * and, if it has a counterexample, the variables whose ranges may exclude it.
   */
  private fun query(
    k: Int,
    budget: Duration,
    ranged: Set<VarDecl<*>>,
  ): Pair<Boolean?, Set<VarDecl<*>>> {
    val none = setOf<VarDecl<*>>()
    val window =
      try {
        OcWindow(loopProgram, k, state, invariants = model.noThinAir, ranged = ranged)
      } catch (e: WindowUnsupported) {
        logger.mainStep("k-induction: no window (${e.message})")
        return null to none
      }
    var eg: XcfaToEventGraph.EventGraph
    try {
      eg =
        XcfaToEventGraph(
            window.window,
            parseContext,
            property.verifiedProperty,
            options = model.eventGraphOptions,
            watch = XcfaOcSpinConstraints.watch(window).takeIf { spinReduction },
          )
          .create()
    } catch (e: Exception) {
      logger.mainStep("k-induction: no window graph (${e.message?.take(160)})")
      return null to none
    }
    var isolated = setOf<Int>()
    val valueConstraints = stateValues(eg, window)
    if (state == WindowState.OWN_STATE) {
      writeBeforeRead(eg)?.let {
        logger.mainStep("k-induction: no window ($it)")
        return null to none
      }
      val foreign = withForeignWrites(eg, window)
      eg = foreign.eg
      isolated = setOf(foreign.envPid)
      valueConstraints.addAll(foreign.values)
    }
    if (eg.violations.isEmpty()) return true to none
    // at least `k` cut entries after `τ`, counted by the writes of the entry markers
    val entries =
      window.entryMarkers.flatMap { v ->
        eg.events[v].orEmpty().flatMap { (pid, list) ->
          list.filter { it.type == EventType.WRITE && !window.isState(it.edge, pid) }
        }
      }
    val entered =
      Geq(Add(entries.map { Ite<IntType>(it.guardExpr, Int(1), Int(0)) } + Int(0)), Int(k))
    logger.info(
      "k-induction: window of ${window.instances.size} threads, " +
        "${eg.events.values.sumOf { m -> m.values.sumOf { it.size } }} events, " +
        "${window.stateWrites} state writes, ${entries.size} entry points"
    )
    val (ppos, wss) = model.filter(eg.events, eg.pos, eg.wss, c11Modes(window.window))
    val checker = newChecker(window.window, isolated)
    val interrupted = AtomicBoolean(false)
    try {
      checker.prepare(eg.events, eg.pos, ppos, eg.rfs, wss)
      addEventGraph(eg, checker.solver, parseContext)
      valueConstraints.forEach { checker.solver.add(it) }
      if (spinReduction) {
        val spin = XcfaOcSpinConstraints(eg, window)
        spin.constraints.forEach { checker.solver.add(it) }
        logger.info("k-induction: ${spin.pairs} spin pairs")
      }
      checker.solver.add(And(Or(eg.violations.map { it.guard }), entered))
      val solver = checker.solver as? InterruptibleSolver
      // the lock keeps the timer from interrupting the solver once the check is over
      val lock = Any()
      var running = true
      val timer =
        solver?.let {
          budgetTimer.schedule(
            {
              synchronized(lock) {
                if (running) {
                  interrupted.set(true)
                  solver.interrupt()
                }
              }
            },
            budget.inWholeMilliseconds,
            TimeUnit.MILLISECONDS,
          )
        }
      val status =
        try {
          checker.check(eg.events, eg.pos, ppos, eg.rfs, wss)
        } finally {
          synchronized(lock) { running = false }
          timer?.cancel(false)
        }
      return when {
        interrupted.get() -> null to none
        status?.isUnsat == true -> true to none
        status?.isSat == true ->
          false to
            (runCatching { refinement(eg, window, isolated, checker.solver.model) }
              .getOrDefault(none))
        else -> null to none
      }
    } catch (e: Exception) {
      if (!interrupted.get())
        logger.mainStep("k-induction: window query failed (${e.message?.take(160)})")
      return null to none
    } finally {
      checker.solver.close()
    }
  }

  /**
   * An atomic unit that writes before it reads, if any: the own-state window cuts between units,
   * and so starts no thread between such a write and read.
   */
  private fun writeBeforeRead(eg: XcfaToEventGraph.EventGraph): String? {
    val units = eg.events.values.flatMap { it.values.flatten() }.groupBy { it.clkId }
    val within = eg.pos.filter { it.from.clkId == it.to.clkId }.groupBy({ it.from }, { it.to })
    for (unit in units.values) {
      for (w in unit.filter { it.type == EventType.WRITE }) {
        val seen = mutableSetOf<E>()
        val todo = ArrayDeque(within[w].orEmpty())
        while (todo.isNotEmpty()) {
          val e = todo.removeFirst()
          if (!seen.add(e)) continue
          if (e.type == EventType.READ) return "write before read in an atomic unit: ${w.edge}"
          todo.addAll(within[e].orEmpty())
        }
      }
    }
    return null
  }

  /**
   * The shared variables of the writes of the state at `τ` (foreign writes included) in [model]
   * whose ranges are not yet used, else the start locals whose ranges are not.
   */
  private fun refinement(
    eg: XcfaToEventGraph.EventGraph,
    window: OcWindow,
    foreign: Set<Int>,
    model: Valuation,
  ): Set<VarDecl<*>> {
    val guards = XcfaOcChecker.GuardValues(model)
    val written =
      eg.events
        .filter { (_, byPid) ->
          byPid.any { (pid, list) ->
            list.any {
              it.type == EventType.WRITE &&
                (window.isState(it.edge, pid) || pid in foreign) &&
                guards.holds(it.guardExpr)
            }
          }
        }
        .keys
    return window.refinable(written).ifEmpty { window.refinableLocals() }
  }

  /** The values of the writes of the state at `τ`, by [OcWindow.stateConstraint]. */
  private fun stateValues(
    eg: XcfaToEventGraph.EventGraph,
    window: OcWindow,
  ): MutableList<Expr<BoolType>> {
    val constraints = mutableListOf<Expr<BoolType>>()
    for ((v, byPid) in eg.events) {
      for ((pid, list) in byPid) {
        list
          .filter { it.type == EventType.WRITE && window.isState(it.edge, pid) }
          .forEach { w ->
            window.stateConstraint(v, w.const.ref)?.let { constraints.add(Imply(w.guardExpr, it)) }
          }
      }
    }
    return constraints
  }

  private class ForeignWrites(
    val eg: XcfaToEventGraph.EventGraph,
    val envPid: Int,
    /** The values each foreign write may have ([OcWindow.foreignValues]). */
    val values: List<Expr<BoolType>>,
  )

  /**
   * The own-state window graph with a write for each read that may read a foreign write before `τ`,
   * read only by that read, in a thread of its own; its value is one the writers may write.
   */
  private fun withForeignWrites(eg: XcfaToEventGraph.EventGraph, window: OcWindow): ForeignWrites {
    val instanceOf =
      eg.threads.associate {
        it.pid to
          checkNotNull(window.instanceOf(it.procedure.name)) {
            "no window instance of thread ${it.procedure.name}"
          }
      }
    val envPid = (eg.threads.maxOfOrNull { it.pid } ?: 0) + 1
    val events = eg.events.mapValues { (_, m) -> m.mapValues { it.value.toMutableList() } }
    val rfs =
      eg.rfs
        .mapValues { (_, set) ->
          set.filterTo(mutableSetOf()) {
            it.from.pid == it.to.pid || !window.isOwnState(it.from.edge, it.from.pid)
          }
        }
        .toMutableMap()
    val env = mutableMapOf<VarDecl<*>, MutableList<E>>()
    val values = mutableListOf<Expr<BoolType>>()
    var index = FOREIGN_INDEX
    for ((v, byPid) in eg.events) {
      if (v !in window.sharedVars && v !in eg.memoryDecls) continue // thread-local
      for ((pid, list) in byPid) {
        val instance = instanceOf.getValue(pid)
        val written = window.foreignValues(instance, v)
        for (r in list.filter { it.type == EventType.READ }) {
          // no writer writes a value: no foreign write, rather than an unsatisfiable one
          if (!window.foreign(instance, v) || written?.isEmpty() == true) continue
          val const = v.getConstDecl(index++)
          val w =
            E(const, EventType.WRITE, setOf(), envPid, r.edge, array = r.array, offset = r.offset)
          env.getOrPut(v) { mutableListOf() }.add(w)
          rfs.getOrPut(v) { mutableSetOf() }.add(R(RelationType.RF, w, r))
          window.foreignConstraint(instance, v, const.ref)?.let { values.add(it) }
        }
      }
    }
    val allEvents = events.toMutableMap()
    env.forEach { (v, ws) -> allEvents[v] = (events[v].orEmpty() + (envPid to ws)) }
    return ForeignWrites(eg.copy(events = allEvents, rfs = rfs), envPid, values)
  }
}
