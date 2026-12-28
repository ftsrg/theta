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

import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.stmt.HavocStmt
import hu.bme.mit.theta.core.stmt.MemoryAssignStmt
import hu.bme.mit.theta.core.stmt.SkipStmt
import hu.bme.mit.theta.core.stmt.Stmts.Assign
import hu.bme.mit.theta.core.stmt.Stmts.Assume
import hu.bme.mit.theta.core.stmt.Stmts.Havoc
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Bool
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Or
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.xcfa.model.AtomicBeginLabel
import hu.bme.mit.theta.xcfa.model.AtomicEndLabel
import hu.bme.mit.theta.xcfa.model.EmptyMetaData
import hu.bme.mit.theta.xcfa.model.FenceLabel
import hu.bme.mit.theta.xcfa.model.InvokeLabel
import hu.bme.mit.theta.xcfa.model.JoinLabel
import hu.bme.mit.theta.xcfa.model.NondetLabel
import hu.bme.mit.theta.xcfa.model.NopLabel
import hu.bme.mit.theta.xcfa.model.SequenceLabel
import hu.bme.mit.theta.xcfa.model.StartLabel
import hu.bme.mit.theta.xcfa.model.StmtLabel
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaBuilder
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaGlobalVar
import hu.bme.mit.theta.xcfa.model.XcfaLabel
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.model.XcfaProcedureBuilder
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import hu.bme.mit.theta.xcfa.utils.collectVarsWithAccessType
import hu.bme.mit.theta.xcfa.utils.dereferences
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.isWritten
import hu.bme.mit.theta.xcfa.utils.memoryTypeKey
import java.util.IdentityHashMap

/** The program has a shape the window encoding does not handle. */
internal class WindowUnsupported(message: String) : Exception(message)

/** What the state of a window program at `τ` is ([OcGraphKInduction]). */
internal enum class WindowState {
  /** One write per shared variable: a read of a write before `τ` reads the last one. */
  LAST_WRITES,
  /** [LAST_WRITES] after a pending phase per thread, whose writes take effect after `τ`. */
  PENDING,
  /** Each thread's own state, and unordered foreign writes for the reads of other threads. */
  OWN_STATE,
}

/**
 * The window program of the step case of [OcGraphKInduction] for [k] (see there). With
 * [invariants], the state at `τ` takes only the values of the input's runs ([OcValueSets]), and the
 * variables in [ranged] only their ranges ([OcRanges]); sound only for models without thin air
 * ([CatModel.noThinAir]).
 */
internal class OcWindow(
  private val input: XCFA,
  val k: Int,
  state: WindowState = WindowState.LAST_WRITES,
  private val invariants: Boolean = false,
  private val ranged: Set<VarDecl<*>> = setOf(),
  maxLocations: Int = 200_000,
) {

  private val pending = state == WindowState.PENDING

  private val ownState = state == WindowState.OWN_STATE

  inner class Instance(val id: Int, val procedure: XcfaProcedure, val parent: Instance?) {
    /** The instance each start label of [procedure] starts. */
    val children = IdentityHashMap<StartLabel, Instance>()
    val cuts: Set<XcfaLocation> = backEdgeTargets(procedure)
    val windowName = "${procedure.name}__win$id"
    val startFlag: VarDecl<BoolType> = Decls.Var("__theta_win_start_$id", Bool())
    /** RC11: whether the initial thread started this child of it before `τ`. */
    val startedFlag: VarDecl<BoolType> = Decls.Var("__theta_win_started_$id", Bool())
    val doneFlag: VarDecl<BoolType> = Decls.Var("__theta_win_done_$id", Bool())
    val entryMarker: VarDecl<BoolType> = Decls.Var("__theta_win_entry_$id", Bool())
  }

  val instances = mutableListOf<Instance>()
  val root: Instance
  val window: XCFA

  /** The variables the event graph treats as shared (non-thread-local globals). */
  val sharedVars: Set<VarDecl<*>>

  /** The entry markers: their writes count the cut entries. */
  val entryMarkers: List<VarDecl<BoolType>>

  /**
   * A location right before the entry marker of a cut entry: [loc] is the cut of [instance],
   * entered for the [count]th time; [plain] if outside the pending phase and atomic blocks.
   */
  class Entry(val instance: Instance, val loc: XcfaLocation, val count: Int, val plain: Boolean)

  private val entries = mutableMapOf<String, Entry>()

  /** The cut entry before which the event graph thread [pid] is at [loc], if any. */
  fun entryOf(loc: XcfaLocation, pid: Int): Entry? =
    loc.name.takeIf { it.endsWith("_$pid") }?.let { entries[it.removeSuffix("_$pid")] }

  /** The arbitrary values of the reads of the pending phases: never assigned, dead after it. */
  val pendingValues = mutableSetOf<VarDecl<*>>()

  /** Number of writes the state at `τ` consists of. */
  var stateWrites = 0
    private set

  private val procedureNames = input.procedures.map { it.name }.toSet()
  private var locationBudget = maxLocations

  /**
   * The shared variables each instance may write before `τ` without the write happening before the
   * start of every other instance: all its writes, except for those of the initial thread before it
   * starts any thread. Its start labels write the start flags of the started instances.
   */
  private val foreignWrites: Map<Instance, Set<VarDecl<*>>> by lazy {
    instances.associateWith { instance ->
      val procedure = instance.procedure
      val starts = procedure.edges.filter { e -> e.getFlatLabels().any { it is StartLabel } }
      val afterStart = mutableSetOf<XcfaLocation>()
      val todo = ArrayDeque(starts.map { it.target })
      while (todo.isNotEmpty()) {
        val l = todo.removeFirst()
        if (afterStart.add(l)) l.outgoingEdges.forEach { todo.add(it.target) }
      }
      procedure.edges
        .filter { instance != root || it.source in afterStart || it in starts }
        .flatMap { e ->
          e.getFlatLabels().flatMap { label ->
            when (label) {
              is StartLabel -> listOf(instance.children.getValue(label).startFlag)
              else -> label.collectVarsWithAccessType().filterValues { it.isWritten }.keys
            }
          }
        }
        .toSet() + instance.doneFlag
    }
  }

  private val ownStateEdges = mutableSetOf<Pair<String, String>>()

  /** The edges that make the state at `τ`: the own states, or the root's arbitrary writes. */
  private val stateEdges = mutableSetOf<Pair<String, String>>()

  /** The values the variables of the input take in its runs. */
  private val values by lazy { OcValueSets(input) }

  /** The ranges the integer variables of the input take in its runs. */
  private val ranges by lazy { OcRanges(input) }

  init {
    if (input.initProcedures.size != 1) throw WindowUnsupported("multiple entry points")
    root = instance(input.initProcedures.first().first, null)
    entryMarkers = instances.map { it.entryMarker }
    val flags =
      instances.flatMap { listOf(it.startFlag, it.doneFlag, it.entryMarker) } +
        root.children.values.filter { ownState }.map { it.startedFlag }
    val globals = input.globalVars + flags.map { XcfaGlobalVar(it, False()) }
    sharedVars = globals.filter { !it.threadLocal }.map { it.wrappedVar }.toSet()
    val builder = XcfaBuilder(input.name, globals.toMutableSet())
    val windows = instances.associateWith { WindowProcedure(it) }
    if (ownState) windows.getValue(root).ownStateRootPrefix()
    else windows.getValue(root).rootPrefix(windows.values.flatMap { it.builder.getEdges() })
    windows.values.forEach { builder.addProcedure(it.builder) }
    builder.addEntryPoint(windows.getValue(root).builder, input.initProcedures.first().second)
    window = builder.build()
  }

  /** The shared variables [instance] accesses: its own state at `τ` (RC11). */
  private fun ownState(instance: Instance): List<VarDecl<*>> {
    val accessed = instance.procedure.edges.flatMap { it.collectVarsWithAccessType().keys }.toSet()
    val flag =
      listOfNotNull(instance.startFlag.takeIf { instance.parent.let { it != null && it != root } })
    return sharedVars.filter { it in accessed } + flag
  }

  /**
   * Whether a read by [instance] of the shared variable or memory [v] may read a write before `τ`
   * of another instance that does not happen before the window of [instance] (RC11).
   */
  fun foreign(instance: Instance, v: VarDecl<*>): Boolean =
    v !in sharedVars ||
      (v != instance.startFlag &&
        v != instance.startedFlag &&
        instances.any { it != instance && v in foreignWrites.getValue(it) })

  /**
   * Whether [edge] of thread [pid] writes an instance's own state (RC11), by its location names.
   */
  fun isOwnState(edge: XcfaEdge, pid: Int): Boolean =
    ownStateEdges.any { (s, t) ->
      edge.source.name == "${s}_$pid" && edge.target.name == "${t}_$pid"
    }

  /** Whether [edge] of thread [pid] writes the state at `τ`, by its location names. */
  fun isState(edge: XcfaEdge, pid: Int): Boolean =
    stateEdges.any { (s, t) -> edge.source.name == "${s}_$pid" && edge.target.name == "${t}_$pid" }

  /** The values a write before `τ` of the shared variable [v] may have; null if any. */
  private fun stateValues(v: VarDecl<*>): Values = if (invariants) values.of(v) else null

  /** That the value [e] of a write before `τ` of [v] is one of its values or in its range. */
  fun stateConstraint(v: VarDecl<*>, e: Expr<*>): Expr<BoolType>? =
    stateValues(v)?.let { oneOf(e, it) } ?: inRange(v, ranges.of(v), e)

  /**
   * That the value [e] of a foreign write of [v] read by [instance] is one of [foreignValues], or
   * in the range of its writers.
   */
  fun foreignConstraint(instance: Instance, v: VarDecl<*>, e: Expr<*>): Expr<BoolType>? =
    foreignValues(instance, v)?.let { oneOf(e, it) }
      ?: inRange(
        v,
        writers(instance, v).map { ranges.writtenBy(it.procedure, v) }.reduceOrNull(::join),
        e,
      )

  /**
   * The variables whose values or ranges are not yet used and would constrain the state at `τ`: the
   * candidates of refining [ranged].
   */
  fun refinable(vs: Collection<VarDecl<*>>): Set<VarDecl<*>> =
    if (!invariants) setOf()
    else
      vs.filterTo(mutableSetOf()) { v ->
        v !in ranged && (if (v in sharedVars) values.of(v) else null) == null && unbounded(v)
      }

  /** The locals of the threads whose ranges at their start locations are not yet used. */
  fun refinableLocals(): Set<VarDecl<*>> =
    refinable(instances.flatMap { it.procedure.vars }.filter { it !in sharedVars })

  private fun unbounded(v: VarDecl<*>): Boolean =
    ranges.of(v)?.top == false ||
      instances.any { i -> i.procedure.locs.any { ranges.at(it, v)?.top == false } }

  @Suppress("UNCHECKED_CAST")
  private fun inRange(v: VarDecl<*>, range: Range?, e: Expr<*>): Expr<BoolType>? =
    if (invariants && v in ranged && range != null) range.constraint(e as Expr<IntType>) else null

  private fun join(a: Range?, b: Range?): Range? = if (a == null || b == null) null else a join b

  private fun writers(instance: Instance, v: VarDecl<*>) =
    instances.filter { it != instance && v in foreignWrites.getValue(it) }

  /**
   * The values a foreign write ([foreign]) of [v] read by [instance] may have: those the other
   * instances that may write it before `τ` write; null if any.
   */
  fun foreignValues(instance: Instance, v: VarDecl<*>): Values {
    if (v !in sharedVars) return null
    var result: Values = setOf()
    for (writer in writers(instance, v)) {
      val written =
        if (instances.any { v == it.startFlag || v == it.doneFlag }) setOf(True())
        else if (invariants) values.writtenBy(writer.procedure, v) else null
      result = if (result == null || written == null) null else result + written
    }
    return result
  }

  /** The instance whose window procedure is [name], possibly suffixed by the event graph pid. */
  fun instanceOf(name: String?): Instance? =
    instances.find { it.windowName == name?.substringBefore('[') }

  private fun instance(procedure: XcfaProcedure, parent: Instance?): Instance {
    if (instances.size >= 32) throw WindowUnsupported("too many thread instances")
    val instance = Instance(instances.size, procedure, parent)
    instances.add(instance)
    val onCycle = locationsOnCycles(procedure)
    for (edge in procedure.edges) {
      for (label in edge.label.getFlatLabels()) {
        when (label) {
          is StartLabel -> {
            if (edge.source in onCycle) throw WindowUnsupported("thread started in a loop")
            val callee =
              input.procedures.find { it.name == label.name }
                ?: throw WindowUnsupported("unknown thread procedure ${label.name}")
            var ancestor: Instance? = instance
            while (ancestor != null) {
              if (ancestor.procedure == callee) throw WindowUnsupported("recursive thread start")
              ancestor = ancestor.parent
            }
            instance.children[label] = instance(callee, instance)
          }
          is InvokeLabel ->
            if (label.name in procedureNames) throw WindowUnsupported("procedure call")
          is NondetLabel -> throw WindowUnsupported("nondeterministic label")
          else -> {}
        }
      }
    }
    return instance
  }

  /** The window copy of one instance. */
  private inner class WindowProcedure(private val instance: Instance) {
    private val procedure = instance.procedure
    val builder = XcfaProcedureBuilder(instance.windowName, ProcedurePassManager())
    private val depth = atomicDepths(procedure)
    private val nodes = mutableMapOf<Node, XcfaLocation>()
    private val todo = ArrayDeque<Node>()
    private var fresh = 0
    private var pendingReads = 0

    private val sink: XcfaLocation by lazy { loc("sink") }

    private val finalTarget: XcfaLocation by lazy {
      builder.createFinalLoc()
      val final = builder.finalLoc.get()
      if (instance == root) final
      else loc("done").also { edge(it, final, assign(instance.doneFlag, True())) }
    }

    private val errorTarget: XcfaLocation by lazy {
      builder.createErrorLoc()
      builder.errorLoc.get()
    }

    /** The index of the thread's location at `τ` in [startLocs]. */
    private val mode =
      Decls.Var("__theta_win_mode_${instance.id}", Int()).also { builder.addVar(it) }

    private val startLocs = procedure.locs.filter { it in depth && it.outgoingEdges.isNotEmpty() }

    /** Where the root's prefix ends and the choice of the start location begins. */
    private val choice: XcfaLocation

    init {
      procedure.params.forEach { (v, dir) -> builder.addParam(v, dir) }
      procedure.vars.forEach {
        if (procedure.params.none { p -> p.first == it }) builder.addVar(it)
      }
      builder.createInitLoc()
      choice =
        when {
          instance == root -> loc("prefix")
          ownState -> loc("state").also { ownStateEdge(builder.initLoc, it) }
          else -> builder.initLoc
        }
      starts(choice)
      while (todo.isNotEmpty()) expand(todo.removeFirst())
      normalizeAssumptions()
    }

    private fun loc(name: String): XcfaLocation {
      if (--locationBudget < 0) throw WindowUnsupported("window too large")
      return XcfaLocation("${instance.windowName}_${name}_${fresh++}", metadata = EmptyMetaData)
        .also { builder.addLoc(it) }
    }

    private fun edge(source: XcfaLocation, target: XcfaLocation, vararg labels: XcfaLabel) =
      builder.addEdge(XcfaEdge(source, target, seq(labels.toList()), EmptyMetaData))

    /**
     * The state at `τ`: an arbitrary value for every shared variable, and for the memory cells the
     * window may read (one per literal address, one per other access); then the other threads.
     */
    fun rootPrefix(windowEdges: List<XcfaEdge>) {
      val labels = mutableListOf<XcfaLabel>()
      sharedVars.forEach { labels.add(StmtLabel(Havoc(it))) }
      val derefs = windowEdges.flatMap { it.label.dereferences }
      for ((key, group) in derefs.groupBy { it.memoryTypeKey }) {
        val literal = group.filter { it.array is LitExpr<*> && it.offset is LitExpr<*> }
        val cells = literal.map { it.array to it.offset }.distinct()
        val others = group.size - literal.size
        if (others > MAX_STATE_CELLS) throw WindowUnsupported("too many memory accesses")
        fun fresh(type: Type, name: String) =
          Decls.Var("__theta_win_state_${name}_${stateWrites}", type)
            .also { builder.addVar(it) }
            .ref
        for ((array, offset) in cells) {
          val value = fresh(key.elemType, "value")
          labels.add(
            StmtLabel(MemoryAssignStmt.create(Dereference.of(array, offset, key.elemType), value))
          )
          stateWrites++
        }
        repeat(others) {
          val array = fresh(key.arrayType, "array")
          val offset = fresh(key.offsetType, "offset")
          val value = fresh(key.elemType, "value")
          labels.add(
            StmtLabel(MemoryAssignStmt.create(Dereference.of(array, offset, key.elemType), value))
          )
          stateWrites++
        }
      }
      stateWrites += sharedVars.size
      val stated = loc("state")
      edge(builder.initLoc, stated, *labels.toTypedArray())
      stateEdges.add(builder.initLoc.name to stated.name)
      edge(stated, choice, *startLabels().toTypedArray())
    }

    /** The start of every other instance. */
    private fun startLabels(): List<XcfaLabel> =
      instances
        .filter { it != root }
        .map { child ->
          val handle = Decls.Var("__theta_win_handle_${child.id}", Int())
          builder.addVar(handle)
          val params =
            child.procedure.params.map { (p, _) ->
              Decls.Var("__theta_win_arg_${child.id}_${p.name}", p.type)
                .also { builder.addVar(it) }
                .ref
            }
          StartLabel(child.windowName, params, handle, EmptyMetaData)
        }

    /** Arbitrary values of the shared variables of the instance's own state (RC11). */
    private fun ownStateEdge(source: XcfaLocation, target: XcfaLocation) {
      val labels = ownState(instance).map { StmtLabel(Havoc(it)) }
      stateWrites += labels.size
      edge(source, target, *labels.toTypedArray())
      ownStateEdges.add(source.name to target.name)
      stateEdges.add(source.name to target.name)
    }

    /**
     * [WindowState.OWN_STATE]: the initial thread chooses its location at `τ` and tells each child
     * whether it is started by then, starts the other threads, then makes its own state.
     */
    fun ownStateRootPrefix() {
      val known = loc("known")
      val started = loc("started")
      edge(builder.initLoc, known, StmtLabel(Havoc(mode)), *startedLabels().toTypedArray())
      edge(known, started, *startLabels().toTypedArray())
      ownStateEdge(started, choice)
    }

    /**
     * The start flag and started flag of each child: true if the initial thread is past its start
     * at the chosen location, false if before it, arbitrary if either.
     */
    private fun startedLabels(): List<XcfaLabel> =
      instance.children.flatMap { (label, child) ->
        val startEdges =
          procedure.edges.filter { e -> e.getFlatLabels().any { it === label } }.toSet()
        fun reach(from: Collection<XcfaLocation>, avoid: Set<XcfaEdge>): Set<XcfaLocation> {
          val seen = mutableSetOf<XcfaLocation>()
          val todo = ArrayDeque(from)
          while (todo.isNotEmpty()) {
            val l = todo.removeFirst()
            if (seen.add(l)) l.outgoingEdges.filter { it !in avoid }.forEach { todo.add(it.target) }
          }
          return seen
        }
        val before = reach(listOf(procedure.initLoc), startEdges)
        val after = reach(startEdges.map { it.target }, setOf())
        val either = Decls.Var("__theta_win_either_${child.id}", Bool()).also { builder.addVar(it) }
        val cases =
          startLocs.indices.mapNotNull { i ->
            val l = startLocs[i]
            val at = Eq(mode.ref, Int(i))
            when {
              l !in after -> null
              l !in before -> at
              else -> And(at, either.ref)
            }
          }
        val value = if (cases.isEmpty()) False() else Or(cases)
        listOf(
          StmtLabel(Havoc(either)),
          StmtLabel(Assign(child.startFlag, value)),
          StmtLabel(Assign(child.startedFlag, value)),
        )
      }

    /** The choice of the location the thread is at at `τ`, with arbitrary locals. */
    private fun starts(at: XcfaLocation) {
      val choose = loc("mode")
      edge(at, choose, if (ownState && instance == root) NopLabel else StmtLabel(Havoc(mode)))
      val locals = builder.getVars().filter { it != mode }.map { StmtLabel(Havoc(it)) }
      startLocs.forEachIndexed { i, start ->
        val labels = mutableListOf<XcfaLabel>(StmtLabel(Assume(Eq(mode.ref, Int(i)))))
        labels.addAll(locals)
        labels.addAll(localValues(start))
        // a thread inside an atomic block at `τ` is in a block of its own
        val origin =
          when (depth[start]) {
            0 -> null
            1 -> start.also { labels.add(AtomicBeginLabel()) }
            else -> throw WindowUnsupported("location in nested atomic blocks")
          }
        if (start == procedure.initLoc && instance != root) {
          // not started at `τ`: it runs once its parent starts it
          val waiting = loc("waiting")
          edge(choose, waiting, *labels.toTypedArray())
          edge(waiting, node(start, 0, pending, origin), StmtLabel(Assume(instance.startFlag.ref)))
          edge(waiting, sink, StmtLabel(Assume(Not(instance.startFlag.ref))))
        } else if (ownState && instance.parent == root) {
          // started at `τ`: the initial thread is past its start
          val running = loc("running")
          edge(choose, running, *labels.toTypedArray())
          edge(
            running,
            node(start, 0, pending, origin),
            StmtLabel(Assume(instance.startedFlag.ref)),
          )
          edge(running, sink, StmtLabel(Assume(Not(instance.startedFlag.ref))))
        } else {
          edge(choose, node(start, 0, pending, origin), *labels.toTypedArray())
        }
      }
    }

    /** The values or ranges the locals may have at [start] in a run of the input. */
    private fun localValues(start: XcfaLocation): List<XcfaLabel> =
      if (!invariants) listOf()
      else if (!values.reachable(start) || !ranges.reachable(start))
        listOf(StmtLabel(Assume(False())))
      else
        procedure.vars.mapNotNull { v ->
          (values.at(start, v)?.let { oneOf(v.ref, it) } ?: inRange(v, ranges.at(start, v), v.ref))
            ?.let { StmtLabel(Assume(it)) }
        }

    private fun node(loc: XcfaLocation, count: Int, pend: Boolean, origin: Any?): XcfaLocation =
      when {
        loc.error -> errorTarget
        loc.final -> finalTarget
        loc.outgoingEdges.isEmpty() -> sink
        else ->
          nodes.getOrPut(Node(loc, count, pend, origin)) {
            todo.add(Node(loc, count, pend, origin))
            loc("${loc.name}_c$count${if (pend) "p" else ""}")
          }
      }

    /**
     * The atomic block a path is in after [e] from [source]: none outside blocks, a new one if [e]
     * begins or ends one, otherwise [origin]. The event graph demands that the paths into a
     * location agree on their atomic block, so paths in different blocks stay apart.
     */
    private fun originAfter(e: XcfaEdge, source: XcfaLocation, origin: Any?): Any? =
      when {
        depth[e.target] == 0 -> null
        e.getFlatLabels().any { it is FenceLabel } -> source to e
        else -> origin
      }

    private fun expand(item: Node) {
      val (loc, count, pend, origin) = item
      var source = nodes.getValue(item)
      // the branch conditions of this location read the same values in every branch
      val conditions = mutableMapOf<Expr<*>, Expr<*>>()
      if (pend) {
        // the end of the pending phase: an exclusive choice, as every branching of the event graph
        val stay = arbitrary(Bool())
        val inside = loc("pending")
        edge(source, node(loc, count, false, origin), StmtLabel(Assume(Not(stay))))
        edge(source, inside, StmtLabel(Assume(stay)))
        source = inside
      }
      for (e in loc.outgoingEdges) {
        val label = rewrite(e.label).let { if (pend) unread(it, conditions) else it }
        val next = originAfter(e, source, origin)
        if (e.target !in instance.cuts) {
          edge(source, node(e.target, count, pend, next), label)
        } else if (count == k) {
          edge(source, sink, label)
        } else {
          val mid = loc("entry")
          entries[mid.name] = Entry(instance, e.target, count + 1, !pend && next == null)
          edge(source, mid, label)
          edge(mid, node(e.target, count + 1, pend, next), assign(instance.entryMarker, True()))
        }
      }
    }

    /** A fresh local that is never assigned: in the acyclic window it has one arbitrary value. */
    @Suppress("UNCHECKED_CAST")
    private fun <T : Type> arbitrary(type: T): Expr<T> =
      Decls.Var("__theta_win_pending_${instance.id}_${pendingReads++}", type)
        .also {
          builder.addVar(it)
          pendingValues.add(it)
        }
        .ref as Expr<T>

    /**
     * A label of the pending phase: its reads of shared memory become arbitrary values, so they are
     * not events. The leading assumptions (the branch condition) take their values from
     * [conditions], shared by the branches of a location; every other read gets its own value.
     */
    private fun unread(label: XcfaLabel, conditions: MutableMap<Expr<*>, Expr<*>>): XcfaLabel {
      // a read of a shared variable returns a value some write writes, so one of its values
      val read = mutableListOf<Expr<BoolType>>()
      fun value(e: Expr<*>): Expr<*> =
        arbitrary(e.type).also { a ->
          ((e as? RefExpr<*>)?.decl as? VarDecl<*>)?.let { stateConstraint(it, a) }?.let(read::add)
        }
      fun subst(e: Expr<*>, values: MutableMap<Expr<*>, Expr<*>>?): Expr<*> =
        when {
          (e is RefExpr<*> && e.decl in sharedVars) || e is Dereference<*, *, *> ->
            values?.getOrPut(e) { value(e) } ?: value(e)
          e.ops.isEmpty() -> e
          else -> e.withOps(e.ops.map { subst(it, values) })
        }
      var leading = true
      val labels =
        label.getFlatLabels().map { l ->
          leading = leading && l is StmtLabel && l.stmt is AssumeStmt
          val values = if (leading) conditions else null
          when (l) {
            is NopLabel,
            is FenceLabel -> l
            is StmtLabel ->
              when (val stmt = l.stmt) {
                is AssignStmt<*> ->
                  StmtLabel(AssignStmt.create<Type>(stmt.varDecl, subst(stmt.expr, values)))
                is AssumeStmt -> StmtLabel(Assume(asBool(subst(stmt.cond, values))))
                is HavocStmt<*>,
                is SkipStmt -> l
                is MemoryAssignStmt<*, *, *> -> {
                  val deref = stmt.deref
                  val ops =
                    listOf(subst(deref.array, values), subst(deref.offset, values)) +
                      deref.ops.drop(2)
                  StmtLabel(
                    MemoryAssignStmt.create(
                      deref.withOps(ops) as Dereference<*, *, *>,
                      subst(stmt.expr, values),
                    )
                  )
                }
                else -> throw WindowUnsupported("statement in a pending phase: $stmt")
              }
            else -> throw WindowUnsupported("label in a pending phase: $l")
          }
        }
      return seq(read.map { StmtLabel(Assume(it)) } + labels)
    }

    /** Start labels set the started instance's flag; joins wait for its done flag. */
    private fun rewrite(label: XcfaLabel): XcfaLabel =
      when (label) {
        is SequenceLabel -> SequenceLabel(label.labels.map { rewrite(it) }, label.metadata)
        is StartLabel -> assign(instance.children.getValue(label).startFlag, True())
        is JoinLabel -> {
          val joined =
            instance.children
              .filterKeys { it.pidVar == label.pidVar }
              .values
              .map { it.doneFlag.ref }
          if (joined.isEmpty()) throw WindowUnsupported("join of a thread started elsewhere")
          StmtLabel(Assume(if (joined.size == 1) joined.first() else Or(joined)))
        }
        else -> label
      }

    private fun mayConstrainRead(label: XcfaLabel) =
      label is StmtLabel &&
        label.stmt is AssumeStmt &&
        ExprUtils.getVars((label.stmt as AssumeStmt).cond).any { it in sharedVars }

    /**
     * Splits edges before every assumption on shared variables that is not their first label, then
     * gives every such assumption that is the only way out of its location a stuck alternative.
     */
    private fun normalizeAssumptions() {
      for (e in builder.getEdges().toList()) {
        val labels = e.getFlatLabels()
        val cuts = labels.indices.filter { it > 0 && mayConstrainRead(labels[it]) }
        if (cuts.isEmpty()) continue
        builder.removeEdge(e)
        var source = e.source
        var from = 0
        for (cut in cuts) {
          val mid = loc("split")
          builder.addEdge(XcfaEdge(source, mid, seq(labels.subList(from, cut)), EmptyMetaData))
          source = mid
          from = cut
        }
        builder.addEdge(
          XcfaEdge(source, e.target, seq(labels.subList(from, labels.size)), e.metadata)
        )
      }
      for (l in builder.getLocs().toList()) {
        val out = l.outgoingEdges.singleOrNull() ?: continue
        val first = out.getFlatLabels().firstOrNull() ?: continue
        if (!mayConstrainRead(first)) continue
        val cond = ((first as StmtLabel).stmt as AssumeStmt).cond
        edge(l, sink, StmtLabel(Assume(Not(cond))))
      }
    }
  }

  /**
   * A location of the window copy: a location of the input, cut entries so far, phase, and where
   * the current atomic block began.
   */
  private data class Node(
    val loc: XcfaLocation,
    val count: Int,
    val pend: Boolean,
    val origin: Any?,
  )

  companion object {
    private const val MAX_STATE_CELLS = 64

    private fun assign(v: VarDecl<BoolType>, value: Expr<BoolType>) = StmtLabel(Assign(v, value))

    @Suppress("UNCHECKED_CAST") private fun asBool(e: Expr<*>) = e as Expr<BoolType>

    private fun seq(labels: List<XcfaLabel>): XcfaLabel =
      when (labels.size) {
        0 -> NopLabel
        1 -> labels[0]
        else -> SequenceLabel(labels.toList())
      }

    /** Targets of the back edges of a depth-first search: every cycle passes one of them. */
    fun backEdgeTargets(procedure: XcfaProcedure): Set<XcfaLocation> {
      val targets = linkedSetOf<XcfaLocation>()
      val onStack = mutableSetOf<XcfaLocation>()
      val finished = mutableSetOf<XcfaLocation>()
      val stack = mutableListOf<Pair<XcfaLocation, Iterator<XcfaEdge>>>()
      fun push(loc: XcfaLocation) {
        onStack.add(loc)
        stack.add(loc to loc.outgoingEdges.toList().iterator())
      }
      push(procedure.initLoc)
      while (stack.isNotEmpty()) {
        val (loc, edges) = stack.last()
        if (edges.hasNext()) {
          val target = edges.next().target
          if (target in onStack) targets.add(target) else if (target !in finished) push(target)
        } else {
          stack.removeLast()
          onStack.remove(loc)
          finished.add(loc)
        }
      }
      return targets
    }

    /** Locations that can reach themselves. */
    fun locationsOnCycles(procedure: XcfaProcedure): Set<XcfaLocation> =
      procedure.locs
        .filter { start ->
          val seen = mutableSetOf<XcfaLocation>()
          val todo = ArrayDeque(start.outgoingEdges.map { it.target })
          var found = false
          while (todo.isNotEmpty() && !found) {
            val l = todo.removeFirst()
            if (l == start) found = true
            else if (seen.add(l)) l.outgoingEdges.forEach { todo.add(it.target) }
          }
          found
        }
        .toSet()

    /** The atomic nesting depth at each location reachable from the initial one. */
    fun atomicDepths(procedure: XcfaProcedure): Map<XcfaLocation, Int> {
      val depth = mutableMapOf(procedure.initLoc to 0)
      val todo = ArrayDeque(listOf(procedure.initLoc))
      while (todo.isNotEmpty()) {
        val l = todo.removeFirst()
        for (e in l.outgoingEdges) {
          var d = depth.getValue(l)
          for (label in e.getFlatLabels()) {
            if (label is AtomicBeginLabel) d++
            if (label is AtomicEndLabel) d--
          }
          if (d < 0) throw WindowUnsupported("unbalanced atomic block")
          val old = depth[e.target]
          if (old == null) {
            depth[e.target] = d
            todo.add(e.target)
          } else if (old != d && !e.target.error && !e.target.final) {
            throw WindowUnsupported("atomic nesting differs at ${e.target.name}")
          }
        }
      }
      return depth
    }
  }
}

/** Whether [e] is one of [values]. */
internal fun oneOf(e: Expr<*>, values: Set<LitExpr<*>>): Expr<BoolType> =
  if (values.isEmpty()) False() else Or(values.map { Eq(e, it) })
