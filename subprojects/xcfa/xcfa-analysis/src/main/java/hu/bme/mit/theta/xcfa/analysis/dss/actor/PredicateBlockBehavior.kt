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
package hu.bme.mit.theta.xcfa.analysis.dss.actor

import hu.bme.mit.theta.analysis.Trace
import hu.bme.mit.theta.analysis.algorithm.arg.ArgNode
import hu.bme.mit.theta.analysis.algorithm.arg.ArgTrace
import hu.bme.mit.theta.analysis.ptr.PtrState
import hu.bme.mit.theta.core.decl.Decls.Param
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.model.BasicSubstitution
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Exists
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.SolverManager
import hu.bme.mit.theta.xcfa.analysis.XcfaAction
import hu.bme.mit.theta.xcfa.analysis.XcfaPrec
import hu.bme.mit.theta.xcfa.analysis.XcfaState
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.BlockXcfaExtraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.CheckerFactory
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPredicateOperators
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssTreeAbstraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUndecidedQueryException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationConditions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectAssumePreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectPreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.combinePredPrecs
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computePathViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computeViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.extractBlockXcfa
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.getPredPrec
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.hasInternalCycle
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.instantiateAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.packPostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.packTreePostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.runWorkerConfig
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.tiedAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withoutAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.analysis.reverseMapping
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.passes.changeVars
import hu.bme.mit.theta.xcfa.utils.collectVars

/** Legacy Z3: its interpolation handles C integer arithmetic, but it is not thread-safe. */
const val DEFAULT_DSS_SOLVER = "Z3"

/** The solver of the concurrent executor, which needs a thread-safe one. */
const val CONCURRENT_DSS_SOLVER = "Z3:new"

/**
 * Experimental (`-Dtheta.dss.quantifiedExclusions=true`): a known error path whose condition cannot
 * be freed of auxiliary variables is excluded by a quantified formula instead of failing the block.
 */
private val QUANTIFIED_EXCLUSIONS = java.lang.Boolean.getBoolean("theta.dss.quantifiedExclusions")

/** How many instances of one known error path a block excludes before its verdict is unknown. */
private const val MAX_PATH_INSTANCES = 16

/** CPAchecker's `DssBlockAnalysis`, running a Theta checker on the extracted block. */
class PredicateBlockBehavior(
  private val wholeProgram: XCFA,
  private val sourceProcedure: XcfaProcedure,
  private val block: Block,
  private val checkerRoster: DssCheckerRoster,
  private val useGlobalPredicatePool: Boolean = true,
  private val resetPrecisionForEveryRun: Boolean = false,
  private val reuseBlockPrecision: Boolean = false,
  private val checkerFallback: Boolean = false,
  private val solverFactory: SolverFactory? = null,
  private val treePostcondition: Boolean = false,
  private val treeExitPaths: Boolean = false,
  private val treeAbstraction: DssTreeAbstraction = DssTreeAbstraction.CARTESIAN,
  private val violationConditionMode: DssViolationConditions = DssViolationConditions.ALL_PATHS,
  /** Whether [newPathFrom] looks for another path when a run found known ones only. */
  private val knownPathSearch: Boolean = true,
) : DssBlockBehavior {

  private val statistics = DssBlockStatistics()

  private data class Summary(val state: Expr<BoolType>, val precision: Set<Expr<BoolType>>) {
    val isTop: Boolean
      get() = state == True()
  }

  private sealed interface RunResult {
    data class Safe(val postcondition: Expr<BoolType>, val precision: Set<Expr<BoolType>>) :
      RunResult

    /** [paths]: the counterexample's first, then the graph's other ones (GRAPH_PATHS). */
    data class Unsafe(val paths: List<PathViolation>) : RunResult
  }

  private data class PathViolation(
    val condition: Expr<BoolType>,
    val reachedReceivedViolation: Boolean,
    val edges: List<XcfaEdge>,
  )

  /** No exact condition over all paths exists, so only per-path ones can be computed. */
  private val hasCycle: Boolean by lazy { hasInternalCycle(block) }

  private val usesPathViolations: Boolean by lazy {
    violationConditionMode != DssViolationConditions.ALL_PATHS || hasCycle
  }

  private val pathViolationsSoFar = linkedSetOf<Expr<BoolType>>()

  /**
   * Whether the last analysis found a new error path: then the block's other paths are still to be
   * searched, also when the predecessor answers with an unchanged postcondition.
   */
  private var pathsPending = false

  private data class AnalysisResult(
    val summaries: List<Summary>,
    val violationCondition: Expr<BoolType>?,
  )

  private val operators by lazy {
    DssPredicateOperators(solverFactory ?: SolverManager.resolveSolverFactory(DEFAULT_DSS_SOLVER))
  }

  private val startPrecision: Set<Expr<BoolType>> by lazy {
    if (useGlobalPredicatePool) wholeProgram.collectAssumePreds() else emptySet()
  }

  private var fastestChecker: Int? = null

  private val ownPrecision = linkedSetOf<Expr<BoolType>>()

  private val preconditions = LinkedHashMap<String, MutableList<Summary>>()
  private val violationConditions = LinkedHashMap<String, MutableList<Expr<BoolType>>>()

  private var containsViolationInsideBlock = false

  private val ownTargets: List<XcfaLocation> = block.locations.filter { it.error }

  private val invariantsByStart = HashMap<Expr<BoolType>, Map<XcfaLocation, List<Expr<BoolType>>>>()
  private val violationRecords = mutableListOf<DssViolationRecord>()
  private val reportedViolationConditions = mutableListOf<Expr<BoolType>>()

  override fun initialMessages(): Collection<DssMessage> = runInitialAnalysis()

  override fun onPostCondition(message: DssPostConditionMessage): Collection<DssMessage> =
    if (storePrecondition(message) || pathsPending) analyzePrecondition() else emptyList()

  override fun onViolationCondition(message: DssViolationConditionMessage): Collection<DssMessage> =
    if (storeViolationCondition(message)) analyzeViolationCondition(message.senderId)
    else emptyList()

  private fun top() = Summary(True(), startPrecision)

  /**
   * Explores the block from top. Only the root publishes the postcondition, as top is its real
   * precondition; elsewhere a postcondition from top would feed itself back through a loop.
   */
  fun runInitialAnalysis(): Collection<DssMessage> {
    return when (val result = run(top(), violationCondition = null)) {
      is RunResult.Safe ->
        if (!block.isRoot || result.postcondition == False()) emptyList()
        else reportPostconditions(listOf(Summary(result.postcondition, result.precision)))
      is RunResult.Unsafe -> {
        containsViolationInsideBlock = true
        if (result.paths.isEmpty()) reportViolationConditions(targetsOfOwnViolations())
        else {
          result.paths.forEach {
            violationRecords += DssPathViolation(it.condition, it.edges, false, emptyList())
          }
          reportViolationCondition(accumulatePathViolations(result.paths.map { it.condition }))
        }
      }
    }
  }

  /**
   * CPAchecker's `AlwaysReplacePreconditionHandler`: the message replaces everything stored from
   * its sender; returns whether the analysis should proceed, i.e. whether the states changed.
   */
  fun storePrecondition(message: DssPostConditionMessage): Boolean {
    val received = message.postconditions.map { Summary(it, message.precision) }
    val stored = preconditions[message.senderId]
    if (stored != null && statesEqual(received, stored)) {
      // The recorded witness states are keyed by the stored states, which the new ones only repeat
      preconditions[message.senderId] =
        stored.map { it.copy(precision = message.precision) }.toMutableList()
      return false
    }
    preconditions[message.senderId] = received.toMutableList()
    return true
  }

  /**
   * Whether both lists cover the same entry states. CPAchecker matches the states pairwise, but
   * Theta's states are not canonical: the same union can arrive split differently every round.
   */
  private fun statesEqual(states1: List<Summary>, states2: List<Summary>): Boolean {
    val union1 = Or(states1.map { it.state })
    val union2 = Or(states2.map { it.state })
    return operators.isLeq(union1, union2) && operators.isLeq(union2, union1)
  }

  /** Returns false if the condition is unsatisfiable or repeats the sender's last one. */
  fun storeViolationCondition(message: DssViolationConditionMessage): Boolean {
    val condition =
      requireNotNull(message.violationCondition) { "Expected a violation condition in $message" }
    val sender = message.senderId
    statistics.violationConditionsReceived++
    val old = violationConditions.remove(sender).orEmpty().toSet()
    if (operators.isUnsat(condition)) return false
    violationConditions[sender] = mutableListOf(condition)
    return condition !in old
  }

  /**
   * Also without a violation condition: on a cycle of blocks nobody else would start the others.
   */
  fun analyzePrecondition(): Collection<DssMessage> {
    val received =
      violationConditions.flatMap { (sender, conditions) -> conditions.map { sender to it } }
    val result = analyzeViolationCondition(received)
    return reportViolationCondition(result.violationCondition) +
      reportPostconditions(result.summaries)
  }

  fun analyzeViolationCondition(sender: String): Collection<DssMessage> {
    val violations = violationConditions[sender]
    require(!violations.isNullOrEmpty()) { "No violation condition found for sender ID: $sender" }
    val result = analyzeViolationCondition(violations.map { sender to it })
    return reportPostconditions(result.summaries) +
      reportViolationCondition(result.violationCondition)
  }

  /**
   * Runs the block analysis with [received] attached at the block exit from every stored
   * precondition, as CPAchecker's `AlwaysReplaceExplorationEngine` does: a postcondition replaces
   * its sender's earlier ones, so it must cover all of them. While a predecessor has not sent
   * anything, a speculative run from top looks for violations only; its postcondition is dropped.
   */
  private fun analyzeViolationCondition(
    received: List<Pair<String, Expr<BoolType>>>
  ): AnalysisResult {
    val violations = received.map { it.second }
    val startStates = linkedSetOf<Summary>()
    startStates.addAll(preconditions.values.flatten())
    if (block.isRoot) startStates.add(top())
    // Non-top first: a top summary would otherwise deduplicate the others away
    val orderedStartStates = startStates.sortedBy { it.isTop }.map { it to false }.toMutableList()
    val speculative =
      !block.isRoot &&
        !preconditions.keys.containsAll(block.predecessorIds) &&
        startStates.none { it.isTop }
    if (speculative) orderedStartStates += top() to true
    val violationCondition = if (violations.isEmpty()) null else Or(violations)
    val summaries = mutableListOf<Summary>()
    var targetReached = false
    var reportReceivedViolations = false
    val pathViolations = mutableListOf<Expr<BoolType>>()
    var analyzedTrivial = false
    for ((start, discardSummary) in orderedStartStates) {
      if (start.isTop && analyzedTrivial) continue
      analyzedTrivial = analyzedTrivial || start.isTop
      val precision =
        if (resetPrecisionForEveryRun || start.isTop) startPrecision
        else combinePrecisionIfPossible() ?: start.precision
      // Without the start state's atoms, the block-end abstraction can forget the precondition
      val startState = start.copy(precision = precision + listOf(start.state).collectPreds())

      when (val result = run(startState, violationCondition)) {
        is RunResult.Safe -> {
          if (!discardSummary && result.postcondition != False()) {
            summaries += Summary(result.postcondition, result.precision)
          }
        }
        is RunResult.Unsafe -> {
          // The checker stopped at the cex, so the postcondition needs a run without targets
          if (!discardSummary) {
            val summary =
              run(startState, violationCondition = null, keepSpecificationTargets = false)
            // Dropping these states would leave reachable exit states out of the postcondition
            check(summary is RunResult.Safe) {
              "Block ${block.id}: the run without targets reached an error location: $summary"
            }
            if (summary.postcondition != False()) {
              summaries += Summary(summary.postcondition, summary.precision)
            }
          }
          targetReached = true
          // Never suppressed: the predecessor replaces its stored condition with every new one
          if (violations.isNotEmpty()) reportReceivedViolations = true
          for (path in newPathsOf(startState, result, violationCondition)) {
            if (path.condition in pathViolations) continue
            pathViolations += path.condition
            violationRecords +=
              DssPathViolation(
                path.condition,
                path.edges,
                path.reachedReceivedViolation,
                if (path.reachedReceivedViolation) received else emptyList(),
              )
          }
        }
      }
    }

    if (!targetReached) {
      pathsPending = false
      return AnalysisResult(summaries, null)
    }
    if (usesPathViolations) {
      val condition = accumulatePathViolations(pathViolations)
      return AnalysisResult(summaries, condition)
    }
    // The cex does not tell which target it reached, so the condition covers all of them
    val targets = buildMap {
      if (containsViolationInsideBlock) putAll(targetsOfOwnViolations())
      if (reportReceivedViolations && violationCondition != null) {
        put(block.finalLocation, violationCondition)
      }
    }
    val newViolationCondition =
      targets
        .takeIf { it.isNotEmpty() }
        ?.let { computeViolationCondition(block, it) }
        ?.also { condition ->
          val used = if (reportReceivedViolations) received else emptyList()
          violationRecords += DssAllPathsViolation(condition, targets, used)
        }
    return AnalysisResult(summaries, newViolationCondition)
  }

  private fun targetsOfOwnViolations(): Map<XcfaLocation, Expr<BoolType>> =
    ownTargets.associateWith { True() }

  private fun combinePrecisionIfPossible(): Set<Expr<BoolType>>? {
    if (preconditions.isEmpty()) return null
    return combinePredPrecs(preconditions.values.flatten().map { it.precision }) + startPrecision
  }

  private fun run(
    start: Summary,
    violationCondition: Expr<BoolType>?,
    keepSpecificationTargets: Boolean = true,
    recordInvariants: Boolean = true,
  ): RunResult {
    statistics.analyses++
    val extraction =
      extractBlockXcfa(
        sourceProcedure,
        block,
        precondition = start.state.takeUnless { start.isTop },
        violationCondition = violationCondition,
        keepSpecificationTargets = keepSpecificationTargets,
      )
    val initialPredicates =
      if (reuseBlockPrecision) start.precision + ownPrecision else start.precision
    val initialPrecision = initialPredicates.takeIf { it.isNotEmpty() }?.let(::getPredPrec)
    val result = runWithCheckerFallback { checker ->
      runWorkerConfig(extraction.xcfa, checker, initialPrecision).also {
        check(it.isSafe || it.isUnsafe) { "Inconclusive block analysis result: $it" }
      }
    }
    if (reuseBlockPrecision) {
      (result.prec.orElse(null) as? XcfaPrec<*>)?.let { ownPrecision += it.collectPreds() }
    }
    if (result.isUnsafe) {
      if (!usesPathViolations) return RunResult.Unsafe(emptyList())
      val cexPath = pathViolation(result.asUnsafe().cex, extraction)
      val others =
        if (violationConditionMode != DssViolationConditions.GRAPH_PATHS) emptyList()
        else graphPaths(result.asUnsafe().proof, extraction, start)
      return RunResult.Unsafe((listOf(cexPath) + others).distinctBy { it.condition })
    }
    val proof = result.asSafe().proof
    if (recordInvariants) {
      // The entry's states are the preconditions, which the predecessors' exits already cover;
      // a bounded checker's proof may say nothing about them, which would hide the others
      val entry = extraction.entryLocation
      val keepEntry = block.isRoot || entry.incomingEdges.any { it != extraction.preconditionEdge }
      invariantsByStart[start.state] =
        proof
          .getPartitions()
          .entries
          .filter { (clone, _) -> keepEntry || clone != entry }
          .mapNotNull { (clone, states) ->
            extraction.originalLocations[clone]?.let { it to states }
          }
          .groupBy({ it.first }, { it.second })
          .mapValues { (_, states) -> states.flatten().map { it.toExpr() }.distinct() }
    }
    val reached = proof.getPartitions().values.flatten().map { it.toExpr() }
    val precision = reached.collectPreds() + start.precision
    val postcondition =
      treePostconditionOf(proof, extraction.exitLocation, precision)
        ?: packPostcondition(result, extraction.exitLocation)
    return RunResult.Safe(normalize(postcondition), precision)
  }

  /**
   * With [treePostcondition], the postcondition from the paths of a CEGAR checker's tree; null
   * without a tree, or if a query fails (the plain postcondition is just as sound).
   */
  private fun treePostconditionOf(
    proof: LocationInvariants,
    exit: XcfaLocation,
    precision: Set<Expr<BoolType>>,
  ): Expr<BoolType>? {
    if (!treePostcondition || proof.tree == null) return null
    return try {
      packTreePostcondition(
          proof,
          exit,
          precision,
          solverFactory ?: SolverManager.resolveSolverFactory(DEFAULT_DSS_SOLVER),
          exactExits = treeExitPaths,
          abstraction = treeAbstraction,
        )
        ?.also { statistics.treePostconditions++ }
    } catch (e: InterruptedException) {
      throw e
    } catch (e: Exception) {
      statistics.treePostconditionFailures++
      null
    }
  }

  /**
   * GRAPH_PATHS: the error paths to the other target nodes of the checker's graph that are feasible
   * from [start]. Abstract paths, which the checker has not refined yet, may be spurious; the exact
   * path condition then contradicts the start state. A covered target node still ends its own path
   * (the second path into an error location is covered by the first); below a covered node, the
   * graph has no paths.
   */
  @Suppress("UNCHECKED_CAST")
  private fun graphPaths(
    proof: LocationInvariants,
    extraction: BlockXcfaExtraction,
    start: Summary,
  ): List<PathViolation> {
    val tree = proof.tree ?: return emptyList()
    val precondition = start.state
    return tree.nodes
      .filter { node -> node.isTarget && node.properAncestors().noneMatch { it.isSubsumed } }
      .mapNotNull { node ->
        val trace = ArgTrace.to(node as ArgNode<XcfaState<PtrState<*>>, XcfaAction>).toTrace()
        val path = pathViolation(trace, extraction)
        if (operators.isUnsat(And(precondition, path.condition))) {
          statistics.graphPathsInfeasible++
          null
        } else {
          statistics.graphPaths++
          path
        }
      }
  }

  /**
   * The paths of [result] not known yet; if all of them are, paths from [start] outside all known
   * ones ([newPathFrom]), unless [knownPathSearch] is off.
   */
  private fun newPathsOf(
    start: Summary,
    result: RunResult.Unsafe,
    violationCondition: Expr<BoolType>?,
  ): List<PathViolation> {
    val fresh = result.paths.filter { it.condition !in pathViolationsSoFar }
    if (fresh.isNotEmpty() || result.paths.isEmpty() || !knownPathSearch) return fresh
    return newPathFrom(start, violationCondition)
  }

  private fun pathViolation(
    cex: Trace<XcfaState<PtrState<*>>, XcfaAction>,
    extraction: BlockXcfaExtraction,
  ): PathViolation {
    val actions = cex.actions
    check(actions.isNotEmpty() && actions.last().target.error) {
      "Block ${block.id}: counterexample does not end in an error location: $actions"
    }
    val originalOf =
      cex.states
        .flatMap { state -> state.processes.values.flatMap { it.varLookup } }
        .fold(mapOf<VarDecl<*>, VarDecl<*>>()) { acc, lookup -> acc + lookup.reverseMapping() }
    fun XcfaAction.isOn(edge: XcfaEdge?) =
      edge != null && source == edge.source && target == edge.target
    val path = actions.drop(actions.indexOfFirst { it.isOn(extraction.preconditionEdge) } + 1)
    val labels = path.map { it.label.changeVars(originalOf) }
    // Checked on the path, not the condition: the wp turns a havoc into an aux variable, so a
    // checker-local variable (a memory array a pass havocs at the block's start) would vanish
    val unknown =
      labels
        .flatMap { it.collectVars() }
        .distinct()
        .filterNot { it in programVars || DssAuxVars.isAux(it) }
    check(unknown.isEmpty()) {
      "Block ${block.id}: error path over variables outside the program $unknown: $labels"
    }
    val condition = computePathViolationCondition(labels)
    val clonesByEnds = extraction.originalEdges.keys.groupBy { it.source to it.target }
    val edges =
      path.mapNotNull { action ->
        val clones = clonesByEnds[action.source to action.target].orEmpty()
        val clone =
          clones.singleOrNull()
            ?: clones.firstOrNull { it.label == action.label.changeVars(originalOf) }
        clone?.let(extraction.originalEdges::get)
      }
    return PathViolation(condition, actions.last().isOn(extraction.violationConditionEdge), edges)
  }

  /**
   * Paths from [start] outside all known ones (none if there is none), for a run that found known
   * paths only. A run yields few paths, and its predecessors may refute every path sent so far, so
   * a known path must not hide the others; [pathsPending] makes the block look again.
   */
  private fun newPathFrom(
    start: Summary,
    violationCondition: Expr<BoolType>?,
  ): List<PathViolation> {
    repeat(MAX_PATH_INSTANCES) {
      val exclusions = pathViolationsSoFar.flatMap { exclusionsOf(it, start.state) }
      val outside = start.copy(state = And(start.state, Not(Or(exclusions))))
      val next =
        (run(outside, violationCondition, recordInvariants = false) as? RunResult.Unsafe)?.paths
          ?: return emptyList()
      val fresh = next.filter { it.condition !in pathViolationsSoFar }
      if (fresh.isNotEmpty()) return fresh
      // Only an instantiated exclusion leaves states of a known path in: exclude more of them
      for (path in next) {
        check(path.condition in pathInstances) {
          "Block ${block.id}: an excluded error path recurred: ${path.condition}"
        }
        addInstance(path.condition, outside.state)
      }
    }
    throw DssUndecidedQueryException(
      IllegalStateException(
        "Block ${block.id}: a known error path still recurs after $MAX_PATH_INSTANCES instances " +
          "of its nondeterministic values were excluded"
      )
    )
  }

  /**
   * Instances of the path violation conditions that [withoutAuxVars] cannot free of auxiliary
   * variables, each with concrete values for the tied ones (see [addInstance]).
   */
  private val pathInstances = HashMap<Expr<BoolType>, MutableList<Expr<BoolType>>>()

  /**
   * What to exclude of known path [condition]'s states: the condition itself, freed of auxiliary
   * variables, if that is exact; else its instances so far, at least one (from [start]).
   */
  private fun exclusionsOf(condition: Expr<BoolType>, start: Expr<BoolType>): List<Expr<BoolType>> {
    pathInstances[condition]?.let {
      return it
    }
    withoutAuxVars(condition, operators::uniqueValue) { !operators.isUnsat(it) }
      ?.let {
        return listOf(it)
      }
    if (QUANTIFIED_EXCLUSIONS) return listOf(existentialClosure(condition))
    addInstance(condition, start)
    return pathInstances.getValue(condition)
  }

  /**
   * Adds an instance of [condition]: its tied auxiliary variables (`exists a. P(a)`) take their
   * values in a model of [context] && [condition], giving `P(v)`. `P(v)` implies `exists a. P(a)`,
   * so excluding it excludes only states of the known path, never those of another one, and a model
   * in which the path recurs yields the next instance. Unsatisfiable: the path has no state left.
   */
  private fun addInstance(condition: Expr<BoolType>, context: Expr<BoolType>) {
    statistics.pathInstances++
    val tied = tiedAuxVars(condition)
    val values = operators.modelOf(And(context, condition), tied)
    val instance =
      if (values == null) False()
      else
        checkNotNull(
          withoutAuxVars(instantiateAuxVars(condition, values), operators::uniqueValue) {
            !operators.isUnsat(it)
          }
        ) {
          "Block ${block.id}: an instance of a path violation condition still ties auxiliary " +
            "variables to program variables: $condition with $values"
        }
    pathInstances.getOrPut(condition) { mutableListOf() } += instance
  }

  /**
   * [condition] with its auxiliary variables bound by an explicit `exists`, which they implicitly
   * are; negated, it excludes the path for every value of them. Experimental: the block checker and
   * the DSS solver then get quantified formulas (only Z3 takes them).
   */
  private fun existentialClosure(condition: Expr<BoolType>): Expr<BoolType> {
    val aux = DssAuxVars.collectVars(condition)
    val params = aux.map { Param("${it.name}_q", it.type) }
    val substitution = BasicSubstitution.builder()
    aux.zip(params).forEach { (decl, param) -> substitution.put(decl, param.ref) }
    return Exists(params, substitution.build().apply(condition))
  }

  /** Predecessors keep only the last condition per sender, so refuted paths must stay in. */
  private fun accumulatePathViolations(new: Collection<Expr<BoolType>>): Expr<BoolType>? {
    val fresh = new.distinct().filter { it !in pathViolationsSoFar }
    pathViolationsSoFar += fresh
    pathsPending = !block.isRoot && fresh.isNotEmpty()
    if (new.isEmpty()) return null
    return Or(pathViolationsSoFar)
  }

  private val programVars: Set<VarDecl<*>> by lazy {
    sourceProcedure.vars + wholeProgram.globalVars.map { it.wrappedVar }
  }

  private inline fun <T> runWithCheckerFallback(analysis: (CheckerFactory) -> T): T {
    val leader = fastestChecker
    if (checkerRoster.ranksPerBlock && leader == null) return runEveryChecker(analysis)
    val order = leader?.let { listOf(it) + (0 until checkerRoster.size).filter { i -> i != it } }
    val attempts = order?.size ?: if (checkerFallback) checkerRoster.size else 1
    var failure: Exception? = null
    repeat(attempts) { attempt ->
      val index = order?.get(attempt)
      try {
        return analysis(if (index != null) checkerRoster[index] else checkerRoster.next(attempt))
      } catch (e: InterruptedException) {
        throw e
      } catch (e: Exception) {
        failure?.addSuppressed(e) ?: run { failure = e }
      }
    }
    throw checkNotNull(failure)
  }

  private inline fun <T> runEveryChecker(analysis: (CheckerFactory) -> T): T {
    var failure: Exception? = null
    var fastest = -1
    var fastestNanos = Long.MAX_VALUE
    var fastestResult: T? = null
    repeat(checkerRoster.size) { index ->
      val start = System.nanoTime()
      try {
        val result = analysis(checkerRoster[index])
        val nanos = System.nanoTime() - start
        if (nanos < fastestNanos) {
          fastest = index
          fastestNanos = nanos
          fastestResult = result
        }
      } catch (e: InterruptedException) {
        throw e
      } catch (e: Exception) {
        failure?.addSuppressed(e) ?: run { failure = e }
      }
    }
    if (fastest < 0) throw checkNotNull(failure)
    fastestChecker = fastest
    @Suppress("UNCHECKED_CAST") return fastestResult as T
  }

  /** Valid states become `true`, as CPAchecker's BDD abstractions do. */
  private fun normalize(state: Expr<BoolType>): Expr<BoolType> {
    val simplified = ExprUtils.simplify(state)
    return if (simplified != False() && operators.isUnsat(Not(simplified))) True() else simplified
  }

  private fun reportPostconditions(summaries: List<Summary>): Collection<DssMessage> {
    if (summaries.isEmpty()) return emptyList()
    val unique = deduplicateStates(summaries)
    return listOf(
      DssPostConditionMessage(
        block.id,
        unique.map { it.state },
        unique.flatMapTo(linkedSetOf()) { it.precision },
      )
    )
  }

  private fun deduplicateStates(summaries: List<Summary>): List<Summary> {
    if (summaries.size < 2) return summaries
    val kept = mutableListOf<Summary>()
    for (summary in summaries) {
      if (kept.none { operators.isLeq(summary.state, it.state) }) {
        kept += summary
      }
    }
    return kept
  }

  private fun reportViolationConditions(
    targets: Map<XcfaLocation, Expr<BoolType>>
  ): Collection<DssMessage> {
    val condition = computeViolationCondition(block, targets)
    violationRecords += DssAllPathsViolation(condition, targets, emptyList())
    return reportViolationCondition(condition)
  }

  private fun reportViolationCondition(condition: Expr<BoolType>?): Collection<DssMessage> {
    if (condition == null || condition == False()) return emptyList()
    if (block.isRoot && operators.isUnsat(condition)) return emptyList()
    reportedViolationConditions += condition
    statistics.violationConditionsSent++
    statistics.largestViolationCondition =
      maxOf(statistics.largestViolationCondition, ExprUtils.getAtoms(condition).size)
    return listOf(DssViolationConditionMessage(block.id, condition))
  }

  override fun statistics(): Map<String, String> = statistics.toMap()

  override fun witness(): DssBlockWitness =
    DssBlockWitness(invariants(), violationRecords.toList(), reportedViolationConditions.toList())

  /** Invariants from start states that cover the block's real entries, else from top. */
  private fun invariants(): Map<XcfaLocation, List<Expr<BoolType>>>? {
    val stored = preconditions.values.flatten().map { it.state }.distinct()
    val cover =
      when {
        !block.isRoot &&
          preconditions.keys.containsAll(block.predecessorIds) &&
          stored.isNotEmpty() &&
          stored.all { it in invariantsByStart } -> stored
        True() in invariantsByStart -> listOf(True())
        else -> return null
      }
    return cover
      .flatMap { invariantsByStart.getValue(it).entries }
      .groupBy({ it.key }, { it.value })
      .mapValues { (_, states) -> states.flatten().distinct() }
  }
}
