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
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DEFAULT_SEMANTIC_UNROLLINGS
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssBlockCutRequest
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster.Companion.BUDGET_GROWTH
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssDeadline
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerCombination
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerKind
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssOriginPostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPreconditionHandling
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPredicateOperators
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifiedPredicates
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifierCleaner
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssTreeAbstraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUndecidedQueryException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationConditions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationMessages
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationStorage
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.Generalization
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.GeneralizationContext
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.Generalizers
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectAssumePreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectPreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.combinePredPrecs
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computeBoundedViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computePathViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computeViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.describeTies
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.extractBlockXcfa
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.getPredPrec
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.hasInternalCycle
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.hasQuantifier
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.instantiateAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.isDssBudgetExceeded
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.packPostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.packTreePostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.runWorkerConfig
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.tiedAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withoutAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.cutBlock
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
 * CPAchecker's `DssBlockAnalysis`, running a Theta checker on the extracted block.
 *
 * Restrictions and conjectures are conjoined to every start state; violation conditions stay exact,
 * as they come from the block's own paths only.
 *
 * Generalized targets ([generalizers]) are only probes: only their SAFE result is used. A
 * conjecture is checked in a separate pass, which never touches the violation conditions or
 * invariants.
 */
/**
 * Experimental (`-Dtheta.dss.quantifiedExclusions=true`): a known error path whose condition cannot
 * be freed of auxiliary variables is excluded by a quantified formula instead of failing the block.
 */
private val QUANTIFIED_EXCLUSIONS = java.lang.Boolean.getBoolean("theta.dss.quantifiedExclusions")

/** How many instances of one known error path a block excludes before its verdict is unknown. */
private const val MAX_PATH_INSTANCES = 16

class PredicateBlockBehavior(
  private val wholeProgram: XCFA,
  private val sourceProcedure: XcfaProcedure,
  private var block: Block,
  checkerRoster: DssCheckerRoster,
  private val useGlobalPredicatePool: Boolean = true,
  private val resetPrecisionForEveryRun: Boolean = false,
  private val reuseBlockPrecision: Boolean = false,
  private val blockLocalPool: Boolean = false,
  private val checkerFallback: Boolean = false,
  private val solverFactory: SolverFactory? = null,
  private val trackSummaries: Boolean = false,
  finishing: Boolean = false,
  generalizationGas: Int = 0,
  private val cutOnTimeout: Boolean = false,
  private val hasCut: () -> Boolean = { cutBlock(block) != null },
  generalizers: List<DssGeneralizerKind> = listOf(DssGeneralizerKind.GSPACER),
  generalizerCombination: DssGeneralizerCombination = DssGeneralizerCombination.FIRST,
  private val semanticUnrollings: Int = DEFAULT_SEMANTIC_UNROLLINGS,
  private val fallbackSolverFactory: SolverFactory? = null,
  quantifiedPredicates: DssQuantifiedPredicates = DssQuantifiedPredicates.KEEP,
  private val treePostcondition: Boolean = false,
  private val treeExitPaths: Boolean = false,
  private val treeAbstraction: DssTreeAbstraction = DssTreeAbstraction.CARTESIAN,
  private val violationConditionMode: DssViolationConditions = DssViolationConditions.ALL_PATHS,
  /** Whether [newPathFrom] looks for another path when a run found known ones only. */
  private val knownPathSearch: Boolean = true,
  private val violationMessages: DssViolationMessages = DssViolationMessages.DISJUNCTION,
  private val violationStorage: DssViolationStorage = DssViolationStorage.SENDER,
  /** Whether every run's precision gets the atoms of its start state ([prepared]). */
  private val startStateAtoms: Boolean = true,
  private val originPostcondition: DssOriginPostcondition = DssOriginPostcondition.KEPT_CONDITIONS,
  private val preconditionHandling: DssPreconditionHandling = DssPreconditionHandling.THETA,
  /** The predecessors in the block's strongly connected component (`BlockGraph`). */
  private val loopPredecessorIds: Set<String> = emptySet(),
  /**
   * CPAchecker's `seenPrefixes`: a condition with a new origin, in a block with loop predecessors,
   * takes its violation conditions from a run from top instead of from the preconditions.
   */
  private val newOriginFromTop: Boolean = false,
  /**
   * Every run's exit gets an edge into the error, with a `false` condition when there is no
   * violation condition: a block-encoded checker drops what cannot reach the error, and the exit's
   * states are the postcondition.
   */
  private val exitEdge: Boolean = false,
) : DssBlockBehavior {

  init {
    require(
      violationStorage == DssViolationStorage.SENDER ||
        (violationMessages == DssViolationMessages.PER_PATH &&
          violationConditionMode != DssViolationConditions.ALL_PATHS)
    ) {
      "--dss-violation-storage ORIGIN needs --dss-violation-messages PER_PATH and " +
        "--dss-violation-conditions PATHS or GRAPH_PATHS"
    }
    require(
      originPostcondition == DssOriginPostcondition.KEPT_CONDITIONS ||
        (violationStorage == DssViolationStorage.ORIGIN && resetPrecisionForEveryRun)
    ) {
      "--dss-origin-postcondition NO_CONDITIONS needs --dss-violation-storage ORIGIN and " +
        "--dss-reset-precision"
    }
    require(
      violationStorage == DssViolationStorage.ORIGIN ||
        (preconditionHandling == DssPreconditionHandling.THETA && !newOriginFromTop)
    ) {
      "--dss-precondition-handling CPACHECKER and --dss-new-origin-from-top need " +
        "--dss-violation-storage ORIGIN"
    }
  }

  private val cpachecker = preconditionHandling == DssPreconditionHandling.CPACHECKER

  /** CPACHECKER: the loop predecessors that repeated their postcondition or are unreachable. */
  private val soundPredecessors = hashSetOf<String>()

  /** CPACHECKER: the predecessors that sent a postcondition, `false` included. */
  private val heardPredecessors = hashSetOf<String>()

  /** CPACHECKER: the received conditions not kept (ORIGIN), by sender; rerun like the kept ones. */
  private val unkeptConditions = LinkedHashMap<String, MutableList<Expr<BoolType>>>()

  /** CPACHECKER: whether an analysis started from stored preconditions since the last rerun. */
  private var analyzedFromStored = false

  /** [newOriginFromTop]: the origins of every received condition, kept or not. */
  private val seenOrigins = mutableListOf<Set<String>>()

  private val byOrigin = violationStorage == DssViolationStorage.ORIGIN

  private val checkerRoster = checkerRoster.forBlock(finishing)

  private val generalizer =
    if (generalizationGas <= 0 || generalizers.isEmpty()) null
    else Generalizers(generalizers, generalizerCombination, generalizationGas)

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

  /** [violationConditions]: what to send, by [reportViolationConditions]. */
  private data class AnalysisResult(
    val summaries: List<Summary>,
    val violationConditions: SentViolations,
  )

  /**
   * Conditions to send; [addPaths] ones each name one more path (PER_PATH), with its origin in
   * [origins] (ORIGIN).
   */
  private data class SentViolations(
    val conditions: List<Expr<BoolType>>,
    val addPaths: Boolean = false,
    val origins: Map<Expr<BoolType>, Set<String>> = emptyMap(),
  ) {
    companion object {
      val NONE = SentViolations(emptyList())

      fun of(condition: Expr<BoolType>?) = SentViolations(listOfNotNull(condition))
    }
  }

  private val operators by lazy {
    DssPredicateOperators(
      solverFactory ?: SolverManager.resolveSolverFactory(DEFAULT_DSS_SOLVER),
      fallbackSolverFactory,
    )
  }

  private val quantifierCleaner = DssQuantifierCleaner(quantifiedPredicates)

  /** The postconditions and precisions a run hands on pass here; they may get weaker. */
  private fun quantifierFree(expr: Expr<BoolType>): Expr<BoolType> {
    if (!hasQuantifier(expr)) return expr
    statistics.quantifiedFormulas++
    return quantifierCleaner.clean(expr)
  }

  /** Witness states, which a backward witness complements, may only become equivalent. */
  private fun quantifierFreeIfEquivalent(expr: Expr<BoolType>): Expr<BoolType> =
    if (!hasQuantifier(expr)) expr else quantifierCleaner.equivalent(expr)

  private val startPrecision: Set<Expr<BoolType>> by lazy {
    if (!useGlobalPredicatePool) return@lazy emptySet()
    val pool = wholeProgram.collectAssumePreds()
    if (!blockLocalPool) return@lazy pool
    // The block leaves the other variables unchanged; the precondition's atoms keep them
    val blockVars = block.edges.flatMapTo(hashSetOf()) { it.label.collectVars() }
    pool.filterTo(linkedSetOf()) { pred -> ExprUtils.getVars(pred).any { it in blockVars } }
  }

  private var fastestChecker: Int? = null

  private val ownPrecision = linkedSetOf<Expr<BoolType>>()

  private val preconditions = LinkedHashMap<String, MutableList<Summary>>()
  private val violationConditions = LinkedHashMap<String, MutableList<Expr<BoolType>>>()

  /**
   * Senders whose stored conditions came from the neighbor they replaced ([onNeighborReplaced]).
   */
  private val inheritedViolations = hashSetOf<String>()

  /** ORIGIN: the origin each received condition arrived with first, and the kept ones' origins. */
  private val receivedOrigins = HashMap<Expr<BoolType>, Set<String>>()
  private val keptOrigins = mutableListOf<Set<String>>()
  private var containsViolationInsideBlock = false

  private val ownTargets: List<XcfaLocation> = block.locations.filter { it.error }

  /**
   * The states a SAFE run reached, and whether it kept the block's error locations as targets: only
   * then do they exclude the error's states, which a complemented (backward) witness needs.
   */
  private class RecordedStates(
    val states: Map<XcfaLocation, List<Expr<BoolType>>>,
    val keptTargets: Boolean,
  )

  private val invariantsByStart = HashMap<Expr<BoolType>, RecordedStates>()
  private val violationRecords = mutableListOf<DssViolationRecord>()
  private val reportedViolationConditions = mutableListOf<Expr<BoolType>>()

  /** The conjunction of all received restrictions; only ever strengthened. */
  private var restriction: Expr<BoolType> = True()
  private var postconditionVersion = 0
  private val inputVersions = LinkedHashMap<String, Int>()
  private val restrictedInputs = HashSet<String>()

  /** The invariants of the live conjectures this block's start states assume, by id. */
  private val assumed = LinkedHashMap<Int, Expr<BoolType>>()

  private class Obligation(val condition: Expr<BoolType>, val maxHops: Int)

  /** The conditions of the live conjectures this block must not reach at its exit. */
  private val obligations = LinkedHashMap<Int, Obligation>()

  /** The latest may violation of each sender, with its hops left, per conjecture. */
  private val mayViolations = LinkedHashMap<Int, LinkedHashMap<String, Pair<Expr<BoolType>, Int>>>()
  private val retractedConjectures = HashSet<Int>()

  /** Exit states under a restriction cover the error paths only: no program invariant. */
  private val restricted: Boolean
    get() = restriction != True() || assumed.isNotEmpty() || restrictedInputs.isNotEmpty()

  private fun startRestriction(): Expr<BoolType> = And(listOf(restriction) + assumed.values)

  private fun canAnalyze() = block.isRoot || preconditions.isNotEmpty()

  override fun initialMessages(): Collection<DssMessage> = runInitialAnalysis()

  override fun onPostCondition(message: DssPostConditionMessage): Collection<DssMessage> =
    if (cpachecker) onPostConditionAsCpachecker(message)
    else if (storePrecondition(message) || pathsPending) analyzePrecondition() else emptyList()

  /**
   * CPAchecker's `runAnalysis` ([DssPreconditionHandling.CPACHECKER]). While the stored
   * preconditions may miss entry states ([storedStartComplete]), analyses start from top, so every
   * received condition analyzed from stored ones is rerun then; a change of complete ones reruns
   * them too. A refutation from states the entry has outgrown would make SAFE unsound.
   */
  private fun onPostConditionAsCpachecker(
    message: DssPostConditionMessage
  ): Collection<DssMessage> {
    val sender = message.senderId
    inputVersions[sender] = message.version
    if (message.restricted) restrictedInputs += sender else restrictedInputs -= sender
    val received = message.postconditions.filter { it != False() }
    val isLoopPredecessor = sender in loopPredecessorIds
    heardPredecessors += sender
    var changed = false
    if (received.isEmpty()) {
      preconditions.remove(sender)
      if (isLoopPredecessor) soundPredecessors += sender
    } else {
      val state = Or(received)
      fun impliesStored(): Boolean {
        val stored = preconditions[sender] ?: return false
        return operators.isLeq(state, Or(stored.map { it.state }))
      }
      if (loopPredecessorIds.isNotEmpty() && !isLoopPredecessor && !impliesStored()) {
        changed = true
        loopPredecessorIds.forEach { preconditions.remove(it) }
        soundPredecessors.clear()
      }
      if (isLoopPredecessor && state == True()) {
        preconditions.remove(sender)
        changed = true
        soundPredecessors -= sender
      } else {
        if (!impliesStored()) {
          changed = true
          soundPredecessors -= sender
        } else if (isLoopPredecessor) soundPredecessors += sender
        preconditions[sender] = received.map { Summary(it, message.precision) }.toMutableList()
      }
    }
    val rerun = if (storedStartComplete()) changed else analyzedFromStored
    if (!rerun) return emptyList()
    analyzedFromStored = false
    return (violationConditions.entries + unkeptConditions.entries)
      .flatMap { (from, conditions) -> conditions.map { from to it } }
      .flatMap { analyzeReceived(listOf(it)) }
  }

  /**
   * CPACHECKER: whether the stored preconditions cover every entry state: not at the root (top is
   * its precondition), every predecessor has sent, and every loop predecessor is sound.
   */
  private fun storedStartComplete(): Boolean =
    !block.isRoot &&
      heardPredecessors.containsAll(block.predecessorIds) &&
      soundPredecessors.containsAll(loopPredecessorIds)

  override fun onViolationCondition(message: DssViolationConditionMessage): Collection<DssMessage> =
    if (byOrigin) onViolationConditionByOrigin(message)
    else if (!storeViolationCondition(message)) emptyList()
    else if (message.addsPath)
      analyzeReceived(listOf(message.senderId to message.violationCondition!!))
    else analyzeViolationCondition(message.senderId)

  /**
   * CPAchecker's `runAnalysisUnderCondition`: every new condition is analyzed alone; it is kept for
   * later preconditions only if its origin includes no kept condition's origin.
   */
  private fun onViolationConditionByOrigin(
    message: DssViolationConditionMessage
  ): Collection<DssMessage> {
    val condition =
      requireNotNull(message.violationCondition) { "Expected a violation condition in $message" }
    val sender = message.senderId
    statistics.violationConditionsReceived++
    if (inheritedViolations.remove(sender)) {
      violationConditions.remove(sender)
      unkeptConditions.remove(sender)
    }
    if (operators.isUnsat(condition)) return emptyList()
    // A sender never sends a path twice, so a repeat is a replayed message (a cut)
    if (condition in receivedOrigins) return emptyList()
    receivedOrigins[condition] = message.origin
    if (keptOrigins.none { message.origin.containsAll(it) }) {
      keptOrigins += message.origin
      statistics.violationConditionsKept++
      violationConditions.getOrPut(sender) { mutableListOf() } += condition
      generalizer?.record(sender, condition)
    } else if (cpachecker) unkeptConditions.getOrPut(sender) { mutableListOf() } += condition
    val seen = seenOrigins.any { message.origin.containsAll(it) }
    seenOrigins += message.origin
    if (!newOriginFromTop || seen || loopPredecessorIds.isEmpty()) {
      return analyzeReceived(listOf(sender to condition))
    }
    // CPAchecker's paths from the preconditions are dropped, so they must not count as sent
    statistics.newOriginRuns++
    val atStart = analyzeViolationCondition(listOf(sender to condition), recordPaths = false)
    val fromTop =
      analyzeViolationCondition(
        listOf(sender to condition),
        keepSummaries = false,
        startsFrom = listOf(top() to false),
      )
    return reportPostconditions(atStart.summaries) +
      reportViolationConditions(fromTop.violationConditions)
  }

  /** A stronger start state can only refute more, so only received conditions are re-analyzed. */
  override fun onRestriction(message: DssRestrictionMessage): Collection<DssMessage> {
    if (operators.isLeq(restriction, message.restriction)) return emptyList()
    restriction = And(restriction, message.restriction)
    return if (violationConditions.isNotEmpty() && canAnalyze()) analyzePrecondition()
    else emptyList()
  }

  /**
   * An assumed conjecture changes the postconditions too: the blocks ending at its location check
   * it against them. A retraction drops everything kept for the conjecture.
   */
  override fun onConjecture(message: DssConjectureMessage): Collection<DssMessage> {
    val id = message.conjecture
    if (message.retracted) {
      if (!retractedConjectures.add(id)) return emptyList()
      obligations.remove(id)
      mayViolations.remove(id)
      val wasAssumed = assumed.remove(id) != null
      return if (wasAssumed && canAnalyze()) analyzePrecondition() else emptyList()
    }
    if (id in retractedConjectures) return emptyList()
    statistics.conjectures++
    val assumes = block.id in message.restrictedIds
    if (assumes) assumed[id] = Not(message.condition)
    if (block.id in message.obligedIds) {
      obligations[id] = Obligation(message.condition, message.maxHops)
    }
    return if (assumes && canAnalyze()) analyzePrecondition() else analyzeMayViolations(listOf(id))
  }

  /** Like [storeViolationCondition]: the message replaces its sender's earlier one. */
  override fun onMayViolation(message: DssMayViolationMessage): Collection<DssMessage> {
    val id = message.conjecture
    if (id in retractedConjectures) return emptyList()
    val stored = mayViolations.getOrPut(id) { LinkedHashMap() }
    val old = stored.remove(message.senderId)?.first
    if (operators.isUnsat(message.condition)) return emptyList()
    stored[message.senderId] = message.condition to message.hopsLeft
    return if (message.condition == old) emptyList() else analyzeMayViolations(listOf(id))
  }

  private fun top() = Summary(True(), startPrecision)

  /**
   * Explores the block from top. Only the root publishes the postcondition, as top is its real
   * precondition; elsewhere a postcondition from top would feed itself back through a loop.
   */
  fun runInitialAnalysis(): Collection<DssMessage> {
    return when (val result = run(top(), violationCondition = null)) {
      // CPAchecker's `reportUnreachableBlockEnd` tells the successors' loops this block is sound
      is RunResult.Safe ->
        if (cpachecker && result.postcondition == False())
          listOf(DssPostConditionMessage(block.id, listOf(False())))
        else if (!block.isRoot && !cpachecker) emptyList()
        else
          reportPostconditions(
            listOf(Summary(result.postcondition, result.precision)).filter { it.state != False() }
          )
      is RunResult.Unsafe -> {
        containsViolationInsideBlock = true
        if (result.paths.isEmpty()) reportViolationConditions(targetsOfOwnViolations())
        else {
          result.paths.forEach {
            violationRecords += DssPathViolation(it.condition, it.edges, false, emptyList())
          }
          val sent = accumulatePathViolations(result.paths.map { it.condition })
          val origins = result.paths.associate { it.condition to originOf(it.edges) }
          reportViolationConditions(if (byOrigin) sent.copy(origins = origins) else sent)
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
    inputVersions[message.senderId] = message.version
    if (message.restricted) restrictedInputs += message.senderId
    else restrictedInputs -= message.senderId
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

  /**
   * Returns false if the condition is unsatisfiable or repeats the sender's last one, or, if it
   * [adds a path][DssViolationConditionMessage.addsPath], one of the sender's stored ones.
   */
  fun storeViolationCondition(message: DssViolationConditionMessage): Boolean {
    val condition =
      requireNotNull(message.violationCondition) { "Expected a violation condition in $message" }
    val sender = message.senderId
    statistics.violationConditionsReceived++
    // The sender's own first message replaces what the neighbor it replaced sent
    if (inheritedViolations.remove(sender) && message.addsPath) violationConditions.remove(sender)
    if (message.addsPath) {
      if (operators.isUnsat(condition)) return false
      val stored = violationConditions.getOrPut(sender) { mutableListOf() }
      if (condition in stored) return false
      stored += condition
      generalizer?.record(sender, condition)
      return true
    }
    val old = violationConditions.remove(sender).orEmpty().toSet()
    if (operators.isUnsat(condition)) return false
    violationConditions[sender] = mutableListOf(condition)
    generalizer?.record(sender, condition)
    return condition !in old
  }

  /**
   * Also without a violation condition: on a cycle of blocks nobody else would start the others.
   */
  fun analyzePrecondition(): Collection<DssMessage> {
    val received =
      violationConditions.flatMap { (sender, conditions) -> conditions.map { sender to it } }
    if (byOrigin) return analyzePreconditionByOrigin(received)
    val result = analyzeViolationCondition(received)
    return reportViolationConditions(result.violationConditions) +
      reportPostconditions(result.summaries) +
      analyzeMayViolations(obligations.keys + mayViolations.keys)
  }

  /**
   * As CPAchecker's `runAnalysis`, the violation conditions of a run under each kept condition. The
   * postcondition and the block's own errors come from a run without received conditions, as in
   * CPAchecker ([DssOriginPostcondition.NO_CONDITIONS]), or by default from a run under all of
   * them, as with SENDER; that run's paths into a received condition are dropped, as their origin
   * is not known.
   */
  private fun analyzePreconditionByOrigin(
    received: List<Pair<String, Expr<BoolType>>>
  ): Collection<DssMessage> {
    val plain =
      if (originPostcondition == DssOriginPostcondition.NO_CONDITIONS)
        analyzeViolationCondition(emptyList())
      else analyzeViolationCondition(received, receivedPaths = false)
    val underConditions =
      received.map { analyzeViolationCondition(listOf(it), keepSummaries = false) }
    val sent = (listOf(plain) + underConditions).map { it.violationConditions }
    pathsPending = !block.isRoot && sent.any { it.conditions.isNotEmpty() }
    return sent.flatMap { reportViolationConditions(it) } +
      reportPostconditions(plain.summaries) +
      analyzeMayViolations(obligations.keys + mayViolations.keys)
  }

  fun analyzeViolationCondition(sender: String): Collection<DssMessage> {
    val violations = violationConditions[sender]
    require(!violations.isNullOrEmpty()) { "No violation condition found for sender ID: $sender" }
    return analyzeReceived(violations.map { sender to it })
  }

  /** The analysis under [received] only: all of a sender's conditions, or its one new path. */
  private fun analyzeReceived(
    received: List<Pair<String, Expr<BoolType>>>
  ): Collection<DssMessage> {
    val result = analyzeViolationCondition(received)
    return reportPostconditions(result.summaries) +
      reportViolationConditions(result.violationConditions)
  }

  /**
   * Runs the block analysis with [received] attached at the block exit from every stored
   * precondition, as CPAchecker's `AlwaysReplaceExplorationEngine` does: a postcondition replaces
   * its sender's earlier ones, so it must cover all of them. While a predecessor has not sent
   * anything, a speculative run from top looks for violations only; its postcondition is dropped.
   */
  private fun analyzeViolationCondition(
    received: List<Pair<String, Expr<BoolType>>>,
    keepSummaries: Boolean = true,
    receivedPaths: Boolean = true,
    recordPaths: Boolean = true,
    startsFrom: List<Pair<Summary, Boolean>>? = null,
  ): AnalysisResult {
    val violations = received.map { it.second }
    val receivedOrigin = received.flatMapTo(linkedSetOf()) { receivedOrigins[it.second].orEmpty() }
    val pathOrigins = HashMap<Expr<BoolType>, Set<String>>()
    val violationCondition = if (violations.isEmpty()) null else Or(violations)
    var generalization = generalizationOf(received)
    val summaries = mutableListOf<Summary>()
    var targetReached = false
    var reportReceivedViolations = false
    val pathViolations = mutableListOf<Expr<BoolType>>()
    for ((start, discardSummary) in startsFrom ?: startStates()) {
      val startState = prepared(start)

      // A speculative run looks for violations only, which a probe cannot find
      val probe = generalization?.takeUnless { discardSummary }
      if (probe != null && violationCondition != null) {
        statistics.probes++
        val probeStart =
          startState.copy(precision = startState.precision + listOf(probe.condition).collectPreds())
        val result =
          try {
            run(probeStart, Or(violationCondition, probe.condition), probe = true)
          } catch (e: InterruptedException) {
            throw e
          } catch (e: Exception) {
            if (e is DssBlockCutRequest || e.isDssBudgetExceeded()) throw e
            // The exact run below decides; a probe must not fail an analysis that would succeed
            RunResult.Unsafe(emptyList())
          }
        if (result is RunResult.Safe) {
          statistics.probesRefuted++
          if (keepSummaries && result.postcondition != False()) {
            summaries += Summary(result.postcondition, result.precision)
          }
          continue
        }
        statistics.probesFailed++
        generalizer?.failed(probe)
        generalization = null
      }

      when (val result = run(startState, violationCondition)) {
        is RunResult.Safe -> {
          if (keepSummaries && !discardSummary && result.postcondition != False()) {
            summaries += Summary(result.postcondition, result.precision)
          }
        }
        is RunResult.Unsafe -> {
          // The checker stopped at the cex, so the postcondition needs a run without targets
          if (keepSummaries && !discardSummary) {
            val summary =
              run(startState, violationCondition = null, keepSpecificationTargets = false)
            // Dropping these states would leave the postcondition short of what its inputs name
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
            if (!receivedPaths && path.reachedReceivedViolation) continue
            if (!recordPaths) continue
            pathViolations += path.condition
            if (byOrigin) {
              pathOrigins[path.condition] =
                originOf(path.edges) +
                  if (path.reachedReceivedViolation) receivedOrigin else emptySet()
            }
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
      return AnalysisResult(summaries, SentViolations.NONE)
    }
    // CPAchecker sends a postcondition only from a run that reaches no error
    if (cpachecker) summaries.clear()
    if (!recordPaths) return AnalysisResult(summaries, SentViolations.NONE)
    if (usesPathViolations) {
      val sent = accumulatePathViolations(pathViolations)
      return AnalysisResult(summaries, sent.copy(origins = pathOrigins))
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
    return AnalysisResult(summaries, SentViolations.of(newViolationCondition))
  }

  /**
   * Every stored precondition (top for the root), paired with whether its summary is dropped: the
   * speculative run from top while a predecessor has not sent anything. Top comes at most once.
   */
  private fun startStates(): List<Pair<Summary, Boolean>> {
    // CPAchecker's `prepareReachedSet`: the stored postconditions once they are complete, else top
    if (cpachecker) {
      val stored = preconditions.values.flatten().distinct()
      if (!storedStartComplete() || stored.isEmpty()) return listOf(top() to false)
      analyzedFromStored = true
      return stored.map { it to false }
    }
    val startStates = linkedSetOf<Summary>()
    startStates.addAll(preconditions.values.flatten())
    if (block.isRoot) startStates.add(top())
    // Non-top first: a top summary would otherwise deduplicate the others away
    val ordered = startStates.sortedBy { it.isTop }.map { it to false }.toMutableList()
    val speculative =
      !block.isRoot &&
        !preconditions.keys.containsAll(block.predecessorIds) &&
        startStates.none { it.isTop }
    if (speculative) ordered += top() to true
    val firstTop = ordered.indexOfFirst { it.first.isTop }
    return ordered.filterIndexed { index, (start, _) -> !start.isTop || index == firstTop }
  }

  private fun prepared(start: Summary): Summary {
    val precision =
      if (resetPrecisionForEveryRun || start.isTop) startPrecision
      else combinePrecisionIfPossible() ?: start.precision
    // Without the start state's atoms, the block-end abstraction can forget the precondition;
    // CPAchecker adds none
    if (!startStateAtoms) return start.copy(precision = precision)
    val startAtoms = listOf(start.state, startRestriction()).collectPreds()
    return start.copy(precision = precision + startAtoms)
  }

  /**
   * The may pass of the conjectures [ids]. Whatever keeps this block from checking a conjecture
   * refutes it, as an unchecked one is unsound.
   */
  private fun analyzeMayViolations(ids: Collection<Int>): List<DssMessage> =
    ids.distinct().mapNotNull { id ->
      val parts =
        listOfNotNull(obligations[id]?.let { it.condition to it.maxHops }) +
          mayViolations[id]?.values.orEmpty()
      if (parts.isEmpty()) null
      else analyzeMayViolation(id, Or(parts.map { it.first }), parts.minOf { it.second })
    }

  private fun analyzeMayViolation(id: Int, target: Expr<BoolType>, hopsLeft: Int): DssMessage? {
    statistics.mayAnalyses++
    // Per-path conditions would have to search the other paths too, as violation conditions do;
    // without a cycle the exact condition exists, whatever the sent conditions are made of
    if (hasCycle) return conjectureFailed(id)
    val condition =
      try {
        val reached =
          startStates().any { (start, _) ->
            val startState = prepared(start)
            val withTarget =
              startState.copy(precision = startState.precision + listOf(target).collectPreds())
            run(
              withTarget,
              target,
              keepSpecificationTargets = false,
              recordInvariants = false,
              probe = true,
            ) is
              RunResult.Unsafe
          }
        if (!reached) return null
        if (block.isRoot || hopsLeft <= 0) return conjectureFailed(id)
        computeViolationCondition(block, mapOf(block.finalLocation to target))
      } catch (e: InterruptedException) {
        throw e
      } catch (e: Exception) {
        if (e is DssBlockCutRequest || e.isDssBudgetExceeded()) throw e
        return conjectureFailed(id)
      }
    statistics.mayViolationsSent++
    return DssMayViolationMessage(block.id, id, condition, hopsLeft - 1)
  }

  private fun conjectureFailed(id: Int): DssMessage {
    statistics.conjectureFailures++
    return DssConjectureFailedMessage(block.id, id)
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
    probe: Boolean = false,
  ): RunResult {
    statistics.analyses++
    val extraction =
      extractBlockXcfa(
        sourceProcedure,
        block,
        precondition = And(start.state, startRestriction()).takeUnless { it == True() },
        violationCondition = violationCondition ?: False().takeIf { exitEdge },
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
      (result.prec.orElse(null) as? XcfaPrec<*>)?.let { prec ->
        ownPrecision += prec.collectPreds().map(::quantifierFree).collectPreds()
      }
    }
    if (result.isUnsafe) {
      // A probe's path may end in its may condition, so it says nothing about real error paths
      if (!usesPathViolations || probe) return RunResult.Unsafe(emptyList())
      val cexPath = pathViolation(result.asUnsafe().cex, extraction)
      val others =
        if (violationConditionMode != DssViolationConditions.GRAPH_PATHS) emptyList()
        else graphPaths(result.asUnsafe().proof, extraction, start)
      return RunResult.Unsafe((listOf(cexPath) + others).distinctBy { it.condition })
    }
    val proof = result.asSafe().proof
    // Witness invariants need a start state that covers the block's entries; a retracted
    // conjecture's would outlive it here
    if (recordInvariants && startRestriction() == True()) {
      // The entry's states are the preconditions, which the predecessors' exits already cover;
      // a bounded checker's proof may say nothing about them, which would hide the others
      val entry = extraction.entryLocation
      val keepEntry = block.isRoot || entry.incomingEdges.any { it != extraction.preconditionEdge }
      invariantsByStart[start.state] =
        RecordedStates(
          proof
            .getPartitions()
            .entries
            .filter { (clone, _) -> keepEntry || clone != entry }
            .mapNotNull { (clone, states) ->
              extraction.originalLocations[clone]?.let { it to states }
            }
            .groupBy({ it.first }, { it.second })
            .mapValues { (_, states) ->
              states.flatten().map { quantifierFreeIfEquivalent(it.toExpr()) }.distinct()
            },
          keepSpecificationTargets,
        )
    }
    val reached = proof.getPartitions().values.flatten().map { quantifierFree(it.toExpr()) }
    val precision = reached.collectPreds() + start.precision
    val postcondition =
      treePostconditionOf(proof, extraction.exitLocation, precision)
        ?: packPostcondition(result, extraction.exitLocation)
    return RunResult.Safe(normalize(quantifierFree(postcondition)), precision)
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
      if (e.isDssBudgetExceeded()) throw e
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
    val precondition = And(start.state, startRestriction())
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
    var recurring: Expr<BoolType>? = null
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
        recurring = path.condition
        addInstance(path.condition, outside.state)
      }
    }
    throw DssUndecidedQueryException(
      IllegalStateException(
        "Block ${block.id}: a known error path still recurs after $MAX_PATH_INSTANCES instances " +
          "of its nondeterministic values were excluded; " +
          recurring.let { if (it == null) "no recurring path" else describeTies(it) } +
          "; last instances: " +
          recurring?.let {
            pathInstances[it]?.takeLast(2)?.joinToString(" | ") { i -> "$i".take(600) }
          }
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

  /**
   * With DISJUNCTION, predecessors keep only the last condition per sender, so refuted paths must
   * stay in; with PER_PATH they keep every path, so only the unknown ones are sent.
   */
  private fun accumulatePathViolations(new: Collection<Expr<BoolType>>): SentViolations {
    val fresh = new.distinct().filter { it !in pathViolationsSoFar }
    pathViolationsSoFar += fresh
    pathsPending = !block.isRoot && fresh.isNotEmpty()
    if (new.isEmpty()) return SentViolations.NONE
    return if (violationMessages == DssViolationMessages.PER_PATH)
      SentViolations(fresh, addPaths = true)
    else SentViolations.of(Or(pathViolationsSoFar))
  }

  private val programVars: Set<VarDecl<*>> by lazy {
    sourceProcedure.vars + wholeProgram.globalVars.map { it.wrappedVar }
  }

  private inline fun <T> runWithCheckerFallback(noinline analysis: (CheckerFactory) -> T): T {
    if (checkerRoster.budgeted) return runWithBudgets(analysis)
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

  /** The checker that finished this block's last analysis; it starts the next one. */
  private var lastFinisher: Int? = null

  private val cuttable: Boolean by lazy { hasCut() }

  /**
   * Gives every checker the roster's budget in turn, growing it after each round. There is no
   * unlimited round, so a checker that never finishes cannot starve the others. With
   * [cutOnTimeout], a round that every checker runs out of asks for the block to be cut instead.
   */
  private fun <T> runWithBudgets(analysis: (CheckerFactory) -> T): T {
    val first = lastFinisher
    val order = listOfNotNull(first) + (0 until checkerRoster.size).filter { it != first }
    val failed = BooleanArray(checkerRoster.size)
    var failure: Exception? = null
    var budget = checkerRoster.budgetMs
    while (order.any { !failed[it] }) {
      for (index in order) {
        if (failed[index]) continue
        // An executor shutting down interrupts the thread; the rounds would go on forever
        if (Thread.interrupted()) throw InterruptedException()
        try {
          val result = DssDeadline.within(budget) { analysis(checkerRoster[index]) }
          lastFinisher = index
          return result
        } catch (e: InterruptedException) {
          throw e
        } catch (e: Exception) {
          if (e.isDssBudgetExceeded()) continue
          failed[index] = true
          failure?.addSuppressed(e) ?: run { failure = e }
        }
      }
      if (cutOnTimeout && order.any { !failed[it] } && cuttable) throw DssBlockCutRequest(block.id)
      budget =
        if (budget > Long.MAX_VALUE / 1_000_000 / BUDGET_GROWTH) budget else budget * BUDGET_GROWTH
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
    if (summaries.isEmpty() && !trackSummaries) return emptyList()
    val unique = deduplicateStates(summaries)
    return listOf(
      DssPostConditionMessage(
        block.id,
        unique.map { it.state }.ifEmpty { listOf(False()) },
        unique.flatMapTo(linkedSetOf()) { it.precision },
        version = if (trackSummaries) ++postconditionVersion else 0,
        inputs = if (trackSummaries) inputVersions.toMap() else emptyMap(),
        restricted = restricted,
        // Successors keep the sender's older states instead, which still cover the exit
        observerOnly = unique.isEmpty(),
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
    return reportViolationConditions(SentViolations.of(condition))
  }

  private fun reportViolationConditions(sent: SentViolations): Collection<DssMessage> =
    sent.conditions.flatMap {
      reportViolationCondition(it, sent.addPaths, sent.origins[it].orEmpty())
    }

  /** CPAchecker's origin of a path: its edges, by their end locations. */
  private fun originOf(edges: List<XcfaEdge>): Set<String> =
    edges.mapTo(linkedSetOf()) { "${it.source.name}->${it.target.name}" }

  private fun reportViolationCondition(
    condition: Expr<BoolType>,
    addsPath: Boolean,
    origin: Set<String> = emptySet(),
  ): Collection<DssMessage> {
    if (condition == False()) return emptyList()
    if (block.isRoot && operators.isUnsat(condition)) return emptyList()
    reportedViolationConditions += condition
    statistics.violationConditionsSent++
    statistics.largestViolationCondition =
      maxOf(statistics.largestViolationCondition, ExprUtils.getAtoms(condition).size)
    return listOf(DssViolationConditionMessage(block.id, condition, addsPath, origin))
  }

  /** A query the solver cannot decide skips the generalization, never the analysis. */
  private fun generalizationOf(received: List<Pair<String, Expr<BoolType>>>): Generalization? {
    if (received.isEmpty()) return null
    val generalizer = generalizer ?: return null
    return try {
      generalizer.generalize(
        received,
        GeneralizationContext(operators::isUnsat, unreachableFromStartStates()),
      )
    } catch (e: DssUndecidedQueryException) {
      null
    }
  }

  /**
   * Whether no start state reaches a condition at the exit, by the block's weakest precondition.
   * With an internal cycle there is no exact one, and a path beyond [semanticUnrollings] back edges
   * may still reach it: the probe then fails. Not deciding is "no".
   */
  private fun unreachableFromStartStates(): ((Expr<BoolType>) -> Boolean)? {
    if (hasCycle && semanticUnrollings <= 0) return null
    val start = And(Or(startStates().map { it.first.state }), startRestriction())
    return { condition ->
      val targets = mapOf(block.finalLocation to condition)
      try {
        val atEntry =
          if (hasCycle) computeBoundedViolationCondition(block, targets, semanticUnrollings)
          else computeViolationCondition(block, targets)
        operators.isUnsat(And(start, atEntry))
      } catch (e: InterruptedException) {
        throw e
      } catch (e: Exception) {
        false
      }
    }
  }

  /**
   * What the replaced neighbor sent stands for each of its pieces next to this block, until the
   * piece sends its own message, which replaces it. A piece with no path to an error or no
   * reachable exit keeps the stale one, an over-approximation of what the neighbor knew.
   */
  override fun onNeighborReplaced(oldId: String, block: Block, replacements: Set<String>) {
    this.block = block
    val predecessors = replacements.filter { it in block.predecessorIds }
    val successors = replacements.filter { it in block.successorIds }
    preconditions.remove(oldId)?.let { stored ->
      predecessors.forEach { preconditions[it] = stored.toMutableList() }
    }
    inputVersions.remove(oldId)?.let { version ->
      predecessors.forEach { inputVersions[it] = version }
    }
    if (restrictedInputs.remove(oldId)) restrictedInputs += predecessors
    if (heardPredecessors.remove(oldId)) heardPredecessors += predecessors
    violationConditions.remove(oldId)?.let { stored ->
      successors.forEach { violationConditions[it] = stored.toMutableList() }
      inheritedViolations += successors
    }
    unkeptConditions.remove(oldId)?.let { stored ->
      successors.forEach { unkeptConditions[it] = stored.toMutableList() }
      inheritedViolations += successors
    }
    inheritedViolations -= oldId
    mayViolations.values.forEach { it.remove(oldId) }
  }

  override fun statistics(): Map<String, String> = statistics.toMap()

  override fun witness(): DssBlockWitness =
    DssBlockWitness(
      invariants(keptTargetsOnly = false),
      violationRecords.toList(),
      reportedViolationConditions.toList(),
      invariants(keptTargetsOnly = true),
    )

  /**
   * Invariants from start states that cover the block's real entries, else from top; with
   * [keptTargetsOnly], only from runs that kept the error locations as targets.
   */
  private fun invariants(keptTargetsOnly: Boolean): Map<XcfaLocation, List<Expr<BoolType>>>? {
    if (restricted) return null
    val recorded =
      if (keptTargetsOnly) invariantsByStart.filterValues { it.keptTargets } else invariantsByStart
    val stored = preconditions.values.flatten().map { it.state }.distinct()
    val cover =
      when {
        !block.isRoot &&
          preconditions.keys.containsAll(block.predecessorIds) &&
          stored.isNotEmpty() &&
          stored.all { it in recorded } -> stored
        True() in recorded -> listOf(True())
        else -> return null
      }
    return cover
      .flatMap { recorded.getValue(it).states.entries }
      .groupBy({ it.key }, { it.value })
      .mapValues { (_, states) -> states.flatten().distinct() }
  }
}
