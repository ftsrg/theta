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

import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.SolverManager
import hu.bme.mit.theta.xcfa.analysis.XcfaPrec
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.BlockXcfaExtraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerScheduler
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssOriginPostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPreconditionHandling
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPredicateOperators
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifierCleaner
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUndecidedQueryException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationConditions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationStorage
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.Generalization
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.GeneralizationContext
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.Generalizers
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectAssumePreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectPreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computeBoundedViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computeViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.extractBlockXcfa
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.getPredPrec
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.hasInternalCycle
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.hasQuantifier
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.recoverDssFailure
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.runWorkerConfig
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.cutBlock
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.utils.collectVars

/**
 * CPAchecker's `DssBlockAnalysis`, running a Theta checker on the extracted block.
 *
 * Every analysis starts from the stored preconditions ([PreconditionStore], or
 * [CpacheckerPreconditions]), with the received violation conditions ([ViolationConditionStore])
 * attached at the exit, and reports the postconditions it reached and the violation conditions of
 * the error paths it found: one exact condition over all paths, or per path
 * ([PathViolationTracker], which blocks with an internal cycle need). Restrictions and assumed
 * conjectures are conjoined to every start state; violation conditions stay exact, as they come
 * from the block's own paths only.
 *
 * With violation conditions stored by origin, every kept condition is analyzed alone, as
 * CPAchecker's paper version does ([DssViolationStorage.ORIGIN]).
 *
 * Generalized targets ([Generalizers]) are only probes: only their SAFE result is used. Conjectures
 * are checked in a separate may pass ([ConjectureParticipant]), which never touches the violation
 * conditions or invariants.
 */
class PredicateBlockBehavior(
  private val wholeProgram: XCFA,
  private val sourceProcedure: XcfaProcedure,
  private var block: Block,
  checkerRoster: DssCheckerRoster,
  private val options: DssBlockOptions = DssBlockOptions(),
  solverFactory: SolverFactory? = null,
  fallbackSolverFactory: SolverFactory? = null,
  finishing: Boolean = false,
  /** The predecessors in the block's strongly connected component (`BlockGraph`). */
  private val loopPredecessorIds: Set<String> = emptySet(),
  hasCut: () -> Boolean = { cutBlock(block) != null },
) : DssBlockBehavior {

  private val statistics = DssBlockStatistics()

  private val checkers =
    DssCheckerScheduler(
      checkerRoster.forBlock(finishing),
      block.id,
      fallback = options.checkerFallback,
      cutOnTimeout = options.cutOnTimeout,
      cuttable = hasCut,
    )

  private val generalizer =
    options.generalization.let {
      if (it.gas <= 0 || it.generalizers.isEmpty()) null
      else Generalizers(it.generalizers, it.combination, it.gas)
    }

  private val dssSolverFactory: SolverFactory by lazy {
    solverFactory ?: SolverManager.resolveSolverFactory(DEFAULT_DSS_SOLVER)
  }

  private val operators by lazy { DssPredicateOperators(dssSolverFactory, fallbackSolverFactory) }
  private val preconditions by lazy { PreconditionStore(operators) }

  /** Null unless the preconditions are handled as CPAchecker does. */
  private val cpachecker by lazy {
    if (options.preconditionHandling != DssPreconditionHandling.CPACHECKER) null
    else CpacheckerPreconditions(preconditions, operators, loopPredecessorIds)
  }

  private val violationConditions by lazy { ViolationConditionStore(operators) }
  private val byOrigin = options.violations.storage == DssViolationStorage.ORIGIN
  private val conjectures by lazy { ConjectureParticipant(operators, statistics) }
  private val paths by lazy {
    PathViolationTracker(
      block.id,
      operators,
      statistics,
      options.violations.messages,
      options.violations.knownPathSearch,
      options.quantifiedExclusions,
    )
  }
  private val postconditions by lazy {
    BlockPostconditionBuilder(options.postcondition, dssSolverFactory, statistics)
  }
  private val witnesses = BlockWitnessRecorder()
  private val quantifierCleaner = DssQuantifierCleaner(options.quantifiedPredicates)

  private sealed interface RunResult {
    data class Safe(val summary: BlockSummary) : RunResult

    /** [paths]: the counterexample's first, then the graph's other ones (GRAPH_PATHS). */
    data class Unsafe(val paths: List<PathViolation>) : RunResult
  }

  /** [violations]: what to send, by [reportViolationConditions]. */
  private data class AnalysisResult(
    val summaries: List<BlockSummary>,
    val violations: SentViolations,
  )

  /** No exact condition over all paths exists, so only per-path ones can be computed. */
  private val hasCycle: Boolean by lazy { hasInternalCycle(block) }

  private val usesPathViolations: Boolean by lazy {
    options.violations.conditions != DssViolationConditions.ALL_PATHS || hasCycle
  }

  private var containsViolationInsideBlock = false

  private val ownTargets: List<XcfaLocation> = block.locations.filter { it.error }

  private val ownPrecision = linkedSetOf<Expr<BoolType>>()

  /** The conjunction of all received restrictions; only ever strengthened. */
  private var restriction: Expr<BoolType> = True()
  private var postconditionVersion = 0

  private val programVars: Set<VarDecl<*>> by lazy {
    sourceProcedure.vars + wholeProgram.globalVars.map { it.wrappedVar }
  }

  private val startPrecision: Set<Expr<BoolType>> by lazy {
    if (!options.precision.globalPredicatePool) return@lazy emptySet()
    val pool = wholeProgram.collectAssumePreds()
    if (!options.precision.blockLocalPool) return@lazy pool
    // The block leaves the other variables unchanged; the precondition's atoms keep them
    val blockVars = block.edges.flatMapTo(hashSetOf()) { it.label.collectVars() }
    pool.filterTo(linkedSetOf()) { pred -> ExprUtils.getVars(pred).any { it in blockVars } }
  }

  /** Exit states under a restriction cover the error paths only: no program invariant. */
  private val restricted: Boolean
    get() =
      restriction != True() ||
        conjectures.assumedInvariants.isNotEmpty() ||
        preconditions.hasRestrictedInput

  private fun startRestriction(): Expr<BoolType> =
    And(listOf(restriction) + conjectures.assumedInvariants)

  private fun canAnalyze() = block.isRoot || !preconditions.isEmpty

  private fun top() = BlockSummary(True(), startPrecision)

  private fun startStates(): List<StartState> =
    cpachecker?.startStates(block, top()) ?: preconditions.startStates(block, top())

  override fun initialMessages(): Collection<DssMessage> = runInitialAnalysis()

  override fun onPostCondition(message: DssPostConditionMessage): Collection<DssMessage> {
    val cpachecker = cpachecker
    if (cpachecker != null) {
      if (!cpachecker.receive(message, block)) return emptyList()
      return violationConditions.allWithUnkept().flatMap { analyzeReceived(listOf(it)) }
    }
    return if (storePrecondition(message) || paths.pathsPending) analyzePrecondition()
    else emptyList()
  }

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
    val receipt =
      violationConditions.storeByOrigin(
        sender,
        condition,
        message.origin,
        keepUnkept = cpachecker != null,
      ) ?: return emptyList()
    if (receipt.kept) {
      statistics.violationConditionsKept++
      generalizer?.record(sender, condition)
    }
    val received = listOf(sender to condition)
    if (!options.violations.newOriginFromTop || !receipt.new || loopPredecessorIds.isEmpty()) {
      return analyzeReceived(received)
    }
    // CPAchecker's paths from the preconditions are dropped, so they must not count as sent
    statistics.newOriginRuns++
    val atStart = analyze(received, recordPaths = false)
    val fromTop = analyze(received, keepSummaries = false, startsFrom = listOf(StartState(top())))
    return reportPostconditions(atStart.summaries) + reportViolationConditions(fromTop.violations)
  }

  /** A stronger start state can only refute more, so only received conditions are re-analyzed. */
  override fun onRestriction(message: DssRestrictionMessage): Collection<DssMessage> {
    if (operators.isLeq(restriction, message.restriction)) return emptyList()
    restriction = And(restriction, message.restriction)
    return if (!violationConditions.isEmpty && canAnalyze()) analyzePrecondition() else emptyList()
  }

  /** An assumed conjecture changes the postconditions too: the blocks at its location check it. */
  override fun onConjecture(message: DssConjectureMessage): Collection<DssMessage> =
    when (conjectures.receive(message, block.id)) {
      ConjectureParticipant.Update.IGNORED -> emptyList()
      ConjectureParticipant.Update.ASSUMPTIONS_CHANGED ->
        if (canAnalyze()) analyzePrecondition() else checkConjectures(listOf(message.conjecture))
      ConjectureParticipant.Update.OBLIGATIONS_CHANGED ->
        checkConjectures(listOf(message.conjecture))
    }

  override fun onMayViolation(message: DssMayViolationMessage): Collection<DssMessage> =
    if (conjectures.receive(message)) checkConjectures(listOf(message.conjecture)) else emptyList()

  /**
   * Explores the block from top. Only the root publishes the postcondition, as top is its real
   * precondition; elsewhere a postcondition from top would feed itself back through a loop.
   */
  fun runInitialAnalysis(): Collection<DssMessage> =
    when (val result = run(top(), violationCondition = null)) {
      // CPAchecker's `reportUnreachableBlockEnd` tells the successors' loops this block is sound
      is RunResult.Safe ->
        if (cpachecker != null && result.summary.state == False())
          listOf(DssPostConditionMessage(block.id, listOf(False())))
        else if (!block.isRoot && cpachecker == null) emptyList()
        else reportPostconditions(listOf(result.summary).filter { it.state != False() })
      is RunResult.Unsafe -> {
        containsViolationInsideBlock = true
        if (result.paths.isEmpty()) reportViolationConditions(targetsOfOwnViolations())
        else {
          result.paths.forEach { witnesses.recordViolation(it.record(emptyList())) }
          val sent = paths.accumulate(result.paths.map { it.condition }, block.isRoot)
          val origins = result.paths.associate { it.condition to originOf(it.edges) }
          reportViolationConditions(if (byOrigin) sent.copy(origins = origins) else sent)
        }
      }
    }

  /** Returns whether the stored states changed, i.e. whether the analysis should proceed. */
  fun storePrecondition(message: DssPostConditionMessage): Boolean = preconditions.store(message)

  /**
   * Returns false if the condition is unsatisfiable or repeats the sender's last one, or, if it
   * [adds a path][DssViolationConditionMessage.addsPath], one of the sender's stored ones.
   */
  fun storeViolationCondition(message: DssViolationConditionMessage): Boolean {
    val condition =
      requireNotNull(message.violationCondition) { "Expected a violation condition in $message" }
    val sender = message.senderId
    statistics.violationConditionsReceived++
    val outcome =
      if (message.addsPath) violationConditions.addPath(sender, condition)
      else violationConditions.replace(sender, condition)
    if (outcome != ViolationConditionStore.Outcome.IGNORED) generalizer?.record(sender, condition)
    return outcome == ViolationConditionStore.Outcome.NEW
  }

  /**
   * Also without a violation condition: on a cycle of blocks nobody else would start the others.
   */
  fun analyzePrecondition(): Collection<DssMessage> {
    val received = violationConditions.all()
    if (byOrigin) return analyzePreconditionByOrigin(received)
    val result = analyze(received)
    return reportViolationConditions(result.violations) +
      reportPostconditions(result.summaries) +
      checkConjectures(conjectures.pendingIds)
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
      if (options.violations.originPostcondition == DssOriginPostcondition.NO_CONDITIONS)
        analyze(emptyList())
      else analyze(received, receivedPaths = false)
    val underConditions = received.map { analyze(listOf(it), keepSummaries = false) }
    val sent = (listOf(plain) + underConditions).map { it.violations }
    paths.pathsPending = !block.isRoot && sent.any { it.conditions.isNotEmpty() }
    return sent.flatMap { reportViolationConditions(it) } +
      reportPostconditions(plain.summaries) +
      checkConjectures(conjectures.pendingIds)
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
    val result = analyze(received)
    return reportPostconditions(result.summaries) + reportViolationConditions(result.violations)
  }

  /**
   * Runs the block analysis with [received] attached at the block exit from every start state, as
   * CPAchecker's `AlwaysReplaceExplorationEngine` does: a postcondition replaces its sender's
   * earlier ones, so it must cover all of them. While a predecessor has not sent anything, a
   * speculative run from top looks for violations only; its postcondition is dropped.
   *
   * Without [keepSummaries] the runs' postconditions are dropped, without [receivedPaths] their
   * paths into [received], and without [recordPaths] all of their paths; [startsFrom] replaces the
   * start states.
   */
  private fun analyze(
    received: List<Pair<String, Expr<BoolType>>>,
    keepSummaries: Boolean = true,
    receivedPaths: Boolean = true,
    recordPaths: Boolean = true,
    startsFrom: List<StartState>? = null,
  ): AnalysisResult {
    val violations = received.map { it.second }
    val receivedOrigin =
      received.flatMapTo(linkedSetOf()) { violationConditions.originOf(it.second) }
    val pathOrigins = HashMap<Expr<BoolType>, Set<String>>()
    val violationCondition = if (violations.isEmpty()) null else Or(violations)
    var generalization = generalizationOf(received)
    val summaries = mutableListOf<BlockSummary>()
    var targetReached = false
    var reportReceivedViolations = false
    val pathViolations = mutableListOf<Expr<BoolType>>()
    for ((start, speculative) in startsFrom ?: startStates()) {
      val startState = prepared(start)

      // A speculative run looks for violations only, which a probe cannot find
      val probe = generalization?.takeUnless { speculative }
      if (probe != null && violationCondition != null) {
        val refuted = runProbe(startState, violationCondition, probe)
        if (refuted != null) {
          if (keepSummaries && refuted.state != False()) summaries += refuted
          continue
        }
        generalization = null
      }

      when (val result = run(startState, violationCondition)) {
        is RunResult.Safe -> {
          if (keepSummaries && !speculative && result.summary.state != False()) {
            summaries += result.summary
          }
        }
        is RunResult.Unsafe -> {
          // The checker stopped at the cex, so the postcondition needs a run without targets;
          // CPACHECKER sends no postcondition from an analysis that reaches a target
          if (keepSummaries && !speculative && cpachecker == null) {
            val summary =
              run(startState, violationCondition = null, keepSpecificationTargets = false)
            // Dropping these states would leave the postcondition short of what its inputs name
            check(summary is RunResult.Safe) {
              "Block ${block.id}: the run without targets reached an error location: $summary"
            }
            if (summary.summary.state != False()) summaries += summary.summary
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
            witnesses.recordViolation(path.record(received))
          }
        }
      }
    }

    if (!targetReached) {
      paths.noTargetReached()
      return AnalysisResult(summaries, SentViolations.NONE)
    }
    // CPAchecker sends a postcondition only from a run that reaches no error
    if (cpachecker != null) summaries.clear()
    if (!recordPaths) return AnalysisResult(summaries, SentViolations.NONE)
    if (usesPathViolations) {
      val sent = paths.accumulate(pathViolations, block.isRoot)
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
          witnesses.recordViolation(DssAllPathsViolation(condition, targets, used))
        }
    return AnalysisResult(summaries, SentViolations.of(newViolationCondition))
  }

  /** The paths of [result] not known yet, else the ones a search outside the known ones finds. */
  private fun newPathsOf(
    start: BlockSummary,
    result: RunResult.Unsafe,
    violationCondition: Expr<BoolType>?,
  ): List<PathViolation> =
    paths.newPathsOf(start.state, result.paths) { outside ->
      val rerun = run(start.copy(state = outside), violationCondition, recordInvariants = false)
      (rerun as? RunResult.Unsafe)?.paths
    }

  /**
   * The summary of [start] if [probe]'s generalized target is unreachable from it too, else null.
   * The exact run decides then; a probe must not fail an analysis that would succeed.
   */
  private fun runProbe(
    start: BlockSummary,
    violationCondition: Expr<BoolType>,
    probe: Generalization,
  ): BlockSummary? {
    statistics.probes++
    val probeStart =
      start.copy(precision = start.precision + listOf(probe.condition).collectPreds())
    val result =
      recoverDssFailure({ RunResult.Unsafe(emptyList()) }) {
        run(probeStart, Or(violationCondition, probe.condition), probe = true)
      }
    if (result is RunResult.Safe) {
      statistics.probesRefuted++
      return result.summary
    }
    statistics.probesFailed++
    generalizer?.failed(probe)
    return null
  }

  private fun prepared(start: BlockSummary): BlockSummary {
    val precision =
      if (options.precision.resetForEveryRun || start.isTop) startPrecision
      else preconditions.combinedPrecision()?.plus(startPrecision) ?: start.precision
    // Without the start state's atoms, the block-end abstraction can forget the precondition;
    // CPAchecker adds none
    if (!options.precision.startStateAtoms) return start.copy(precision = precision)
    val startAtoms = listOf(start.state, startRestriction()).collectPreds()
    return start.copy(precision = precision + startAtoms)
  }

  /** The may pass of the conjectures [ids], from every start state. */
  private fun checkConjectures(ids: Collection<Int>): List<DssMessage> =
    conjectures.check(ids, block, hasCycle) { target ->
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
    }

  private fun targetsOfOwnViolations(): Map<XcfaLocation, Expr<BoolType>> =
    ownTargets.associateWith { True() }

  /**
   * One checker run of the block from [start], with [violationCondition] attached at the exit. A
   * [probe]'s path may end in its may condition, so it says nothing about real error paths.
   */
  private fun run(
    start: BlockSummary,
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
        violationCondition = violationCondition ?: False().takeIf { options.exitEdge },
        keepSpecificationTargets = keepSpecificationTargets,
      )
    val reuse = options.precision.reuseBlockPrecision
    val initialPredicates = if (reuse) start.precision + ownPrecision else start.precision
    val initialPrecision = initialPredicates.takeIf { it.isNotEmpty() }?.let(::getPredPrec)
    val result =
      checkers.run { checker ->
        runWorkerConfig(extraction.xcfa, checker, initialPrecision).also {
          check(it.isSafe || it.isUnsafe) { "Inconclusive block analysis result: $it" }
        }
      }
    if (reuse) {
      (result.prec.orElse(null) as? XcfaPrec<*>)?.let { prec ->
        ownPrecision += prec.collectPreds().map(::quantifierFree).collectPreds()
      }
    }
    if (result.isUnsafe) {
      if (!usesPathViolations || probe) return RunResult.Unsafe(emptyList())
      val unsafe = result.asUnsafe()
      val cexPath = pathViolationOf(block.id, unsafe.cex, extraction, programVars)
      val others =
        if (options.violations.conditions != DssViolationConditions.GRAPH_PATHS) emptyList()
        else
          graphPaths(unsafe.proof, extraction, start, violationCondition, keepSpecificationTargets)
      // An exact condition already covers the counterexample's path
      val paths = if (others.any { it.exact }) others else listOf(cexPath) + others
      return RunResult.Unsafe(paths.distinctBy { it.condition })
    }
    val proof = result.asSafe().proof
    // Witness invariants need a start state that covers the block's entries; a retracted
    // conjecture's would outlive it here
    if (recordInvariants && startRestriction() == True()) {
      witnesses.recordRun(
        start.state,
        block,
        proof,
        extraction,
        keepSpecificationTargets,
        ::quantifierFreeIfEquivalent,
      )
    }
    val reached = proof.getPartitions().values.flatten().map { quantifierFree(it.toExpr()) }
    val precision = reached.collectPreds() + start.precision
    val postcondition = postconditions.build(result, extraction.exitLocation, precision)
    return RunResult.Safe(BlockSummary(normalize(quantifierFree(postcondition)), precision))
  }

  /**
   * GRAPH_PATHS: the error paths of the checker's graph that are feasible from [start]. An abstract
   * path the checker has not refined yet may be spurious: its exact condition contradicts [start].
   * When a path through a covered node reaches a target in an acyclic block, the exact conditions
   * over all of the block's paths are sent instead, as CPAchecker's path formulas keep the paths of
   * a merge together; listing them would double the paths with every merge.
   */
  private fun graphPaths(
    proof: LocationInvariants,
    extraction: BlockXcfaExtraction,
    start: BlockSummary,
    violationCondition: Expr<BoolType>?,
    ownErrors: Boolean,
  ): List<PathViolation> {
    val precondition = And(start.state, startRestriction())
    val (listed, complete) =
      graphPathViolationsOf(block.id, proof, extraction, programVars, stopAtCovering = !hasCycle)
    val candidates =
      if (complete || hasCycle) listed else allPathsViolations(violationCondition, ownErrors)
    return candidates.filter { path ->
      val feasible = !operators.isUnsat(And(precondition, path.condition))
      if (feasible) statistics.graphPaths++ else statistics.graphPathsInfeasible++
      feasible
    }
  }

  /**
   * The exact conditions of reaching the block's own errors and [violationCondition] over all of
   * its paths, each standing for a whole set of paths; only an acyclic block has them.
   */
  private fun allPathsViolations(
    violationCondition: Expr<BoolType>?,
    ownErrors: Boolean,
  ): List<PathViolation> {
    statistics.graphPathsExact++
    val edges = block.edges.toList()
    val own =
      ownTargets
        .takeIf { ownErrors && it.isNotEmpty() }
        ?.associateWith { True() }
        ?.let { targets ->
          PathViolation(computeViolationCondition(block, targets), false, edges, targets)
        }
    val received =
      violationCondition?.let {
        val targets = mapOf(block.finalLocation to it)
        PathViolation(computeViolationCondition(block, targets), true, edges, targets)
      }
    return listOfNotNull(own, received)
  }

  /** The postconditions and precisions a run hands on pass here; they may get weaker. */
  private fun quantifierFree(expr: Expr<BoolType>): Expr<BoolType> {
    if (!hasQuantifier(expr)) return expr
    statistics.quantifiedFormulas++
    return quantifierCleaner.clean(expr)
  }

  /** Witness states, which a backward witness complements, may only become equivalent. */
  private fun quantifierFreeIfEquivalent(expr: Expr<BoolType>): Expr<BoolType> =
    if (!hasQuantifier(expr)) expr else quantifierCleaner.equivalent(expr)

  /** Valid states become `true`, as CPAchecker's BDD abstractions do. */
  private fun normalize(state: Expr<BoolType>): Expr<BoolType> {
    val simplified = ExprUtils.simplify(state)
    return if (simplified != False() && operators.isUnsat(Not(simplified))) True() else simplified
  }

  private fun reportPostconditions(summaries: List<BlockSummary>): Collection<DssMessage> {
    val track = options.trackSummaries
    if (summaries.isEmpty() && !track) return emptyList()
    val unique = deduplicateStates(summaries)
    return listOf(
      DssPostConditionMessage(
        block.id,
        unique.map { it.state }.ifEmpty { listOf(False()) },
        unique.flatMapTo(linkedSetOf()) { it.precision },
        provenance =
          if (track) SummaryProvenance(++postconditionVersion, preconditions.versions) else null,
        restricted = restricted,
        // Successors keep the sender's older states instead, which still cover the exit
        observerOnly = unique.isEmpty(),
      )
    )
  }

  private fun deduplicateStates(summaries: List<BlockSummary>): List<BlockSummary> {
    if (summaries.size < 2) return summaries
    val kept = mutableListOf<BlockSummary>()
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
    witnesses.recordViolation(DssAllPathsViolation(condition, targets, emptyList()))
    return reportViolationConditions(SentViolations.of(condition))
  }

  private fun reportViolationConditions(sent: SentViolations): Collection<DssMessage> =
    sent.conditions.flatMap {
      reportViolationCondition(it, sent.addPaths, sent.origins[it].orEmpty())
    }

  private fun reportViolationCondition(
    condition: Expr<BoolType>,
    addsPath: Boolean,
    origin: Set<String>,
  ): Collection<DssMessage> {
    if (condition == False()) return emptyList()
    if (block.isRoot && operators.isUnsat(condition)) return emptyList()
    witnesses.recordSent(condition)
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
   * With an internal cycle there is no exact one, and a path beyond
   * [DssGeneralizationOptions.semanticUnrollings] back edges may still reach it: the probe then
   * fails. Not deciding is "no".
   */
  private fun unreachableFromStartStates(): ((Expr<BoolType>) -> Boolean)? {
    val unrollings = options.generalization.semanticUnrollings
    if (hasCycle && unrollings <= 0) return null
    val start = And(Or(startStates().map { it.summary.state }), startRestriction())
    return { condition ->
      val targets = mapOf(block.finalLocation to condition)
      recoverDssFailure({ false }) {
        val atEntry =
          if (hasCycle) computeBoundedViolationCondition(block, targets, unrollings)
          else computeViolationCondition(block, targets)
        operators.isUnsat(And(start, atEntry))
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
    preconditions.neighborReplaced(oldId, predecessors)
    cpachecker?.neighborReplaced(oldId, predecessors)
    violationConditions.neighborReplaced(oldId, replacements.filter { it in block.successorIds })
    conjectures.neighborReplaced(oldId)
  }

  override fun statistics(): Map<String, String> = statistics.toMap()

  override fun witness(): DssBlockWitness = witnesses.witness(block, preconditions, restricted)
}
