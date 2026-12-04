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
package hu.bme.mit.theta.xcfa.cli.checkers

import hu.bme.mit.theta.frontend.transformation.grammar.preprocess.ArithmeticTrait
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.analysis.dss.actor.CONCURRENT_DSS_SOLVER
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DEFAULT_DSS_SOLVER
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssBlockOptions
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssGeneralizationOptions
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssPostconditionOptions
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssPrecisionOptions
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssViolationOptions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerKind
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifiedPredicates
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssTreeAbstraction
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.AcyclicMergeDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.CutLoopHandling
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.DEFAULT_PORT_BLOCK_LIMIT
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.DssBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.LinearBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.MergeBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.MinCutDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.NO_PORT_BLOCKS
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.SelfLoopAbsorbingDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.SingleBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.SpinePortDecomposition
import hu.bme.mit.theta.xcfa.cli.params.Backend
import hu.bme.mit.theta.xcfa.cli.params.DssCheckerSelectionMethod
import hu.bme.mit.theta.xcfa.cli.params.DssConfig
import hu.bme.mit.theta.xcfa.cli.params.DssCutRestart
import hu.bme.mit.theta.xcfa.cli.params.DssDecomposition
import hu.bme.mit.theta.xcfa.cli.params.DssDirection
import hu.bme.mit.theta.xcfa.cli.params.DssExecutor

/** The `--backend`s that check error-location reachability of a single procedure. */
private val DSS_CHECKER_BACKENDS =
  setOf(Backend.CEGAR, Backend.BMC, Backend.KIND, Backend.IMC, Backend.KINDIMC, Backend.BOUNDED)

/**
 * Blocks only search for error locations, so a property must be rewritten to one by a pass first,
 * before the decomposition or on each block after it ([instrumentsBlocks]); any other would be
 * reported SAFE unchecked. Termination is checked by a liveness check in every block
 * ([checkingTermination]).
 */
fun checkDssSupports(property: XcfaProperty) =
  check(
    property.verifiedProperty == ErrorDetection.ERROR_LOCATION ||
      property.verifiedProperty == ErrorDetection.NO_ASSERTION_VIOLATION ||
      property.verifiedProperty == ErrorDetection.TERMINATION ||
      instrumentsBlocks(property)
  ) {
    "DSS only checks properties reducible to error-location reachability, and termination, not " +
      "${property.verifiedProperty} (input property ${property.inputProperty})"
  }

/**
 * `--dss-nonlinear-solver` takes over a program with nonlinear integer arithmetic and neither
 * floats nor bitwise operations; `--dss-solver` is then what a failing checker is retried with.
 */
internal fun DssConfig.forArithmetic(traits: Set<ArithmeticTrait>): DssConfig {
  val nonlinear = nonlinearSolver ?: return this
  val applies =
    ArithmeticTrait.NONLIN_INT in traits &&
      ArithmeticTrait.FLOAT !in traits &&
      ArithmeticTrait.BITWISE !in traits
  return if (applies) copy(solver = nonlinear, fallbackSolver = solver ?: fallbackSolver) else this
}

/** The solver of the block checkers and of DSS's own queries. */
internal val DssConfig.effectiveSolver: String
  get() =
    solver ?: if (executor == DssExecutor.CONCURRENT) CONCURRENT_DSS_SOLVER else DEFAULT_DSS_SOLVER

internal val DssConfig.finisherSelection: Boolean
  get() = checkerSelection == DssCheckerSelectionMethod.FINISHER

/**
 * Whether the last `--dss-checker-backends` entry is a FINISHER whose summaries cannot be certified
 * (`DssMeetingSide.uncertified`).
 */
internal val DssConfig.uncertifiedFinisher: Boolean
  get() = finisherSelection && checkerBackends.last() != Backend.CEGAR

/**
 * Whether a cut block is replaced in place: only in a single sequential network, which nothing else
 * (a coordinator, a finisher's roster) has to follow.
 */
internal val DssConfig.cutsInPlace: Boolean
  get() =
    cutOnTimeout &&
      cutRestart == DssCutRestart.BLOCK &&
      executor == DssExecutor.SEQUENTIAL &&
      direction != DssDirection.BIDIRECTIONAL &&
      !conjectureInvariants &&
      !finisherSelection

/** The generalizers of the block analyses' probes. */
internal val DssConfig.probeGeneralizers: List<DssGeneralizerKind>
  get() =
    (generalizers + listOfNotNull(DssGeneralizerKind.GSPACER.takeIf { generalizeViolations }))
      .distinct()

/**
 * Rejects the option combinations DSS cannot run, before anything is built; the block options check
 * their own ([DssBlockOptions]).
 */
internal fun DssConfig.validate() {
  require(checkerBackends.isNotEmpty()) { "--dss-checker-backends must list at least one backend" }
  checkerBackends
    .firstOrNull { it !in DSS_CHECKER_BACKENDS }
    ?.let { throw IllegalArgumentException("--dss-checker-backends: $it cannot check DSS blocks") }
  // Bounded proofs keep path variables whose names recur across runs, so the solver would conflate
  // them when the meeting actor intersects two summaries; a finisher's are kept from it
  val certifiedBackends = if (finisherSelection) checkerBackends.dropLast(1) else checkerBackends
  require(
    direction != DssDirection.BIDIRECTIONAL || certifiedBackends.all { it == Backend.CEGAR }
  ) {
    "--dss-direction BIDIRECTIONAL needs CEGAR --dss-checker-backends, except for the finisher " +
      "of FINISHER: the summaries of ${certifiedBackends.filter { it != Backend.CEGAR }} " +
      "cannot be certified"
  }
  // SAFE under a conjecture needs its coordinator in the quiescence check, and in-process blocks
  require(
    !conjectureInvariants ||
      (direction != DssDirection.BIDIRECTIONAL && executor != DssExecutor.PROCESS)
  ) {
    "--dss-conjecture-invariants needs --dss-direction FORWARD or BACKWARD and a SEQUENTIAL or " +
      "CONCURRENT --dss-executor"
  }
  require(conjectureGas > 0) { "--dss-conjecture-gas must be positive" }
  require(!cutPorts || decomposition == DssDecomposition.MIN_CUT_ACYCLIC) {
    "--dss-cut-ports needs --dss-decomposition MIN_CUT_ACYCLIC"
  }
  require(checkerBudgetMs >= 0) { "--dss-checker-budget cannot be negative" }
  require(checkerBudgetMs == 0L || checkerSelection == DssCheckerSelectionMethod.PRIORITY) {
    "--dss-checker-budget orders the checkers itself, so it needs --dss-checker-selection PRIORITY"
  }
  require(!finisherSelection || !explChecker) {
    "--dss-expl-checker adds a checker after the FINISHER finisher, which must be the last of " +
      "--dss-checker-backends"
  }
  require(!cutOnTimeout || checkerBudgetMs > 0) {
    "--dss-cut-on-timeout cuts blocks that the checkers run out of their budget on, so it needs " +
      "--dss-checker-budget"
  }
  require(!conjectureInvariants || conjectureGeneralizers.isNotEmpty()) {
    "--dss-conjecture-invariants needs at least one --dss-conjecture-generalizers entry"
  }
  require(probeGeneralizers.isEmpty() || generalizationGas > 0) {
    "--dss-generalization-gas must be positive"
  }
  require(!treeExitPaths || treePostcondition) {
    "--dss-tree-exit-paths refines --dss-tree-postcondition, which is not set"
  }
  require(treeAbstraction == DssTreeAbstraction.CARTESIAN || treePostcondition) {
    "--dss-tree-abstraction refines --dss-tree-postcondition, which is not set"
  }
  require(semanticUnrollings >= 0) { "--dss-semantic-unrollings must not be negative" }
  require(quantifiedPredicates != DssQuantifiedPredicates.FALLBACK || fallbackSolver != null) {
    "--dss-quantified-predicates FALLBACK retries DSS's queries on --dss-fallback-solver, which " +
      "is not set"
  }
  // The EXPL checker is ruled out above, so the backends are all of the roster
  require(!finisherSelection || checkerBackends.size >= 2) {
    "--dss-checker-selection FINISHER: the last --dss-checker-backends entry is the finisher, so " +
      "at least two are needed"
  }
}

/**
 * Rejects the options [property] cannot be checked with: its instrumented checks ([instrumented])
 * and termination are only added to forward blocks, and termination needs a graph without cycles.
 */
internal fun DssConfig.validateFor(property: XcfaProperty, instrumented: Boolean) {
  val termination = property.verifiedProperty == ErrorDetection.TERMINATION
  require(!(instrumented || termination) || direction == DssDirection.FORWARD) {
    "DSS checks ${property.inputProperty} on the forward blocks only: use --dss-direction FORWARD"
  }
  // A cut would put a piece of a loop in a block of its own
  require(!termination || !cutOnTimeout) {
    "DSS checks termination on a block graph without cycles, which --dss-cut-on-timeout breaks"
  }
}

/** The options of every block analysis; [trackSummaries] for `DssMeetingActor`. */
internal fun DssConfig.blockOptions(trackSummaries: Boolean): DssBlockOptions {
  val probes = probeGeneralizers
  return DssBlockOptions(
    precision =
      DssPrecisionOptions(
        globalPredicatePool = globalPredicatePool,
        blockLocalPool = blockLocalPool,
        resetForEveryRun = resetPrecisionForEveryRun,
        reuseBlockPrecision = reuseBlockPrecision,
        startStateAtoms = startStateAtoms,
      ),
    postcondition =
      DssPostconditionOptions(
        tree = treePostcondition,
        treeExitPaths = treeExitPaths,
        treeAbstraction = treeAbstraction,
      ),
    violations =
      DssViolationOptions(
        conditions = violationConditions,
        knownPathSearch = knownPathSearch,
        messages = violationMessages,
        storage = violationStorage,
        originPostcondition = originPostcondition,
        newOriginFromTop = newOriginFromTop,
      ),
    generalization =
      DssGeneralizationOptions(
        gas = if (probes.isEmpty()) 0 else generalizationGas,
        generalizers = probes,
        combination = generalizerCombination,
        semanticUnrollings = semanticUnrollings,
      ),
    preconditionHandling = preconditionHandling,
    checkerFallback = true,
    trackSummaries = trackSummaries,
    cutOnTimeout = cutOnTimeout,
    quantifiedPredicates = quantifiedPredicates,
    quantifiedExclusions = quantifiedExclusions,
    exitEdge = blockEncoding,
  )
}

internal fun DssConfig.decompositionOf(decomposition: DssDecomposition): DssBlockDecomposition {
  fun minCut(loopHandling: CutLoopHandling) =
    MinCutDecomposition(
      blockCount = cutBlockCount,
      loopHandling = loopHandling,
      minShare = cutMinShare,
      sizeMeasure = cutSize,
      minBlockSize = cutMinBlockSize,
      internalErrorEdges = internalErrorEdges,
    )
  val linear = LinearBlockDecomposition(internalErrorEdges = internalErrorEdges)
  val count = mergeBlockCount
  fun selfLoops(ports: Int) =
    SelfLoopAbsorbingDecomposition(
      targetBlockCount = count,
      linearDecomposition = linear,
      portBlockLimit = ports,
    )
  fun acyclic(ports: Int) =
    AcyclicMergeDecomposition(
      targetBlockCount = count,
      linearDecomposition = linear,
      portBlockLimit = ports,
    )
  return when (decomposition) {
    DssDecomposition.LINEAR -> linear
    DssDecomposition.MERGE ->
      MergeBlockDecomposition(targetBlockCount = count, linearDecomposition = linear)
    DssDecomposition.MERGE_ABSORB_SELF_LOOPS -> selfLoops(NO_PORT_BLOCKS)
    DssDecomposition.MERGE_ACYCLIC -> acyclic(NO_PORT_BLOCKS)
    DssDecomposition.MERGE_ABSORB_SELF_LOOPS_PORTS -> selfLoops(DEFAULT_PORT_BLOCK_LIMIT)
    DssDecomposition.MERGE_ACYCLIC_PORTS -> acyclic(DEFAULT_PORT_BLOCK_LIMIT)
    DssDecomposition.MIN_CUT -> minCut(CutLoopHandling.ALLOW)
    DssDecomposition.MIN_CUT_ABSORB_SELF_LOOPS -> minCut(CutLoopHandling.ABSORB_SELF_LOOPS)
    DssDecomposition.MIN_CUT_ACYCLIC ->
      if (cutPorts) SpinePortDecomposition(cutBlockCount) else minCut(CutLoopHandling.FORBID)
    DssDecomposition.NONE -> SingleBlockDecomposition
  }
}

/** What cuts a block: the decomposition of the run, which for `NONE` cuts nothing, so another. */
internal fun DssConfig.cutDecomposition(): DssBlockDecomposition =
  decompositionOf(
    cutStrategy
      ?: decomposition.takeUnless { it == DssDecomposition.NONE }
      ?: DssDecomposition.MIN_CUT_ABSORB_SELF_LOOPS
  )
