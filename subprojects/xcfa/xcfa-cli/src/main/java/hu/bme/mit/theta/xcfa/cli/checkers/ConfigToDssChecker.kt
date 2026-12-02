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

import hu.bme.mit.theta.analysis.Cex
import hu.bme.mit.theta.analysis.Trace
import hu.bme.mit.theta.analysis.algorithm.EmptyProof
import hu.bme.mit.theta.analysis.algorithm.Proof
import hu.bme.mit.theta.analysis.algorithm.SafetyChecker
import hu.bme.mit.theta.analysis.algorithm.SafetyResult
import hu.bme.mit.theta.analysis.expl.ExplPrec
import hu.bme.mit.theta.analysis.expl.ExplState
import hu.bme.mit.theta.analysis.ptr.PtrPrec
import hu.bme.mit.theta.analysis.ptr.PtrState
import hu.bme.mit.theta.analysis.runtimemonitor.MonitorCheckpoint
import hu.bme.mit.theta.analysis.unit.UnitPrec
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.core.model.ImmutableValuation
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.grammar.preprocess.ArithmeticTrait
import hu.bme.mit.theta.graphsolver.patterns.constraints.MCM
import hu.bme.mit.theta.solver.Solver
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.SolverManager
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.analysis.XcfaAction
import hu.bme.mit.theta.xcfa.analysis.XcfaPrec
import hu.bme.mit.theta.xcfa.analysis.XcfaState
import hu.bme.mit.theta.xcfa.analysis.dss.actor.CONCURRENT_DSS_SOLVER
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DEFAULT_DSS_SOLVER
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssBlockBehavior
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssBlockCutter
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssBlockWitness
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssConjectureActor
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssCoordinatorFactory
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssExprCodec
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssInvariants
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssMeet
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssMeetingActor
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssMeetingSide
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssNetwork
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssResult
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssRun
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssWorkerLauncher
import hu.bme.mit.theta.xcfa.analysis.dss.actor.PredicateBlockBehavior
import hu.bme.mit.theta.xcfa.analysis.dss.actor.backwardInvariants
import hu.bme.mit.theta.xcfa.analysis.dss.actor.combineInvariants
import hu.bme.mit.theta.xcfa.analysis.dss.actor.fingerprint
import hu.bme.mit.theta.xcfa.analysis.dss.actor.runDssNetworks
import hu.bme.mit.theta.xcfa.analysis.dss.actor.runDssNetworksInProcesses
import hu.bme.mit.theta.xcfa.analysis.dss.actor.runDssNetworksSequentially
import hu.bme.mit.theta.xcfa.analysis.dss.actor.serveDssBlocks
import hu.bme.mit.theta.xcfa.analysis.dss.actor.stitchViolationPath
import hu.bme.mit.theta.xcfa.analysis.dss.actor.violationTrace
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.CheckerFactory
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssBlockCutRequest
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerKind
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifiedPredicates
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssTreeAbstraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUndecidedQueryException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUnprovenTerminationException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationConditions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.FastestCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.FinisherCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.PriorityCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.ProgramReversal
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.RoundRobinCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.XcfaChecker
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectPreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.finishingBlocks
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.getPredPrec
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.reverseBlockGraph
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.reverseProgram
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withSolverConstructionLock
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.AcyclicMergeDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.BlockGraph
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.CutLoopHandling
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.CutSizeMeasure
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.DEFAULT_PORT_BLOCK_LIMIT
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.DssBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.LinearBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.MergeBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.MinCutDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.NO_PORT_BLOCKS
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.SelfLoopAbsorbingDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.SingleBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.SpinePortDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.cut
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.cutBlock
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.getStatistics
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.instrumentBlocks
import hu.bme.mit.theta.xcfa.analysis.isInlined
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.cli.XcfaCli
import hu.bme.mit.theta.xcfa.cli.params.Backend
import hu.bme.mit.theta.xcfa.cli.params.BoundedConfig
import hu.bme.mit.theta.xcfa.cli.params.CegarConfig
import hu.bme.mit.theta.xcfa.cli.params.CexMonitorOptions
import hu.bme.mit.theta.xcfa.cli.params.DssCegarDomain
import hu.bme.mit.theta.xcfa.cli.params.DssCheckerSelectionMethod
import hu.bme.mit.theta.xcfa.cli.params.DssConfig
import hu.bme.mit.theta.xcfa.cli.params.DssCutRestart
import hu.bme.mit.theta.xcfa.cli.params.DssDecomposition
import hu.bme.mit.theta.xcfa.cli.params.DssDirection
import hu.bme.mit.theta.xcfa.cli.params.DssExecutor
import hu.bme.mit.theta.xcfa.cli.params.OutputLevel
import hu.bme.mit.theta.xcfa.cli.params.SpecBackendConfig
import hu.bme.mit.theta.xcfa.cli.params.SpecFrontendConfig
import hu.bme.mit.theta.xcfa.cli.params.WitnessLevel
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
import hu.bme.mit.theta.xcfa.cli.params.getDefaultPredCegarConfig
import hu.bme.mit.theta.xcfa.cli.params.toJson
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.model.optimizeFurther
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import hu.bme.mit.theta.xcfa.passes.memory.DereferenceToArrayPass
import hu.bme.mit.theta.xcfa.utils.dereferences
import java.lang.management.ManagementFactory
import java.nio.file.Files
import java.nio.file.Paths
import java.util.concurrent.ConcurrentHashMap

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

/**
 * [xcfa] with its dereferences turned into the memory arrays of [DereferenceToArrayPass], once for
 * the whole program and before the decomposition. The arrays are then ordinary global variables,
 * shared by every block: the root block's init edge havocs (or zeroes) them, and every other block
 * reads them through its precondition. Left to the block checkers (the monolithic adapter runs the
 * pass on each block program), every block got arrays of its own, havoced at its entry, so its
 * violation condition held for some memory rather than for the program's, and DSS's own weakest
 * preconditions met the unconverted dereferences. On the converted program the adapter's pass finds
 * no dereference and adds nothing. Workers come through [getDssChecker] too, so they convert the
 * same way and their arrays have the same names.
 */
internal fun withSharedMemory(xcfa: XCFA): XCFA {
  val converted = xcfa.optimizeFurther(ProcedurePassManager(listOf(DereferenceToArrayPass())))
  check(converted.procedures.none { p -> p.edges.any { it.label.dereferences.isNotEmpty() } }) {
    "DSS: dereferences left after DereferenceToArrayPass"
  }
  return converted
}

/** `--backend DSS`: distributed summary synthesis (`xcfa-analysis's dss/README.md`). */
fun getDssChecker(
  inputXcfa: XCFA,
  mcm: MCM,
  config: XcfaConfig<*, *>,
  parseContext: ParseContext,
  logger: Logger,
): SafetyChecker<Proof, Cex, XcfaPrec<*>> = SafetyChecker { _ ->
  val property = config.inputConfig.property
  checkDssSupports(property)
  // The checks are added to the finished blocks, so they do not shape the decomposition
  val instrumented = instrumentsBlocks(property)
  val termination = property.verifiedProperty == ErrorDetection.TERMINATION
  // The blocks convert their dereferences themselves, after their checks
  val plainXcfa = if (instrumented) inputXcfa else withSharedMemory(inputXcfa)
  if (instrumented) property.transformSpecification(ErrorDetection.ERROR_LOCATION)
  val dssConfig =
    (config.backendConfig.specConfig as DssConfig).forArithmetic(parseContext.arithmeticTraits)
  logger.write(
    Logger.Level.INFO,
    "DSS solver: %s, fallback: %s" + System.lineSeparator(),
    dssConfig.solver,
    dssConfig.fallbackSolver,
  )
  val cutDecomposition = decompositionOf(cutStrategyOf(dssConfig), dssConfig)
  val plainProcedure =
    (if (plainXcfa.isInlined) plainXcfa.initProcedures.singleOrNull()?.first
    else plainXcfa.procedures.singleOrNull())
      ?: error(
        "DSS only supports single-procedure programs so far (found " +
          "${plainXcfa.procedures.size} procedures) - see xcfa-analysis's dss/README.md's Known " +
          "Limitations."
      )

  val decomposition = decompositionOf(dssConfig.decomposition, dssConfig)
  val direction = dssConfig.direction
  require(!(instrumented || termination) || direction == DssDirection.FORWARD) {
    "DSS checks ${property.inputProperty} on the forward blocks only: use --dss-direction FORWARD"
  }
  // A cut would put a piece of a loop in a block of its own
  require(!termination || !dssConfig.cutOnTimeout) {
    "DSS checks termination on a block graph without cycles, which --dss-cut-on-timeout breaks"
  }
  val reversal = if (direction == DssDirection.FORWARD) null else reverseProgram(plainXcfa)
  // Shared block boundaries are where the two directions can meet
  fun backwardOf(forward: BlockGraph?): BlockGraph? =
    reversal?.let {
      val graph =
        if (forward != null) reverseBlockGraph(forward, it)
        else decomposition.decompose(it.procedure)
      graph.checkConsistency()
      graph.withIdPrefix(BACKWARD_BLOCK_PREFIX)
    }
  var forwardGraph: BlockGraph? =
    if (direction == DssDirection.BACKWARD) null
    else decomposition.decompose(plainProcedure).also { it.checkConsistency() }
  var backwardGraph: BlockGraph? = backwardOf(forwardGraph)
  // A cut is of a forward block (of a backward one in BACKWARD); BIDIRECTIONAL then rebuilds the
  // backward graph from the forward one, so that the two directions still share their boundaries
  fun cutBlockAt(id: String) {
    val forward = forwardGraph
    if (forward == null) backwardGraph = cutToRestart(backwardGraph!!, id, cutDecomposition)
    else {
      forwardGraph = cutToRestart(forward, id, cutDecomposition)
      backwardGraph = backwardOf(forwardGraph)
    }
  }
  val cuts = dssConfig.workerCuts.toMutableList()
  cuts.forEach(::cutBlockAt)
  // Each block then runs to its exit, so the program terminates if every block does
  require(!termination || forwardGraph!!.isAcyclic()) {
    "DSS checks termination on a block graph without cycles, but --dss-decomposition " +
      "${dssConfig.decomposition} leaves a loop across blocks: use one that keeps every loop " +
      "inside a block, e.g. NONE"
  }
  fun graphStatistics() =
    listOfNotNull(forwardGraph, backwardGraph).joinToString(" | ") { "${it.getStatistics()}" }
  logger.write(Logger.Level.INFO, "DSS block graph statistics: %s\n", graphStatistics())
  logger.write(
    Logger.Level.INFO,
    "DSS block sizes (locations/labels): %s\n",
    listOfNotNull(forwardGraph, backwardGraph).joinToString(" | ") { graph ->
      graph.blocks.joinToString(" ") {
        "${it.id}=${CutSizeMeasure.LOCATIONS.of(it)}/${CutSizeMeasure.LABELS.of(it)}"
      }
    },
  )

  dssConfig.blockGraphFile?.let { path ->
    val graphs = listOfNotNull(forwardGraph, backwardGraph)
    Files.writeString(Paths.get(path), graphs.joinToString(",", "[", "]") { it.toJson() })
  }

  require(dssConfig.checkerBackends.isNotEmpty()) {
    "--dss-checker-backends must list at least one backend"
  }
  dssConfig.checkerBackends
    .firstOrNull { it !in DSS_CHECKER_BACKENDS }
    ?.let { throw IllegalArgumentException("--dss-checker-backends: $it cannot check DSS blocks") }
  // Bounded proofs keep path variables whose names recur across runs, so the solver would conflate
  // them when the meeting actor intersects two summaries; a finisher's are kept from it
  val finisherSelection = dssConfig.checkerSelection == DssCheckerSelectionMethod.FINISHER
  val certifiedBackends =
    if (finisherSelection) dssConfig.checkerBackends.dropLast(1) else dssConfig.checkerBackends
  require(
    direction != DssDirection.BIDIRECTIONAL || certifiedBackends.all { it == Backend.CEGAR }
  ) {
    "--dss-direction BIDIRECTIONAL needs CEGAR --dss-checker-backends, except for the finisher " +
      "of FINISHER: the summaries of ${certifiedBackends.filter { it != Backend.CEGAR }} " +
      "cannot be certified"
  }
  val uncertifiedFinisher = finisherSelection && dssConfig.checkerBackends.last() != Backend.CEGAR
  // SAFE under a conjecture needs its coordinator in the quiescence check, and in-process blocks
  require(
    !dssConfig.conjectureInvariants ||
      (direction != DssDirection.BIDIRECTIONAL && dssConfig.executor != DssExecutor.PROCESS)
  ) {
    "--dss-conjecture-invariants needs --dss-direction FORWARD or BACKWARD and a SEQUENTIAL or " +
      "CONCURRENT --dss-executor"
  }
  require(dssConfig.conjectureGas > 0) { "--dss-conjecture-gas must be positive" }
  require(!dssConfig.cutPorts || dssConfig.decomposition == DssDecomposition.MIN_CUT_ACYCLIC) {
    "--dss-cut-ports needs --dss-decomposition MIN_CUT_ACYCLIC"
  }
  require(dssConfig.checkerBudgetMs >= 0) { "--dss-checker-budget cannot be negative" }
  require(
    dssConfig.checkerBudgetMs == 0L ||
      dssConfig.checkerSelection == DssCheckerSelectionMethod.PRIORITY
  ) {
    "--dss-checker-budget orders the checkers itself, so it needs --dss-checker-selection PRIORITY"
  }
  require(!finisherSelection || !dssConfig.explChecker) {
    "--dss-expl-checker adds a checker after the FINISHER finisher, which must be the last of " +
      "--dss-checker-backends"
  }
  require(!dssConfig.cutOnTimeout || dssConfig.checkerBudgetMs > 0) {
    "--dss-cut-on-timeout cuts blocks that the checkers run out of their budget on, so it needs " +
      "--dss-checker-budget"
  }
  // A single network the cut block is replaced in; the others would have to follow it
  val cutInPlace =
    dssConfig.cutOnTimeout &&
      dssConfig.cutRestart == DssCutRestart.BLOCK &&
      dssConfig.executor == DssExecutor.SEQUENTIAL &&
      direction != DssDirection.BIDIRECTIONAL &&
      !dssConfig.conjectureInvariants &&
      !finisherSelection
  require(!dssConfig.conjectureInvariants || dssConfig.conjectureGeneralizers.isNotEmpty()) {
    "--dss-conjecture-invariants needs at least one --dss-conjecture-generalizers entry"
  }
  val probeGeneralizers =
    (dssConfig.generalizers +
        listOfNotNull(DssGeneralizerKind.GSPACER.takeIf { dssConfig.generalizeViolations }))
      .distinct()
  require(probeGeneralizers.isEmpty() || dssConfig.generalizationGas > 0) {
    "--dss-generalization-gas must be positive"
  }
  require(!dssConfig.treeExitPaths || dssConfig.treePostcondition) {
    "--dss-tree-exit-paths refines --dss-tree-postcondition, which is not set"
  }
  require(
    dssConfig.treeAbstraction == DssTreeAbstraction.CARTESIAN || dssConfig.treePostcondition
  ) {
    "--dss-tree-abstraction refines --dss-tree-postcondition, which is not set"
  }
  require(dssConfig.semanticUnrollings >= 0) { "--dss-semantic-unrollings must not be negative" }
  require(
    dssConfig.quantifiedPredicates != DssQuantifiedPredicates.FALLBACK ||
      dssConfig.fallbackSolver != null
  ) {
    "--dss-quantified-predicates FALLBACK retries DSS's queries on --dss-fallback-solver, which " +
      "is not set"
  }
  val blockLogger = BlockAnalysisLogger(logger)
  val solver =
    dssConfig.solver
      ?: if (dssConfig.executor == DssExecutor.CONCURRENT) CONCURRENT_DSS_SOLVER
      else DEFAULT_DSS_SOLVER
  // The counterexample monitor's registry is global: only concurrent block checkers go without it
  val cexMonitor =
    if (dssConfig.executor == DssExecutor.CONCURRENT) CexMonitorOptions.DISABLE
    else CexMonitorOptions.CHECK
  val checkers: List<CheckerFactory> =
    blockCheckers(dssConfig, solver) { backend, domain, blockSolver ->
        val blockConfig =
          if (backend == Backend.CEGAR)
            getDefaultPredCegarConfig(
                domain.domain,
                blockSolver ?: solver,
                cexMonitor,
                dssConfig.cegarRefinement,
              )
              .also { config ->
                (config.backendConfig.specConfig as CegarConfig).abstractorConfig.search =
                  dssConfig.cegarSearch
              }
          else
            getDefaultConfig(backend).also { config ->
              blockSolver?.let { config.useSolver(it) }
              val bounded = config.backendConfig.specConfig as BoundedConfig
              // Postconditions and witness invariants must be over program variables
              bounded.interpolateProof = dssConfig.interpolateBoundedProofs
              // The block's exit must survive the encoding: its states are the postcondition
              bounded.blockEncoding = dssConfig.blockEncoding
              bounded.blockEncodingKeepsExits = dssConfig.blockEncoding
            }
        return@blockCheckers { blockXcfa: XCFA ->
          if (backend == Backend.CEGAR) {
            val cegar =
              getCegarChecker(
                blockXcfa,
                mcm,
                parseContext,
                blockConfig,
                blockLogger,
                keepProofTree =
                  dssConfig.treePostcondition ||
                    dssConfig.violationConditions == DssViolationConditions.GRAPH_PATHS,
              )
            if (domain == DssCegarDomain.EXPL) adaptExplChecker(cegar) else cegar
          } else
            adaptBoundedChecker(
              getBoundedChecker(blockXcfa, parseContext, blockConfig, blockLogger)
            )
        }
      }
      .let { factories ->
        if (!termination) factories
        else factories.map { checkingTermination(it, solver, parseContext, mcm, blockLogger) }
      }
  val selectionStrategy: DssCheckerSelectionStrategy =
    when (dssConfig.checkerSelection) {
      DssCheckerSelectionMethod.ROUND_ROBIN -> RoundRobinCheckerSelectionStrategy()
      DssCheckerSelectionMethod.PRIORITY -> PriorityCheckerSelectionStrategy()
      DssCheckerSelectionMethod.FASTEST -> FastestCheckerSelectionStrategy()
      DssCheckerSelectionMethod.FINISHER -> {
        require(checkers.size >= 2) {
          "--dss-checker-selection FINISHER: the last --dss-checker-backends entry is the " +
            "finisher, so at least two are needed"
        }
        FinisherCheckerSelectionStrategy()
      }
    }
  val checkerRoster = DssCheckerRoster(checkers, selectionStrategy, dssConfig.checkerBudgetMs)
  val dssSolverFactory = SolverManager.resolveSolverFactory(solver)
  val queryFallbackFactory =
    if (dssConfig.quantifiedPredicates != DssQuantifiedPredicates.FALLBACK) null
    else SolverManager.resolveSolverFactory(dssConfig.fallbackSolver!!)
  val behaviors = ConcurrentHashMap<String, DssBlockBehavior>()
  val bidirectional = direction == DssDirection.BIDIRECTIONAL
  val forwardIndex = if (forwardGraph != null) 0 else null
  val backwardIndex = if (backwardGraph == null) null else if (forwardGraph == null) 0 else 1
  val backwardCodec by lazy { DssExprCodec(reversal!!.xcfa) }
  val processWitnesses = ConcurrentHashMap<String, DssBlockWitness>()
  var meeting: DssMeetingActor? = null
  var conjectures: DssConjectureActor? = null
  var finished: DssRun? = null
  // With [instrumented], the program of the instrumented blocks; it is rebuilt after every cut
  var xcfa = plainXcfa
  var procedure = plainProcedure
  var runForwardGraph: BlockGraph? = null
  // A cut starts the run over: the other blocks' summaries were computed for the old graphs
  while (finished == null) {
    val forward =
      forwardGraph?.let { plain ->
        if (!instrumented) plain
        else {
          val passes = dssBlockPasses(property, parseContext, plainXcfa, logger)
          val program = instrumentBlocks(plainXcfa, plainProcedure, plain, passes)
          xcfa = program.xcfa
          procedure = program.procedure
          logger.write(
            Logger.Level.INFO,
            "DSS instrumented block sizes (locations/labels): %s\n",
            program.graph.blocks.joinToString(" ") {
              "${it.id}=${CutSizeMeasure.LOCATIONS.of(it)}/${CutSizeMeasure.LABELS.of(it)}"
            },
          )
          program.graph
        }
      }
    runForwardGraph = forward
    val runXcfa = xcfa
    val forwardCodec by lazy { DssExprCodec(runXcfa) }
    val backward = backwardGraph
    val cutGraph = forward ?: backward!!
    behaviors.clear()
    processWitnesses.clear()
    meeting = null
    conjectures = null
    fun behaviorsOf(
      program: XCFA,
      programProcedure: XcfaProcedure,
      finishing: Set<String>,
      graph: BlockGraph,
    ) = { block: Block ->
      PredicateBlockBehavior(
          program,
          programProcedure,
          block,
          checkerRoster,
          useGlobalPredicatePool = dssConfig.globalPredicatePool,
          resetPrecisionForEveryRun = dssConfig.resetPrecisionForEveryRun,
          reuseBlockPrecision = dssConfig.reuseBlockPrecision,
          treePostcondition = dssConfig.treePostcondition,
          treeExitPaths = dssConfig.treeExitPaths,
          treeAbstraction = dssConfig.treeAbstraction,
          violationConditionMode = dssConfig.violationConditions,
          knownPathSearch = dssConfig.knownPathSearch,
          violationMessages = dssConfig.violationMessages,
          violationStorage = dssConfig.violationStorage,
          startStateAtoms = dssConfig.startStateAtoms,
          originPostcondition = dssConfig.originPostcondition,
          preconditionHandling = dssConfig.preconditionHandling,
          loopPredecessorIds = graph.loopPredecessorIds(block),
          newOriginFromTop = dssConfig.newOriginFromTop,
          exitEdge = dssConfig.blockEncoding,
          blockLocalPool = dssConfig.blockLocalPool,
          checkerFallback = true,
          solverFactory = dssSolverFactory,
          trackSummaries = bidirectional,
          finishing = block.id in finishing,
          generalizationGas = if (probeGeneralizers.isEmpty()) 0 else dssConfig.generalizationGas,
          generalizers = probeGeneralizers,
          generalizerCombination = dssConfig.generalizerCombination,
          semanticUnrollings = dssConfig.semanticUnrollings,
          fallbackSolverFactory = queryFallbackFactory,
          quantifiedPredicates = dssConfig.quantifiedPredicates,
          cutOnTimeout = dssConfig.cutOnTimeout,
          hasCut = {
            if (cutInPlace) cutBlock(block, cutDecomposition) != null
            else
              cutTargetOf(block.id, forward)?.let { target ->
                cutBlock(cutGraph.blocks.single { it.id == target }, cutDecomposition) != null
              } == true
          },
        )
        .also { behaviors[block.id] = it }
    }
    val networks =
      listOfNotNull(
        forward?.let { DssNetwork(it, behaviorsOf(xcfa, procedure, it.finishingBlocks(), it)) },
        backward?.let {
          DssNetwork(it, behaviorsOf(reversal!!.xcfa, reversal.procedure, it.finishingBlocks(), it))
        },
      )
    val backwardIds = backward?.blocks?.mapTo(hashSetOf()) { it.id }.orEmpty()
    val codecOf = { id: String -> if (id in backwardIds) backwardCodec else forwardCodec }

    if (dssConfig.workerPort != 0) {
      val blocks =
        networks
          .flatMap { network -> network.blockGraph.blocks.map { it.id to (it to network) } }
          .toMap()
      serveDssBlocks(
        dssConfig.workerPort,
        dssConfig.workerIndex,
        fingerprint(networks.map { it.blockGraph }),
        dssConfig.workerBlocks.associateWith { id ->
          blocks.getValue(id).let { (block, network) -> network.behaviorFor(block) }
        },
        codecOf,
      )
      kotlin.system.exitProcess(0)
    }

    val coordinator: DssCoordinatorFactory? =
      if (!bidirectional) {
        if (!dssConfig.conjectureInvariants) null
        else
          { connection ->
            DssConjectureActor(
                connection,
                networks.single().blockGraph,
                dssSolverFactory,
                dssConfig.conjectureGas,
                generalizers = dssConfig.conjectureGeneralizers,
                combination = dssConfig.generalizerCombination,
                fallbackSolverFactory = queryFallbackFactory,
              )
              .also { conjectures = it }
          }
      } else
        { connection ->
          DssMeetingActor(
              connection,
              procedure,
              DssMeetingSide(
                forward!!,
                procedure.locs.associateWith { it },
                if (uncertifiedFinisher) forward.finishingBlocks() else emptySet(),
              ),
              DssMeetingSide(
                backward!!,
                reversal!!.originalOf,
                if (uncertifiedFinisher) backward.finishingBlocks() else emptySet(),
              ),
              dssSolverFactory,
              sharedVars = procedure.vars + xcfa.globalVars.map { it.wrappedVar },
              shareInvariants = dssConfig.shareInvariants,
              fallbackSolverFactory = queryFallbackFactory,
            )
            .also { meeting = it }
        }

    try {
      finished =
        when (dssConfig.executor) {
          DssExecutor.CONCURRENT ->
            runDssNetworks(networks, coordinator, maxParallelBlocks = dssConfig.maxParallelBlocks)
          DssExecutor.SEQUENTIAL ->
            runDssNetworksSequentially(
              networks,
              coordinator,
              cutter =
                DssBlockCutter { graph, id ->
                    graph.cut(id, cutDecomposition)?.also {
                      logger.write(
                        Logger.Level.INFO,
                        "DSS: every checker ran out of its budget on block %s, replacing it by its " +
                          "pieces: %s\n",
                        id,
                        it.getStatistics(),
                      )
                    }
                  }
                  .takeIf { cutInPlace },
            )
          DssExecutor.PROCESS ->
            runDssNetworksInProcesses(
              networks.map { it.blockGraph },
              getDssWorkerLauncher(config, dssConfig.copy(workerCuts = cuts.toList())),
              codecOf,
              coordinator,
              witnesses = processWitnesses,
            )
        }
    } catch (e: RuntimeException) {
      val causes = generateSequence<Throwable>(e) { it.cause }
      val request = causes.filterIsInstance<DssBlockCutRequest>().firstOrNull()
      if (request == null) {
        val undecided =
          causes.firstOrNull {
            it is DssUndecidedQueryException || it is DssUnprovenTerminationException
          } ?: throw e
        logger.write(Logger.Level.RESULT, "%s\n", undecided.message)
        return@SafetyChecker SafetyResult.unknown()
      }
      val target =
        checkNotNull(cutTargetOf(request.blockId, forward)) {
          "DSS block ${request.blockId} asked to be cut, but no block reverses it"
        }
      cutBlockAt(target)
      cuts += target
      logger.write(
        Logger.Level.INFO,
        "DSS: every checker ran out of its budget on block %s, starting over with it cut%s: %s\n",
        request.blockId,
        if (target == request.blockId) "" else " (as block $target)",
        graphStatistics(),
      )
    } finally {
      // Block checkers register counterexample monitors globally; later CEGAR runs would see them
      MonitorCheckpoint.reset()
      logBlockStatistics(behaviors.values, logger)
      conjectures?.let {
        logger.write(
          Logger.Level.INFO,
          "DSS conjectures: proposed=%d retracted=%d\n",
          it.proposed,
          it.retracted,
        )
      }
    }
  }
  val dssRun = checkNotNull(finished)
  if (instrumented) forwardGraph = runForwardGraph
  // Blocks cut in place: the graph the run ended with is the one the witnesses are about
  dssRun.blockGraphs.singleOrNull()?.let { graph ->
    if (forwardGraph != null) forwardGraph = graph else backwardGraph = graph
  }

  val witnesses =
    if (dssConfig.executor == DssExecutor.PROCESS) processWitnesses
    else
      behaviors.entries
        .mapNotNull { (id, behavior) ->
          runCatching { behavior.witness() }.getOrNull()?.let { id to it }
        }
        .toMap()
  meeting?.failure?.let {
    logger.write(Logger.Level.INFO, "DSS: the two directions stopped meeting: %s\n", it)
  }
  when (dssRun.result) {
    DssResult.SAFE ->
      SafetyResult.safe(
        when (dssRun.network) {
          forwardIndex -> combineInvariants(procedure, forwardGraph!!, witnesses)
          backwardIndex -> backwardInvariants(reversal!!, backwardGraph!!, witnesses)
          // A cut of disjoint summaries: neither network's invariants are known to hold
          else -> DssInvariants(procedure.locs.associateWith { null })
        }
      )
    DssResult.UNSAFE -> {
      // Blocks report no run that does not terminate, so this rests on an error location
      if (termination) return@SafetyChecker SafetyResult.unknown()
      val initial =
        ImmutableValuation.from(
          xcfa.globalVars
            .mapNotNull { global -> global.initValue?.let { global.wrappedVar to it } }
            .toMap()
        )
      // Without a program path the UNSAFE rests on block conditions alone, so it is not reported
      val path =
        stitchViolationPath(dssSolverFactory, logger) { solver ->
          when (dssRun.network) {
            forwardIndex -> stitchViolationPath(forwardGraph!!, witnesses, initial, solver)
            // The reversed program starts at the error, in any state
            backwardIndex ->
              stitchViolationPath(backwardGraph!!, witnesses, ImmutableValuation.empty(), solver)
                ?.let(reversal!!::originalPath)
            else ->
              meeting?.meet?.let { meet ->
                meetPath(meet, forwardGraph!!, backwardGraph!!, reversal!!, witnesses, solver)
              }
          }
        } ?: return@SafetyChecker SafetyResult.unknown()
      val trace = violationTrace(xcfa, procedure.initLoc, path, initial)
      SafetyResult.unsafe(trace, EmptyProof.getInstance())
    }
  }
}

private fun decompositionOf(
  decomposition: DssDecomposition,
  dssConfig: DssConfig,
): DssBlockDecomposition {
  fun minCut(loopHandling: CutLoopHandling) =
    MinCutDecomposition(
      blockCount = dssConfig.cutBlockCount,
      loopHandling = loopHandling,
      minShare = dssConfig.cutMinShare,
      sizeMeasure = dssConfig.cutSize,
      minBlockSize = dssConfig.cutMinBlockSize,
      internalErrorEdges = dssConfig.internalErrorEdges,
    )
  val linear = LinearBlockDecomposition(internalErrorEdges = dssConfig.internalErrorEdges)
  val count = dssConfig.mergeBlockCount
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
      if (dssConfig.cutPorts) SpinePortDecomposition(dssConfig.cutBlockCount)
      else minCut(CutLoopHandling.FORBID)
    DssDecomposition.NONE -> SingleBlockDecomposition
  }
}

/** What cuts a block: the decomposition of the run, which for `NONE` cuts nothing, so another. */
/** For `--dss-block-graph-file`: blocks with their ends, successors and edges, by location name. */
private fun BlockGraph.toJson(): String {
  fun str(s: String) = "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\""
  return blocks
    .sortedBy { it.id }
    .joinToString(",", "[", "]") { block ->
      val edges =
        block.edges.joinToString(",", "[", "]") {
          "[${str(it.source.name)},${str(it.target.name)}]"
        }
      "{\"id\":${str(block.id)},\"initial\":${str(block.initialLocation.name)}," +
        "\"final\":${str(block.finalLocation.name)}," +
        "\"successors\":${block.successorIds.sorted().joinToString(",", "[", "]") { str(it) }}," +
        "\"edges\":$edges}"
    }
}

private fun cutStrategyOf(dssConfig: DssConfig): DssDecomposition =
  dssConfig.cutStrategy
    ?: dssConfig.decomposition.takeUnless { it == DssDecomposition.NONE }
    ?: DssDecomposition.MIN_CUT_ABSORB_SELF_LOOPS

private fun cutToRestart(
  blockGraph: BlockGraph,
  id: String,
  decomposition: DssBlockDecomposition,
): BlockGraph =
  checkNotNull(blockGraph.cut(id, decomposition)) {
    "DSS block $id was to be cut, but it has no cut"
  }

/**
 * The block that `--dss-cut-on-timeout` cuts for block [id], or null if none: a backward block of
 * `BIDIRECTIONAL` keeps the id of the forward block it reverses, with a suffix if that was split.
 */
private fun cutTargetOf(id: String, forward: BlockGraph?): String? {
  if (forward == null || forward.blocks.any { it.id == id }) return id
  val reversed = id.removePrefix(BACKWARD_BLOCK_PREFIX)
  return forward.blocks
    .map { it.id }
    .filter { reversed == it || reversed.startsWith("$it.") }
    .maxByOrNull { it.length }
}

/** Block ids of the backward network, apart from the forward network's. */
private const val BACKWARD_BLOCK_PREFIX = "R."

/** The block counters summed over every in-process block; worker processes keep their own. */
private fun logBlockStatistics(behaviors: Collection<DssBlockBehavior>, logger: Logger) {
  if (behaviors.isEmpty()) return
  val totals = LinkedHashMap<String, Long>()
  for (behavior in behaviors) {
    for ((name, value) in behavior.statistics()) {
      val number = value.toLongOrNull() ?: continue
      totals.merge(name, number) { a, b -> if (name == "vcMaxAtoms") maxOf(a, b) else a + b }
    }
  }
  if (totals.isEmpty()) return
  logger.write(
    Logger.Level.INFO,
    "DSS block statistics: %s\n",
    totals.entries.joinToString(" ") { "${it.key}=${it.value}" },
  )
}

/** The path to the meeting state from the backward network, then on to the error. */
private fun meetPath(
  meet: DssMeet,
  forwardGraph: BlockGraph,
  backwardGraph: BlockGraph,
  reversal: ProgramReversal,
  witnesses: Map<String, DssBlockWitness>,
  solver: Solver,
): List<XcfaEdge>? {
  fun stitch(graph: BlockGraph, blockId: String, condition: Expr<BoolType>) =
    stitchViolationPath(
      graph,
      witnesses,
      meet.state,
      solver,
      start = graph.blocks.single { it.id == blockId },
      conditions = listOf(condition),
    )
  val toError = stitch(forwardGraph, meet.forwardBlock, meet.forwardCondition) ?: return null
  val fromEntry = stitch(backwardGraph, meet.backwardBlock, meet.backwardCondition) ?: return null
  return reversal.originalPath(fromEntry) + toError
}

private const val STITCH_TRACE_LINES = 8

private fun stitchViolationPath(
  solverFactory: SolverFactory,
  logger: Logger,
  stitch: (Solver) -> List<XcfaEdge>?,
): List<XcfaEdge>? =
  try {
    withSolverConstructionLock { solverFactory.createSolver() }
      .use(stitch)
      .also {
        if (it == null) logger.write(Logger.Level.RESULT, "DSS: no violation path to stitch\n")
      }
  } catch (e: Exception) {
    logger.write(
      Logger.Level.RESULT,
      "DSS: stitching the violation path failed: %s\n",
      e.stackTraceToString().lines().take(STITCH_TRACE_LINES).joinToString("\n"),
    )
    null
  }

/**
 * Starts DSS worker processes as this JVM with this run's config (`-c`, as `InProcessChecker`), so
 * they decompose the same way.
 */
private fun getDssWorkerLauncher(
  config: XcfaConfig<*, *>,
  dssConfig: DssConfig,
): DssWorkerLauncher {
  @Suppress("UNCHECKED_CAST") val dssRun = config as XcfaConfig<SpecFrontendConfig, DssConfig>
  val java =
    ProcessHandle.current()
      .info()
      .command()
      .orElse(Paths.get(System.getProperty("java.home"), "bin", "java").toString())
  val jvmArgs =
    ManagementFactory.getRuntimeMXBean().inputArguments.filterNot {
      it.startsWith("-agentlib:jdwp")
    }
  return DssWorkerLauncher { index, blockIds, port ->
    val workerConfig =
      dssRun.copy(
        inputConfig = dssRun.inputConfig.copy(xcfaWCtx = null),
        outputConfig =
          dssRun.outputConfig.copy(
            enabled = OutputLevel.NONE,
            witnessConfig = dssRun.outputConfig.witnessConfig.copy(enabled = WitnessLevel.NONE),
          ),
        backendConfig =
          dssRun.backendConfig.copy(
            inProcess = false,
            timeoutMs = 0,
            specConfig =
              dssConfig.copy(workerPort = port, workerIndex = index, workerBlocks = blockIds),
          ),
      )
    val configFile =
      Files.createTempFile("dss-worker-$index-", ".json").toFile().apply {
        deleteOnExit()
        writeText(workerConfig.toJson())
      }
    val command =
      listOf(java) +
        jvmArgs +
        listOf("-cp", System.getProperty("java.class.path"), XcfaCli::class.java.name) +
        listOf("-c", configFile.absolutePath)
    ProcessBuilder(command)
      .redirectOutput(ProcessBuilder.Redirect.DISCARD)
      .redirectError(ProcessBuilder.Redirect.INHERIT)
      .start()
  }
}

/** The `--backend`s that check error-location reachability of a single procedure. */
private val DSS_CHECKER_BACKENDS =
  setOf(Backend.CEGAR, Backend.BMC, Backend.KIND, Backend.IMC, Backend.KINDIMC, Backend.BOUNDED)

/** The default [XcfaConfig] of [backend], as `--backend` [backend] would build it. */
private fun getDefaultConfig(backend: Backend): XcfaConfig<*, *> {
  val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
  config.backendConfig.backend = backend
  config.backendConfig.createSpecConfig()
  return config
}

/**
 * Runs an EXPL CEGAR checker on DSS's predicate precisions: it tracks their variables, and reports
 * its final precision as one `v = v` atom per tracked variable.
 */
fun adaptExplChecker(inner: XcfaChecker): XcfaChecker =
  object : XcfaChecker {
    // The no-argument check lets the checker use its own initial precision; check(null) does not
    override fun check() = reportTrackedVars(inner.check())

    override fun check(input: XcfaPrec<*>?) =
      reportTrackedVars(
        inner.check(
          input?.let {
            XcfaPrec(PtrPrec(ExplPrec.of(ExprUtils.getVars(it.collectPreds())), emptySet()))
          }
        )
      )
  }

private fun reportTrackedVars(
  result: SafetyResult<LocationInvariants, Trace<XcfaState<PtrState<*>>, XcfaAction>>
): SafetyResult<LocationInvariants, Trace<XcfaState<PtrState<*>>, XcfaAction>> {
  val tracked =
    ((result.prec.orElse(null) as? XcfaPrec<*>)?.p as? PtrPrec<*>)?.innerPrec as? ExplPrec
      ?: return result
  val prec = getPredPrec(tracked.vars.map { Eq(it.ref, it.ref) }.toSet())
  val stats = result.stats.orElse(null)
  return when {
    result.isSafe -> SafetyResult.safe(result.proof, stats, prec)
    result.isUnsafe -> SafetyResult.unsafe(result.asUnsafe().cex, result.proof, stats, prec)
    else -> result
  }
}

/** Discards the initial precision; the unchecked cast is safe, as the trace is only read. */
@Suppress("UNCHECKED_CAST")
private fun adaptBoundedChecker(
  inner:
    SafetyChecker<LocationInvariants, Trace<XcfaState<PtrState<ExplState>>, XcfaAction>, UnitPrec>
): XcfaChecker = SafetyChecker { _ ->
  inner.check() as SafetyResult<LocationInvariants, Trace<XcfaState<PtrState<*>>, XcfaAction>>
}

/** Demotes block analysis output, so their `SafetyResult` lines aren't taken as the verdict. */
private class BlockAnalysisLogger(private val delegate: Logger) : Logger {
  override fun write(level: Logger.Level, pattern: String, vararg objects: Any?): Logger {
    val demoted =
      when {
        level == Logger.Level.DISABLE -> level
        level <= Logger.Level.SUBSTEP -> Logger.Level.DETAIL
        else -> Logger.Level.VERBOSE
      }
    delegate.write(demoted, pattern, *objects)
    return this
  }
}
