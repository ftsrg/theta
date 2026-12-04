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
import hu.bme.mit.theta.analysis.algorithm.EmptyProof
import hu.bme.mit.theta.analysis.algorithm.Proof
import hu.bme.mit.theta.analysis.algorithm.SafetyChecker
import hu.bme.mit.theta.analysis.algorithm.SafetyResult
import hu.bme.mit.theta.analysis.runtimemonitor.MonitorCheckpoint
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.core.model.ImmutableValuation
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.graphsolver.patterns.constraints.MCM
import hu.bme.mit.theta.solver.Solver
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.SolverManager
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.analysis.XcfaPrec
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssBlockBehavior
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssBlockCutter
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssBlockStatistics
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
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssBlockCutRequest
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifiedPredicates
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUndecidedQueryException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUnprovenTerminationException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.ProgramReversal
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.finishingBlocks
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.reverseProgram
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withSolverConstructionLock
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.BlockGraph
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.InstrumentedProgram
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.cut
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.getStatistics
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.instrumentBlocks
import hu.bme.mit.theta.xcfa.analysis.isInlined
import hu.bme.mit.theta.xcfa.cli.XcfaCli
import hu.bme.mit.theta.xcfa.cli.params.DssConfig
import hu.bme.mit.theta.xcfa.cli.params.DssDirection
import hu.bme.mit.theta.xcfa.cli.params.DssExecutor
import hu.bme.mit.theta.xcfa.cli.params.OutputLevel
import hu.bme.mit.theta.xcfa.cli.params.SpecFrontendConfig
import hu.bme.mit.theta.xcfa.cli.params.WitnessLevel
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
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
import kotlin.system.exitProcess

/**
 * [xcfa] with its dereferences turned into the memory arrays of [DereferenceToArrayPass], once for
 * the whole program and before the decomposition. The arrays are then ordinary global variables,
 * shared by every block: the root block's init edge havocs (or zeroes) them, and every other block
 * reads them through its precondition. Left to the block checkers, every block would get arrays of
 * its own, havoced at its entry, so its violation condition would hold for some memory rather than
 * for the program's. Workers come through [getDssChecker] too, so their arrays have the same names.
 */
internal fun withSharedMemory(xcfa: XCFA): XCFA {
  val converted = xcfa.optimizeFurther(ProcedurePassManager(listOf(DereferenceToArrayPass())))
  check(converted.procedures.none { p -> p.edges.any { it.label.dereferences.isNotEmpty() } }) {
    "DSS: dereferences left after DereferenceToArrayPass"
  }
  return converted
}

/**
 * `--backend DSS`: distributed summary synthesis (`xcfa-analysis's dss/README.md`). A worker
 * process of `--dss-executor PROCESS` runs this too, with the same config: it builds the same block
 * graphs, serves its blocks, and exits.
 */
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
  val xcfa = if (instrumented) inputXcfa else withSharedMemory(inputXcfa)
  if (instrumented) property.transformSpecification(ErrorDetection.ERROR_LOCATION)
  val dssConfig =
    (config.backendConfig.specConfig as DssConfig).forArithmetic(parseContext.arithmeticTraits)
  logger.write(
    Logger.Level.INFO,
    "DSS solver: %s, fallback: %s" + System.lineSeparator(),
    dssConfig.solver,
    dssConfig.fallbackSolver,
  )
  dssConfig.validateFor(property, instrumented)
  val procedure = singleProcedureOf(xcfa)
  val direction = dssConfig.direction
  val graphs =
    DssBlockGraphs(
      procedure,
      dssConfig.decompositionOf(dssConfig.decomposition),
      dssConfig.cutDecomposition(),
      reversal = if (direction == DssDirection.FORWARD) null else reverseProgram(xcfa),
      withForward = direction != DssDirection.BACKWARD,
    )
  dssConfig.workerCuts.forEach(graphs::cut)
  // Each block then runs to its exit, so the program terminates if every block does
  require(!termination || graphs.forward!!.isAcyclic()) {
    "DSS checks termination on a block graph without cycles, but --dss-decomposition " +
      "${dssConfig.decomposition} leaves a loop across blocks: use one that keeps every loop " +
      "inside a block, e.g. NONE"
  }
  logger.write(Logger.Level.INFO, "DSS block graph statistics: %s\n", graphs.statistics())
  logger.write(Logger.Level.INFO, "DSS block sizes (locations/labels): %s\n", graphs.blockSizes())
  dssConfig.blockGraphFile?.let { Files.writeString(Paths.get(it), graphs.toJson()) }
  dssConfig.validate()

  val roster = dssCheckerRoster(dssConfig, mcm, parseContext, logger, termination)
  val program =
    DssProgram(
      xcfa,
      procedure,
      instrumentation =
        if (!instrumented) null
        else {
          { dssBlockPasses(property, parseContext, xcfa, logger) }
        },
    )
  val driver = DssDriver(program, graphs, config, dssConfig, roster, termination, logger)
  if (dssConfig.workerPort != 0) {
    driver.serveAsWorker()
    exitProcess(0)
  }
  driver.verify()
}

/**
 * The program of a DSS run; with [instrumentation], the program of the forward blocks is rebuilt
 * from them, with the passes it gives run on each ([instrumentBlocks]), for every attempt.
 */
private class DssProgram(
  val xcfa: XCFA,
  val procedure: XcfaProcedure,
  private val instrumentation: (() -> ProcedurePassManager)?,
) {
  /** The program and forward graph of an attempt on the block graph [forward]. */
  fun forAttempt(forward: BlockGraph?, logger: Logger): InstrumentedProgram? {
    if (forward == null || instrumentation == null) return null
    return instrumentBlocks(xcfa, procedure, forward, instrumentation()).also {
      logger.write(
        Logger.Level.INFO,
        "DSS instrumented block sizes (locations/labels): %s\n",
        blockSizesOf(it.graph),
      )
    }
  }
}

private fun singleProcedureOf(xcfa: XCFA): XcfaProcedure =
  (if (xcfa.isInlined) xcfa.initProcedures.singleOrNull()?.first
  else xcfa.procedures.singleOrNull())
    ?: error(
      "DSS only supports single-procedure programs so far (found ${xcfa.procedures.size} " +
        "procedures) - see xcfa-analysis's dss/README.md's Known Limitations."
    )

/**
 * Runs DSS on [graphs] until it has a verdict. A block that asks to be cut ends the attempt: the
 * other blocks' summaries were computed for the old graphs, so the run starts over on the cut ones
 * (unless the sequential executor replaced the block in place).
 */
private class DssDriver(
  private val program: DssProgram,
  private val graphs: DssBlockGraphs,
  private val config: XcfaConfig<*, *>,
  private val dssConfig: DssConfig,
  private val checkerRoster: DssCheckerRoster,
  private val termination: Boolean,
  private val logger: Logger,
) {

  private sealed interface Attempt {
    data class Finished(val run: DssRun) : Attempt

    /** A block was cut: start over. */
    data object Restarted : Attempt

    /** A solver query DSS needed, or a block's termination, could not be decided. */
    data object Undecided : Attempt
  }

  private val dssSolverFactory: SolverFactory =
    SolverManager.resolveSolverFactory(dssConfig.effectiveSolver)
  private val queryFallbackFactory: SolverFactory? =
    if (dssConfig.quantifiedPredicates != DssQuantifiedPredicates.FALLBACK) null
    else SolverManager.resolveSolverFactory(dssConfig.fallbackSolver!!)
  private val bidirectional = dssConfig.direction == DssDirection.BIDIRECTIONAL
  private val blockOptions = dssConfig.blockOptions(trackSummaries = bidirectional)
  private val cutDecomposition = dssConfig.cutDecomposition()
  private val backwardCodec by lazy { DssExprCodec(graphs.reversal!!.xcfa) }

  /** The forward program and graph of the current attempt; instrumented ones replace the plain. */
  private var xcfa = program.xcfa
  private var procedure = program.procedure
  private var forward: BlockGraph? = null
  private var forwardCodec = lazy { DssExprCodec(xcfa) }

  /** The in-process behaviors of the current attempt, by block id. */
  private val behaviors = ConcurrentHashMap<String, DssBlockBehavior>()
  private val processWitnesses = ConcurrentHashMap<String, DssBlockWitness>()
  private var meeting: DssMeetingActor? = null
  private var conjectures: DssConjectureActor? = null

  fun verify(): SafetyResult<Proof, Cex> {
    while (true) {
      when (val attempt = attempt()) {
        is Attempt.Finished -> return verdictOf(attempt.run)
        Attempt.Undecided -> return SafetyResult.unknown()
        Attempt.Restarted -> continue
      }
    }
  }

  /** Worker side of `--dss-executor PROCESS`: serves `--dss-worker-blocks` until told to stop. */
  fun serveAsWorker() {
    startAttempt()
    val networks = networks()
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
      ::codecOf,
    )
  }

  private fun startAttempt() {
    behaviors.clear()
    processWitnesses.clear()
    meeting = null
    conjectures = null
    val instrumented = program.forAttempt(graphs.forward, logger)
    xcfa = instrumented?.xcfa ?: program.xcfa
    procedure = instrumented?.procedure ?: program.procedure
    forward = instrumented?.graph ?: graphs.forward
    val runXcfa = xcfa
    forwardCodec = lazy { DssExprCodec(runXcfa) }
  }

  private fun attempt(): Attempt {
    startAttempt()
    val networks = networks()
    try {
      return Attempt.Finished(execute(networks, coordinator(networks)))
    } catch (e: RuntimeException) {
      val causes = generateSequence<Throwable>(e) { it.cause }
      val request = causes.filterIsInstance<DssBlockCutRequest>().firstOrNull()
      if (request != null) {
        restartWithCut(request)
        return Attempt.Restarted
      }
      val undecided =
        causes.firstOrNull {
          it is DssUndecidedQueryException || it is DssUnprovenTerminationException
        } ?: throw e
      logger.write(Logger.Level.RESULT, "%s\n", undecided.message)
      return Attempt.Undecided
    } finally {
      // Block checkers register counterexample monitors globally; later CEGAR runs would see them
      MonitorCheckpoint.reset()
      logBlockStatistics()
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

  private fun networks(): List<DssNetwork> {
    val inPlace = dssConfig.cutsInPlace
    val cutGraph = forward ?: graphs.backward!!
    fun behaviorsOf(program: XCFA, programProcedure: XcfaProcedure, graph: BlockGraph) =
      graph.finishingBlocks().let { finishing ->
        { block: Block ->
          PredicateBlockBehavior(
              program,
              programProcedure,
              block,
              checkerRoster,
              blockOptions,
              solverFactory = dssSolverFactory,
              fallbackSolverFactory = queryFallbackFactory,
              finishing = block.id in finishing,
              loopPredecessorIds = graph.loopPredecessorIds(block),
              hasCut = { graphs.hasCut(block, inPlace, cutGraph) },
            )
            .also { behaviors[block.id] = it }
        }
      }
    val reversal = graphs.reversal
    return listOfNotNull(
      forward?.let { DssNetwork(it, behaviorsOf(xcfa, procedure, it)) },
      graphs.backward?.let { DssNetwork(it, behaviorsOf(reversal!!.xcfa, reversal.procedure, it)) },
    )
  }

  private fun codecOf(id: String): DssExprCodec =
    if (graphs.backward?.blocks?.any { it.id == id } == true) backwardCodec else forwardCodec.value

  /** `DssMeetingActor` for both directions, `DssConjectureActor` for conjectures, else none. */
  private fun coordinator(networks: List<DssNetwork>): DssCoordinatorFactory? =
    when {
      bidirectional -> { connection ->
          val forward = forward!!
          val backward = graphs.backward!!
          val uncertified = dssConfig.uncertifiedFinisher
          DssMeetingActor(
              connection,
              procedure,
              DssMeetingSide(
                forward,
                procedure.locs.associateWith { it },
                if (uncertified) forward.finishingBlocks() else emptySet(),
              ),
              DssMeetingSide(
                backward,
                graphs.reversal!!.originalOf,
                if (uncertified) backward.finishingBlocks() else emptySet(),
              ),
              dssSolverFactory,
              sharedVars = procedure.vars + xcfa.globalVars.map { it.wrappedVar },
              shareInvariants = dssConfig.shareInvariants,
              fallbackSolverFactory = queryFallbackFactory,
            )
            .also { meeting = it }
        }
      dssConfig.conjectureInvariants -> { connection ->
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
      else -> null
    }

  private fun execute(networks: List<DssNetwork>, coordinator: DssCoordinatorFactory?): DssRun =
    when (dssConfig.executor) {
      DssExecutor.CONCURRENT ->
        runDssNetworks(networks, coordinator, maxParallelBlocks = dssConfig.maxParallelBlocks)
      DssExecutor.SEQUENTIAL ->
        runDssNetworksSequentially(
          networks,
          coordinator,
          cutter = inPlaceCutter().takeIf { dssConfig.cutsInPlace },
        )
      DssExecutor.PROCESS ->
        runDssNetworksInProcesses(
          networks.map { it.blockGraph },
          getDssWorkerLauncher(config, dssConfig.copy(workerCuts = graphs.cutIds)),
          ::codecOf,
          coordinator,
          witnesses = processWitnesses,
        )
    }

  private fun inPlaceCutter() = DssBlockCutter { graph, id ->
    graph.cut(id, cutDecomposition)?.also {
      logger.write(
        Logger.Level.INFO,
        "DSS: every checker ran out of its budget on block %s, replacing it by its pieces: %s\n",
        id,
        it.getStatistics(),
      )
    }
  }

  private fun restartWithCut(request: DssBlockCutRequest) {
    val target =
      checkNotNull(graphs.cutTargetOf(request.blockId)) {
        "DSS block ${request.blockId} asked to be cut, but no block reverses it"
      }
    graphs.cut(target)
    logger.write(
      Logger.Level.INFO,
      "DSS: every checker ran out of its budget on block %s, starting over with it cut%s: %s\n",
      request.blockId,
      if (target == request.blockId) "" else " (as block $target)",
      graphs.statistics(),
    )
  }

  /** The block counters summed over every in-process block; worker processes keep their own. */
  private fun logBlockStatistics() {
    val totals = DssBlockStatistics.combine(behaviors.values.map { it.statistics() })
    if (totals.isEmpty()) return
    logger.write(
      Logger.Level.INFO,
      "DSS block statistics: %s\n",
      totals.entries.joinToString(" ") { "${it.key}=${it.value}" },
    )
  }

  private fun verdictOf(run: DssRun): SafetyResult<Proof, Cex> {
    graphs.adopt(run, forward)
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
    return when (run.result) {
      DssResult.SAFE -> SafetyResult.safe(invariantsOf(run, witnesses))
      DssResult.UNSAFE -> {
        // Blocks report no run that does not terminate, so this rests on an error location
        if (termination) return SafetyResult.unknown()
        val initial =
          ImmutableValuation.from(
            xcfa.globalVars
              .mapNotNull { global -> global.initValue?.let { global.wrappedVar to it } }
              .toMap()
          )
        // Without a program path the UNSAFE rests on block conditions alone, so it is not reported
        val path =
          stitchViolationPath(dssSolverFactory, logger) { solver ->
            violationPath(run, witnesses, initial, solver)
          } ?: return SafetyResult.unknown()
        SafetyResult.unsafe(
          violationTrace(xcfa, procedure.initLoc, path, initial),
          EmptyProof.getInstance(),
        )
      }
    }
  }

  private fun invariantsOf(run: DssRun, witnesses: Map<String, DssBlockWitness>): DssInvariants =
    when (run.network) {
      graphs.forwardIndex -> combineInvariants(procedure, graphs.forward!!, witnesses)
      graphs.backwardIndex -> backwardInvariants(graphs.reversal!!, graphs.backward!!, witnesses)
      // A cut of disjoint summaries: neither network's invariants are known to hold
      else -> DssInvariants(procedure.locs.associateWith { null })
    }

  private fun violationPath(
    run: DssRun,
    witnesses: Map<String, DssBlockWitness>,
    initial: ImmutableValuation,
    solver: Solver,
  ): List<XcfaEdge>? =
    when (run.network) {
      graphs.forwardIndex -> stitchViolationPath(graphs.forward!!, witnesses, initial, solver)
      // The reversed program starts at the error, in any state
      graphs.backwardIndex ->
        stitchViolationPath(graphs.backward!!, witnesses, ImmutableValuation.empty(), solver)
          ?.let(graphs.reversal!!::originalPath)
      else ->
        meeting?.meet?.let { meet ->
          meetPath(meet, graphs.forward!!, graphs.backward!!, graphs.reversal!!, witnesses, solver)
        }
    }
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
