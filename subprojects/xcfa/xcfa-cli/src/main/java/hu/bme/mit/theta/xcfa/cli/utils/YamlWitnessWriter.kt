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
package hu.bme.mit.theta.xcfa.cli.utils

import hu.bme.mit.theta.analysis.Trace
import hu.bme.mit.theta.analysis.algorithm.EmptyProof
import hu.bme.mit.theta.analysis.algorithm.Proof
import hu.bme.mit.theta.analysis.algorithm.SafetyResult
import hu.bme.mit.theta.analysis.algorithm.arg.ARG
import hu.bme.mit.theta.analysis.algorithm.arg.ArgNode
import hu.bme.mit.theta.analysis.algorithm.asg.ASGTrace
import hu.bme.mit.theta.analysis.algorithm.asg.HackyAsgTrace
import hu.bme.mit.theta.analysis.expl.ExplState
import hu.bme.mit.theta.analysis.ptr.PtrState
import hu.bme.mit.theta.c2xcfa.CMetaData
import hu.bme.mit.theta.c2xcfa.getCMetaData
import hu.bme.mit.theta.c2xcfa.targetPosition
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.core.decl.Decl
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.model.BasicSubstitution
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.HavocStmt
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Add
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Or
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs
import hu.bme.mit.theta.core.type.bvtype.BvLitExpr
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.utils.BvUtils
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig
import hu.bme.mit.theta.frontend.transformation.model.statements.CCall
import hu.bme.mit.theta.frontend.transformation.model.statements.CIf
import hu.bme.mit.theta.frontend.transformation.model.statements.CStatement
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.analysis.*
import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssInvariants
import hu.bme.mit.theta.xcfa.analysis.oc.XcfaOcDataRaces
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.XcfaTraceConcretizer
import hu.bme.mit.theta.xcfa.cli.witnesstransformation.traceToWitness
import hu.bme.mit.theta.xcfa.model.ChoiceType
import hu.bme.mit.theta.xcfa.model.MetaData
import hu.bme.mit.theta.xcfa.model.SequenceLabel
import hu.bme.mit.theta.xcfa.model.StmtLabel
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.passes.library.CLibraryFunctionsPass.Companion.SYNC_VAR_METADATA_KEY
import hu.bme.mit.theta.xcfa.passes.property.DataRaceToReachabilityPass
import hu.bme.mit.theta.xcfa.passes.structure.StaticCoiPass
import hu.bme.mit.theta.xcfa.toC
import hu.bme.mit.theta.xcfa.toCConstraint
import hu.bme.mit.theta.xcfa.utils.collectVars
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.witnesses.*
import java.io.File
import java.util.*
import java.util.concurrent.Callable
import java.util.concurrent.ExecutionException
import java.util.concurrent.Executors
import java.util.concurrent.TimeUnit
import kotlinx.serialization.encodeToString

/**
 * The concretizer checks the whole trace again, with another solver than the analysis. That check
 * can take longer than the analysis itself, and then the target-only witness is written instead.
 * The bound is short: a portfolio step that prints its result late gets only 10% more time.
 */
private const val CONCRETIZATION_TIMEOUT_SECONDS = 10L

/** [block] in a daemon thread: a native solver call cannot be interrupted, only left behind. */
private fun <T> withTimeout(seconds: Long, block: () -> T): T {
  val executor = Executors.newSingleThreadExecutor { Thread(it).apply { isDaemon = true } }
  try {
    return executor.submit(Callable(block)).get(seconds, TimeUnit.SECONDS)
  } catch (e: ExecutionException) {
    throw e.cause as? Exception ?: e
  } finally {
    executor.shutdownNow()
  }
}

class YamlWitnessWriter : XcfaWitnessWriter {

  override val extension: String = "yml"

  override fun writeWitness(
    safetyResult: SafetyResult<*, *>,
    inputFile: File,
    property: XcfaProperty,
    cexSolverFactory: SolverFactory,
    parseContext: ParseContext,
    witnessfile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
    logger: Logger,
  ) {
    // violation witnesses of multi-threaded programs use the concurrency extension
    // (thread_id, multi-follow segments) introduced in witness format 2.2
    val formatVersion = if (safetyResult.isUnsafe && parseContext.multiThreading) "2.2" else "2.1"
    val metadata = getMetadata(inputFile, ltlSpecification, architecture, formatVersion)

    if (safetyResult.isUnsafe) {
      try {
        val trace =
          safetyResult.asUnsafe().cex.let {
            when (it) {
              is HackyAsgTrace<*> -> {
                val actions = it.trace.actions
                val explStates = it.trace.states
                val states =
                  it.originalStates.mapIndexed { i, state ->
                    state as XcfaState<PtrState<*>>
                    state.withState(PtrState(explStates[i]))
                  }

                Trace.of(states, actions)
              }

              is ASGTrace<*, *> -> it.toTrace()
              else -> it
            }
          }
        if (trace is Trace<*, *>) {
          @Suppress("NAME_SHADOWING")
          val trace =
            (trace as Trace<XcfaState<PtrState<*>>, XcfaAction>).let {
              if (property.inputProperty == ErrorDetection.DATA_RACE) withoutHeldAccess(it) else it
            }
          val lasso =
            if (property.inputProperty == ErrorDetection.TERMINATION)
              XcfaTraceConcretizer().concretizeLasso(trace, cexSolverFactory, parseContext)
            else null
          // A rejected termination witness has a path to a violated invariant, often no lasso
          if (lasso == null && property.isTerminationWitnessValidation) {
            logger.benchmark("No lasso found, writing no violation witness")
            return
          }
          val concrTrace: Trace<XcfaState<ExplState>, XcfaAction> =
            lasso?.trace
              ?: withTimeout(CONCRETIZATION_TIMEOUT_SECONDS) {
                XcfaTraceConcretizer()
                  .concretize(trace, cexSolverFactory, parseContext, property, logger)
              }

          val witness =
            violationWitnessFromConcreteTrace(
              concrTrace,
              metadata,
              inputFile,
              property,
              parseContext,
              witnessfile,
              lasso?.cycleStart,
              XcfaOcDataRaces.of(safetyResult.asUnsafe().cex),
            )

          if (witness.content.isEmpty()) {
            logger.benchmark("Encountered empty witness, trying best-effort witness now.")
            val bestEffortWitness =
              generateBestEffortWitness(
                safetyResult,
                property,
                inputFile,
                parseContext,
                witnessfile,
                ltlSpecification,
                architecture,
                logger,
              )
            witnessfile.writeText(bestEffortWitness)
          } else {
            witnessfile.writeText(WitnessYamlConfig.encodeToString(listOf(witness)))
          }
        } else if (property.inputProperty == ErrorDetection.DATA_RACE) {
          ocRaceWitness(safetyResult, inputFile, parseContext, ltlSpecification, architecture)
            ?.let {
              logger.benchmark("No trace to concretize, writing the racing pair only")
              witnessfile.writeText(it)
            }
        }
      } catch (e: Exception) {
        if (property.isTerminationWitnessValidation) {
          logger.benchmark("Could not emit witness, writing no violation witness")
          logger.info(e.message)
          return
        }
        logger.benchmark(
          "Could not emit witness, writing reachability witness with target only if possible"
        )
        logger.info("%s", e.message)
        val bestEffortWitness =
          generateBestEffortWitness(
            safetyResult,
            property,
            inputFile,
            parseContext,
            witnessfile,
            ltlSpecification,
            architecture,
            logger,
          )
        witnessfile.writeText(bestEffortWitness)
      }
    } else if (safetyResult.isSafe) {
      try {
        val witness =
          YamlWitness(
            entryType = EntryType.INVARIANTS,
            metadata = metadata,
            content = safetyResult.asSafe().proof.toContent(inputFile, parseContext, property),
          )

        witnessfile.writeText(WitnessYamlConfig.encodeToString(listOf(witness)))
      } catch (e: Exception) {
        logger.info("Could not emit witness, outputting empty witness")
      }
    }
  }

  private fun generateBestEffortWitness(
    safetyResult: SafetyResult<*, *>,
    property: XcfaProperty,
    inputFile: File,
    parseContext: ParseContext,
    witnessfile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
    logger: Logger,
  ): String {
    if (property.inputProperty == ErrorDetection.DATA_RACE) {
      ocRaceWitness(safetyResult, inputFile, parseContext, ltlSpecification, architecture)?.let {
        return it
      }
    }

    val trace =
      safetyResult.asUnsafe().cex.let {
        when (it) {
          is HackyAsgTrace<*> -> {
            val actions = it.trace.actions
            val explStates = it.trace.states
            val states =
              it.originalStates.mapIndexed { i, state ->
                state as XcfaState<PtrState<*>>
                state.withState(PtrState(explStates[i]))
              }

            Trace.of(states, actions)
          }

          is ASGTrace<*, *> -> it.toTrace()
          else -> it as Trace<*, XcfaAction>
        }
      }

    // A no-data-race witness must end with a multi-follow segment of exactly two target waypoints
    // (the conflicting accesses); an empty witness is rejected by the linter. When the trace cannot
    // be concretized (e.g. an OC counterexample whose sequential replay is infeasible), reconstruct
    // the racing pair directly from the raw trace's flags so the witness is still conformant.
    if (property.inputProperty == ErrorDetection.DATA_RACE) {
      @Suppress("UNCHECKED_CAST") val rawTrace = trace as Trace<XcfaState<*>, XcfaAction>
      val threadIds = ThreadIdEmission(rawTrace, parseContext, targetOnly = true)
      reconstructDataRaceFromFlags(rawTrace, inputFile, threadIds)?.let { targetWaypoints ->
        val dataRaceMetadata =
          getMetadata(
            inputFile,
            ltlSpecification,
            architecture,
            formatVersion =
              if (!parseContext.multiThreading) "2.1"
              else targetOnlyFormatVersion(targetWaypoints.map { it.waypoint.threadId }),
          )
        return WitnessYamlConfig.encodeToString(
          listOf(
            YamlWitness(
              entryType = EntryType.VIOLATION,
              metadata = dataRaceMetadata,
              content = listOf(ContentItem(targetWaypoints)),
            )
          )
        )
      }
    }

    val lastLabel =
      (trace as Trace<*, XcfaAction>)
        .actions
        .flatMap { it.label.getFlatLabels() }
        .findLast { it.metadata.isSubstantial() }
    val metadata = lastLabel?.getCMetaData()
    @Suppress("UNCHECKED_CAST")
    val target =
      runCatching { violationTarget(trace as Trace<XcfaState<*>, XcfaAction>, inputFile) }
        .onFailure { logger.info("Could not locate the violation target: ${it.message}") }
        .getOrNull()
    // an undeterminable target thread gets `any`: an absent thread_id would mean the main thread
    @Suppress("UNCHECKED_CAST")
    val targetThreadId =
      if (!parseContext.multiThreading) null
      else
        runCatching {
            val t = trace as Trace<XcfaState<*>, XcfaAction>
            violatingPid(t)?.let { ThreadIdEmission(t, parseContext, targetOnly = true).ofPid(it) }
          }
          .getOrNull() ?: WaypointContent.ANY_THREAD_ID

    return if (property.inputProperty == ErrorDetection.ERROR_LOCATION) {
      val call = metadata?.astNodes?.find { it -> it is CCall && it.functionId == "reach_error" }
      val callLocation =
        call?.let { Location(inputFile.name, it.lineNumberStart, it.colNumberStart + 1) }
      (callLocation ?: target)?.let { loc ->
        generateTrivialViolationWitness(
          safetyResult = safetyResult,
          inputFile = inputFile,
          property = property,
          parseContext = parseContext,
          witnessfile = witnessfile,
          ltlSpecification = ltlSpecification,
          architecture = architecture,
          targetLocation = loc,
          threadId = targetThreadId,
        )
      } ?: generateEmptyViolationWitness(inputFile, ltlSpecification, architecture)
    } else if (
      listOf(ErrorDetection.OVERFLOW, ErrorDetection.MEMCLEANUP, ErrorDetection.MEMSAFETY)
        .contains(property.inputProperty)
    ) {
      target?.let {
        generateTrivialViolationWitness(
          safetyResult = safetyResult,
          inputFile = inputFile,
          property = property,
          parseContext = parseContext,
          witnessfile = witnessfile,
          ltlSpecification = ltlSpecification,
          architecture = architecture,
          targetLocation = it,
          threadId = targetThreadId,
        )
      } ?: generateEmptyViolationWitness(inputFile, ltlSpecification, architecture)
    } else generateEmptyViolationWitness(inputFile, ltlSpecification, architecture)
  }

  override fun writeTrivialCorrectnessWitness(
    safetyResult: SafetyResult<*, *>,
    inputFile: File,
    property: XcfaProperty,
    parseContext: ParseContext,
    witnessfile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
  ) {
    val metadata = getMetadata(inputFile, ltlSpecification, architecture)
    val witness =
      YamlWitness(
        entryType = EntryType.INVARIANTS,
        metadata = metadata,
        content = EmptyProof.getInstance().toContent(inputFile, parseContext),
      )
    witnessfile.writeText(WitnessYamlConfig.encodeToString(listOf(witness)))
  }

  /**
   * The racing pair the OC checker read off its model, without the trace leading to it. Only the
   * main thread is known; the other accesses get `any`.
   */
  private fun ocRaceWitness(
    safetyResult: SafetyResult<*, *>,
    inputFile: File,
    parseContext: ParseContext,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
  ): String? {
    val (access1, access2) = XcfaOcDataRaces.of(safetyResult.asUnsafe().cex) ?: return null
    val threadId = { pid: Int ->
      if (!parseContext.multiThreading) null
      else if (pid == XcfaOcDataRaces.MAIN_PID) 0 else WaypointContent.ANY_THREAD_ID
    }
    val targets =
      runCatching {
          listOf(access1, access2).map {
            Waypoint(it.toTargetWaypoint(inputFile, threadId(it.pid)))
          }
        }
        .getOrNull() ?: return null
    val metadata =
      getMetadata(
        inputFile,
        ltlSpecification,
        architecture,
        formatVersion =
          if (!parseContext.multiThreading) "2.1"
          else targetOnlyFormatVersion(targets.map { it.waypoint.threadId }),
      )
    return WitnessYamlConfig.encodeToString(
      listOf(
        YamlWitness(
          entryType = EntryType.VIOLATION,
          metadata = metadata,
          content = listOf(ContentItem(targets)),
        )
      )
    )
  }

  override fun generateEmptyViolationWitness(
    inputFile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
  ): String {
    val metadata = getMetadata(inputFile, ltlSpecification, architecture)
    return WitnessYamlConfig.encodeToString(
      listOf(YamlWitness(entryType = EntryType.VIOLATION, metadata = metadata, content = listOf()))
    )
  }

  fun generateTrivialViolationWitness(
    safetyResult: SafetyResult<*, *>,
    inputFile: File,
    property: XcfaProperty,
    parseContext: ParseContext,
    witnessfile: File,
    ltlSpecification: String,
    architecture: ArchitectureConfig.ArchitectureType?,
    targetLocation: Location,
    threadId: Int? = null,
  ): String {
    val metadata =
      getMetadata(
        inputFile,
        ltlSpecification,
        architecture,
        formatVersion = if (threadId == null) "2.1" else targetOnlyFormatVersion(listOf(threadId)),
      )
    val witness =
      YamlWitness(
        entryType = EntryType.VIOLATION,
        metadata = metadata,
        content =
          listOf(
            ContentItem(
              listOf(
                Waypoint(
                  WaypointContent(
                    WaypointType.TARGET,
                    null,
                    location = targetLocation,
                    Action.FOLLOW,
                    threadId,
                  )
                )
              )
            )
          ),
      )
    return WitnessYamlConfig.encodeToString(listOf(witness))
  }

  fun getMetadata(
    inputFile: File,
    ltlSpecification:
      String, // ErrorDetection enum is not enough, several violation specifications can fit for a
    // single ErrorDetection value
    architecture: ArchitectureConfig.ArchitectureType?,
    formatVersion: String = "2.1",
  ): Metadata {
    return Metadata(
      formatVersion = formatVersion,
      uuid = UUID.randomUUID().toString(),
      creationTime = getIsoDate(),
      producer =
        Producer(
          name = (System.getenv("VERIFIER_NAME") ?: "").ifEmpty { "Theta" },
          version = (System.getenv("VERIFIER_VERSION") ?: "").ifEmpty { "no version found" },
        ),
      task =
        Task(
          inputFiles = listOf(inputFile.name),
          // keyed like input_files, which names the file without its path
          inputFileHashes = mapOf(Pair(inputFile.name, createTaskHash(inputFile.path))),
          specification = ltlSpecification,
          dataModel =
            architecture?.let {
              if (it == ArchitectureConfig.ArchitectureType.ILP32) DataModel.ILP32
              else DataModel.LP64
            } ?: DataModel.ILP32,
          language = Language.C,
        ),
    )
  }

  fun tracegenWitnessFromConcreteTrace(
    concrTrace: Trace<XcfaState<ExplState>, XcfaAction>,
    metadata: Metadata,
    inputFile: File,
    property: ErrorDetection,
    ltlViolationProperty: String,
    parseContext: ParseContext,
    witnessfile: File,
  ) {
    check(property == ErrorDetection.ERROR_LOCATION)
    val witnessTrace =
      traceToWitness(
        trace = concrTrace,
        parseContext = parseContext,
        property = XcfaProperty(property),
      )

    val waypoints =
      (0..(witnessTrace.length()))
        .flatMap {
          listOfNotNull(
            witnessTrace.states[it]?.toSegment(
              witnessTrace.actions.getOrNull(it - 1),
              witnessTrace.actions.getOrNull(it),
              inputFile,
              parseContext = parseContext,
              violation =
                witnessTrace.states[it].violation ||
                  witnessTrace.states.getOrNull(it + 1)?.violation ?: false,
            ),
            witnessTrace.actions.getOrNull(it)?.toSegment(inputFile),
          )
        }
        .let {
          if (it.any { wp -> wp.type == WaypointType.TARGET })
            it.subList(0, it.indexOfFirst { it.type == WaypointType.TARGET } + 1)
          else it
        }
        .toMutableList()

    if (!waypoints.any { wp -> wp.type == WaypointType.TARGET }) {
      val last = waypoints.last()
      val newLast =
        last.copy(type = WaypointType.TARGET, constraint = null) // change last follow to be target
      waypoints[waypoints.size - 1] = newLast
    }
    val witnessContent = waypoints.map { ContentItem(it) }

    val witness =
      YamlWitness(entryType = EntryType.VIOLATION, metadata = metadata, content = witnessContent)

    witnessfile.writeText(WitnessYamlConfig.encodeToString(listOf(witness)))
  }

  private fun terminationViolationWitnessFromConcreteTrace(
    concrTrace: Trace<XcfaState<ExplState>, XcfaAction>,
    metadata: Metadata,
    inputFile: File,
    property: XcfaProperty,
    parseContext: ParseContext,
    witnessfile: File,
    cycleStart: Int?,
  ): YamlWitness {
    // last state is cycle_head, find its earliest occurrence
    // stem is everything beforehand
    // cycle's segments are everything in-between

    val cycleHead = concrTrace.states.last()
    val cycleHeadFirst =
      cycleStart
        ?: concrTrace.states
          .indexOfFirst {
            it.processes.values.map { it.locs } == cycleHead.processes.values.map { it.locs } &&
              it.sGlobal == cycleHead.sGlobal
          }
          .let { index ->
            if (index == concrTrace.states.size - 1) {
              // we go backwards, and find a candidate.
              val revIdx =
                1 +
                  concrTrace.states.subList(0, concrTrace.states.size - 1).reversed().indexOfFirst {
                    it.processes.values.map { it.locs } ==
                      cycleHead.processes.values.map { it.locs } &&
                      it.sGlobal.toMap().all { (key, value) ->
                        cycleHead.sGlobal.toMap()[key] == value
                      }
                  }
              concrTrace.states.size - 1 - revIdx
            } else {
              index
            }
          }
    if (cycleHeadFirst == -1) {
      error("Lasso not found")
    }
    val stem =
      Trace.of(
        concrTrace.states.subList(0, cycleHeadFirst + 1),
        concrTrace.actions.subList(0, cycleHeadFirst),
      )
    val lasso = // TODO this works for CHCs, with the CHC backend, but adds wrong location in
      // case of e.g., BMC !!
      Trace.of(
        concrTrace.states.subList(cycleHeadFirst, concrTrace.states.size),
        concrTrace.actions.subList(cycleHeadFirst, concrTrace.actions.size),
      )

    val stemTrace = traceToWitness(trace = stem, parseContext = parseContext, property = property)
    val lassoTrace = traceToWitness(trace = lasso, parseContext = parseContext, property = property)

    return YamlWitness(
      entryType = EntryType.VIOLATION,
      metadata = metadata,
      content =
        (0..(stemTrace.length() - 1))
          .flatMap {
            listOfNotNull(
              stemTrace.states[it]?.toSegment(
                stemTrace.actions.getOrNull(it - 1),
                stemTrace.actions.getOrNull(it),
                inputFile,
                parseContext = parseContext,
                violation = false,
              ),
              stemTrace.actions.getOrNull(it)?.toSegment(inputFile),
            )
          }
          .map { ContentItem(it) } +
          (0..<(lassoTrace.length()))
            .flatMap {
              listOfNotNull(
                lassoTrace.states[it]?.toSegment(
                  lassoTrace.actions.getOrNull(it - 1),
                  lassoTrace.actions.getOrNull(it),
                  inputFile,
                  Action.CYCLE,
                  parseContext = parseContext,
                ),
                lassoTrace.actions.getOrNull(it)?.toSegment(inputFile, Action.CYCLE),
              )
            }
            .ifEmpty {
              val lastLoc =
                lassoTrace.actions
                  .flatMap { it.edge?.getFlatLabels() ?: listOf() }
                  .reversed()
                  .first { it.metadata.isSubstantial() }
              val metadata = (lastLoc.metadata as? CMetaData)?.asExportableCMetadata
              listOf(
                WaypointContent(
                  WaypointType.ASSUMPTION,
                  Constraint("1", Format.C_EXPRESSION),
                  Location(
                    fileName = inputFile.name,
                    line = metadata?.lineNumberStart ?: -1,
                    column = metadata?.colNumberStart?.plus(1) ?: -1,
                  ),
                  Action.CYCLE,
                )
              )
            }
            .map { ContentItem(it) },
    )
  }

  /**
   * Emits the waypoints of the witness trace in trace order. In a multi-threaded program the trace
   * order of the waypoints (i.e., the segment order of the resulting witness) is the cross-thread
   * ordering of the violating execution, every waypoint carries the `thread_id` of its executing
   * thread, and each thread creation is emitted as a thread-registering `function_enter` waypoint
   * (witness format 2.2: the k-th such waypoint of the witness registers thread k).
   */
  private fun witnessTraceWaypoints(
    witnessTrace: Trace<WitnessNode, WitnessEdge>,
    threadIds: ThreadIdEmission,
    inputFile: File,
    parseContext: ParseContext,
    withTargets: Boolean,
    targetLocation: Location? = null,
  ): List<WaypointContent> {
    val waypoints = mutableListOf<WaypointContent>()
    // per thread: the start of the statement whose thread-creating edge it is still inside
    val createdAt = mutableMapOf<Int?, Location>()
    for (i in 0..witnessTrace.length()) {
      val incoming = witnessTrace.actions.getOrNull(i - 1)
      val outgoing = witnessTrace.actions.getOrNull(i)
      witnessTrace.states[i]
        ?.toSegment(
          incoming,
          outgoing,
          inputFile,
          parseContext = parseContext,
          violation =
            withTargets &&
              (witnessTrace.states[i].violation ||
                (witnessTrace.states.getOrNull(i + 1)?.violation ?: false)),
          threadId = threadIds.ofNode(witnessTrace.states[i], incoming, outgoing),
          targetLocation = targetLocation,
        )
        ?.let {
          // One C statement can span several XCFA edges (e.g. an inlined memcpy), each yielding
          // a waypoint at the statement's location. Every waypoint is a separate segment, so a
          // validator would have to reach the statement once per edge. Keep only the target, and
          // of the assumptions only the first: the later ones describe mid-statement states.
          val last = waypoints.lastOrNull()
          if (it.type == WaypointType.TARGET) {
            while (waypoints.lastOrNull()?.location == it.location) {
              waypoints.removeLast()
            }
            waypoints.add(it)
          } else if (
            !(it.type == WaypointType.ASSUMPTION &&
              last?.type == WaypointType.ASSUMPTION &&
              last.location == it.location &&
              last.threadId == it.threadId) &&
              // after the thread creation, the rest of the statement is no new visit of it
              !(it.type == WaypointType.ASSUMPTION && createdAt[it.threadId] == it.location)
          ) {
            waypoints.add(it)
          }
        }
      if (outgoing != null) {
        val start =
          outgoing.startline?.let { line ->
            outgoing.startcol?.let { Location(inputFile.name, line = line, column = it + 1) }
          }
        val thread = threadIds.ofEdge(outgoing)
        if (createdAt[thread] != start) createdAt.remove(thread)
        val registrations = threadIds.registrations(outgoing, inputFile)
        if (registrations.isNotEmpty()) {
          (start ?: threadCreateStart(outgoing, inputFile))?.let { createdAt[thread] = it }
        }
        waypoints.addAll(registrations)
        outgoing.toSegment(inputFile, threadId = threadIds.ofEdge(outgoing))?.let {
          waypoints.add(it)
        }
      }
    }
    return waypoints
  }

  private fun reachabilityViolationWitnessFromConcreteTrace(
    concrTrace: Trace<XcfaState<ExplState>, XcfaAction>,
    metadata: Metadata,
    inputFile: File,
    property: XcfaProperty,
    parseContext: ParseContext,
    witnessfile: File,
  ): YamlWitness {
    val witnessTrace =
      traceToWitness(trace = concrTrace, parseContext = parseContext, property = property)
    val threadIds = ThreadIdEmission(concrTrace, parseContext)

    val content =
      witnessTraceWaypoints(
          witnessTrace,
          threadIds,
          inputFile,
          parseContext,
          withTargets = true,
          targetLocation = violationTarget(concrTrace, inputFile),
        )
        .let { it.subList(0, it.indexOfFirst { it.type == WaypointType.TARGET } + 1) }
        .let(::keepEssentialWaypoints)
        .map { ContentItem(it) }

    return YamlWitness(entryType = EntryType.VIOLATION, metadata = metadata, content = content)
  }

  private fun dataRaceViolationWitnessFromConcreteTrace(
    concrTrace: Trace<XcfaState<ExplState>, XcfaAction>,
    metadata: Metadata,
    inputFile: File,
    property: XcfaProperty,
    parseContext: ParseContext,
    ocRace: Pair<DataRaceAccess, DataRaceAccess>?,
  ): YamlWitness {
    val witnessTrace =
      traceToWitness(trace = concrTrace, parseContext = parseContext, property = property)
    val threadIds = ThreadIdEmission(concrTrace, parseContext)

    // no target waypoints along the trace: the violation is the racing pair below
    val content =
      witnessTraceWaypoints(witnessTrace, threadIds, inputFile, parseContext, withTargets = false)
        .let(::keepEssentialWaypoints)
        .map { ContentItem(it) }
        .toMutableList()

    // The trace ends in the state where the two conflicting accesses are both enabled; the racing
    // pair is emitted as the two target waypoints of a single multi-follow final segment, leaving
    // them deliberately unordered (ordering them would introduce a happens-before edge that
    // removes the very race the witness exhibits).
    val lastState = concrTrace.states.last()
    val race =
      try {
        findDataRace(
          XcfaState(
            lastState.xcfa,
            lastState.processes,
            PtrState(lastState.sGlobal),
            lastState.mutexState,
            lastState.threadLookup,
            lastState.bottom,
          ),
          parseContext,
        )
      } catch (_: Exception) {
        // the final state of a --datarace-to-reachability trace is an inserted error location, not
        // necessarily one findDataRace's interleaving-search assumptions hold for (e.g. a process
        // that has not yet entered a procedure); fall through to flag-based reconstruction below.
        null
      }
    val targetWaypoints =
      if (race != null) {
        listOf(race.access1, race.access2).map { access ->
          Waypoint(access.toTargetWaypoint(inputFile, threadIds.ofPid(access.pid)))
        }
      } else {
        // --datarace-to-reachability rewrote the property to an inserted error location, so the
        // final state no longer has both conflicting accesses enabled: reconstruct the racing pair
        // from the flag the error state is blocked on (see DataRaceToReachabilityPass), or take the
        // pair the OC checker read off its model.
        reconstructDataRaceFromFlags(concrTrace, inputFile, threadIds)
          ?: ocRace?.toList()?.map { access ->
            Waypoint(access.toTargetWaypoint(inputFile, threadIds.ofPid(access.pid)))
          }
          ?: listOf(Waypoint(targetWaypointAtViolation(concrTrace, inputFile, threadIds)))
      }
    content.add(ContentItem(targetWaypoints))

    return YamlWitness(entryType = EntryType.VIOLATION, metadata = metadata, content = content)
  }

  private fun violationWitnessFromConcreteTrace(
    concrTrace: Trace<XcfaState<ExplState>, XcfaAction>,
    metadata: Metadata,
    inputFile: File,
    property: XcfaProperty,
    parseContext: ParseContext,
    witnessfile: File,
    cycleStart: Int? = null,
    ocRace: Pair<DataRaceAccess, DataRaceAccess>? = null,
  ): YamlWitness =
    when (property.inputProperty) {
      ErrorDetection.TERMINATION -> {
        terminationViolationWitnessFromConcreteTrace(
          concrTrace,
          metadata,
          inputFile,
          property,
          parseContext,
          witnessfile,
          cycleStart,
        )
      }

      ErrorDetection.DATA_RACE -> {
        dataRaceViolationWitnessFromConcreteTrace(
          concrTrace,
          metadata,
          inputFile,
          property,
          parseContext,
          ocRace,
        )
      }

      else -> {
        reachabilityViolationWitnessFromConcreteTrace(
          concrTrace,
          metadata,
          inputFile,
          property,
          parseContext,
          witnessfile,
        )
      }
    }
}

/**
 * Keeps only essential waypoints to avoid having too many waypoints.
 *
 * We keep the waypoints a test-based validator needs: the target, every `function_enter` (thread
 * registrations) and `function_return` (nondet results), and -- for every context switch -- the
 * last waypoint of the outgoing thread and the first of the incoming thread, to pin the
 * interleaving without the dense per-step assumptions in between.
 *
 * The filtering is done on *locations*, not on individual waypoint occurrences: we first collect
 * the set of "interesting" locations (the ones a per-occurrence filter would single out), then keep
 * every waypoint sitting on such a location. This way a location that is interesting in one loop
 * iteration is kept in *all* iterations -- otherwise, replaying the witness would mis-match a later
 * visit of the location against the single kept segment and skip the remaining iterations.
 */
private fun keepEssentialWaypoints(waypoints: List<WaypointContent>): List<WaypointContent> {
  val interestingLocations =
    waypoints
      .filterIndexed { i, w ->
        w.type == WaypointType.TARGET ||
          w.type == WaypointType.FUNCTION_RETURN ||
          w.type == WaypointType.FUNCTION_ENTER ||
          (i > 0 && waypoints[i - 1].threadId != w.threadId) ||
          (i < waypoints.lastIndex && waypoints[i + 1].threadId != w.threadId)
      }
      .map { it.location }
      .toSet()
  return waypoints.filter { it.location in interestingLocations }
}

/** The integer value of a flag literal (int or bitvector), or null for any other literal kind. */
private val LitExpr<*>.intValue: Int?
  get() =
    when (this) {
      is IntLitExpr -> value.toInt()
      is BvLitExpr -> BvUtils.neutralBvLitExprToBigInteger(this).toInt()
      else -> null
    }

/**
 * True if [flagName] is a flag declaration name introduced by `DataRaceToReachabilityPass`: a
 * per-variable `_theta_dr_write`/`read_counter_`, or one of the shared `_theta_deref_*`
 * pointer-access flags.
 */
private fun isRaceFlagName(flagName: String): Boolean =
  DataRaceToReachabilityPass.WRITE_COUNTER_PREFIX in flagName ||
    DataRaceToReachabilityPass.READ_COUNTER_PREFIX in flagName ||
    DataRaceToReachabilityPass.DEREF_PREFIX in flagName

/**
 * True if this assignment sets a racing flag in [raceFlagNames] to its "held" value: the
 * per-variable flags are held at `1`, while the shared pointer-dereference flags store the accessed
 * array/offset and are unset to the sentinel `-1`, so any value other than `-1` means held.
 */
private fun AssignStmt<*>.isHeldFlagSet(raceFlagNames: Set<String>): Boolean {
  if (varDecl.name !in raceFlagNames) return false
  return if (DataRaceToReachabilityPass.DEREF_PREFIX in varDecl.name) {
    (expr as? LitExpr<*>)?.intValue != -1
  } else {
    expr == Add(varDecl.ref, Int(1))
  }
}

/**
 * The C location of [action]'s racing access. `DataRaceToReachabilityPass` stamps the inserted
 * guard/error edges with `EmptyMetaData`, so the edge's own metadata is often empty; the access's
 * source line survives on the edge's source (and, failing that, target) location instead.
 */
private fun XcfaAction.accessLocation(inputFile: File): Location? =
  edge.getFlatLabels().asReversed().firstNotNullOfOrNull {
    getTargetLocation(inputFile, it.metadata)
  }
    ?: getTargetLocation(inputFile, edge.metadata)
    ?: getLocation(inputFile, edge.source.metadata)
    ?: getLocation(inputFile, edge.target.metadata)

/**
 * The access location of the most recent action up to and including [fromIndex] (inclusive,
 * searching backwards) belonging to [pid].
 */
private fun nearestLocatedAction(
  actions: List<XcfaAction>,
  fromIndex: Int,
  pid: Int,
  inputFile: File,
): Location? {
  for (i in fromIndex downTo 0) {
    val action = actions[i]
    if (action.pid != pid) continue
    action.accessLocation(inputFile)?.let {
      return it
    }
  }
  return null
}

/**
 * Reconstructs the racing pair from a `--datarace-to-reachability` counterexample, whose final
 * state is an inserted error location rather than a state with both conflicting accesses enabled
 * (see `DataRaceToReachabilityPass`): thread A is the process stuck at the error location, and the
 * guard it got stuck on (the failed `assume` of the inserted error edge) names the flag(s) of the
 * racing variable. Thread B is whichever thread most recently set one of those flags to 1 before
 * the error -- the access immediately following the flag-set edge is the one that conflicts with
 * A's. The flag values themselves are not read from the trace's global state: the OC backend's
 * concretized states do not necessarily track these auxiliary flag variables (they are folded into
 * the backend's own event-ordering constraints), so only the trace's actions/edges are relied on.
 * Returns null if no held flag can be identified.
 */
private fun reconstructDataRaceFromFlags(
  concrTrace: Trace<out XcfaState<*>, XcfaAction>,
  inputFile: File,
  threadIds: ThreadIdEmission,
): List<Waypoint>? {
  val race = findFlagRace(concrTrace) ?: return null
  val actions = concrTrace.actions
  // The guard/flag edges carry no metadata of their own, so each access is located on the edge
  // it guards, falling back to the nearest located action of the thread.
  val locA =
    guardedAccessLocation(actions[race.errorActionIndex].edge, inputFile, viaError = true)
      ?: nearestLocatedAction(actions, race.errorActionIndex, race.pidA, inputFile)
      ?: return null
  val locB =
    guardedAccessLocation(actions[race.flagSetActionIndex].edge, inputFile, viaError = false)
      ?: nearestLocatedAction(actions, race.flagSetActionIndex, race.pidB, inputFile)
      ?: return null
  val pidA = race.pidA
  val pidB = race.pidB

  return listOf(
    Waypoint(
      WaypointContent(
        type = WaypointType.TARGET,
        location = locA,
        action = Action.FOLLOW,
        threadId = threadIds.ofPid(pidA),
      )
    ),
    Waypoint(
      WaypointContent(
        type = WaypointType.TARGET,
        location = locB,
        action = Action.FOLLOW,
        threadId = threadIds.ofPid(pidB),
      )
    ),
  )
}

/**
 * The C location of the access that a `DataRaceToReachabilityPass` guard protects: for a flag-set
 * edge ([viaError] false) the access is on the edges leaving its target; for an error edge
 * ([viaError] true) it is behind the sibling (non-error) guard edge leaving the same source. The
 * first located label of the access edge is its statement.
 */
private fun guardedAccessLocation(edge: XcfaEdge, inputFile: File, viaError: Boolean): Location? {
  val guardTargets =
    if (viaError) edge.source.outgoingEdges.filter { !it.target.error }.map { it.target }
    else listOf(edge.target)
  return guardTargets
    .flatMap { it.outgoingEdges }
    .filter { !it.target.error }
    .firstNotNullOfOrNull { access ->
      access.getFlatLabels().firstNotNullOfOrNull { getTargetLocation(inputFile, it.metadata) }
        // e.g., the dispatch of an indirect call is synthesized, only its edge is located
        ?: getTargetLocation(inputFile, access.metadata)
    }
}

/** The racing pair of a `--datarace-to-reachability` trace, see [reconstructDataRaceFromFlags]. */
private data class FlagRace(
  val pidA: Int,
  val errorActionIndex: Int,
  val pidB: Int,
  val flagSetActionIndex: Int,
)

private fun findFlagRace(trace: Trace<out XcfaState<*>, XcfaAction>): FlagRace? {
  val lastState = trace.states.last()
  val pidA =
    lastState.processes.entries.firstOrNull { it.value.locs.peek()?.error == true }?.key
      ?: return null
  val actions = trace.actions
  val errorActionIndex = actions.indexOfLast { it.pid == pidA }
  if (errorActionIndex < 0) return null
  val errorAction = actions[errorActionIndex]

  val raceFlagNames =
    errorAction.edge.label.collectVars().map { it.name }.filter(::isRaceFlagName).toMutableSet()
  if (raceFlagNames.isEmpty()) return null

  // Thread B is the other thread holding the racing access: the most recent edge that set one of
  // the racing flags to its "held" value (1 for the per-variable flags, any non `-1` for the shared
  // pointer-dereference flags, whose unset sentinel is `-1`) and that does not belong to thread A.
  val flagSetActionIndex =
    actions.indexOfLast { action ->
      if (action.pid == pidA) {
        // the data race counters/flags might have been replaced by temporary local variants in the
        // AtomicReadsOneWritePass
        action.edge.getFlatLabels().forEach { l ->
          if (l is StmtLabel && l.stmt is AssignStmt<*>) {
            val stmt = l.stmt as AssignStmt<*>
            if (stmt.varDecl.name in raceFlagNames) {
              (stmt.expr as? RefExpr<*>)?.let { raceFlagNames.add(it.decl.name) }
            }
          }
        }
      }
      action.pid != pidA &&
        action.edge.getFlatLabels().any { label ->
          label is StmtLabel &&
            label.stmt is AssignStmt<*> &&
            (label.stmt as AssignStmt<*>).isHeldFlagSet(raceFlagNames)
        }
    }
  if (flagSetActionIndex < 0) return null
  return FlagRace(pidA, errorActionIndex, actions[flagSetActionIndex].pid, flagSetActionIndex)
}

/**
 * The thread B holding the flag may already have executed its access (the flag is cleared only
 * after it), but the witness needs both accesses ahead, so B's later actions are dropped. This
 * stays feasible: B cannot pass the access, and no other thread can observe it without hitting the
 * guard.
 *
 * In the later states B stays put and the values are forgotten, for the concretizer to find again.
 */
private fun withoutHeldAccess(
  trace: Trace<XcfaState<PtrState<*>>, XcfaAction>
): Trace<XcfaState<PtrState<*>>, XcfaAction> {
  val race = findFlagRace(trace) ?: return trace
  val pidB = race.pidB
  val keep =
    trace.actions.indices.filter { i ->
      i <= race.flagSetActionIndex || trace.actions[i].pid != pidB
    }
  if (keep.size == trace.actions.size) return trace
  val heldProcess = trace.states[race.flagSetActionIndex + 1].processes[pidB] ?: return trace
  val states = mutableListOf(trace.states[0])
  keep.forEach { i ->
    val state = trace.states[i + 1]
    states.add(
      if (i <= race.flagSetActionIndex) state
      else
        state
          .copy(processes = state.processes + (pidB to heldProcess))
          .withState(PtrState(ExplState.top()))
    )
  }
  return Trace.of(states, keep.map { trace.actions[it] })
}

/**
 * Safe fallback when the racing pair cannot be reconstructed: a single target waypoint at the
 * violating (error) location, so the witness still points at the violation instead of being empty.
 */
private fun targetWaypointAtViolation(
  concrTrace: Trace<out XcfaState<*>, XcfaAction>,
  inputFile: File,
  threadIds: ThreadIdEmission,
): WaypointContent {
  val lastState = concrTrace.states.last()
  val pidA =
    lastState.processes.entries.firstOrNull { it.value.locs.peek()?.error == true }?.key
      ?: concrTrace.actions.last().pid
  val loc =
    concrTrace.actions.lastOrNull { it.pid == pidA }?.accessLocation(inputFile)
      ?: concrTrace.actions.last().accessLocation(inputFile)
      ?: error("No source location for the data-race violation")
  return WaypointContent(
    type = WaypointType.TARGET,
    location = loc,
    action = Action.FOLLOW,
    threadId = threadIds.ofPid(pidA),
  )
}

private fun getLocation(inputFile: File, metadata: MetaData?): Location? {
  val m = (metadata as? CMetaData)?.asExportableCMetadata ?: return null
  val line =
    m.lineNumberStart?.takeIf { it > 0 } ?: m.lineNumberStop?.takeIf { it > 0 } ?: return null
  val column = m.colNumberStart ?: m.colNumberStop
  return Location(fileName = inputFile.name, line = line, column = column?.plus(1))
}

/**
 * The location of [metadata]'s target position, also for a label that does not start a statement.
 */
private fun getTargetLocation(inputFile: File, metadata: MetaData?): Location? =
  metadata?.targetPosition()?.let {
    Location(fileName = inputFile.name, line = it.line, column = it.column + 1)
  }

/**
 * Where the violation of [trace] lies: the target position of the last located label of the process
 * that reaches the error location. Edges into the error location often have no position of their
 * own, so the earlier labels of that process are searched as well.
 */
/** `thread_id: any` needs format 2.4; numeric thread ids are format 2.2. */
private fun targetOnlyFormatVersion(threadIds: List<Int?>): String =
  if (WaypointContent.ANY_THREAD_ID in threadIds) "2.4" else "2.2"

private fun violatingPid(trace: Trace<out XcfaState<*>, XcfaAction>): Int? =
  trace.states.last().processes.entries.firstOrNull { it.value.locs.peek()?.error == true }?.key
    ?: trace.actions.lastOrNull()?.pid

private fun violationTarget(
  trace: Trace<out XcfaState<*>, XcfaAction>,
  inputFile: File,
): Location? {
  val pid = violatingPid(trace) ?: return null
  for (action in trace.actions.asReversed()) {
    if (action.pid != pid) continue
    for (label in action.edge.getFlatLabels().asReversed()) {
      getTargetLocation(inputFile, label.metadata)?.let {
        return it
      }
    }
    getTargetLocation(inputFile, action.edge.metadata)?.let {
      return it
    }
  }
  return null
}

/** The C type of [decl], or null if the frontend recorded none. */
private fun cTypeOf(decl: Decl<*>, parseContext: ParseContext): CComplexType? =
  runCatching { CComplexType.getType(decl.ref, parseContext) }.getOrNull()

private fun getStopLocation(inputFile: File, statement: CStatement): Location {
  val line = statement.lineNumberStop
  val column = statement.colNumberStop
  return Location(fileName = inputFile.name, line = line, column = column.plus(1))
}

/**
 * The location of the closing parenthesis of the `pthread_create` call on [edge], where the format
 * anchors a `function_enter` waypoint. Returns null when the call cannot be located.
 */
private fun threadCreateLocation(edge: WitnessEdge, inputFile: File): Location? {
  val call =
    edge.edge?.getCMetaData()?.astNodes?.filterIsInstance<CCall>()?.firstOrNull {
      it.functionId == "pthread_create"
    } ?: return null
  if (call.lineNumberStop <= 0 || call.colNumberStop < 0) return null
  if (!call.sourceText.trimEnd().endsWith(")")) return null
  return getStopLocation(inputFile, call)
}

/** Where the thread-creating call starts, as the waypoints of its statement are located. */
private fun threadCreateStart(edge: WitnessEdge, inputFile: File): Location? {
  val call =
    edge.edge?.getCMetaData()?.astNodes?.filterIsInstance<CCall>()?.firstOrNull {
      it.functionId == "pthread_create"
    } ?: return null
  if (call.lineNumberStart <= 0 || call.colNumberStart < 0) return null
  return Location(
    fileName = inputFile.name,
    line = call.lineNumberStart,
    column = call.colNumberStart + 1,
  )
}

private fun getLocation(inputFile: File, witnessEdge: WitnessEdge?): Location? {
  if (witnessEdge == null) return null
  val endLoc =
    Location(
      fileName = inputFile.name,
      line =
        witnessEdge.startline?.takeIf { it > 0 }
          ?: witnessEdge.endline?.takeIf { it > 0 }
          ?: return null,
      column = (witnessEdge.startcol ?: witnessEdge.endcol)?.plus(1),
    )
  return endLoc
}

var prevVal: Map<Decl<*>, LitExpr<*>> = emptyMap()

private fun WitnessNode.toSegment(
  incomingEdge: WitnessEdge?,
  outgoingEdge: WitnessEdge?,
  inputFile: File,
  action: Action = Action.FOLLOW,
  parseContext: ParseContext,
  violation: Boolean = false,
  threadId: Int? = null,
  targetLocation: Location? = null,
): WaypointContent? {
  var loc =
    Location(
      fileName = inputFile.name,
      line = outgoingEdge?.startline ?: -1,
      column = outgoingEdge?.startcol?.plus(1),
    )
  if (violation && targetLocation != null) {
    return WaypointContent(
      type = WaypointType.TARGET,
      location = targetLocation,
      action = action,
      threadId = threadId,
    )
  } else if (violation) {
    if (loc.line == -1) {
      // prefer the process standing at the violation (in a multi-threaded
      // program the violating process is not necessarily the first one)
      val locLoc =
        xcfaLocations.values.flatten().firstOrNull { it.error }
          ?: outgoingEdge?.threadId?.toIntOrNull()?.let { xcfaLocations[it]?.first() }
          ?: xcfaLocations.values.first().first()
      loc =
        getLocation(inputFile, locLoc.metadata)
          ?: getLocation(inputFile, incomingEdge)
          ?: getLocation(inputFile, incomingEdge?.edge?.metadata)
          ?: return null
    }
    return WaypointContent(
      type = WaypointType.TARGET,
      location = loc,
      action = action,
      threadId = threadId,
    )
  } else if (outgoingEdge?.startline != null && outgoingEdge.startcol != null) {
    val edgeMetadata = outgoingEdge.edge?.metadata as? CMetaData ?: return null
    val nondetCalls =
      edgeMetadata.astNodes.filter { it is CCall && it.functionId.contains("__VERIFIER_nondet_") }
    val havocs =
      (outgoingEdge.edge?.label as? SequenceLabel)?.labels?.mapNotNull {
        (it as? StmtLabel)?.stmt as? HavocStmt<*>
      } ?: emptyList()
    if (nondetCalls.isNotEmpty() && havocs.isNotEmpty()) {
      // with several nondet calls on one edge, values and calls cannot be paired up reliably
      if (nondetCalls.size > 1 || havocs.size > 1) return null
      val varOnEdge = havocs.first().varDecl
      val assignedValue =
        outgoingEdge.target.globalState?.`val`?.toMap()?.get(varOnEdge) ?: return null
      val constraint =
        assignedValue.toCConstraint("\\result", cTypeOf(varOnEdge, parseContext)) ?: return null
      loc = getStopLocation(inputFile, nondetCalls.first())
      return WaypointContent(
        type = WaypointType.FUNCTION_RETURN,
        location = loc,
        action = action,
        constraint = Constraint(constraint, Format.EXT_C_EXPRESSION),
        threadId = threadId,
      )
    } else if (edgeMetadata.astNodes.any { it is CIf }) {
      val constraintValue =
        if (
          outgoingEdge.edge!!.label.getFlatLabels().any {
            it is StmtLabel && it.choiceType == ChoiceType.ALTERNATIVE_PATH
          }
        )
          "false"
        else "true"
      return WaypointContent(
        type = WaypointType.BRANCHING,
        location = loc,
        action = action,
        constraint = Constraint(constraintValue),
        threadId = threadId,
      )
    } else {
      // we only want assumptions that are actually about something in a function
      if (edgeMetadata.functionName == "NotC") {
        return null
      } else {
        val constraint =
          globalState
            ?.toMap()
            ?.filter { (varDecl, value) -> !(prevVal[varDecl]?.equals(value) ?: false) }
            ?.mapNotNull { (varDecl, value) ->
              val splitName = varDecl.name.split("::")
              val rootName =
                if (splitName[0].matches(Regex("T[0-9]*")))
                  splitName.subList(2, splitName.size).joinToString("::")
                else varDecl.name
              if (
                splitName.size > 1 && splitName[splitName.size - 2] != edgeMetadata.functionName
              ) {
                null
              } else if (
                parseContext.metadata.getMetadataValue(rootName, SYNC_VAR_METADATA_KEY).isPresent
              ) {
                // A non-scalar C synchronization object (e.g. pthread_mutex_t) that Theta models
                // internally as an integer: a term like `m == 0` is not a valid C expression over
                // the original program, so it must not appear in a c_expression constraint.
                null
              } else {
                parseContext.metadata
                  .getMetadataValue(rootName, "cName")
                  .orElse(null)
                  ?.let { value.toCConstraint(it as String, cTypeOf(varDecl, parseContext)) }
                  ?.let { "($it)" }
              }
            }
            ?.joinToString("&&")
            ?.let { it.ifEmpty { "1" } }
        prevVal = globalState?.toMap() ?: prevVal

        return if (constraint != null && constraint.isNotEmpty()) {
          WaypointContent(
            type = WaypointType.ASSUMPTION,
            location = loc,
            action = action,
            constraint = Constraint(constraint, format = Format.C_EXPRESSION),
            threadId = threadId,
          )
        } else {
          null
        }
      }
    }
  } else {
    return null
  }
}

private fun WitnessEdge.toSegment(
  inputFile: File,
  action: Action = Action.FOLLOW,
  threadId: Int? = null,
): WaypointContent? {
  val endLoc =
    Location(
      fileName = inputFile.name,
      line = endline ?: startline ?: return null,
      column = (endcol ?: startcol)?.plus(1),
    )
  val startLoc =
    Location(
      fileName = inputFile.name,
      line = startline ?: endline ?: return null,
      column = (startcol ?: endcol)?.plus(1),
    )

  val (loc, constraint, type) =
    if (assumption != null) {
      return null
    } else if (control != null) {
      // Triple(startLoc, Constraint(value = control.toString()), WaypointType.BRANCHING)
      return null
    } else if (enterLoopHead) {
      // Triple(startLoc, Constraint(value = "true"), WaypointType.BRANCHING)
      return null
    } else if (enterFunction != null) {
      Triple(startLoc, Constraint(value = enterFunction!!), WaypointType.FUNCTION_ENTER)
    } else if (returnFromFunction != null) {
      Triple(endLoc, Constraint(value = returnFromFunction!!), WaypointType.FUNCTION_RETURN)
    } else return null
  return WaypointContent(
    type = type,
    constraint = constraint,
    location = loc,
    action = action,
    threadId = threadId,
  )
}

/**
 * The target waypoint of a data race witness: one of the two conflicting accesses, located at the
 * accessing statement and executed by the racing thread.
 */
private fun DataRaceAccess.toTargetWaypoint(inputFile: File, threadId: Int?): WaypointContent {
  // the access may be anywhere in its statement (e.g. in a `&&` operand), so the full expression
  // locates it, not the exportable statement start
  val location =
    getTargetLocation(inputFile, label.metadata)
      ?: getTargetLocation(inputFile, edge.metadata)
      ?: error("No source location for racing access $label")
  return WaypointContent(
    type = WaypointType.TARGET,
    location = location,
    action = Action.FOLLOW,
    threadId = threadId,
  )
}

/**
 * Assigns format-2.2 `thread_id`s to the runtime processes of a trace: the entry process is thread
 * 0, and a spawned process is numbered when its creation is emitted as a thread-registering
 * `function_enter` waypoint, in trace order -- matching the witness-anchored numbering of the
 * format (the k-th registering waypoint of the witness denotes thread k). A process whose creation
 * cannot be emitted fails the witness, except in a [targetOnly] fallback witness, which registers
 * no threads: there a non-entry process gets `any`. For single-threaded programs no `thread_id`s
 * are emitted.
 */
private class ThreadIdEmission(
  concrTrace: Trace<out XcfaState<*>, XcfaAction>,
  parseContext: ParseContext,
  private val targetOnly: Boolean = false,
) {
  private val enabled = parseContext.multiThreading
  private val threadIds = mutableMapOf<String, Int>()
  private var nextThreadId = 1

  init {
    concrTrace.states.firstOrNull()?.processes?.keys?.forEach { threadIds["$it"] = 0 }
  }

  fun ofPid(pid: Int): Int? = if (enabled) threadIds["$pid"] ?: unregistered("$pid") else null

  fun ofEdge(edge: WitnessEdge?): Int? =
    if (enabled) edge?.threadId?.let { threadIds[it] ?: unregistered(it) } else null

  private fun unregistered(pid: String): Int =
    if (targetOnly) WaypointContent.ANY_THREAD_ID
    else error("No thread-registering waypoint for process $pid")

  /**
   * The thread of a node's waypoint: the erroring process for a violation node, otherwise the
   * process executing the adjacent action.
   */
  fun ofNode(node: WitnessNode, incoming: WitnessEdge?, outgoing: WitnessEdge?): Int? {
    if (!enabled) return null
    val erroringPid =
      node.xcfaLocations.entries.firstOrNull { it.value.any { loc -> loc.error } }?.key
    return erroringPid?.let { ofPid(it) } ?: ofEdge(outgoing ?: incoming)
  }

  /**
   * The thread-registering `function_enter` waypoints for the threads spawned by this step (a new
   * process in the target state), also assigning the spawned threads' ids. The waypoint belongs to
   * the spawning thread and is located at the closing parenthesis of the thread-creating call (the
   * call-site anchor that the format expects for `function_enter`).
   */
  fun registrations(edge: WitnessEdge, inputFile: File): List<WaypointContent> {
    if (!enabled) return emptyList()
    check(!targetOnly) { "A target-only witness registers no threads" }
    val newPids = edge.target.xcfaLocations.keys - edge.source.xcfaLocations.keys
    return newPids.map { pid ->
      // without a column, validators take the first matching call on the line
      val location =
        threadCreateLocation(edge, inputFile)
          ?: (edge.endline ?: edge.startline)?.let {
            Location(fileName = inputFile.name, line = it)
          }
          ?: error("No source location for the creation of process $pid")
      threadIds["$pid"] = nextThreadId++
      WaypointContent(
        type = WaypointType.FUNCTION_ENTER,
        location = location,
        action = Action.FOLLOW,
        threadId = ofEdge(edge),
      )
    }
  }
}

private fun Proof.toContent(
  inputFile: File,
  parseContext: ParseContext,
  property: XcfaProperty? = null,
): List<ContentItem> {
  if (this is ARG<*, *>) {
    val locMap =
      nodes
        .toList()
        .mapNotNull {
          it as ArgNode<XcfaState<*>, XcfaAction>
          val loc = it.state.processes.values.firstOrNull()?.locs?.peek() ?: return@mapNotNull null
          val metadata = loc.getCMetaData()
          val locLoc =
            Location(
              fileName = inputFile.name,
              line =
                metadata?.lineNumberStart ?: metadata?.lineNumberStop ?: return@mapNotNull null,
              column = metadata?.colNumberStart ?: metadata?.colNumberStop,
            )
          locLoc to it.state.sGlobal.toExpr()
        }
        .groupBy { it.first }
    val invs =
      locMap
        .mapValues { entry -> ExprUtils.simplify(Or(entry.value.map { it.second })) }
        .map {
          ContentItem(
            invariant =
              Invariant(
                type = InvariantType.LOCATION_INVARIANT,
                location = it.key,
                value = it.value.toC(parseContext),
                format = Format.C_EXPRESSION,
              )
          )
        }
    return invs
  }
  if (this is DssInvariants) return toContent(inputFile, parseContext)
  if (this is LocationInvariants && isTransitionInvariant)
    return transitionInvariantContent(inputFile, parseContext)
  if (
    this is LocationInvariants &&
      !StaticCoiPass.enabled &&
      property?.inputProperty in setOf(ErrorDetection.ERROR_LOCATION, ErrorDetection.OVERFLOW)
  )
  // the verdict is already decided: an empty witness is valid, a failed export must not cost it
  return try {
      loopInvariantContent(inputFile, parseContext)
    } catch (_: Throwable) {
      listOf()
    }
  return listOf()
}

/**
 * Transition invariants at the C statements that start an outgoing edge, as violation witnesses
 * place states. Unlike state invariants, they cannot be joined over several XCFA locations, so
 * positions shared by several, or also reached inside an edge, are skipped.
 */
private fun LocationInvariants.transitionInvariantContent(
  inputFile: File,
  parseContext: ParseContext,
): List<ContentItem> {
  fun cNameOf(decl: VarDecl<*>) =
    parseContext.metadata.getMetadataValue(decl.name, "cName").orElse(null) as? String
  // A C name shared by several variables (shadowing, same-named locals) cannot be resolved
  val shared =
    partitions.keys
      .flatMap { it.outgoingEdges }
      .flatMap { it.label.collectVars() }
      .toSet()
      .groupBy(::cNameOf)
      .filter { (name, vars) -> name != null && vars.size > 1 }
      .keys
  fun isCVar(decl: VarDecl<*>) = cNameOf(decl)?.let { it !in shared } ?: false
  fun isAnyPrev(decl: VarDecl<*>) =
    parseContext.metadata.getMetadataValue(decl.name, "isAnyPrev").isPresent
  val sources = LinkedHashMap<Location, MutableSet<XcfaLocation>>()
  val inside = HashSet<Location>()
  for (edge in partitions.keys.flatMap { it.outgoingEdges }) {
    edge.label.getFlatLabels().forEachIndexed { index, label ->
      val location = getLocation(inputFile, label.metadata) ?: return@forEachIndexed
      if (index == 0) sources.getOrPut(location) { linkedSetOf() } += edge.source
      else inside += location
    }
  }
  return sources
    .filterKeys { it !in inside }
    .mapNotNull { (location, locs) ->
      val states = locs.singleOrNull()?.let { partitions[it] } ?: return@mapNotNull null
      // Dropping conjuncts over non-C variables only weakens the relation
      val value =
        ExprUtils.simplify(
          Or(
            states.map { state ->
              SmartBoolExprs.And(
                ExprUtils.getConjuncts(state.toExpr()).filter {
                  ExprUtils.getVars(it).all(::isCVar)
                }
              )
            }
          )
        )
      if (value == True()) return@mapNotNull null
      val inC =
        BasicSubstitution.builder()
          .apply {
            ExprUtils.getVars(value).filterNot(::isAnyPrev).forEach {
              put(it, Var(cNameOf(it)!!, it.type).ref)
            }
          }
          .build()
          .apply(value)
      ContentItem(
        invariant =
          Invariant(
            type = InvariantType.LOCATION_TRANSITION_INVARIANT,
            location = location,
            value = inC.toC(parseContext),
            format = Format.EXT_C_EXPRESSION,
          )
      )
    }
}
