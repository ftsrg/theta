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
package hu.bme.mit.theta.xcfa.analysis

import hu.bme.mit.theta.analysis.algorithm.SafetyResult
import hu.bme.mit.theta.c2xcfa.getXcfaFromC
import hu.bme.mit.theta.common.exception.NotSolvableException
import hu.bme.mit.theta.common.logging.NullLogger
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.UnsupportedFrontendElementException
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig.ArithmeticType
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig.MemoryModelType
import hu.bme.mit.theta.solver.SolverManager
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.analysis.oc.AutoConflictFinderConfig
import hu.bme.mit.theta.xcfa.analysis.oc.OcDecisionProcedureType
import hu.bme.mit.theta.xcfa.analysis.oc.XcfaOcChecker
import hu.bme.mit.theta.xcfa.analysis.oc.XcfaOcMemoryConsistencyModel
import hu.bme.mit.theta.xcfa.analysis.oc.XcfaToEventGraph
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.passes.memory.PtrSizeToMemoryPass
import hu.bme.mit.theta.xcfa.passes.structure.LbePass
import org.junit.jupiter.api.Assertions
import org.junit.jupiter.api.BeforeAll
import org.junit.jupiter.api.Test
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.CsvSource
import org.junit.jupiter.params.provider.MethodSource

class XcfaOcCheckerTest {

  companion object {

    private val programs = listOf("/04multithread.c", "/16shortcircuit_call_or.c")
    private val verdict = SafetyResult<*, *>::isUnsafe
    private val property = XcfaProperty(ErrorDetection.ERROR_LOCATION)

    @JvmStatic
    fun data(): Collection<Array<Any?>> {
      return programs.flatMap { program ->
        listOf(
          arrayOf(program, OcDecisionProcedureType.IDL, AutoConflictFinderConfig.NONE, null),
          arrayOf(
            program,
            OcDecisionProcedureType.PROPAGATOR,
            AutoConflictFinderConfig.SIMPLE,
            null,
          ),
          arrayOf(program, OcDecisionProcedureType.BASIC, AutoConflictFinderConfig.GENERIC, 3),
        )
      }
    }

    /**
     * Verdicts depending on the unroll exits, on cell-sensitive ordering constraints and on the
     * program order within atomic units.
     */
    @JvmStatic
    fun unrollData(): Collection<Array<Any>> =
      OcDecisionProcedureType.entries.flatMap { dp ->
        listOf(
          arrayOf("/13loop_bound_safe.c", dp, SafetyResult<*, *>::isSafe),
          arrayOf("/14sequential_loops_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/15sequential_loops_safe.c", dp, SafetyResult<*, *>::isSafe),
          arrayOf("/20mutex_counter_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/23atomic_loop_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/27overwrite_in_atomic_safe.c", dp, SafetyResult<*, *>::isSafe),
          arrayOf("/28overwrite_in_atomic_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/29alloca_thread_join_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/31conditional_join_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          // single-threaded: the candidates and branches are decided on the forward values
          arrayOf("/42forward_conditional_overwrite_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/43forward_overwrite_safe.c", dp, SafetyResult<*, *>::isSafe),
          arrayOf("/44forward_known_branch_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/45forward_known_branch_safe.c", dp, SafetyResult<*, *>::isSafe),
          arrayOf("/46forward_pointer_in_memory_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/47forward_two_addresses_unsafe.c", dp, SafetyResult<*, *>::isUnsafe),
          arrayOf("/48forward_two_addresses_safe.c", dp, SafetyResult<*, *>::isSafe),
        )
      } +
        // the propagator fails to look up the rf terms of this program's memory accesses
        OcDecisionProcedureType.entries
          .filter { it != OcDecisionProcedureType.PROPAGATOR }
          .map { arrayOf("/30atomic_memassign_safe.c", it, SafetyResult<*, *>::isSafe) }

    @JvmStatic
    fun dataRaceData(): Collection<Array<Any>> =
      listOf(
        arrayOf("/04multithread.c", SafetyResult<*, *>::isSafe),
        arrayOf("/05datarace.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/06ptrdatarace.c", SafetyResult<*, *>::isSafe),
        arrayOf("/07mutex.c", SafetyResult<*, *>::isSafe),
        arrayOf("/09atomicfield_norace.c", SafetyResult<*, *>::isSafe),
        arrayOf("/10plainfield_race.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/11atomicarray_norace.c", SafetyResult<*, *>::isSafe),
        arrayOf("/12pthread_array_race.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/16race_one_atomic.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/17norace_atomic_blocks.c", SafetyResult<*, *>::isSafe),
        arrayOf("/18race_after_loop.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/19norace_join.c", SafetyResult<*, *>::isSafe),
        arrayOf("/21race_atomic_abort_loop.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/22race_atomic_reach_error_loop.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/24race_atomic_abort_write.c", SafetyResult<*, *>::isUnsafe),
        arrayOf("/33struct_array_field_norace.c", SafetyResult<*, *>::isSafe),
        arrayOf("/34struct_array_field_race.c", SafetyResult<*, *>::isUnsafe),
      )

    @BeforeAll
    @JvmStatic
    fun registerSolver() {
      SolverManager.registerSolverManager(hu.bme.mit.theta.solver.z3.Z3SolverManager.create())
    }
  }

  @ParameterizedTest
  @MethodSource("data")
  fun testOcChecker(
    program: String,
    decisionProcedure: OcDecisionProcedureType,
    autoConflictFinderConfig: AutoConflictFinderConfig,
    autoConflictBound: Int?,
  ) {
    println(
      "Testing $program with ($decisionProcedure, $autoConflictFinderConfig${autoConflictBound.let{"($it)"}})..."
    )
    val stream = javaClass.getResourceAsStream(program)
    val parseContext = ParseContext()
    val xcfa = getXcfaFromC(stream!!, parseContext, false, property, NullLogger.getInstance()).first

    val ocChecker =
      XcfaOcChecker(
        xcfa = xcfa,
        property = property,
        parseContext = parseContext,
        decisionProcedure = decisionProcedure,
        solverFactory = SolverManager.resolveSolverFactory("Z3:new"),
        logger = NullLogger.getInstance(),
        outputConflictClauses = false,
        autoConflictConfig = autoConflictFinderConfig,
        autoConflictBound = autoConflictBound ?: -1,
      )

    val safetyResult = ocChecker.check(null)
    Assertions.assertTrue(verdict(safetyResult))
  }

  private fun check(
    program: String,
    property: XcfaProperty,
    decisionProcedure: OcDecisionProcedureType,
    maxExitQueries: Int = -1,
    forceUnrollBoundEnd: Int = -1,
    arithmetic: ArithmeticType = ArithmeticType.efficient,
    memoryModel: MemoryModelType = MemoryModelType.multi,
    ocMemoryModel: XcfaOcMemoryConsistencyModel = XcfaOcMemoryConsistencyModel.SC,
  ): SafetyResult<*, *> {
    val (xcfa, parseContext) = parse(program, property, arithmetic, memoryModel)
    return XcfaOcChecker(
        xcfa = xcfa,
        property = property,
        parseContext = parseContext,
        decisionProcedure = decisionProcedure,
        solverFactory = SolverManager.resolveSolverFactory("Z3:new"),
        logger = NullLogger.getInstance(),
        outputConflictClauses = false,
        autoConflictConfig = AutoConflictFinderConfig.NONE,
        autoConflictBound = -1,
        forceUnrollBoundEnd = forceUnrollBoundEnd,
        maxExitQueries = maxExitQueries,
        memoryModel = ocMemoryModel,
      )
      .check(null)
  }

  private fun parse(
    program: String,
    property: XcfaProperty,
    arithmetic: ArithmeticType = ArithmeticType.efficient,
    memoryModel: MemoryModelType = MemoryModelType.multi,
  ): Pair<XCFA, ParseContext> {
    val stream = javaClass.getResourceAsStream(program)
    val parseContext = ParseContext()
    parseContext.arithmetic = arithmetic
    parseContext.memoryModel = memoryModel
    // As the CLI runs the OC checker: without LBE, which would merge the atomic units races are
    // detected between.
    val lbeLevel = LbePass.defaultLevel
    LbePass.defaultLevel = LbePass.LbeLevel.NO_LBE
    return try {
      getXcfaFromC(stream!!, parseContext, false, property, NullLogger.getInstance()).first to
        parseContext
    } finally {
      LbePass.defaultLevel = lbeLevel
    }
  }

  @ParameterizedTest
  @MethodSource("unrollData")
  fun testUnrollExits(
    program: String,
    decisionProcedure: OcDecisionProcedureType,
    verdict: (SafetyResult<*, *>) -> Boolean,
  ) {
    println("Testing $program with $decisionProcedure...")
    Assertions.assertTrue(verdict(check(program, property, decisionProcedure)))
  }

  @ParameterizedTest
  @MethodSource("dataRaceData")
  fun testIdlDataRace(program: String, verdict: (SafetyResult<*, *>) -> Boolean) {
    println("Testing $program for data races with IDL...")
    val property = XcfaProperty(ErrorDetection.DATA_RACE)
    Assertions.assertTrue(verdict(check(program, property, OcDecisionProcedureType.IDL)))
  }

  @Test
  fun testBitvectorStartArgumentWidth() {
    val property = XcfaProperty(ErrorDetection.DATA_RACE)
    val result =
      check(
        "/35start_arg_width_race.c",
        property,
        OcDecisionProcedureType.IDL,
        arithmetic = ArithmeticType.bitvector,
      )
    Assertions.assertTrue(result.isUnsafe)
  }

  /** The owners of mutexes on the heap are kept in an array, or under flat in ghost memory. */
  @ParameterizedTest
  @CsvSource(
    "/40heap_mutex_norace.c,false,true",
    "/40heap_mutex_norace.c,true,true",
    "/41heap_mutex_race.c,false,false",
    "/41heap_mutex_race.c,true,false",
  )
  fun testHeapMutexesUnderFlat(program: String, inMemory: Boolean, safe: Boolean) {
    val property = XcfaProperty(ErrorDetection.DATA_RACE)
    val enabled = PtrSizeToMemoryPass.mutexesEnabled
    val result =
      try {
        PtrSizeToMemoryPass.mutexesEnabled = inMemory
        check(program, property, OcDecisionProcedureType.IDL, memoryModel = MemoryModelType.flat)
      } finally {
        PtrSizeToMemoryPass.mutexesEnabled = enabled
      }
    Assertions.assertEquals(safe, result.isSafe)
    Assertions.assertEquals(!safe, result.isUnsafe)
  }

  /** The value analysis evaluates a compare-and-swap by its branches. */
  @ParameterizedTest
  @CsvSource(
    "/42cas_index_unsafe.c,flat,false",
    "/42cas_index_unsafe.c,multi,false",
    "/43cas_index_safe.c,flat,true",
    "/43cas_index_safe.c,multi,true",
  )
  fun testCompareAndSwapAddress(program: String, memoryModel: MemoryModelType, safe: Boolean) {
    val result = check(program, property, OcDecisionProcedureType.IDL, memoryModel = memoryModel)
    Assertions.assertEquals(safe, result.isSafe)
    Assertions.assertEquals(!safe, result.isUnsafe)
  }

  /**
   * Under hardware models, C11 orders keep stores before later loads; unknown orders fail, and so
   * do accesses the native checkers reorder while they may alias (WR).
   */
  @ParameterizedTest
  @CsvSource(
    "/51sb_plain_unsafe.c,TSO,UNSAFE",
    "/51sb_plain_unsafe.c,PSO,UNSAFE",
    "/51sb_atomic_safe.c,TSO,SAFE",
    "/51sb_atomic_safe.c,PSO,SAFE",
    "/51sb_seq_cst_safe.c,TSO,SAFE",
    "/51sb_seq_cst_safe.c,PSO,SAFE",
    "/51sb_dynamic_order.c,TSO,UNKNOWN",
    "/51sb_dynamic_order.c,PSO,UNKNOWN",
    "/51sb_dynamic_order.c,SC,SAFE",
    "/52sb_struct_unsafe.c,TSO,UNSAFE",
    "/52sb_struct_unsafe.c,WSC,UNSAFE",
    "/52sb_heap.c,TSO,UNSAFE",
    "/52sb_heap.c,PSO,UNSAFE",
    "/52sb_heap.c,WR,UNKNOWN",
    "/52sb_heap.c,SC,SAFE",
  )
  fun testStoreBuffering(
    program: String,
    memoryModel: XcfaOcMemoryConsistencyModel,
    verdict: String,
  ) {
    val result = check(program, property, OcDecisionProcedureType.IDL, ocMemoryModel = memoryModel)
    val actual =
      when {
        result.isSafe -> "SAFE"
        result.isUnsafe -> "UNSAFE"
        else -> "UNKNOWN"
      }
    Assertions.assertEquals(verdict, actual)
  }

  /** Initial writes, allocations on a branch and heap mutexes under weak memory models. */
  @ParameterizedTest
  @CsvSource(
    "/53init_writes_unsafe.c,TSO,multi,UNSAFE",
    "/53init_writes_unsafe.c,PSO,multi,UNSAFE",
    "/53init_writes_unsafe.c,WSC,multi,UNSAFE",
    "/53init_writes_unsafe.c,RC11,multi,UNSAFE",
    "/54malloc_on_branch_safe.c,RC11,multi,SAFE",
    "/55heap_mutex_mp_safe.c,RC11,flat,SAFE",
    "/55heap_mutex_mp_safe.c,TSO,flat,SAFE",
  )
  fun testWeakMemoryModels(
    program: String,
    ocMemoryModel: XcfaOcMemoryConsistencyModel,
    memoryModel: MemoryModelType,
    verdict: String,
  ) {
    val result =
      check(
        program,
        property,
        OcDecisionProcedureType.IDL,
        memoryModel = memoryModel,
        ocMemoryModel = ocMemoryModel,
      )
    val actual =
      when {
        result.isSafe -> "SAFE"
        result.isUnsafe -> "UNSAFE"
        else -> "UNKNOWN"
      }
    Assertions.assertEquals(verdict, actual)
  }

  /** A write under a guard bounding its value, like `if (n >= 0) head = n`, writes only those. */
  @ParameterizedTest
  @CsvSource("/49guarded_write_safe.c,true", "/49guarded_write_unsafe.c,false")
  fun testGuardedWriteValues(program: String, safe: Boolean) {
    val (xcfa, parseContext) = parse(program, property)
    val eventGraph =
      XcfaToEventGraph(xcfa, parseContext, property.verifiedProperty, true, true).create()
    Assertions.assertEquals(safe, eventGraph.violations.isEmpty())
    val result = check(program, property, OcDecisionProcedureType.IDL)
    Assertions.assertEquals(safe, result.isSafe)
    Assertions.assertEquals(!safe, result.isUnsafe)
  }

  /** An error behind `n >= 0` is discharged if only a negative value of `n` would reach it. */
  @ParameterizedTest
  @CsvSource("/50guarded_violation_safe.c,true", "/50guarded_violation_unsafe.c,false")
  fun testGuardedViolation(program: String, safe: Boolean) {
    val (xcfa, parseContext) = parse(program, property)
    val eventGraph =
      XcfaToEventGraph(xcfa, parseContext, property.verifiedProperty, true, true).create()
    Assertions.assertEquals(safe, eventGraph.violations.isEmpty())
    val result = check(program, property, OcDecisionProcedureType.IDL)
    Assertions.assertEquals(safe, result.isSafe)
    Assertions.assertEquals(!safe, result.isUnsafe)
  }

  @Test
  fun testThreadLocalAggregateUnsupported() {
    Assertions.assertThrows(UnsupportedFrontendElementException::class.java) {
      check("/32thread_local_aggregate.c", property, OcDecisionProcedureType.IDL)
    }
  }

  @Test
  fun testNoExitQueries() {
    // without exit queries, a force-unrolled loop never yields a safe verdict
    Assertions.assertThrows(NotSolvableException::class.java) {
      check("/13loop_bound_safe.c", property, OcDecisionProcedureType.IDL, 0, 4)
    }
  }

  @Test
  fun testSingleExitQuery() {
    val result = check("/15sequential_loops_safe.c", property, OcDecisionProcedureType.IDL, 1)
    Assertions.assertTrue(result.isSafe)
  }
}
