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

import hu.bme.mit.theta.xcfa.cli.XcfaCli
import hu.bme.mit.theta.xcfa.cli.params.Backend
import hu.bme.mit.theta.xcfa.cli.params.DssDecomposition
import hu.bme.mit.theta.xcfa.passes.loops.SpinLoopEffectPass
import hu.bme.mit.theta.xcfa.passes.memory.FetchExecuteWriteback
import hu.bme.mit.theta.xcfa.passes.memory.PtrSizeToMemoryPass
import hu.bme.mit.theta.xcfa.passes.property.DataRaceToReachabilityPass
import hu.bme.mit.theta.xcfa.passes.structure.LbePass
import hu.bme.mit.theta.xcfa.passes.structure.StaticCoiPass
import java.io.BufferedOutputStream
import java.io.FileOutputStream
import java.io.PrintStream
import java.util.stream.Stream
import kotlin.io.path.absolutePathString
import kotlin.io.path.createTempDirectory
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Assumptions.assumeTrue
import org.junit.jupiter.api.Test
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.Arguments
import org.junit.jupiter.params.provider.EnumSource
import org.junit.jupiter.params.provider.MethodSource
import org.junit.jupiter.params.provider.ValueSource

/** The decomposition and block checkers the heap programs run with. */
private val HEAP_SETTINGS =
  arrayOf(
    "--dss-decomposition",
    "MIN_CUT_ABSORB_SELF_LOOPS",
    "--dss-checker-backends",
    "KIND,CEGAR",
    "--dss-checker-selection",
    "PRIORITY",
  )

class XcfaCliDssTest {

  companion object {

    @JvmStatic
    fun decompositions(): Stream<Arguments> =
      DssDecomposition.entries
        .flatMap { d -> listOf("loop", "loop_unsafe").map { Arguments.of(d.name, it) } }
        .stream()

    @JvmStatic
    fun options(): Stream<Arguments> =
      listOf(
          listOf("--output", "ALL"),
          listOf("--dss-reset-precision"),
          listOf("--dss-reuse-block-precision"),
          listOf("--dss-global-predicate-pool", "true"),
          listOf("--dss-checker-backends", "CEGAR,KIND", "--dss-checker-selection", "PRIORITY"),
          listOf("--dss-checker-backends", "CEGAR,KIND", "--dss-checker-selection", "FASTEST"),
          listOf("--dss-checker-backends", "CEGAR,BMC", "--dss-checker-selection", "ROUND_ROBIN"),
          listOf("--dss-checker-backends", "KIND"),
          listOf("--dss-checker-backends", "BMC"),
          listOf("--dss-tree-postcondition"),
          listOf("--dss-tree-postcondition", "--dss-decomposition", "MIN_CUT_ABSORB_SELF_LOOPS"),
          listOf("--dss-tree-postcondition", "--dss-executor", "PROCESS"),
          listOf("--dss-tree-postcondition", "--dss-tree-exit-paths"),
          listOf("--dss-cegar-domain", "PRED_BOOL"),
          listOf("--dss-violation-conditions", "PATHS"),
          listOf("--dss-violation-conditions", "PATHS", "--dss-executor", "PROCESS"),
          listOf("--dss-violation-conditions", "PATHS", "--dss-checker-backends", "KIND,CEGAR"),
          listOf("--dss-tree-postcondition", "--dss-tree-abstraction", "BOOLEAN"),
          listOf("--dss-cegar-refinement", "MULTI_SEQ"),
          listOf("--dss-violation-conditions", "PATHS", "--dss-known-path-search", "false"),
          listOf("--dss-violation-conditions", "PATHS", "--dss-violation-messages", "PER_PATH"),
          listOf("--dss-start-state-atoms", "false"),
          listOf(
            "--dss-violation-conditions",
            "PATHS",
            "--dss-violation-messages",
            "PER_PATH",
            "--dss-violation-storage",
            "ORIGIN",
            "--dss-precondition-handling",
            "CPACHECKER",
            "--dss-new-origin-from-top",
            "--dss-executor",
            "PROCESS",
          ),
          listOf("--dss-reset-precision", "--dss-start-state-atoms", "false"),
          listOf(
            "--dss-violation-conditions",
            "PATHS",
            "--dss-violation-messages",
            "PER_PATH",
            "--dss-violation-storage",
            "ORIGIN",
            "--dss-executor",
            "PROCESS",
          ),
          listOf(
            "--dss-violation-conditions",
            "GRAPH_PATHS",
            "--dss-cegar-refinement",
            "MULTI_SEQ",
            "--dss-violation-messages",
            "PER_PATH",
            "--dss-executor",
            "PROCESS",
          ),
          listOf("--dss-violation-conditions", "GRAPH_PATHS"),
          listOf(
            "--dss-violation-conditions",
            "GRAPH_PATHS",
            "--dss-cegar-refinement",
            "MULTI_SEQ",
          ),
          listOf(
            "--dss-violation-conditions",
            "GRAPH_PATHS",
            "--dss-cegar-refinement",
            "MULTI_SEQ",
            "--dss-executor",
            "PROCESS",
          ),
          listOf(
            "--dss-violation-conditions",
            "GRAPH_PATHS",
            "--dss-cegar-refinement",
            "MULTI_SEQ",
            "--dss-checker-backends",
            "KIND,CEGAR",
          ),
          listOf(
            "--dss-cegar-domain",
            "PRED_BOOL",
            "--dss-tree-postcondition",
            "--dss-tree-exit-paths",
            "--dss-tree-abstraction",
            "BOOLEAN",
          ),
          listOf(
            "--dss-tree-postcondition",
            "--dss-tree-exit-paths",
            "--dss-decomposition",
            "MIN_CUT_ABSORB_SELF_LOOPS",
          ),
        )
        .flatMap { o -> listOf("safe", "unsafe").map { Arguments.of(o, it) } }
        .stream()
  }

  private fun expected(program: String) =
    if (program.endsWith("unsafe")) "SafetyResult Unsafe" else "SafetyResult Safe"

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("decompositions")
  fun `every decomposition gives the right verdict`(decomposition: String, program: String) {
    assertTrue(
      dssVerdict(program, "--dss-decomposition", decomposition).contains(expected(program))
    )
  }

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("decompositions")
  fun `every decomposition gives the right verdict with per-path violation conditions`(
    decomposition: String,
    program: String,
  ) {
    assertTrue(
      dssVerdict(
          program,
          "--dss-decomposition",
          decomposition,
          "--dss-violation-conditions",
          "PATHS",
        )
        .contains(expected(program))
    )
  }

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("decompositions")
  fun `every decomposition gives the right verdict with violation conditions from the whole graph`(
    decomposition: String,
    program: String,
  ) {
    assertTrue(
      dssVerdict(
          program,
          "--dss-decomposition",
          decomposition,
          "--dss-violation-conditions",
          "GRAPH_PATHS",
          "--dss-cegar-refinement",
          "MULTI_SEQ",
        )
        .contains(expected(program))
    )
  }

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("decompositions")
  fun `every decomposition gives the right verdict with one violation message per path`(
    decomposition: String,
    program: String,
  ) {
    assertTrue(
      dssVerdict(
          program,
          "--dss-decomposition",
          decomposition,
          "--dss-violation-conditions",
          "GRAPH_PATHS",
          "--dss-cegar-refinement",
          "MULTI_SEQ",
          "--dss-violation-messages",
          "PER_PATH",
        )
        .contains(expected(program))
    )
  }

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("decompositions")
  fun `every decomposition gives the right verdict with violation conditions kept by origin`(
    decomposition: String,
    program: String,
  ) {
    assertTrue(
      dssVerdict(
          program,
          "--dss-decomposition",
          decomposition,
          "--dss-violation-conditions",
          "GRAPH_PATHS",
          "--dss-cegar-refinement",
          "MULTI_SEQ",
          "--dss-violation-messages",
          "PER_PATH",
          "--dss-violation-storage",
          "ORIGIN",
        )
        .contains(expected(program))
    )
  }

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("decompositions")
  fun `every decomposition gives the right verdict with CPAchecker's precision`(
    decomposition: String,
    program: String,
  ) {
    assertTrue(
      dssVerdict(
          program,
          "--dss-decomposition",
          decomposition,
          "--dss-reset-precision",
          "--dss-start-state-atoms",
          "false",
          "--dss-violation-conditions",
          "GRAPH_PATHS",
          "--dss-cegar-refinement",
          "MULTI_SEQ",
          "--dss-violation-messages",
          "PER_PATH",
          "--dss-violation-storage",
          "ORIGIN",
          "--dss-origin-postcondition",
          "NO_CONDITIONS",
        )
        .contains(expected(program))
    )
  }

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("decompositions")
  fun `every decomposition gives the right verdict with CPAchecker's precondition handling`(
    decomposition: String,
    program: String,
  ) {
    assertTrue(
      dssVerdict(program, "--dss-decomposition", decomposition, *cpacheckerOptions)
        .contains(expected(program))
    )
  }

  /**
   * MathSAT's interpolants refute the one-iteration path at the loop entry, so the violation is
   * found only if the self-loop block does not take that refutation as final and resends known
   * paths.
   */
  @Test
  fun `CPAchecker's precondition handling finds the violation with MathSAT`() {
    val output =
      runCliInChildJvm(
        "loop_unsafe",
        "--dss-solver",
        "JavaSMT:MATHSAT5",
        "--dss-violation-conditions",
        "PATHS",
        "--dss-violation-messages",
        "PER_PATH",
        "--dss-violation-storage",
        "ORIGIN",
        "--dss-precondition-handling",
        "CPACHECKER",
      )
    assumeTrue(!output.contains("A fatal error has been detected")) { "MathSAT crashed: $output" }
    assertTrue(output.contains("SafetyResult Unsafe")) { output }
  }

  /**
   * The loop's blocks wait for each other to be sound, and the root's postcondition makes the loop
   * head forget the loop's states: a violation condition one unrolling short must still reach the
   * root.
   */
  @Test
  fun `CPAchecker's precondition handling finds a violation deep inside a loop`() {
    val verdict =
      dssVerdict(
        "counter_unsafe",
        "--dss-decomposition",
        "MERGE",
        "--dss-solver",
        "Z3:new",
        *cpacheckerOptions,
      )
    assertTrue(verdict.contains(expected("counter_unsafe"))) { verdict }
  }

  /**
   * The error needs the loop's other branch in the laps before it; without predicates, that
   * branch's node is covered where the two meet, and its path must still reach the root.
   */
  @Test
  fun `CPAchecker's options find a violation behind a covered branch`() {
    val verdict =
      dssVerdict(
        "branch_counter_unsafe",
        "--dss-decomposition",
        "MERGE",
        "--dss-solver",
        "Z3:new",
        *cpacheckerOptions,
      )
    assertTrue(verdict.contains(expected("branch_counter_unsafe"))) { verdict }
  }

  /** CPAchecker's DSS, as the `--dss-*` options emulate it. */
  private val cpacheckerOptions =
    arrayOf(
      "--dss-reset-precision",
      "--dss-start-state-atoms",
      "false",
      "--dss-violation-conditions",
      "GRAPH_PATHS",
      "--dss-cegar-refinement",
      "MULTI_SEQ",
      "--dss-violation-messages",
      "PER_PATH",
      "--dss-violation-storage",
      "ORIGIN",
      "--dss-origin-postcondition",
      "NO_CONDITIONS",
      "--dss-precondition-handling",
      "CPACHECKER",
      "--dss-new-origin-from-top",
    )

  @ParameterizedTest(name = "{0} on {1}")
  @MethodSource("options")
  fun `every option keeps the verdict`(options: List<String>, program: String) {
    assertTrue(dssVerdict(program, *options.toTypedArray()).contains(expected(program)))
  }

  @ParameterizedTest
  @EnumSource(Backend::class, names = ["CEGAR", "BMC", "KIND", "IMC", "KINDIMC", "BOUNDED"])
  fun `every checker backend finds the violation`(backend: Backend) {
    assertTrue(dssVerdict("unsafe", "--dss-checker-backends", backend.name).contains("Unsafe"))
  }

  @Test
  fun `a backend outside the DSS-compatible subset is rejected`() {
    val (output, thrown) = runDss("safe", "--dss-checker-backends", "OC")
    assertTrue(thrown != null && "OC" in output) { output }
  }

  /** Later tests in this JVM build their XCFAs with the global pass switches the CLI sets. */
  @Test
  fun `a CLI run leaves the global pass switches as it found them`() {
    val before = LbePass.defaultLevel
    LbePass.defaultLevel = LbePass.LbeLevel.NO_LBE
    try {
      runDss("safe")
      assertEquals(LbePass.LbeLevel.NO_LBE, LbePass.defaultLevel)
    } finally {
      LbePass.defaultLevel = before
    }
  }

  @Test
  fun `properties a pass reduces to error-location reachability are checked`() {
    assertTrue(
      dssVerdict("overflow_unsafe", property = "no-overflow").contains("SafetyResult Unsafe")
    )
    assertTrue(
      dssVerdict("assert_unsafe", property = "no-assertion-violation")
        .contains("SafetyResult Unsafe")
    )
  }

  @Test
  fun `termination is rejected`() {
    val (output, thrown) = runDss("safe", property = "termination")
    assertTrue(thrown != null && "not TERMINATION" in output) { output }
  }

  @ParameterizedTest
  @ValueSource(strings = ["safe", "unsafe"])
  fun `--loglevel INFO prints exactly one SafetyResult line, the DSS verdict`(program: String) {
    val (output, thrown) = runDss(program, "--loglevel", "INFO", debug = false)
    assertEquals(null, thrown)
    val resultLines = output.lines().filter { it.contains("SafetyResult") }
    assertEquals(1, resultLines.size) { "$resultLines" }
    assertTrue(resultLines.single().contains(expected(program))) { resultLines.single() }
  }

  @Test
  fun `a SAFE run writes location invariants that Theta validates`() {
    val witness = dssWitness("loop", "SEQUENTIAL")
    assertTrue(witness.contains("entry_type: 'invariant_set'")) { witness }
    assertTrue(witness.contains("location_invariant")) { witness }
    assertTrue(verdictWithWitness("loop", witness).contains("SafetyResult Safe"))
  }

  /** After inlining, every C function's statements see the variables of all the others. */
  @Test
  fun `invariants name only the variables in scope at their statement`() {
    val witness = dssWitness("inlined", "SEQUENTIAL")
    val invariants =
      Regex("""line: (\d+)\s+column: \d+\s+value: '(.*?)'\s+format""", RegexOption.DOT_MATCHES_ALL)
        .findAll(witness)
        .map { it.groupValues[1].toInt() to it.groupValues[2] }
        .toList()
    assertTrue(invariants.isNotEmpty()) { witness }
    for ((line, value) in invariants) {
      // `check` spans lines 4-9 of inlined.c, `main` lines 11-19
      val foreign = if (line < 10) listOf("x", "n") else listOf("c", "d")
      assertTrue(foreign.none { Regex("""\b$it\b""").containsMatchIn(value) }) { witness }
    }
    assertTrue(verdictWithWitness("inlined", witness).contains("SafetyResult Safe"))
  }

  /**
   * Bit-vector terms do not print as C with their meaning, so their conjuncts are left out. Not
   * validated: the STABLE portfolio does not terminate on this unbounded loop.
   */
  @Test
  fun `a SAFE run over bit-vectors still writes a correctness witness`() {
    val witness = dssWitness("bitwise", "SEQUENTIAL")
    assertTrue(witness.contains("entry_type: 'invariant_set'")) { witness }
  }

  /** Each worker process only knows its own blocks, so the trace is stitched from all of them. */
  @Test
  fun `an UNSAFE run of the process executor writes a stitched violation witness`() {
    val witness = dssWitness("loop_unsafe", "PROCESS")
    assertTrue(witness.contains("entry_type: 'violation_sequence'")) { witness }
    assertTrue(witness.contains("\\result == 3")) { witness }
    assertTrue(witness.contains("type: 'target'")) { witness }
    assertTrue(verdictWithWitness("loop_unsafe", witness).contains("SafetyResult Unsafe"))
  }

  /**
   * The memory is converted to arrays once, before the decomposition, so every block shares them.
   * Converted per block, a bounded checker's memory pass havocked the heap at the start of the loop
   * block, and as an aux variable in the condition that heap let the root reach it from any state
   * (a wrong UNSAFE).
   */
  @Test
  fun `blocks share the memory arrays, so a heap program is proven safe`() {
    val (output, thrown) = runDss("heap_list", *HEAP_SETTINGS)
    if (thrown != null) throw AssertionError(output, thrown)
    assertTrue(!output.contains("variables outside the program")) { output }
    val verdict = output.lines().lastOrNull { it.contains("SafetyResult") }.orEmpty()
    assertTrue(verdict.contains("SafetyResult Safe")) { verdict }
  }

  /** A heap over-read found through memory safety, which DSS checks as an error location. */
  @Test
  fun `a heap over-read is UNSAFE for valid-memsafety`() {
    val verdict = dssVerdict("heap_oob", *HEAP_SETTINGS, property = "valid-memsafety")
    assertTrue(verdict.contains("SafetyResult Unsafe")) { verdict }
  }

  /** The verdict line of a DSS run on [program] against `<property>.prp`. */
  private fun dssVerdict(
    program: String,
    vararg options: String,
    property: String = "unreach-call",
  ): String {
    val (output, thrown) = runDss(program, *options, property = property)
    if (thrown != null) throw AssertionError(output, thrown)
    return output.lines().lastOrNull { it.contains("SafetyResult") }.orEmpty()
  }

  /** The output of a DSS run on [program] against `<property>.prp`, and what it threw. */
  private fun runDss(
    program: String,
    vararg options: String,
    property: String = "unreach-call",
    debug: Boolean = true,
  ): Pair<String, Throwable?> {
    val temp = createTempDirectory()
    val captured = temp.resolve("stdout_stderr").toFile()
    var thrown: Throwable? = null
    try {
      PrintStream(BufferedOutputStream(FileOutputStream(captured)), true).use { ps ->
        val savedOut = System.out
        val savedErr = System.err
        System.setOut(ps)
        System.setErr(ps)
        try {
          runCli(
            arrayOf(
              "--backend",
              "DSS",
              *options,
              "--property",
              javaClass.getResource("/c/dss/$property.prp")!!.path,
              "--output-directory",
              temp.absolutePathString(),
              "--input",
              javaClass.getResource("/c/dss/$program.c")!!.path,
              "--stacktrace",
              *(if (debug) arrayOf("--debug") else emptyArray()),
            )
          )
        } catch (e: Exception) {
          thrown = e
        } finally {
          System.setOut(savedOut)
          System.setErr(savedErr)
        }
      }
      return captured.readText() to thrown
    } finally {
      temp.toFile().deleteRecursively()
    }
  }

  /**
   * The output of a DSS run on [program] in a JVM of its own: MathSAT's native library can crash
   * the JVM that loads it, which must not be the test JVM.
   */
  private fun runCliInChildJvm(program: String, vararg options: String): String {
    val java = ProcessHandle.current().info().command().orElse("java")
    val process =
      ProcessBuilder(
          java,
          "-Xss120m",
          "-cp",
          System.getProperty("java.class.path"),
          XcfaCli::class.java.name,
          "--backend",
          "DSS",
          *options,
          "--property",
          javaClass.getResource("/c/dss/unreach-call.prp")!!.path,
          "--input",
          javaClass.getResource("/c/dss/$program.c")!!.path,
          "--output",
          "NONE",
          "--loglevel",
          "RESULT",
        )
        .redirectErrorStream(true)
        .start()
    val output = process.inputStream.bufferedReader().readText()
    process.waitFor()
    return output
  }

  /** The SV-COMP witness of a DSS run on [program] with emergent27's settings. */
  private fun dssWitness(program: String, executor: String): String {
    val temp = createTempDirectory()
    try {
      runCli(
        arrayOf(
          "--svcomp",
          "--backend",
          "DSS",
          "--dss-executor",
          executor,
          "--dss-decomposition",
          "MIN_CUT_ABSORB_SELF_LOOPS",
          "--dss-checker-backends",
          "CEGAR,KIND",
          "--dss-checker-selection",
          "PRIORITY",
          "--property",
          javaClass.getResource("/c/dss/unreach-call.prp")!!.path,
          "--output-directory",
          temp.absolutePathString(),
          "--input",
          javaClass.getResource("/c/dss/$program.c")!!.path,
          "--stacktrace",
        )
      )
      return temp.resolve("witness.yml").toFile().readText()
    } finally {
      temp.toFile().deleteRecursively()
    }
  }

  /** The verdict line of the STABLE portfolio on [program] restricted by [witness]. */
  private fun verdictWithWitness(program: String, witness: String): String {
    val temp = createTempDirectory()
    val witnessFile = temp.resolve("witness.yml").toFile().apply { writeText(witness) }
    val captured = temp.resolve("stdout_stderr").toFile()
    try {
      PrintStream(BufferedOutputStream(FileOutputStream(captured)), true).use { ps ->
        val savedOut = System.out
        System.setOut(ps)
        try {
          runCli(
            arrayOf(
              "--svcomp",
              "--portfolio",
              "STABLE",
              "--property",
              javaClass.getResource("/c/dss/unreach-call.prp")!!.path,
              "--witness",
              witnessFile.absolutePath,
              "--output-directory",
              temp.resolve("validation").absolutePathString(),
              "--input",
              javaClass.getResource("/c/dss/$program.c")!!.path,
            )
          )
        } finally {
          System.setOut(savedOut)
        }
      }
      return captured.readLines().lastOrNull { it.contains("SafetyResult") }.orEmpty()
    } finally {
      temp.toFile().deleteRecursively()
    }
  }
}

/**
 * `XcfaCli.main` in this JVM. The CLI sets global pass switches from its config and, as a process
 * would exit, never resets them; later tests here would build their XCFAs with them.
 */
private fun runCli(args: Array<String>) {
  val lbe = LbePass.defaultLevel
  val coi = StaticCoiPass.enabled
  val ptrSize = PtrSizeToMemoryPass.enabled
  val dataRace = DataRaceToReachabilityPass.enabled
  val spinLoops = SpinLoopEffectPass.ENABLED
  val few = FetchExecuteWriteback.enabled
  try {
    XcfaCli.main(args)
  } finally {
    LbePass.defaultLevel = lbe
    StaticCoiPass.enabled = coi
    PtrSizeToMemoryPass.enabled = ptrSize
    DataRaceToReachabilityPass.enabled = dataRace
    SpinLoopEffectPass.ENABLED = spinLoops
    FetchExecuteWriteback.enabled = few
  }
}
