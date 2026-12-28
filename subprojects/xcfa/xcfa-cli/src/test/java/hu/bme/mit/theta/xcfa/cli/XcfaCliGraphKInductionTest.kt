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
package hu.bme.mit.theta.xcfa.cli

import hu.bme.mit.theta.xcfa.cli.XcfaCli.Companion.main
import java.io.BufferedOutputStream
import java.io.FileOutputStream
import java.io.PrintStream
import java.util.stream.Stream
import kotlin.io.path.absolutePathString
import kotlin.io.path.createTempDirectory
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.Arguments
import org.junit.jupiter.params.provider.MethodSource

/**
 * Graph k-induction of the OC checker on unbounded loops: the base case alone never proves these
 * programs, so a Safe verdict rests on the step case. "Unknown" marks a program the step case must
 * not prove under the model: message passing under RC11 is safe, but only because of the writes
 * before the cut, which a sound step case reads as arbitrary. The counter exceeds its bound only
 * after more rounds than the base case unrolls, so no verdict is right there.
 */
class XcfaCliGraphKInductionTest {
  companion object {
    @JvmStatic
    fun tasks(): Stream<Arguments> =
      listOf(
          Arguments.of("handoff.c", "SC", "Safe"),
          Arguments.of("handoff_bug.c", "SC", "Unsafe"),
          Arguments.of("handoff_bug.c", "TSO", "Unsafe"),
          Arguments.of("handoff_bug.c", "RC11", "Unsafe"),
          Arguments.of("message_passing.c", "SC", "Safe"),
          Arguments.of("message_passing.c", "TSO", "Safe"),
          Arguments.of("message_passing.c", "RC11", "Unknown"),
          Arguments.of("counter.c", "SC", "Unknown"),
          Arguments.of("counter.c", "TSO", "Unknown"),
          Arguments.of("counter.c", "RC11", "Unknown"),
          Arguments.of("bounded_counter.c", "SC", "Safe"),
          Arguments.of("bounded_counter.c", "TSO", "Safe"),
          Arguments.of("bounded_counter.c", "RC11", "Safe"),
        )
        .stream()
  }

  @ParameterizedTest
  @MethodSource("tasks")
  fun testVerdict(file: String, model: String, expected: String) {
    val dir = "/c/graph-k-induction"
    val params =
      arrayOf(
        "--input-type",
        "C",
        "--input",
        javaClass.getResource("$dir/$file")!!.path,
        "--property",
        javaClass.getResource("$dir/unreach-call.prp")!!.path,
        "--backend",
        "OC",
        "--oc-decision-procedure",
        "IDL",
        "--lbe",
        "NO_LBE",
        "--oc-memory-model",
        model,
        "--oc-k-induction",
        "true",
        "--oc-unroll-start",
        "1",
        "--oc-unroll-end",
        "6",
        "--stacktrace",
        "--debug",
        "--output-directory",
        createTempDirectory().absolutePathString(),
      )
    val verdict = runCatchingOutput(params).lines().lastOrNull { "SafetyResult" in it } ?: ""
    val decided = listOf("Safe", "Unsafe").filter { "SafetyResult $it" in verdict }
    assertTrue(decided == listOf(expected).filter { it != "Unknown" }) {
      "$file ($model): $verdict"
    }
  }

  private fun runCatchingOutput(params: Array<String>): String {
    val output = createTempDirectory().resolve("stdout_stderr_combined").toFile()
    PrintStream(BufferedOutputStream(FileOutputStream(output)), true).use { ps ->
      val savedSysOut = System.out
      val savedSysErr = System.err
      System.setOut(ps)
      System.setErr(ps)
      try {
        // an undecided run throws instead of exiting; the verdict check below rejects it if
        // unexpected
        runCatching { main(params) }.exceptionOrNull()?.printStackTrace()
      } finally {
        System.setOut(savedSysOut)
        System.setErr(savedSysErr)
        print(output.readText())
      }
    }
    return output.readText()
  }
}
