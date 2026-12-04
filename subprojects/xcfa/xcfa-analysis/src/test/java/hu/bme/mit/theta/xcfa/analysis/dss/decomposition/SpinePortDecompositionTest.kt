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
package hu.bme.mit.theta.xcfa.analysis.dss.decomposition

import hu.bme.mit.theta.core.type.inttype.IntExprs.*
import hu.bme.mit.theta.xcfa.model.*
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

class SpinePortDecompositionTest {

  /** A branch at X: a short checked arm, and a long arm with a checked loop; both join at Y. */
  private fun branchAroundLoop() =
    xcfa("branch-around-loop") {
        procedure("main") {
          "x" type Int()
          "n" type Int()
          (init to "check1") { havoc("x") }
          ("check1" to "fail") { assume("(< x 0)") }
          ("check1" to "X") { assume("(>= x 0)") }
          ("X" to "short1") { assume("(< x 3)") }
          ("short1" to "fail") { assume("(= x 2)") }
          ("short1" to "short2") { assume("(/= x 2)") }
          ("short2" to "Y") { "x" assign "(+ x 1)" }
          ("X" to "pre") { assume("(>= x 3)") }
          ("pre" to "loophead") { havoc("n") }
          ("loophead" to "body") { assume("(< x n)") }
          ("body" to "fail") { assume("(= x 100)") }
          ("body" to "loophead") { "x" assign "(+ x 1)" }
          ("loophead" to "after") { assume("(>= x n)") }
          ("after" to "Y") { "x" assign "(+ x 1)" }
          ("Y" to "check2") { "x" assign "(+ x 1)" }
          ("check2" to "fail") { assume("(< x 0)") }
          ("check2" to final) { assume("(>= x 0)") }
          ("fail" to err) { nop() }
        }
      }
      .procedures
      .single()

  @Test
  fun `a branch region larger than a block becomes one block per arm`() {
    val procedure = branchAroundLoop()
    val graph = SpinePortDecomposition(blockCount = 12).decompose(procedure)
    graph.checkConsistency()

    // both arms start at X as blocks of their own, and the graph has no cycle
    val fromX = graph.blocks.filter { it.initialLocation.name == "X" }
    assertEquals(2, fromX.size) {
      graph.blocks
        .map { "${it.id}: ${it.initialLocation.name}..${it.finalLocation.name}" }
        .toString()
    }
    assertEquals(0, graph.getStatistics().cyclicSccs)
    assertEquals(1, graph.blocks.count { it.isRoot })
    // the loop is inside one block, which neither starts nor ends at the loop head
    val loop =
      graph.blocks.single { block ->
        block.edges.any { it.source.name == "body" && it.target.name == "loophead" }
      }
    assertTrue(loop.initialLocation.name != "loophead" && loop.finalLocation.name != "loophead")
    // every edge is in a block, and every block with a failing check holds the error
    val covered = graph.blocks.flatMapTo(hashSetOf()) { it.edges }
    assertTrue(procedure.edges.all { it in covered })
    for (block in graph.blocks) {
      if (block.edges.any { it.target.name == "fail" }) assertTrue(block.locations.any { it.error })
    }
    // apart from the error-only part, no edge belongs to two blocks
    val errorOnly = LinearBlockDecomposition.errorOnlyLocations(procedure)
    val owned = graph.blocks.flatMap { block -> block.edges.filter { it.target !in errorOnly } }
    assertEquals(owned.size, owned.toSet().size)
  }

  @Test
  fun `with one block per procedure, the branch region is not split`() {
    val procedure = branchAroundLoop()
    val graph = SpinePortDecomposition(blockCount = 1).decompose(procedure)
    graph.checkConsistency()
    assertTrue(graph.blocks.none { it.initialLocation.name == "X" })
  }
}
