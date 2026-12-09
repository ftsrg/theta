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

import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.analysis.monolithic.XcfaSingleThreadToMonolithicAdapter
import hu.bme.mit.theta.xcfa.model.*
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertTrue
import org.junit.jupiter.api.Test

/** A DSS block reads its postcondition at its exit, so block encoding must keep that location. */
class BlockEncodingExitTest {

  /** A block whose exit is a dead end, or (with [exitEntersError]) only enters the error. */
  private fun block(exitEntersError: Boolean): XCFA =
    xcfa("block") {
      val main =
        procedure("main") {
          "x" type Int()
          (init to "check") { "x" assign "0" }
          ("check" to err) { assume("(> x 5)") }
          ("check" to "body") { assume("(<= x 5)") }
          ("body" to "exit") { "x" assign "(+ x 1)" }
          if (exitEntersError) ("exit" to err) { assume("false") }
        }
      main.start()
    }

  private fun reachesExit(xcfa: XCFA, keepExits: Boolean): Boolean {
    val adapter =
      XcfaSingleThreadToMonolithicAdapter(
        xcfa,
        XcfaProperty(ErrorDetection.ERROR_LOCATION),
        ParseContext(),
        blockEncoding = true,
        blockEncodingKeepsExits = keepExits,
      )
    val procedure = adapter.model.procedures.single()
    val exit = procedure.locs.singleOrNull { it.name == "exit" } ?: return false
    val reached = hashSetOf(procedure.initLoc)
    val waitlist = ArrayDeque(listOf(procedure.initLoc))
    while (waitlist.isNotEmpty()) {
      for (edge in waitlist.removeFirst().outgoingEdges) {
        if (reached.add(edge.target)) waitlist.addLast(edge.target)
      }
    }
    return exit in reached
  }

  @Test
  fun `a dead-end exit is kept and reachable only when exits are kept`() {
    assertTrue(reachesExit(block(exitEntersError = false), keepExits = true))
    assertFalse(reachesExit(block(exitEntersError = false), keepExits = false))
  }

  @Test
  fun `an exit that only enters the error is not merged away when exits are kept`() {
    assertTrue(reachesExit(block(exitEntersError = true), keepExits = true))
    assertFalse(reachesExit(block(exitEntersError = true), keepExits = false))
  }
}
