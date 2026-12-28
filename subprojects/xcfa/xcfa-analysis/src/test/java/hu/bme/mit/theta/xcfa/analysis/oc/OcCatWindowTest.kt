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
package hu.bme.mit.theta.xcfa.analysis.oc

import hu.bme.mit.theta.xcfa.analysis.oc.Cat.co
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.fr
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.po
import hu.bme.mit.theta.xcfa.analysis.oc.Cat.rf
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Test

class OcCatWindowTest {

  @Test
  fun windowsOfTheModels() {
    val expected =
      mapOf(
        OcCatModels.SC to WindowState.LAST_WRITES,
        OcCatModels.TSO to WindowState.PENDING,
        OcCatModels.WR to WindowState.PENDING,
        OcCatModels.WSC to WindowState.OWN_STATE,
        OcCatModels.PSO to WindowState.OWN_STATE,
        OcCatModels.RR to WindowState.OWN_STATE,
        OcCatModels.RW to WindowState.OWN_STATE,
        OcCatModels.WW to WindowState.OWN_STATE,
        OcCatModels.RMO to WindowState.OWN_STATE,
        OcCatModels.ALPHA to WindowState.OWN_STATE,
        OcCatModels.RC11 to WindowState.OWN_STATE,
        OcCatModels.RC11_CAT to WindowState.OWN_STATE,
      )
    expected.forEach { (model, window) -> assertEquals(window, model.window, model.name) }
  }

  @Test
  fun unitsAreIndivisibleOnlyUnderOrderedCommunication() {
    val divisible = setOf(OcCatModels.RC11, OcCatModels.RC11_CAT)
    listOf(
        OcCatModels.SC,
        OcCatModels.WSC,
        OcCatModels.TSO,
        OcCatModels.PSO,
        OcCatModels.RR,
        OcCatModels.RW,
        OcCatModels.WW,
        OcCatModels.WR,
        OcCatModels.RMO,
        OcCatModels.ALPHA,
      )
      .plus(divisible)
      .forEach { assertEquals(it !in divisible, it.indivisibleUnits, it.name) }
  }

  @Test
  fun valueInvariantsOnlyWithoutThinAir() {
    val thinAir = setOf(OcCatModels.PSO, OcCatModels.RW, OcCatModels.WW, OcCatModels.RMO)
    listOf(
        OcCatModels.SC,
        OcCatModels.WSC,
        OcCatModels.TSO,
        OcCatModels.RR,
        OcCatModels.WR,
        OcCatModels.ALPHA,
        OcCatModels.RC11,
        OcCatModels.RC11_CAT,
      )
      .plus(thinAir)
      .forEach { assertEquals(it !in thinAir, it.noThinAir, it.name) }
  }

  @Test
  fun differenceFromReadFromIsNotDownwardClosed() {
    val model = cat("NoRf") { acyclic((po - rf) or rf or co or fr) }
    assertEquals(false, model.downwardClosed)
    assertEquals(null, model.window)
  }
}
