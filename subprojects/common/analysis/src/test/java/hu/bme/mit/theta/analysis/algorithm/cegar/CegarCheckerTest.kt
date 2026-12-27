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
package hu.bme.mit.theta.analysis.algorithm.cegar

import hu.bme.mit.theta.analysis.EmptyCex
import hu.bme.mit.theta.analysis.algorithm.EmptyProof
import hu.bme.mit.theta.analysis.pred.PredPrec
import hu.bme.mit.theta.analysis.utils.PrecCache
import hu.bme.mit.theta.common.visualization.Graph
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Test

class CegarCheckerTest {

  @Test
  fun initialPrecisionIsStoredIfTheFirstRefinementFails() {
    val abstractor =
      object : Abstractor<PredPrec, EmptyProof> {
        override fun createProof() = EmptyProof.getInstance()

        override fun check(proof: EmptyProof, prec: PredPrec) = AbstractorResult.unsafe()
      }
    val refiner =
      Refiner<PredPrec, EmptyProof, EmptyCex> { _, _ -> throw IllegalStateException("solver") }
    val stored = mutableListOf<Any?>()
    PrecCache.register { stored.add(PrecCache.get()) }

    val checker = CegarChecker.create(abstractor, refiner) { Graph("", "") }

    assertThrows(IllegalStateException::class.java) { checker.check(PredPrec.of()) }
    assertEquals(listOf<Any?>(PredPrec.of()), stored)
  }
}
