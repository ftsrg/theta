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

import hu.bme.mit.theta.analysis.expl.ExplPrec
import hu.bme.mit.theta.analysis.pred.PredPrec
import hu.bme.mit.theta.common.logging.NullLogger
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.inttype.IntExprs.Eq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.xcfa.cli.params.SpecBackendConfig
import hu.bme.mit.theta.xcfa.cli.params.SpecFrontendConfig
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Test

class PrecReuseTest {

  private val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
  private val parseContext = ParseContext()
  private val logger = NullLogger.getInstance()

  private val x = Var("main::x", Int())

  private fun roundTrip(prec: PredPrec): PredPrec {
    val serializer = GenericPredPrecSerializer()
    val serialized = serializer.serialize(prec, config, parseContext, logger)
    return serializer.parse(serialized, prec.usedVars, parseContext, logger)
  }

  @Test
  fun dereferencesSurviveTheGenericFormat() {
    val deref = Dereference.of(x.ref, Int(1), Int()).withUniquenessExpr(Int(0))
    val prec = PredPrec.of(listOf(Eq(deref, Int(5)), Eq(x.ref, Int(3))))
    assertEquals(prec, roundTrip(prec))
  }

  @Test
  fun predicatesOverUnknownVariablesAreSkipped() {
    val serializer = GenericPredPrecSerializer()
    val prec = PredPrec.of(Eq(x.ref, Int(3)))
    val serialized = serializer.serialize(prec, config, parseContext, logger)
    assertEquals(PredPrec.of(), serializer.parse(serialized, listOf(), parseContext, logger))
  }

  @Test
  fun emptyPrecisions() {
    assertEquals(PredPrec.of(), roundTrip(PredPrec.of()))
    val serializer = GenericExplPrecSerializer()
    val serialized = serializer.serialize(ExplPrec.empty(), config, parseContext, logger)
    assertEquals(ExplPrec.empty(), serializer.parse(serialized, listOf(x), parseContext, logger))
  }
}
