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

import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.inttype.IntExprs.Add
import hu.bme.mit.theta.core.type.inttype.IntExprs.Eq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntExprs.Leq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Neg
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig.ArithmeticType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.xcfa.ExactCPrinter
import java.math.BigInteger
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertNull
import org.junit.jupiter.api.Test

/** The printed C expressions have the value of the Theta expression. */
class ExactCPrinterTest {

  companion object {
    private val xDecl = Var("main::x", Int())
    private val x = xDecl.ref
    private val yDecl = Var("main::y", Int())
    private val y = yDecl.ref

    private val parseContext =
      ParseContext().apply {
        arithmetic = ArithmeticType.integer
        metadata.create(xDecl.name, "cName", "x")
        metadata.create(x, "cType", CComplexType.getSignedInt(this))
        metadata.create(yDecl.name, "cName", "y")
        metadata.create(y, "cType", CComplexType.getUnsignedLongLong(this))
      }

    private fun print(expr: Expr<BoolType>) =
      ExactCPrinter(mapOf(xDecl to "x", yDecl to "y"), parseContext).print(expr)
  }

  @Test
  fun testUnsignedValuesAreNotComparedWithNegativeOnes() {
    assertEquals("(((unsigned long long)y) <= (5LL - 2LL))", print(Leq(Add(y, Int(-5)), Int(-2))))
    assertNull(print(Eq(x, y)))
  }

  @Test
  fun testNegationStaysInTheRangeOfItsType() {
    val limit = Int(BigInteger.TWO.pow(63))
    assertEquals(
      "((-9223372036854775807LL - 1) <= ((long long)x))",
      print(Leq(Int(-limit.value), x)),
    )
    assertNull(print(Leq(Neg(limit), x)))
    assertNull(print(Eq(y, Neg(Int(-limit.value)))))
  }
}
