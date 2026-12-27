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

import hu.bme.mit.theta.c2xcfa.getBoolExpressionFromC
import hu.bme.mit.theta.common.logging.NullLogger
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.model.ImmutableValuation
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.inttype.IntExprs.Add
import hu.bme.mit.theta.core.type.inttype.IntExprs.Div
import hu.bme.mit.theta.core.type.inttype.IntExprs.Eq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntExprs.Leq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Lt
import hu.bme.mit.theta.core.type.inttype.IntExprs.Mod
import hu.bme.mit.theta.core.type.inttype.IntExprs.Mul
import hu.bme.mit.theta.core.type.inttype.IntExprs.Neg
import hu.bme.mit.theta.core.type.inttype.IntExprs.Rem
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig.ArithmeticType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CPointer
import hu.bme.mit.theta.xcfa.ExactCPrinter
import java.math.BigInteger
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertNull
import org.junit.jupiter.api.Test
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.MethodSource

/** The printed C expressions have the value of the Theta expression, also for division. */
class ExactCPrinterTest {

  companion object {
    private val xDecl = Var("main::x", Int())
    private val x = xDecl.ref
    private val yDecl = Var("main::y", Int())
    private val y = yDecl.ref
    private val two32 = Int(BigInteger.TWO.pow(32))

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

    @JvmStatic
    fun divisions(): List<Expr<BoolType>> =
      listOf(
        Eq(Mod(x, Int(3)), Int(2)),
        Eq(Rem(x, Int(3)), Int(1)),
        Eq(Div(x, Int(3)), Int(-2)),
        Eq(Div(Mod(x, Int(5)), Int(2)), Int(1)),
        Leq(Mod(Add(x, Int(-1)), two32), Int(5)),
        Eq(Div(Add(x, Int(1)), two32), Int(-1)),
        Leq(Mod(Mul(Add(x, Int(9)), two32, y), Int(BigInteger.TWO.pow(64))), Int(5)),
        Leq(Mod(Mul(y, y, x), two32), Int(9)),
        Leq(Add(y, Int(-5)), Int(-2)),
        Lt(Int(0), Div(y, Int(2))),
        Eq(Mod(y, Int(3)), Int(1)),
      )
  }

  @ParameterizedTest
  @MethodSource("divisions")
  fun testDivisionsKeepTheirValue(expr: Expr<BoolType>) {
    val printed = print(expr)!!
    val parsed =
      getBoolExpressionFromC(
        printed,
        parseContext,
        false,
        false,
        NullLogger.getInstance(),
        listOf(xDecl, yDecl),
      )
    for (x in -8..8) for (y in 0..8) {
      val valuation = ImmutableValuation.builder().put(xDecl, Int(x)).put(yDecl, Int(y)).build()
      assertEquals(expr.eval(valuation), ExprUtils.simplify(parsed, valuation)) {
        "$expr -> $printed at $x, $y"
      }
    }
  }

  @Test
  fun testWraparoundIsPrintedAsConversion() {
    assertEquals(
      "(((long long)(unsigned int)(((long long)x) + 1LL)) <= 5LL)",
      print(Leq(Mod(Add(x, Int(1)), two32), Int(5))),
    )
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

  @Test
  fun testPointersAreOnlyComparedWithPointersAndNull() {
    val pointer = Var("main::p", Int())
    parseContext.metadata.create(pointer.ref, "cType", CPointer(null, null, parseContext))
    val printer = ExactCPrinter(mapOf(xDecl to "x", pointer to "p"), parseContext)
    assertEquals("(((void *)p) == ((void *)0))", printer.print(Eq(pointer.ref, Int(0))))
    assertNull(printer.print(Eq(pointer.ref, Int(5))))
    assertNull(printer.print(Eq(pointer.ref, x)))
  }

  @Test
  fun testPossibleDivisionByZeroIsNotPrinted() {
    assertNull(print(Eq(Mod(Int(5), x), Int(2))))
    assertNull(print(Eq(Div(Int(5), x), Int(2))))
  }
}
