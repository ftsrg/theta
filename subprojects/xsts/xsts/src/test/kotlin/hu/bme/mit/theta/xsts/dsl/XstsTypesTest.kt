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
package hu.bme.mit.theta.xsts.dsl

import hu.bme.mit.theta.core.model.ImmutableValuation
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.abstracttype.EqExpr
import hu.bme.mit.theta.core.type.bvtype.BvLitExpr
import hu.bme.mit.theta.core.type.fptype.FpAssignExpr
import hu.bme.mit.theta.core.type.fptype.FpLitExpr
import hu.bme.mit.theta.core.type.rattype.RatExprs.Rat
import hu.bme.mit.theta.core.utils.BvUtils
import hu.bme.mit.theta.xsts.XSTS
import java.math.BigInteger
import org.antlr.v4.runtime.misc.ParseCancellationException
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertFalse
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Test
import org.junit.jupiter.params.ParameterizedTest
import org.junit.jupiter.params.provider.ValueSource

class XstsTypesTest {

  private fun parse(decls: String, trans: String = "", prop: String = "true"): XSTS =
    XstsDslManager.createXsts("$decls\ntrans { $trans }\ninit {}\nenv {}\nprop { $prop }\n")

  private fun initValue(decl: String): Expr<*> {
    val init = parse(decl).initFormula
    check(init is FpAssignExpr || init is EqExpr<*>) { "Unexpected init formula $init" }
    return init.ops[1]
  }

  private fun bits(lit: FpLitExpr): BigInteger {
    val exponent = BvUtils.neutralBvLitExprToBigInteger(lit.exponent)
    val significand = BvUtils.neutralBvLitExprToBigInteger(lit.significand)
    val sign = if (lit.hidden) BigInteger.ONE else BigInteger.ZERO
    return sign
      .shiftLeft(lit.exponent.type.size + lit.significand.type.size)
      .or(exponent.shiftLeft(lit.significand.type.size))
      .or(significand)
  }

  @ParameterizedTest
  @ValueSource(
    strings =
      [
        "0.0",
        "0.1",
        "1.0",
        "123456.789",
        "3.4028235e38",
        "3.5e38",
        "1.17549435e-38",
        "2.5e-40",
        "1.4e-45",
        "0.7e-45",
        "1.0e-46",
      ]
  )
  fun `decimal literals round to the nearest fp value`(literal: String) {
    val single = initValue("var x : fp[8,24] = $literal") as FpLitExpr
    assertEquals(
      BigInteger.valueOf(java.lang.Float.floatToRawIntBits(literal.toFloat()).toLong()),
      bits(single),
    )
    val double = initValue("var x : fp[11,53] = $literal") as FpLitExpr
    assertEquals(
      BigInteger(
        java.lang.Long.toUnsignedString(java.lang.Double.doubleToRawLongBits(literal.toDouble()))
      ),
      bits(double),
    )
  }

  @Test
  fun `integer literals in fp context are fp`() {
    val lit = initValue("var x : fp[8,24] = 3") as FpLitExpr
    assertEquals(BigInteger.valueOf(java.lang.Float.floatToRawIntBits(3.0f).toLong()), bits(lit))
  }

  @Test
  fun `decimals are exact rationals`() {
    assertEquals(Rat(3, 4), initValue("var r : rational = 0.75"))
    assertEquals(
      Rat(-125, 1),
      initValue("var r : rational = -1.25e2").eval(ImmutableValuation.empty()),
    )
    assertEquals(Rat(1, 1000), initValue("var r : rational = 1.0e-3"))
    assertEquals(Rat(5, 1), initValue("var r : rational = 5"))
  }

  @Test
  fun `bitvector literal bases agree`() {
    val expected = BvUtils.bigIntegerToNeutralBvLitExpr(BigInteger.valueOf(255), 8)
    for (lit in listOf("8'd-1", "8'd255", "8'xff", "8'b11111111")) {
      assertEquals(expected, initValue("var b : bv[8] = $lit") as BvLitExpr, lit)
    }
  }

  @Test
  fun `fp declaration initializers are bitwise assignments`() {
    val init = parse("var x : fp[8,24] = nan").initFormula
    assert(init is FpAssignExpr) { "Expected FpAssignExpr, got $init" }
  }

  @ParameterizedTest
  @ValueSource(
    strings =
      [
        "var b : bv[8] = 8'd1|b < 8'd2",
        "var b : bv[8] = 8'd1|b / 8'd2 == b",
        "var b : bv[8] = 8'd256|true",
        "var b : bv[8] = 8'd-129|true",
        "var x : fp[8,24] = 1.0|fpisnan(nan)",
        "var x : fp[8,24] = 1.0|fpabs[RTZ](x) == x",
        "var x : fp[8,24] = 1.0|fpadd[XYZ](x, x) == x",
        "var x : fp[8,24] = 1.0|x % 2.0 == x",
        "var r : rational = 1.0|r % 2 == r",
        "var r : rational = 1.0|r rem 2 == r",
        "var i : integer = 1.5|true",
        "var y : fp[8,24] = 1.0\nvar x : fp[11,53] = y|true",
      ]
  )
  fun `ill-typed models are rejected`(input: String) {
    val (decls, prop) = input.split("|")
    val e = assertThrows(Exception::class.java) { parse(decls, prop = prop) }
    assertFalse(e is ParseCancellationException, "Expected a type error, got a syntax error")
  }

  @Test
  fun `assignments infer literal types from the variable`() {
    parse(
      "var x : fp[8,24] = 0.0\nvar r : rational = 0.0\nvar a : [integer] -> fp[11,53] = [<integer>default <- nan]",
      "x := -inf; x := x + 1; r := 1 / 3; a[0] := 0.5; a := a[1 <- inf];",
    )
  }
}
