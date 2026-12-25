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
package hu.bme.mit.theta.c2xcfa

import hu.bme.mit.theta.common.logging.NullLogger
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.model.ImmutableValuation
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig.ArithmeticType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import org.junit.jupiter.api.Assertions.assertEquals
import org.junit.jupiter.api.Assertions.assertThrows
import org.junit.jupiter.api.Test

/** Bitwise operators of expressions outside of programs have their exact value over integers. */
class IntegerBitwiseTest {

  private val x = Var("x", Int())
  private val u = Var("u", Int())
  private val parseContext =
    ParseContext().apply {
      arithmetic = ArithmeticType.integer
      metadata.create(x.ref, "cType", CComplexType.getSignedInt(this))
      metadata.create(u.ref, "cType", CComplexType.getUnsignedInt(this))
    }

  private fun parse(value: String) =
    getExpressionFromC(value, parseContext, false, false, NullLogger.getInstance(), listOf(x, u))

  private fun check(value: String, expected: (Int, UInt) -> Number) {
    val expr = parse(value)
    for (i in listOf(Int.MIN_VALUE, -13, -2, -1, 0, 1, 2, 3, 6, 77, Int.MAX_VALUE)) {
      val valuation =
        ImmutableValuation.builder()
          .put(x, Int(i))
          .put(u, Int(i.toUInt().toLong().toBigInteger()))
          .build()
      val actual = (ExprUtils.simplify(expr, valuation) as IntLitExpr).value.toLong()
      assertEquals(expected(i, i.toUInt()).toLong(), actual) { "$value for $i: $expr" }
    }
  }

  @Test
  fun shiftsByConstants() {
    check("x >> 3") { x, _ -> x shr 3 }
    check("u >> 3") { _, u -> (u shr 3).toLong() }
    check("u << 3") { _, u -> (u shl 3).toLong() }
    check("(x & 7) << 2") { x, _ -> (x and 7) shl 2 }
    check("u >> 1 >> 2") { _, u -> (u shr 3).toLong() }
  }

  @Test
  fun constantMasks() {
    check("x & 1") { x, _ -> x and 1 }
    check("x & 44") { x, _ -> x and 44 }
    check("x & -7") { x, _ -> x and -7 }
    check("4 | x") { x, _ -> x or 4 }
    check("u ^ 5") { _, u -> (u xor 5u).toLong() }
    check("~x") { x, _ -> x.inv() }
    check("~u") { _, u -> u.inv().toLong() }
  }

  @Test
  fun singleBits() {
    check("(~(x >> 1 & 1) & 1) & (u & 1)") { x, _ -> ((x shr 1).inv() and 1) and (x and 1) }
    check("(x < 0) | (u >> 2 & 1)") { x, _ -> (if (x < 0) 1 else 0) or (x shr 2 and 1) }
    check("(x < 0) ^ (u & 1)") { x, _ -> (if (x < 0) 1 else 0) xor (x and 1) }
  }

  @Test
  fun otherOperandsAreRejected() {
    for (value in listOf("x & u", "x | u", "x << u", "u >> 32")) {
      assertThrows(IllegalStateException::class.java) { parse(value) }
    }
  }
}
