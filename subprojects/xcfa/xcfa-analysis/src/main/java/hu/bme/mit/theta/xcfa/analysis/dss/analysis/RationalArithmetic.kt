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
package hu.bme.mit.theta.xcfa.analysis.dss.analysis

import java.math.BigInteger

/** The nonzero rows of [rows]' reduced row echelon form. */
internal fun rowReduce(rows: List<List<Rational>>): List<List<Rational>> {
  if (rows.isEmpty()) return emptyList()
  val matrix = rows.map { it.toMutableList() }.toMutableList()
  val width = matrix[0].size
  var pivotRow = 0
  for (col in 0 until width) {
    val found = (pivotRow until matrix.size).firstOrNull { matrix[it][col].signum != 0 } ?: continue
    matrix[pivotRow] = matrix[found].also { matrix[found] = matrix[pivotRow] }
    val pivot = matrix[pivotRow][col]
    matrix[pivotRow] = matrix[pivotRow].map { it / pivot }.toMutableList()
    for (r in matrix.indices) {
      if (r == pivotRow || matrix[r][col].signum == 0) continue
      val factor = matrix[r][col]
      matrix[r] =
        matrix[r].indices.map { matrix[r][it] - factor * matrix[pivotRow][it] }.toMutableList()
    }
    pivotRow++
    if (pivotRow == matrix.size) break
  }
  return matrix.take(pivotRow)
}

/** An exact rational with a positive denominator, in lowest terms. */
internal class Rational private constructor(val num: BigInteger, val den: BigInteger) :
  Comparable<Rational> {

  companion object {
    val ZERO = Rational(BigInteger.ZERO, BigInteger.ONE)
    val ONE = Rational(BigInteger.ONE, BigInteger.ONE)

    fun of(num: BigInteger, den: BigInteger = BigInteger.ONE): Rational {
      require(den.signum() != 0)
      val gcd = num.gcd(den)
      val sign = if (den.signum() < 0) BigInteger.ONE.negate() else BigInteger.ONE
      return Rational(num / gcd * sign, den / gcd * sign)
    }
  }

  val signum: Int
    get() = num.signum()

  operator fun plus(other: Rational) = of(num * other.den + other.num * den, den * other.den)

  operator fun minus(other: Rational) = this + -other

  operator fun unaryMinus() = Rational(num.negate(), den)

  operator fun times(other: Rational) = of(num * other.num, den * other.den)

  operator fun div(other: Rational) = of(num * other.den, den * other.num)

  override fun compareTo(other: Rational) = (num * other.den).compareTo(other.num * den)

  override fun equals(other: Any?) = other is Rational && num == other.num && den == other.den

  override fun hashCode() = 31 * num.hashCode() + den.hashCode()

  override fun toString() = if (den == BigInteger.ONE) "$num" else "$num/$den"
}
