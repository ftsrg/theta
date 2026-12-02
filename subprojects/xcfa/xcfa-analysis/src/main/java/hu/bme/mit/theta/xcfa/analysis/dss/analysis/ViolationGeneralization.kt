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

import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import java.math.BigInteger

/**
 * GSpacer's global guidance (Krishnan et al., FMSD 2024) for violation conditions: cubes of one
 * shape whose numbers keep drifting are covered by their widened convex hull, or by the cube
 * without its drifting literals. The result is a *may* condition, only ever a probe target.
 */
class ViolationGeneralizer(private val gas: Int, private val minClusterSize: Int = 2) {

  init {
    require(gas > 0 && minClusterSize >= 2)
  }

  /** A probe target for the conditions received together, from the clusters [keys]. */
  class Generalization
  internal constructor(
    val condition: Expr<BoolType>,
    internal val candidates: Map<ClusterKey, Expr<BoolType>>,
  )

  internal data class ClusterKey(val sender: String, val shape: List<Any>)

  /** Distinct bound vectors per shape, in arrival order. */
  private val clusters = HashMap<ClusterKey, MutableList<List<BigInteger>>>()
  private val gasLeft = HashMap<ClusterKey, Int>()
  private val failedCandidates = HashMap<ClusterKey, MutableSet<Expr<BoolType>>>()

  fun record(sender: String, condition: Expr<BoolType>) {
    for (cube in normalizedCubes(condition) ?: return) {
      val points = clusters.getOrPut(ClusterKey(sender, cube.shape)) { mutableListOf() }
      if (cube.bounds !in points) points += cube.bounds
    }
  }

  /**
   * A generalization of the [received] conditions, or null if no cluster qualifies. [isUnsat]
   * decides the usefulness checks; an undecided query must throw, which skips the generalization.
   */
  fun generalize(
    received: List<Pair<String, Expr<BoolType>>>,
    isUnsat: (Expr<BoolType>) -> Boolean,
  ): Generalization? {
    val exact = Or(received.map { it.second })
    val chosen = LinkedHashMap<ClusterKey, Expr<BoolType>>()
    for ((sender, condition) in received) {
      for (cube in normalizedCubes(condition) ?: continue) {
        val key = ClusterKey(sender, cube.shape)
        if (key in chosen || gasLeft.getOrPut(key) { gas } <= 0) continue
        val points = clusters[key] ?: continue
        if (points.size < minClusterSize) continue
        val failed = failedCandidates[key].orEmpty()
        candidates(cube, points)
          .firstOrNull { it !in failed && isUseful(it, exact, isUnsat) }
          ?.let { chosen[key] = it }
      }
    }
    if (chosen.isEmpty()) return null
    return Generalization(DssAuxVars.canonicalize(Or(chosen.values)), chosen)
  }

  /** [generalization] was reached from a start state: its clusters lose gas. */
  fun failed(generalization: Generalization) {
    for ((key, candidate) in generalization.candidates) {
      gasLeft.merge(key, gas - 1) { left, _ -> left - 1 }
      failedCandidates.getOrPut(key) { hashSetOf() } += candidate
    }
  }

  private fun isUseful(
    candidate: Expr<BoolType>,
    exact: Expr<BoolType>,
    isUnsat: (Expr<BoolType>) -> Boolean,
  ): Boolean = !isUnsat(Not(candidate)) && !isUnsat(And(candidate, Not(exact)))

  private fun candidates(cube: Cube, points: List<List<BigInteger>>): List<Expr<BoolType>> {
    val varying = cube.bounds.indices.filter { j -> points.any { it[j] != points[0][j] } }
    if (varying.isEmpty()) return emptyList()
    return listOfNotNull(widenedHull(cube, points, varying), withoutDrifting(cube, varying))
      .filter { it != True() }
      .distinct()
  }
}

// ---------------------------------------------------------------------------------------------
// Generalizing a cluster

/** [cube] without the literals whose bounds differ between the [varying] positions. */
private fun withoutDrifting(cube: Cube, varying: List<Int>): Expr<BoolType> =
  Cube(cube.linear.filterIndexed { j, _ -> j !in varying }, cube.opaque).toExpr()

/**
 * The convex hull of [points], widened along each direction they keep moving in, by Fourier-Motzkin
 * over the rationals. Null if no direction moves monotonically or the elimination grows too large.
 */
private fun widenedHull(
  cube: Cube,
  points: List<List<BigInteger>>,
  varying: List<Int>,
  maxConstraints: Int = 64,
): Expr<BoolType>? {
  val base = points[0].map { Rational.of(it) }
  val basis =
    rowReduce(points.drop(1).map { p -> varying.map { j -> Rational.of(p[j]) - base[j] } })
  if (basis.isEmpty()) return null
  // The coordinates of each point in the reduced basis can be read off at the pivot columns
  val pivots = basis.map { row -> row.indexOfFirst { it.signum != 0 } }
  val coordinates =
    points.map { p -> pivots.map { col -> Rational.of(p[varying[col]]) - base[varying[col]] } }
  val ranges =
    basis.indices.map { k ->
      val values = coordinates.map { it[k] }
      val increasing = values.zipWithNext().all { (a, b) -> a <= b } && values.last() > values[0]
      val decreasing = values.zipWithNext().all { (a, b) -> a >= b } && values.last() < values[0]
      Triple(
        values.min().takeUnless { decreasing },
        values.max().takeUnless { increasing },
        increasing || decreasing,
      )
    }
  if (ranges.none { it.third }) return null

  // sum(xs) + sum(ts * t) + constant (<= | =) 0
  val constraints = mutableListOf<Constraint>()
  cube.linear.forEachIndexed { j, literal ->
    val column = varying.indexOf(j)
    val ts =
      if (column < 0) emptyMap()
      else basis.indices.associateWith { k -> -basis[k][column] }.filterValues { it.signum != 0 }
    constraints +=
      Constraint(
        literal.terms.associate { (v, c) -> v to Rational.of(c) },
        ts,
        -(if (column < 0) Rational.of(literal.bound) else base[j]),
        literal.equality,
      )
  }
  ranges.forEachIndexed { k, (low, high, _) ->
    if (low != null) constraints += Constraint(emptyMap(), mapOf(k to -Rational.ONE), low, false)
    if (high != null) constraints += Constraint(emptyMap(), mapOf(k to Rational.ONE), -high, false)
  }
  var system: List<Constraint> = constraints
  for (k in basis.indices) {
    system = eliminate(system, k) ?: return null
    if (system.size > maxConstraints) return null
  }
  val literals = mutableListOf<Expr<BoolType>>()
  for (constraint in system) {
    when (val literal = constraint.toLiteral()) {
      is LinearLit -> literals += literal.literal.toExpr()
      FalseLit -> return null
      else -> {}
    }
  }
  return normalizeCube(literals + cube.opaque)?.toExpr()
}

private class Constraint(
  val xs: Map<VarDecl<*>, Rational>,
  val ts: Map<Int, Rational>,
  val constant: Rational,
  val equality: Boolean,
) {
  fun scaled(factor: Rational) =
    Constraint(
      xs.mapValues { it.value * factor },
      ts.mapValues { it.value * factor },
      constant * factor,
      equality,
    )

  operator fun plus(other: Constraint) =
    Constraint(
      add(xs, other.xs),
      add(ts, other.ts),
      constant + other.constant,
      equality && other.equality,
    )

  /** Over the integers: scaled to integer coefficients, then normalized. */
  fun toLiteral(): Literal {
    check(ts.isEmpty())
    val lcm = (xs.values + constant).fold(BigInteger.ONE) { acc, r -> acc / acc.gcd(r.den) * r.den }
    val factor = Rational.of(lcm)
    val terms = xs.map { (v, c) -> v to (c * factor).num }
    return normalizeLinear(terms, equality, -(constant * factor).num)
  }
}

private fun <K> add(a: Map<K, Rational>, b: Map<K, Rational>): Map<K, Rational> =
  (a.keys + b.keys)
    .associateWith { (a[it] ?: Rational.ZERO) + (b[it] ?: Rational.ZERO) }
    .filterValues { it.signum != 0 }

/** Fourier-Motzkin elimination of parameter [k]; an equality on it is solved and substituted. */
private fun eliminate(system: List<Constraint>, k: Int): List<Constraint>? {
  val (involved, without) = system.partition { k in it.ts }
  val definition = involved.firstOrNull { it.equality }
  if (definition != null) {
    val coefficient = definition.ts.getValue(k)
    return without +
      involved
        .filter { it !== definition }
        .map { c ->
          val factor = -(c.ts.getValue(k) / coefficient)
          // c + factor * definition: factor's sign does not matter, definition is an equality
          (c + definition.scaled(factor)).let {
            Constraint(it.xs, it.ts - k, it.constant, c.equality)
          }
        }
  }
  val (upper, lower) = involved.partition { it.ts.getValue(k).signum > 0 }
  val combined =
    upper.flatMap { u ->
      lower.map { l ->
        val sum =
          u.scaled(Rational.ONE / u.ts.getValue(k)) + l.scaled(Rational.ONE / -l.ts.getValue(k))
        Constraint(sum.xs, sum.ts - k, sum.constant, false)
      }
    }
  return without + combined
}
