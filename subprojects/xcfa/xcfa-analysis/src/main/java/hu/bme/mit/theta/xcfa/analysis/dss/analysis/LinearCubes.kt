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
import hu.bme.mit.theta.core.model.BasicSubstitution
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.booltype.AndExpr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.NotExpr
import hu.bme.mit.theta.core.type.booltype.OrExpr
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And
import hu.bme.mit.theta.core.type.inttype.IntAddExpr
import hu.bme.mit.theta.core.type.inttype.IntEqExpr
import hu.bme.mit.theta.core.type.inttype.IntExprs.Add
import hu.bme.mit.theta.core.type.inttype.IntExprs.Eq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Geq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntExprs.Leq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Mul
import hu.bme.mit.theta.core.type.inttype.IntGeqExpr
import hu.bme.mit.theta.core.type.inttype.IntGtExpr
import hu.bme.mit.theta.core.type.inttype.IntLeqExpr
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.type.inttype.IntLtExpr
import hu.bme.mit.theta.core.type.inttype.IntMulExpr
import hu.bme.mit.theta.core.type.inttype.IntNegExpr
import hu.bme.mit.theta.core.type.inttype.IntPosExpr
import hu.bme.mit.theta.core.type.inttype.IntSubExpr
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.core.utils.ExprUtils
import java.math.BigInteger

// Conjunctions of integer literals in a canonical linear normal form, which `ViolationGeneralizer`
// clusters by shape.

/** `sum(terms) <= bound`, or `= bound`: terms ordered by [termOrder], with nonzero coefficients. */
internal data class LinearLiteral(
  val terms: List<Pair<VarDecl<*>, BigInteger>>,
  val equality: Boolean,
  val bound: BigInteger,
)

/** A conjunction of [LinearLiteral]s and opaque literals, in a canonical order. */
internal class Cube(val linear: List<LinearLiteral>, val opaque: List<Expr<BoolType>>) {
  val shape: List<Any> = linear.map { it.terms to it.equality } + opaque
  val bounds: List<BigInteger> = linear.map { it.bound }

  fun toExpr(): Expr<BoolType> = And(linear.map { it.toExpr() } + opaque)
}

internal val termOrder = compareBy<VarDecl<*>>({ it.name }, { System.identityHashCode(it) })

/** The cubes of [condition]'s DNF in normal form (false ones dropped), or null above [maxCubes]. */
internal fun normalizedCubes(condition: Expr<BoolType>, maxCubes: Int = 16): List<Cube>? =
  dnf(ExprUtils.simplify(condition), maxCubes)?.mapNotNull(::normalizeCube)

internal fun dnf(expr: Expr<BoolType>, maxCubes: Int): List<List<Expr<BoolType>>>? =
  when {
    expr == True() -> listOf(emptyList())
    expr == False() -> emptyList()
    expr is OrExpr ->
      expr.ops.map { dnf(it, maxCubes) ?: return null }.flatten().takeIf { it.size <= maxCubes }
    expr is AndExpr ->
      expr.ops.fold(listOf(emptyList<Expr<BoolType>>())) { acc, op ->
        val cubes = dnf(op, maxCubes) ?: return null
        if (acc.size * cubes.size > maxCubes) return null
        acc.flatMap { prefix -> cubes.map { prefix + it } }
      }
    else -> listOf(listOf(expr))
  }

internal sealed interface Literal

internal data class LinearLit(val literal: LinearLiteral) : Literal

internal data class OpaqueLit(val expr: Expr<BoolType>) : Literal

internal object TrueLit : Literal

internal object FalseLit : Literal

/**
 * Normalizes the conjunction [literals]: equalities `x = c` are substituted into the other
 * literals, and literals implied by another one of the same terms are dropped; null if false.
 */
internal fun normalizeCube(literals: List<Expr<BoolType>>): Cube? {
  var current = literals.map(::parseLiteral)
  val substituted = HashSet<VarDecl<*>>()
  while (true) {
    if (current.any { it == FalseLit }) return null
    current = current.filter { it != TrueLit }
    val definition =
      current.firstNotNullOfOrNull { lit ->
        (lit as? LinearLit)?.literal?.takeIf {
          it.equality && it.terms.size == 1 && it.terms[0].first !in substituted
        }
      } ?: break
    val (variable, coefficient) = definition.terms.single()
    check(coefficient == BigInteger.ONE)
    substituted += variable
    current =
      current.map { lit ->
        if (lit is LinearLit && lit.literal == definition) lit
        else substitute(lit, variable, definition.bound)
      }
  }
  // An auxiliary variable is existential: once substituted, its definition says nothing more
  current =
    current.filterNot { lit ->
      lit is LinearLit &&
        lit.literal.equality &&
        lit.literal.terms.singleOrNull()?.first?.let {
          it in substituted && DssAuxVars.isAux(it)
        } == true
    }
  val linear = mergeBounds(current.filterIsInstance<LinearLit>().map { it.literal }) ?: return null
  val opaque = current.filterIsInstance<OpaqueLit>().map { it.expr }.distinct()
  return Cube(
    linear.sortedWith(compareBy({ it.terms.toString() }, { it.equality })),
    opaque.sortedBy { it.toString() },
  )
}

internal fun substitute(literal: Literal, variable: VarDecl<*>, value: BigInteger): Literal =
  when (literal) {
    is LinearLit -> {
      val coefficient = literal.literal.terms.firstOrNull { it.first == variable }?.second
      if (coefficient == null) literal
      else
        normalizeLinear(
          literal.literal.terms.filter { it.first != variable },
          literal.literal.equality,
          literal.literal.bound - coefficient * value,
        )
    }
    is OpaqueLit -> {
      if (variable !in ExprUtils.getVars(literal.expr)) literal
      else {
        @Suppress("UNCHECKED_CAST")
        val substitution =
          BasicSubstitution.builder().put(variable as VarDecl<IntType>, Int(value)).build()
        parseLiteral(ExprUtils.simplify(substitution.apply(literal.expr)))
      }
    }
    else -> literal
  }

/** Keeps the tightest bound per terms; `t <= b` and `-t <= -b` become `t = b`. Null if false. */
internal fun mergeBounds(literals: List<LinearLiteral>): List<LinearLiteral>? {
  val equalities = HashMap<List<Pair<VarDecl<*>, BigInteger>>, BigInteger>()
  val upper = LinkedHashMap<List<Pair<VarDecl<*>, BigInteger>>, BigInteger>()
  for (literal in literals) {
    if (literal.equality) {
      val old = equalities.put(literal.terms, literal.bound)
      if (old != null && old != literal.bound) return null
    } else {
      upper.merge(literal.terms, literal.bound, BigInteger::min)
    }
  }
  fun negated(terms: List<Pair<VarDecl<*>, BigInteger>>) = terms.map { (v, c) -> v to -c }
  // An equality is stored with a positive first coefficient, see normalizeLinear
  fun equalityValue(terms: List<Pair<VarDecl<*>, BigInteger>>): BigInteger? =
    equalities[terms] ?: equalities[negated(terms)]?.negate()
  val result = mutableListOf<LinearLiteral>()
  equalities.forEach { (terms, bound) -> result += LinearLiteral(terms, true, bound) }
  val done = HashSet<List<Pair<VarDecl<*>, BigInteger>>>()
  for ((terms, bound) in upper) {
    if (terms in done) continue
    val value = equalityValue(terms)
    if (value != null) {
      if (value > bound) return null
      continue
    }
    val lower = upper[negated(terms)]?.negate()
    if (lower != null) {
      done += negated(terms)
      when {
        lower > bound -> return null
        lower == bound -> {
          result += (normalizeLinear(terms, true, bound) as LinearLit).literal
          continue
        }
        else -> result += LinearLiteral(negated(terms), false, -lower)
      }
    }
    result += LinearLiteral(terms, false, bound)
  }
  return result
}

internal fun parseLiteral(expr: Expr<BoolType>): Literal {
  if (expr == True()) return TrueLit
  if (expr == False()) return FalseLit
  val negated = expr is NotExpr
  val atom = if (expr is NotExpr) expr.op else expr
  fun difference(left: Expr<*>, right: Expr<*>): LinearTerm? =
    linearTerm(left)?.let { l -> linearTerm(right)?.let { r -> l - r } }
  // `left - right rel 0`, as (difference, equality, strict)
  val relation: Triple<LinearTerm, Boolean, Boolean>? =
    when (atom) {
      is IntLeqExpr -> difference(atom.leftOp, atom.rightOp)?.let { Triple(it, false, false) }
      is IntLtExpr -> difference(atom.leftOp, atom.rightOp)?.let { Triple(it, false, true) }
      is IntGeqExpr -> difference(atom.rightOp, atom.leftOp)?.let { Triple(it, false, false) }
      is IntGtExpr -> difference(atom.rightOp, atom.leftOp)?.let { Triple(it, false, true) }
      is IntEqExpr -> difference(atom.leftOp, atom.rightOp)?.let { Triple(it, true, false) }
      else -> null
    }
  if (relation == null) return OpaqueLit(expr)
  val (term, equality, strict) = relation
  if (equality && negated) return OpaqueLit(expr)
  val terms = term.coefficients.entries.map { it.key to it.value }
  // t + c <= 0 is t <= -c; t + c < 0 is t <= -c - 1; not(t + c <= 0) is -t <= c - 1
  return when {
    equality -> normalizeLinear(terms, true, -term.constant)
    !negated -> normalizeLinear(terms, false, -term.constant - (if (strict) ONE else ZERO))
    else ->
      normalizeLinear(
        terms.map { (v, c) -> v to -c },
        false,
        term.constant - (if (strict) ZERO else ONE),
      )
  }
}

private val ONE = BigInteger.ONE
private val ZERO = BigInteger.ZERO

/** Divides by the gcd (rounding the bound down), so equal half-spaces are equal literals. */
internal fun normalizeLinear(
  rawTerms: List<Pair<VarDecl<*>, BigInteger>>,
  equality: Boolean,
  bound: BigInteger,
): Literal {
  val terms =
    rawTerms
      .groupBy({ it.first }, { it.second })
      .mapValues { (_, cs) -> cs.fold(ZERO, BigInteger::add) }
      .filterValues { it.signum() != 0 }
      .entries
      .map { it.key to it.value }
      .sortedWith(compareBy(termOrder) { it.first })
  if (terms.isEmpty()) {
    val holds = if (equality) bound.signum() == 0 else bound.signum() >= 0
    return if (holds) TrueLit else FalseLit
  }
  val gcd = terms.fold(ZERO) { acc, (_, c) -> acc.gcd(c) }
  if (equality) {
    if (bound.mod(gcd).signum() != 0) return FalseLit
    val sign = if (terms[0].second.signum() < 0) gcd.negate() else gcd
    return LinearLit(LinearLiteral(terms.map { (v, c) -> v to c / sign }, true, bound / sign))
  }
  return LinearLit(LinearLiteral(terms.map { (v, c) -> v to c / gcd }, false, floorDiv(bound, gcd)))
}

internal fun floorDiv(a: BigInteger, b: BigInteger): BigInteger {
  val (q, r) = a.divideAndRemainder(b)
  return if (r.signum() != 0 && (r.signum() < 0) != (b.signum() < 0)) q - ONE else q
}

internal class LinearTerm(val coefficients: Map<VarDecl<*>, BigInteger>, val constant: BigInteger) {
  operator fun plus(other: LinearTerm) =
    LinearTerm(
      (coefficients.keys + other.coefficients.keys).associateWith {
        (coefficients[it] ?: ZERO) + (other.coefficients[it] ?: ZERO)
      },
      constant + other.constant,
    )

  operator fun times(factor: BigInteger) =
    LinearTerm(coefficients.mapValues { it.value * factor }, constant * factor)

  operator fun minus(other: LinearTerm) = this + other * ONE.negate()
}

internal fun linearTerm(expr: Expr<*>): LinearTerm? =
  when (expr) {
    is IntLitExpr -> LinearTerm(emptyMap(), expr.value)
    is RefExpr<*> ->
      (expr.decl as? VarDecl<*>)
        ?.takeIf { it.type is IntType }
        ?.let { LinearTerm(mapOf(it to ONE), ZERO) }
    is IntAddExpr ->
      expr.ops.fold(LinearTerm(emptyMap(), ZERO)) { acc, op ->
        acc + (linearTerm(op) ?: return null)
      }
    is IntSubExpr ->
      linearTerm(expr.leftOp)?.let { l -> linearTerm(expr.rightOp)?.let { r -> l - r } }
    is IntNegExpr -> linearTerm(expr.op)?.times(ONE.negate())
    is IntPosExpr -> linearTerm(expr.op)
    is IntMulExpr -> {
      val factors = expr.ops.map { linearTerm(it) ?: return null }
      val variable = factors.filter { it.coefficients.values.any { c -> c.signum() != 0 } }
      if (variable.size > 1) null
      else {
        val constant = factors.filter { it !in variable }.fold(ONE) { acc, f -> acc * f.constant }
        (variable.singleOrNull() ?: LinearTerm(emptyMap(), ONE)) * constant
      }
    }
    else -> null
  }

internal fun LinearLiteral.toExpr(): Expr<BoolType> {
  @Suppress("UNCHECKED_CAST") fun ref(v: VarDecl<*>) = (v as VarDecl<IntType>).ref
  val single = terms.singleOrNull()
  if (single != null && single.second == ONE.negate() && !equality) {
    return Geq(ref(single.first), Int(bound.negate()))
  }
  val summands = terms.map { (v, c) -> if (c == ONE) ref(v) else Mul(Int(c), ref(v)) }
  val sum = summands.singleOrNull() ?: Add(summands)
  return if (equality) Eq(sum, Int(bound)) else Leq(sum, Int(bound))
}
