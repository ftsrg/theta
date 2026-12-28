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

import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.anytype.IteExpr
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.booltype.AndExpr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.NotExpr
import hu.bme.mit.theta.core.type.inttype.IntAddExpr
import hu.bme.mit.theta.core.type.inttype.IntEqExpr
import hu.bme.mit.theta.core.type.inttype.IntExprs.Geq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntExprs.Leq
import hu.bme.mit.theta.core.type.inttype.IntGeqExpr
import hu.bme.mit.theta.core.type.inttype.IntGtExpr
import hu.bme.mit.theta.core.type.inttype.IntLeqExpr
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.type.inttype.IntLtExpr
import hu.bme.mit.theta.core.type.inttype.IntMulExpr
import hu.bme.mit.theta.core.type.inttype.IntNegExpr
import hu.bme.mit.theta.core.type.inttype.IntSubExpr
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.xcfa.model.StmtLabel
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaLabel
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.utils.collectVarsWithAccessType
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.isWritten
import java.math.BigInteger

/** Updates of a range before it is widened to the program's constants. */
private const val WIDEN_AFTER = 3

/** An interval of integers, unbounded where a bound is null. */
internal data class Range(val lo: BigInteger?, val hi: BigInteger?) {
  val empty: Boolean
    get() = lo != null && hi != null && lo > hi

  val top: Boolean
    get() = lo == null && hi == null

  infix fun join(o: Range): Range =
    when {
      empty -> o
      o.empty -> this
      else -> Range(lo?.let { a -> o.lo?.min(a) }, hi?.let { a -> o.hi?.max(a) })
    }

  infix fun meet(o: Range): Range =
    Range(
      if (lo == null) o.lo else o.lo?.max(lo) ?: lo,
      if (hi == null) o.hi else o.hi?.min(hi) ?: hi,
    )

  operator fun plus(o: Range): Range =
    if (empty || o.empty) EMPTY else Range(lo?.let { o.lo?.add(it) }, hi?.let { o.hi?.add(it) })

  operator fun unaryMinus(): Range = if (empty) EMPTY else Range(hi?.negate(), lo?.negate())

  operator fun times(o: Range): Range {
    if (empty || o.empty) return EMPTY
    if (this == ZERO || o == ZERO) return ZERO
    if (top || o.top || lo == null || hi == null || o.lo == null || o.hi == null) return TOP
    val products = listOf(lo * o.lo, lo * o.hi, hi * o.lo, hi * o.hi)
    return Range(products.min(), products.max())
  }

  /** Whether [e] is in the range; null if every value is. */
  fun constraint(e: Expr<IntType>): Expr<BoolType>? =
    when {
      empty -> False()
      top -> null
      else -> And(listOfNotNull(lo?.let { Geq(e, Int(it)) }, hi?.let { Leq(e, Int(it)) }))
    }

  companion object {
    val TOP = Range(null, null)
    val EMPTY = Range(BigInteger.ONE, BigInteger.ZERO)
    val ZERO = Range(BigInteger.ZERO, BigInteger.ZERO)
  }
}

/**
 * The integer ranges variables take in any run of [xcfa], with the same structure as [OcValueSets]:
 * flow-insensitive for globals, per location for locals, any value after a write that is not an
 * assignment of an evaluated expression. A range that keeps growing is widened to the integer
 * constants of the program, so the analysis terminates.
 */
internal class OcRanges(private val xcfa: XCFA) {

  private val globals = xcfa.globalVars.map { it.wrappedVar }.toSet()

  /** The bounds a range is widened to. */
  private val thresholds: List<BigInteger> =
    xcfa.procedures
      .flatMap { p -> p.edges.flatMap { it.label.getFlatLabels() } }
      .flatMap { label ->
        val stmt = (label as? StmtLabel)?.stmt
        val exprs =
          when (stmt) {
            is AssignStmt<*> -> listOf(stmt.expr)
            is AssumeStmt -> listOf(stmt.cond)
            else -> listOf()
          }
        exprs.flatMap { literals(it) }
      }
      .plus(xcfa.globalVars.mapNotNull { (it.initValue as? IntLitExpr)?.value })
      .flatMap { listOf(it - BigInteger.ONE, it, it + BigInteger.ONE) }
      .distinct()
      .sorted()

  private val global: MutableMap<VarDecl<*>, Range> =
    xcfa.globalVars
      .filter { it.wrappedVar.type is IntType }
      .associateTo(mutableMapOf()) { g ->
        g.wrappedVar to ((g.initValue as? IntLitExpr)?.let { point(it.value) } ?: Range.TOP)
      }

  /** The ranges each procedure writes to each global. */
  private val written = mutableMapOf<XcfaProcedure, MutableMap<VarDecl<*>, Range>>()

  /** The ranges of the locals of each procedure at each of its locations. */
  private val local = mutableMapOf<XcfaLocation, Map<VarDecl<*>, Range>>()

  init {
    var rounds = 0
    do {
      val before = global.toMap()
      xcfa.procedures.forEach { analyze(it) }
      if (++rounds > WIDEN_AFTER) global.replaceAll { v, r -> widen(before[v] ?: r, r) }
    } while (global != before)
  }

  /** The range of a global [v] at any time; null if it is not tracked. */
  fun of(v: VarDecl<*>): Range? = global[v]

  /** The range of the values [procedure] may write to the global [v]; empty if none. */
  fun writtenBy(procedure: XcfaProcedure, v: VarDecl<*>): Range? =
    if (v !in global) null else written[procedure]?.get(v) ?: Range.EMPTY

  /** The range of the local [v] at [loc]; null if it is not tracked. */
  fun at(loc: XcfaLocation, v: VarDecl<*>): Range? = local[loc]?.get(v)

  /** Whether some run reaches [loc], as far as the ranges tell. */
  fun reachable(loc: XcfaLocation): Boolean = loc in local

  private fun analyze(procedure: XcfaProcedure) {
    val writes = written.getOrPut(procedure) { mutableMapOf() }
    val locals = procedure.vars.filter { it !in globals && it.type is IntType }
    val states = mutableMapOf(procedure.initLoc to locals.associateWith { Range.TOP })
    val updates = mutableMapOf<XcfaLocation, Int>()
    val todo = ArrayDeque(listOf(procedure.initLoc))
    while (todo.isNotEmpty()) {
      val loc = todo.removeFirst()
      for (edge in loc.outgoingEdges) {
        val state = states.getValue(loc).toMutableMap()
        if (!edge.label.getFlatLabels().all { transfer(it, state, writes) }) continue
        val old = states[edge.target]
        var new =
          old?.let { o -> o.keys.associateWith { (o.getValue(it) join state.getValue(it)) } }
        if (old != null && new != old) {
          val n = updates.merge(edge.target, 1, Int::plus)!!
          if (n > WIDEN_AFTER) new = new!!.mapValues { (v, r) -> widen(old.getValue(v), r) }
        }
        new = new ?: state
        if (new != old) {
          states[edge.target] = new
          todo.add(edge.target)
        }
      }
    }
    local.putAll(states)
  }

  /** Applies [label] to [state]; false if no value in the ranges passes it. */
  private fun transfer(
    label: XcfaLabel,
    state: MutableMap<VarDecl<*>, Range>,
    writes: MutableMap<VarDecl<*>, Range>,
  ): Boolean {
    val stmt = (label as? StmtLabel)?.stmt
    if (stmt is AssumeStmt) return assume(stmt.cond, state, true)
    val assigned = (stmt as? AssignStmt<*>)?.varDecl
    val value = (stmt as? AssignStmt<*>)?.let { eval(it.expr, state) } ?: Range.TOP
    for (v in label.collectVarsWithAccessType().filterValues { it.isWritten }.keys) {
      if (v.type !is IntType) continue
      val range = if (v == assigned) value else Range.TOP
      if (v in globals) {
        writes[v] = (writes[v] ?: Range.EMPTY) join range
        global[v] = global.getValue(v) join range
      } else state[v] = range
    }
    return true
  }

  /**
   * Restricts the locals of the comparisons of [cond] (if [holds], else of its negation) to the
   * values that pass it; false if none do. Conditions of another shape are kept as any value.
   */
  private fun assume(
    cond: Expr<BoolType>,
    state: MutableMap<VarDecl<*>, Range>,
    holds: Boolean,
  ): Boolean =
    when {
      cond is NotExpr -> assume(cond.op, state, !holds)
      cond is AndExpr && holds -> cond.ops.all { assume(it, state, true) }
      else -> {
        val cmp = comparison(cond, holds)
        cmp == null || cmp.first.let { (l, r) -> restrict(l, r, cmp.second, state) }
      }
    }

  /**
   * The operands of an integer comparison and its relation (`<`, `<=`, `=`), negated if not
   * [holds].
   */
  private fun comparison(
    cond: Expr<BoolType>,
    holds: Boolean,
  ): Pair<Pair<Expr<*>, Expr<*>>, String>? {
    val (l, r, rel) =
      when (cond) {
        is IntLtExpr -> Triple(cond.leftOp, cond.rightOp, "<")
        is IntLeqExpr -> Triple(cond.leftOp, cond.rightOp, "<=")
        is IntGtExpr -> Triple(cond.rightOp, cond.leftOp, "<")
        is IntGeqExpr -> Triple(cond.rightOp, cond.leftOp, "<=")
        is IntEqExpr -> Triple(cond.leftOp, cond.rightOp, "=")
        else -> return null
      }
    return when {
      holds -> (l to r) to rel
      rel == "<" -> (r to l) to "<="
      rel == "<=" -> (r to l) to "<"
      else -> null // a disequality
    }
  }

  private fun restrict(
    l: Expr<*>,
    r: Expr<*>,
    rel: String,
    state: MutableMap<VarDecl<*>, Range>,
  ): Boolean {
    val a = eval(l, state)
    val b = eval(r, state)
    val one = BigInteger.ONE
    // the values of each side that some value of the other side passes
    val (left, right) =
      when (rel) {
        "<" -> (a meet Range(null, b.hi?.minus(one))) to (b meet Range(a.lo?.plus(one), null))
        "<=" -> (a meet Range(null, b.hi)) to (b meet Range(a.lo, null))
        else -> (a meet b) to (a meet b)
      }
    if (left.empty || right.empty) return false
    listOf(l to left, r to right).forEach { (e, range) ->
      val v = (e as? RefExpr<*>)?.decl as? VarDecl<*>
      if (v != null && v !in globals && v in state) state[v] = range
    }
    return true
  }

  private fun eval(expr: Expr<*>, state: Map<VarDecl<*>, Range>): Range =
    when (expr) {
      is IntLitExpr -> point(expr.value)
      is RefExpr<*> -> (expr.decl as? VarDecl<*>)?.let { global[it] ?: state[it] } ?: Range.TOP
      is IntAddExpr -> expr.ops.map { eval(it, state) }.reduce(Range::plus)
      is IntSubExpr -> eval(expr.leftOp, state) + -eval(expr.rightOp, state)
      is IntNegExpr -> -eval(expr.op, state)
      is IntMulExpr -> expr.ops.map { eval(it, state) }.reduce(Range::times)
      is IteExpr<*> -> branch(expr, state, true) join branch(expr, state, false)
      else -> Range.TOP
    }

  /**
   * The range of the branch of [ite] taken if its condition [holds]; empty if it is never taken.
   */
  private fun branch(ite: IteExpr<*>, state: Map<VarDecl<*>, Range>, holds: Boolean): Range {
    val taken = state.toMutableMap()
    return if (!assume(ite.cond, taken, holds)) Range.EMPTY
    else eval(if (holds) ite.then else ite.`else`, taken)
  }

  /** [new], with each bound that grew past [old] moved out to the next threshold. */
  private fun widen(old: Range, new: Range): Range {
    if (old.empty) return new
    val lo =
      if (new.lo == null || old.lo != null && new.lo >= old.lo) new.lo
      else thresholds.lastOrNull { it <= new.lo }
    val hi =
      if (new.hi == null || old.hi != null && new.hi <= old.hi) new.hi
      else thresholds.firstOrNull { it >= new.hi }
    return Range(lo, hi)
  }

  private fun point(v: BigInteger) = Range(v, v)

  private fun literals(e: Expr<*>): List<BigInteger> =
    if (e is IntLitExpr) listOf(e.value) else e.ops.flatMap { literals(it) }
}
