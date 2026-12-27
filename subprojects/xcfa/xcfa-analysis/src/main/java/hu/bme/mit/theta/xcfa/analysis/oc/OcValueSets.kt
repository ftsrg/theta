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
import hu.bme.mit.theta.core.model.ImmutableValuation
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.xcfa.model.StmtLabel
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaLabel
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.utils.collectVarsWithAccessType
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.isWritten

/** Most values tracked per variable: a larger set is any value. */
private const val MAX_VALUES = 16

/** Most valuations an expression is evaluated in. */
private const val MAX_VALUATIONS = 256

/** A set of values, null for any value. */
internal typealias Values = Set<LitExpr<*>>?

/**
 * The values variables take in any run of [xcfa], over-approximated by finite sets of literals:
 * flow-insensitive for globals, which every procedure shares, and per location for the locals of a
 * procedure. Only assignments of expressions over tracked variables are evaluated; any other write
 * (a havoc, a memory write, a call) makes the written variable take any value.
 */
internal class OcValueSets(private val xcfa: XCFA) {

  private val globals = xcfa.globalVars.map { it.wrappedVar }.toSet()

  private val global: MutableMap<VarDecl<*>, Values> =
    xcfa.globalVars.associateTo(mutableMapOf()) { g ->
      g.wrappedVar to g.initValue?.let { setOf(it) }
    }

  /** The values each procedure writes to each global. */
  private val written = mutableMapOf<XcfaProcedure, MutableMap<VarDecl<*>, Values>>()

  /** The values of the locals of each procedure at each of its locations. */
  private val local = mutableMapOf<XcfaLocation, Map<VarDecl<*>, Values>>()

  init {
    do {
      val before = global.toMap()
      xcfa.procedures.forEach { analyze(it) }
    } while (global != before)
  }

  /** The values a global [v] may hold at any time. */
  fun of(v: VarDecl<*>): Values = if (v in global) global[v] else null

  /** The values [procedure] may write to the global [v]; empty if it never writes it. */
  fun writtenBy(procedure: XcfaProcedure, v: VarDecl<*>): Values {
    val writes = written[procedure] ?: return null
    return if (v in writes) writes[v] else setOf()
  }

  /** The values the local [v] may hold at [loc]. */
  fun at(loc: XcfaLocation, v: VarDecl<*>): Values = local[loc]?.get(v)

  /** Whether some run reaches [loc], as far as the tracked values tell. */
  fun reachable(loc: XcfaLocation): Boolean = loc in local

  private fun analyze(procedure: XcfaProcedure) {
    val writes = written.getOrPut(procedure) { mutableMapOf() }
    val locals = procedure.vars.filter { it !in globals }
    // a local is any value at the initial location: parameters, and locals not yet assigned
    val states =
      mutableMapOf(procedure.initLoc to locals.associateWith<VarDecl<*>, Values> { null })
    val todo = ArrayDeque(listOf(procedure.initLoc))
    while (todo.isNotEmpty()) {
      val loc = todo.removeFirst()
      for (edge in loc.outgoingEdges) {
        val state = states.getValue(loc).toMutableMap()
        if (!edge.label.getFlatLabels().all { transfer(it, state, writes) }) continue
        val old = states[edge.target]
        val new = old?.let { join(it, state) } ?: state
        if (new != old) {
          states[edge.target] = new
          todo.add(edge.target)
        }
      }
    }
    local.putAll(states)
  }

  /** Applies [label] to [state]; false if no tracked values pass it. */
  private fun transfer(
    label: XcfaLabel,
    state: MutableMap<VarDecl<*>, Values>,
    writes: MutableMap<VarDecl<*>, Values>,
  ): Boolean {
    val stmt = (label as? StmtLabel)?.stmt
    if (stmt is AssumeStmt) return assume(stmt.cond, state)
    val assigned = (stmt as? AssignStmt<*>)?.varDecl
    val value = (stmt as? AssignStmt<*>)?.let { eval(it.expr, state) }
    for (v in label.collectVarsWithAccessType().filterValues { it.isWritten }.keys) {
      val values = if (v == assigned) value else null
      if (v in globals) {
        writes[v] = union(if (v in writes) writes[v] else setOf(), values)
        global[v] = union(global[v], values)
      } else state[v] = values
    }
    return true
  }

  /** Restricts the locals of [cond] to the values of the valuations that satisfy it. */
  private fun assume(cond: Expr<BoolType>, state: MutableMap<VarDecl<*>, Values>): Boolean {
    val vars = ExprUtils.getVars(cond).toList()
    val sat = valuations(vars, state)?.filter { evalIn(cond, it) != False() } ?: return true
    vars
      .filter { it !in globals }
      .forEach { v -> state[v] = sat.mapTo(mutableSetOf()) { it.getValue(v) } }
    return sat.isNotEmpty()
  }

  private fun valuations(
    vars: List<VarDecl<*>>,
    state: Map<VarDecl<*>, Values>,
  ): List<Map<VarDecl<*>, LitExpr<*>>>? {
    val domains = vars.map { (if (it in globals) global[it] else state[it]) ?: return null }
    if (domains.fold(1L) { n, d -> n * d.size } > MAX_VALUATIONS) return null
    var valuations = listOf(mapOf<VarDecl<*>, LitExpr<*>>())
    vars.zip(domains).forEach { (v, d) ->
      valuations = valuations.flatMap { m -> d.map { m + (v to it) } }
    }
    return valuations
  }

  /** The value of [expr] in [m], or null if it does not simplify to a literal. */
  private fun evalIn(expr: Expr<*>, m: Map<VarDecl<*>, LitExpr<*>>): LitExpr<*>? {
    val valuation = ImmutableValuation.builder().apply { m.forEach { (v, l) -> put(v, l) } }
    return try {
      ExprUtils.simplify(expr, valuation.build()) as? LitExpr<*>
    } catch (e: RuntimeException) {
      null
    }
  }

  private fun eval(expr: Expr<*>, state: Map<VarDecl<*>, Values>): Values {
    val valuations = valuations(ExprUtils.getVars(expr).toList(), state) ?: return null
    return valuations
      .mapTo(mutableSetOf()) { evalIn(expr, it) ?: return null }
      .takeIf { it.size <= MAX_VALUES }
  }

  private fun join(a: Map<VarDecl<*>, Values>, b: Map<VarDecl<*>, Values>) =
    (a.keys + b.keys).associateWith { union(a[it], b[it]) }

  private fun union(a: Values, b: Values): Values =
    if (a == null || b == null) null else (a + b).takeIf { it.size <= MAX_VALUES }
}
