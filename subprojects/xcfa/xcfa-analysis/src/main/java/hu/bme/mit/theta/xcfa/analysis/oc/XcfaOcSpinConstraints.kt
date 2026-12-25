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

import hu.bme.mit.theta.analysis.algorithm.oc.EventType.WRITE
import hu.bme.mit.theta.core.decl.IndexedConstDecl
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.xcfa.model.InvokeLabel
import hu.bme.mit.theta.xcfa.model.JoinLabel
import hu.bme.mit.theta.xcfa.model.StartLabel
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.deepCopy
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.strongLiveVars
import java.util.IdentityHashMap

/**
 * The spin reduction of the window graphs of [OcGraphKInduction]. Pairs of entries in the pending
 * phase or in atomic blocks, or with a thread start, join or call in between, are left alone.
 */
internal class XcfaOcSpinConstraints(
  private val eg: XcfaToEventGraph.EventGraph,
  private val window: OcWindow,
) {

  var pairs = 0
    private set

  val constraints: List<Expr<BoolType>> = eg.threads.flatMap { thread -> constraints(thread) }

  private fun constraints(thread: Thread): List<Expr<BoolType>> {
    val pid = thread.pid
    val entries =
      thread.procedure.locs.mapNotNull { l ->
        window
          .entryOf(l, pid)
          ?.takeIf { it.plain && (pid to l) in eg.watchedLocals }
          ?.let { l to it }
      }
    if (entries.size < 2) return listOf()
    val events = eg.events.values.flatMap { it[pid].orEmpty() }
    val byEdge = IdentityHashMap<XcfaEdge, MutableList<E>>()
    events.forEach { byEdge.getOrPut(it.edge) { mutableListOf() }.add(it) }
    val markers = window.entryMarkers.toSet<VarDecl<*>>()
    val markerAt = events.filter { it.const.varDecl in markers }.associateBy { it.edge.source }
    val forward =
      entries.associate { (l, _) -> l to reach(l) { it.outgoingEdges.map { e -> e.target } } }
    val result = mutableListOf<Expr<BoolType>>()
    for ((_, group) in entries.groupBy { (_, entry) -> entry.instance to entry.loc }) {
      for ((a, _) in group) for ((b, _) in group) {
        if (a == b || b !in forward.getValue(a)) continue
        val ma = markerAt[a] ?: continue
        val mb = markerAt[b] ?: continue
        val backward = reach(b) { it.incomingEdges.map { e -> e.source } }
        val between =
          thread.procedure.edges.filter {
            it.source in forward.getValue(a) && it.target in backward
          }
        val labels = between.flatMap { it.getFlatLabels() }
        if (labels.any { it is StartLabel || it is JoinLabel || it is InvokeLabel }) continue
        val noWrite =
          between
            .flatMap { byEdge[it].orEmpty() }
            .filter { it.type == WRITE && it.const.varDecl !in markers }
            .map { Not(it.guardExpr) }
        val equal =
          equalLocals(eg.watchedLocals.getValue(pid to a), eg.watchedLocals.getValue(pid to b))
        if (equal == null) continue
        pairs++
        result.add(Not(And(listOf(ma.guardExpr, mb.guardExpr) + noWrite + equal)))
      }
    }
    return result
  }

  /** The live locals are equal; null if one is unassigned at only one of them or not comparable. */
  private fun equalLocals(
    a: Map<VarDecl<*>, IndexedConstDecl<*>>,
    b: Map<VarDecl<*>, IndexedConstDecl<*>>,
  ): List<Expr<BoolType>>? =
    (a.keys + b.keys).mapNotNull { v ->
      val x = a[v] ?: return null
      val y = b[v] ?: return null
      if (x == y) null
      else
        runCatching { Eq(x.ref, y.ref) }
          .getOrElse {
            return null
          }
    }

  private fun reach(
    from: XcfaLocation,
    next: (XcfaLocation) -> List<XcfaLocation>,
  ): Set<XcfaLocation> {
    val seen = mutableSetOf<XcfaLocation>()
    val todo = ArrayDeque(listOf(from))
    while (todo.isNotEmpty()) {
      val l = todo.removeFirst()
      if (seen.add(l)) todo.addAll(next(l))
    }
    return seen
  }

  companion object {
    /**
     * The procedure locals dead at each cut entry of [window]'s plain entries, for
     * [XcfaToEventGraph]'s `watch`: their values do not matter for the future of the thread.
     */
    fun watch(window: OcWindow): (Int, XcfaLocation) -> Set<VarDecl<*>>? {
      val dead = mutableMapOf<OcWindow.Instance, Map<String, Set<VarDecl<*>>>>()
      return { pid, loc ->
        window
          .entryOf(loc, pid)
          ?.takeIf { it.plain }
          ?.let { entry ->
            val byName =
              dead.getOrPut(entry.instance) {
                val builder = entry.instance.procedure.deepCopy(ProcedurePassManager())
                val locals = builder.getVars() + builder.getParams().map { it.first }
                strongLiveVars(builder).entries.associate { (l, live) -> l.name to locals - live }
              }
            byName[entry.loc.name]?.plus(window.pendingValues)
          }
      }
    }
  }
}
