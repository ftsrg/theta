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

import hu.bme.mit.theta.analysis.algorithm.oc.BooleanGlobalRelation
import hu.bme.mit.theta.analysis.algorithm.oc.Event
import hu.bme.mit.theta.analysis.algorithm.oc.EventType.READ
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.FalseExpr
import hu.bme.mit.theta.core.type.booltype.TrueExpr

/**
 * The preserved program order between blocks the native OC checkers are given, and the write
 * serializations; [inexact] notes a dropped pair of blocks that is preserved if two of their
 * accesses are to the same address.
 */
internal data class PpoOrder(
  val ppo: BooleanGlobalRelation,
  val wss: Map<VarDecl<*>, Set<R>>,
  val inexact: String? = null,
) {

  companion object {
    /**
     * The program order closed transitively between blocks, keeping a pair of blocks of a thread
     * only if [ppo] certainly holds between two of their events (all of it if [ppo] is null).
     */
    fun of(
      ppo: CatRel?,
      events: Map<VarDecl<*>, Map<Int, List<E>>>,
      pos: List<R>,
      wss: Map<VarDecl<*>, Set<R>>,
      modes: (E) -> C11Mode,
    ): PpoOrder {
      val closed = closedPo(pos)
      if (ppo == null) return PpoOrder(closed, wss)
      val accesses = Array(Event.clkSize) { linkedMapOf<Any, EventAccess>() }
      val pid = arrayOfNulls<Int>(Event.clkSize)
      events.values.forEach { byPid ->
        byPid.values.forEach { evs ->
          evs.forEach { e ->
            val a = EventAccess(e, modes(e))
            val key = if (e.array == null) listOf(e.const.varDecl, a.kind, a.mode) else e
            accesses[e.clkId].putIfAbsent(key, a)
            check(pid[e.clkId] == null || pid[e.clkId] == e.pid)
            pid[e.clkId] = e.pid
          }
        }
      }
      var inexact: String? = null
      fun preserved(i: Int, j: Int): Boolean {
        if (pid[i] != pid[j]) return true
        var mayAlias: Pair<E, E>? = null
        for (a in accesses[i].values) for (b in accesses[j].values) {
          when (ppo.local(a, b, CatPair.PO)) {
            is TrueExpr -> return true
            is FalseExpr -> {}
            else -> mayAlias = a.e to b.e
          }
        }
        if (inexact == null)
          mayAlias?.let { (e1, e2) -> inexact = "reordered ${e1.const} and ${e2.const} may alias" }
        return false
      }
      closed.forEachPair { i, j, b -> if (b && !preserved(i, j)) closed[i, j] = false }
      return PpoOrder(closed, wss, inexact)
    }

    /** Program order closed transitively, between blocks. */
    private fun closedPo(pos: List<R>): BooleanGlobalRelation {
      val n = Event.clkSize
      val rels = BooleanGlobalRelation(n) { false }
      val succ = Array(n) { mutableListOf<Int>() }
      val indeg = IntArray(n)
      pos
        .filter { it.from.clkId != it.to.clkId }
        .forEach {
          succ[it.from.clkId].add(it.to.clkId)
          indeg[it.to.clkId]++
        }
      val order = ArrayList<Int>(n)
      val queue = ArrayDeque((0 until n).filter { indeg[it] == 0 })
      while (queue.isNotEmpty()) {
        val v = queue.removeFirst()
        order.add(v)
        succ[v].forEach { if (--indeg[it] == 0) queue.add(it) }
      }
      check(order.size == n) { "Program order between atomic units is cyclic." }
      val reach = arrayOfNulls<java.util.BitSet>(n)
      for (v in order.asReversed()) {
        val r = java.util.BitSet(n)
        succ[v].forEach {
          r.set(it)
          r.or(reach[it]!!)
        }
        reach[v] = r
        var j = r.nextSetBit(0)
        while (j >= 0) {
          rels[v, j] = true
          j = r.nextSetBit(j + 1)
        }
      }
      return rels
    }
  }
}

/** An event of an event graph as the static relations of a CAT model see it. */
internal class EventAccess(val e: E, override val mode: C11Mode) : CatAccess {
  override val kind =
    when {
      e.c11Fence != null -> CatKind.FENCE
      e.type == READ -> CatKind.READ
      else -> CatKind.WRITE
    }

  override fun sameLocation(other: CatAccess): Expr<BoolType> {
    val o = (other as EventAccess).e
    return when {
      kind == CatKind.FENCE || other.kind == CatKind.FENCE -> lit(false)
      e.const.varDecl != o.const.varDecl || !e.potentialSameMemory(o) -> lit(false)
      e.array == null || e.sameAddress(o) -> lit(true)
      else -> e.interferenceCond(o) ?: lit(true)
    }
  }
}
