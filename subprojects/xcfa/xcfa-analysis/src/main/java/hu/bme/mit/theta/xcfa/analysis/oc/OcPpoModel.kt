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
import hu.bme.mit.theta.analysis.algorithm.oc.EventType
import hu.bme.mit.theta.analysis.algorithm.oc.EventType.READ
import hu.bme.mit.theta.analysis.algorithm.oc.EventType.WRITE
import hu.bme.mit.theta.core.decl.VarDecl

/**
 * A memory model of the OC checkers as a CAT fragment: `ppo = po` minus the [relaxed] pairs, and
 * `acyclic ppo | rf | co | fr` (without `co | fr` unless [coherent]). A pair of blocks is relaxed
 * only if all their event pairs are, and no C11 order of theirs keeps it ([c11Pinned]).
 */
internal data class OcPpoModel(val relaxed: List<Relax>, val coherent: Boolean = true) {

  /** `[src]; po; [dst]`, only between different locations if [differentLocation]. */
  data class Relax(val src: EventType, val dst: EventType, val differentLocation: Boolean)

  val isSc: Boolean
    get() = relaxed.isEmpty() && coherent

  /** Coherence and an acyclic `po | rf`, on which pruning read-from candidates relies. */
  val prunable: Boolean
    get() = coherent && relaxed.all { it.src == WRITE && it.dst == READ }

  /** Graph k-induction ([OcGraphKInduction]) is sound under the same condition as pruning. */
  val inductive: Boolean
    get() = prunable

  /** The k-induction window needs a pending phase for the store buffers ([OcWindow]). */
  val pending: Boolean
    get() = relaxed.isNotEmpty()

  /**
   * The preserved program order between blocks and the write serializations; [Order.inexact] notes
   * a dropped pair of memory accesses that may be to the same address.
   */
  data class Order(
    val ppo: BooleanGlobalRelation,
    val wss: Map<VarDecl<*>, Set<R>>,
    val inexact: String? = null,
  )

  fun filter(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<R>,
    wss: Map<VarDecl<*>, Set<R>>,
  ): Order {
    val (ppo, inexact) = preservedPo(events, pos)
    return Order(ppo, if (coherent) wss else mapOf(), inexact)
  }

  /** A variable access, or a memory access [e] whose address is compared per event. */
  private class Access(val v: VarDecl<*>, val type: EventType, val e: E?)

  private fun preservedPo(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<R>,
  ): Pair<BooleanGlobalRelation, String?> {
    val closed = closedPo(pos)
    if (relaxed.isEmpty()) return closed to null
    val access = Array(Event.clkSize) { linkedMapOf<Any, Access>() }
    val pid = arrayOfNulls<Int>(Event.clkSize)
    events.values.forEach { byPid ->
      byPid.values.forEach { evs ->
        evs.forEach { e ->
          val v = e.const.varDecl
          if (e.array == null) access[e.clkId].putIfAbsent(v to e.type, Access(v, e.type, null))
          else access[e.clkId][e] = Access(v, e.type, e)
          check(pid[e.clkId] == null || pid[e.clkId] == e.pid)
          pid[e.clkId] = e.pid
        }
      }
    }
    val pinned =
      c11Pinned(events, storeReorder = relaxed.any { it.src == WRITE && it.dst == WRITE })
    var inexact: String? = null
    fun dropped(i: Int, j: Int): Boolean {
      if (pid[i] != pid[j] || pinned(i, j)) return false
      var mayAlias: Pair<E, E>? = null
      val all =
        access[i].values.all { a ->
          access[j].values.all { b ->
            val (e1, e2) = a.e to b.e
            // memory accesses of one partition are relaxed unless certainly at the same address
            val sameAddress = e1 != null && e2 != null && a.v == b.v && e1.sameAddress(e2)
            val different = a.v != b.v || e1 != null && e2 != null && !sameAddress
            relaxed
              .any { it.src == a.type && it.dst == b.type && (!it.differentLocation || different) }
              .also {
                if (it && a.v == b.v && different && e1!!.potentialSameMemory(e2!!))
                  mayAlias = e1 to e2
              }
          }
        }
      if (all && inexact == null)
        mayAlias?.let { (e1, e2) -> inexact = "reordered ${e1.const} and ${e2.const} may alias" }
      return all
    }
    closed.forEachPair { i, j, b -> if (b && dropped(i, j)) closed[i, j] = false }
    return closed to inexact
  }

  companion object {
    val SC = OcPpoModel(listOf())
    val WSC = OcPpoModel(listOf(), coherent = false)
    val TSO = OcPpoModel(listOf(Relax(WRITE, READ, differentLocation = true)))
    val PSO =
      OcPpoModel(listOf(Relax(WRITE, READ, differentLocation = true), Relax(WRITE, WRITE, true)))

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
