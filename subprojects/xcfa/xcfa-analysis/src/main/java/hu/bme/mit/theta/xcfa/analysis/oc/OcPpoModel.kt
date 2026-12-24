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
  data class Relax(val src: EventType, val dst: EventType, val differentLocation: Boolean) {
    fun drops(v1: VarDecl<*>, type1: EventType, v2: VarDecl<*>, type2: EventType) =
      type1 == src && type2 == dst && (!differentLocation || v1 != v2)
  }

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

  val filter = MemoryConsistencyModelFilter { events, pos, wss ->
    preservedPo(events, pos) to if (coherent) wss else mapOf()
  }

  private fun preservedPo(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<R>,
  ): BooleanGlobalRelation {
    val closed = closedPo(pos)
    if (relaxed.isEmpty()) return closed
    val access = Array(Event.clkSize) { mutableMapOf<VarDecl<*>, MutableSet<EventType>>() }
    val pid = arrayOfNulls<Int>(Event.clkSize)
    events.values.forEach { byPid ->
      byPid.values.forEach { evs ->
        evs.forEach { e ->
          access[e.clkId].getOrPut(e.const.varDecl) { mutableSetOf() }.add(e.type)
          check(pid[e.clkId] == null || pid[e.clkId] == e.pid)
          pid[e.clkId] = e.pid
        }
      }
    }
    val pinned =
      c11Pinned(events, storeReorder = relaxed.any { it.src == WRITE && it.dst == WRITE })
    fun dropped(i: Int, j: Int) =
      pid[i] == pid[j] &&
        !pinned(i, j) &&
        access[i].all { (v1, a1) ->
          access[j].all { (v2, a2) ->
            a1.all { t1 -> a2.all { t2 -> relaxed.any { it.drops(v1, t1, v2, t2) } } }
          }
        }
    closed.forEachPair { i, j, b -> if (b && dropped(i, j)) closed[i, j] = false }
    return closed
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
