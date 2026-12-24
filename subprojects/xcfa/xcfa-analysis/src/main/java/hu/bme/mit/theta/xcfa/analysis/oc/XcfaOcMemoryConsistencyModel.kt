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
import hu.bme.mit.theta.analysis.algorithm.oc.EventType.WRITE
import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Bool
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.xcfa.model.AtomicBeginLabel
import hu.bme.mit.theta.xcfa.passes.concurrency.C11AccessMode
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import java.util.BitSet

internal fun interface MemoryConsistencyModelFilter {
  operator fun invoke(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<R>,
    wss: Map<VarDecl<*>, Set<R>>,
  ): Pair<
    BooleanGlobalRelation, // ppo
    Map<VarDecl<*>, Set<R>>, // wss
  >
}

/** The memory models of the OC checkers ([OcMemoryModel]). */
@Suppress("unused")
enum class XcfaOcMemoryConsistencyModel(internal val model: OcMemoryModel) {
  SC(OcPpoMemoryModel(OcPpoModel.SC)),
  WSC(OcPpoMemoryModel(OcPpoModel.WSC)),
  TSO(OcPpoMemoryModel(OcPpoModel.TSO)),
  PSO(OcPpoMemoryModel(OcPpoModel.PSO)),
  RC11(Rc11MemoryModel),
}

/**
 * Whether the order of unit `i` before unit `j` is kept for the C11 orders of their accesses, in a
 * hardware model that relaxes store-to-load (and with [storeReorder] store-to-store) order: a
 * `seq_cst` fence or store orders both ways (mfence, xchg), a release store keeps earlier units.
 * Untagged stores of `_Atomic` variables are `seq_cst`; the orders weaker than C11 are
 * [c11Inexact].
 */
internal fun c11Pinned(
  events: Map<VarDecl<*>, Map<Int, List<E>>>,
  storeReorder: Boolean,
): (Int, Int) -> Boolean {
  val full = BitSet(Event.clkSize)
  val release = BitSet(Event.clkSize)
  events.values.forEach { byPid ->
    byPid.values.forEach { evs ->
      evs.forEach { e ->
        val fence = e.c11Fence
        if (fence != null) {
          if (fence.sc) full.set(e.clkId)
          else if (fence.release && storeReorder)
            error("Feature not supported by OC checker: release fence under store reordering.")
        } else if (e.type == WRITE) {
          val tags = c11Tags(e)
          if (tags.any { it.sc } || tags.isEmpty() && e.atomicVar) full.set(e.clkId)
          else if (storeReorder && tags.any { it.release }) release.set(e.clkId)
        }
      }
    }
  }
  return { i, j -> full[i] || full[j] || release[j] }
}

/** The location of the fence events of an event graph ([XcfaEvent.c11Fence]). */
internal val C11_FENCE: VarDecl<BoolType> = Decls.Var("__theta_c11_fence", Bool())

/** The [C11AccessMode] tags of the builtin [e] belongs to, for its own variable. */
internal fun c11Tags(e: E): List<C11AccessMode> =
  if (!e.inAtomicBlock) listOf()
  else
    e.edge
      .getFlatLabels()
      .filterIsInstance<AtomicBeginLabel>()
      .mapNotNull { it.metadata as? C11AccessMode }
      .filter { it.location == e.const.varDecl }

/**
 * Why an execution of [events] a hardware model allows may not be allowed under the C11 orders of
 * the program (inexact builtin [tags], stores to atomic memory), or null if they are exact.
 */
internal fun c11Inexact(events: Collection<E>, tags: String?): String? =
  tags
    ?: events
      .firstOrNull { it.type == WRITE && it.array != null && it.atomicCell }
      ?.let { "atomic memory store ${it.const}" }
