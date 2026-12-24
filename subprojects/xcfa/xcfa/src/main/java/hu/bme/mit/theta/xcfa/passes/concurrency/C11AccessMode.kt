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
package hu.bme.mit.theta.xcfa.passes.concurrency

import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.xcfa.model.AtomicBeginLabel
import hu.bme.mit.theta.xcfa.model.MetaData
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaBuilder

/**
 * The C11 memory order of an atomic builtin ([AtomicFunctionsPass]) for the accesses of its block
 * to [location]. Unknown and consume orders weaken to relaxed (the sound side); an untagged
 * read-modify-write has no [location], and hardware models take it as a full fence.
 */
data class C11AccessMode(
  val location: VarDecl<*>?,
  val acquire: Boolean,
  val release: Boolean,
  val sc: Boolean = false,
  val rmw: Boolean = false,
) : MetaData() {

  override fun combine(other: MetaData): MetaData =
    when {
      other !is C11AccessMode -> this
      other.location != location -> this
      else ->
        C11AccessMode(
          location,
          acquire && other.acquire,
          release && other.release,
          sc && other.sc,
          rmw || other.rmw,
        )
    }

  override fun isSubstantial(): Boolean = false

  companion object {

    /** The key of [XcfaBuilder.metaData] noting why the tags are weaker than the C11 orders. */
    const val INEXACT = "c11Inexact"

    /** Why the tags of [xcfa] are weaker than C11 ([INEXACT]), or null if they are exact. */
    fun inexact(xcfa: XCFA): String? =
      (xcfa.procedureBuilders + xcfa.initProcedureBuilders.map { it.first })
        .firstOrNull()
        ?.parent
        ?.metaData
        ?.get(INEXACT) as? String

    // the C11 `memory_order` (and GCC `__ATOMIC_*`) values
    private const val CONSUME = 1
    const val ACQUIRE = 2
    const val RELEASE = 3
    const val ACQ_REL = 4
    const val SEQ_CST = 5

    /** Whether a read with [order] (null: unknown) is an acquire read. */
    fun acquires(order: Int?): Boolean = order?.and(0xffff) in setOf(ACQUIRE, ACQ_REL, SEQ_CST)

    /** Whether a write with [order] (null: unknown) is a release write. */
    fun releases(order: Int?): Boolean = order?.and(0xffff) in setOf(RELEASE, ACQ_REL, SEQ_CST)

    /** Whether a read or write with [order] is a `seq_cst` access. */
    fun seqCst(order: Int?): Boolean = order?.and(0xffff) == SEQ_CST

    /** Whether [order] is unknown or consume, which the tags weaken to relaxed. */
    fun weakened(order: Int?): Boolean = order?.and(0xffff).let { it == null || it == CONSUME }
  }
}

/** A non-relaxed C11 fence: the metadata of the [AtomicBeginLabel] of an empty atomic block. */
data class C11Fence(val acquire: Boolean, val release: Boolean, val sc: Boolean) : MetaData() {

  override fun combine(other: MetaData): MetaData = this

  override fun isSubstantial(): Boolean = false
}
