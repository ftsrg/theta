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
package hu.bme.mit.theta.xcfa.analysis.dss.actor

import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPredicateOperators
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computeViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.recoverDssFailure
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block

/**
 * One block's part in the conjectures of `DssConjectureActor`: the invariants its start states
 * assume, and the may pass that checks the conjectures it is obliged to.
 *
 * An assumed conjecture is sound only because every block ending at its location checks it, and
 * every block before those passes the may violations on; whatever keeps this block from checking
 * one refutes it. A conjecture never touches the violation conditions or the witness invariants.
 */
internal class ConjectureParticipant(
  private val operators: DssPredicateOperators,
  private val statistics: DssBlockStatistics,
) {

  enum class Update {
    /** Retracted already, or a repeated retraction: nothing to do. */
    IGNORED,
    /** The start states assume an invariant more or less: the block must be re-analyzed. */
    ASSUMPTIONS_CHANGED,
    /** Only the may pass of the conjecture is to be run. */
    OBLIGATIONS_CHANGED,
  }

  private class Obligation(val condition: Expr<BoolType>, val maxHops: Int)

  /** The invariants of the live conjectures this block's start states assume, by id. */
  private val assumed = LinkedHashMap<Int, Expr<BoolType>>()

  /** The conditions of the live conjectures this block must not reach at its exit. */
  private val obligations = LinkedHashMap<Int, Obligation>()

  /** The latest may violation of each sender, with its hops left, per conjecture. */
  private val mayViolations = LinkedHashMap<Int, LinkedHashMap<String, Pair<Expr<BoolType>, Int>>>()
  private val retracted = HashSet<Int>()

  val assumedInvariants: Collection<Expr<BoolType>>
    get() = assumed.values

  /** Every conjecture the may pass has something to check for. */
  val pendingIds: Set<Int>
    get() = obligations.keys + mayViolations.keys

  /** A retraction drops everything kept for the conjecture. */
  fun receive(message: DssConjectureMessage, blockId: String): Update {
    val id = message.conjecture
    if (message.retracted) {
      if (!retracted.add(id)) return Update.IGNORED
      obligations.remove(id)
      mayViolations.remove(id)
      return if (assumed.remove(id) != null) Update.ASSUMPTIONS_CHANGED else Update.IGNORED
    }
    if (id in retracted) return Update.IGNORED
    statistics.conjectures++
    val assumes = blockId in message.restrictedIds
    if (assumes) assumed[id] = Not(message.condition)
    if (blockId in message.obligedIds) {
      obligations[id] = Obligation(message.condition, message.maxHops)
    }
    return if (assumes) Update.ASSUMPTIONS_CHANGED else Update.OBLIGATIONS_CHANGED
  }

  /** Like a violation condition, the message replaces its sender's earlier one; returns if new. */
  fun receive(message: DssMayViolationMessage): Boolean {
    val id = message.conjecture
    if (id in retracted) return false
    val stored = mayViolations.getOrPut(id) { LinkedHashMap() }
    val old = stored.remove(message.senderId)?.first
    if (operators.isUnsat(message.condition)) return false
    stored[message.senderId] = message.condition to message.hopsLeft
    return message.condition != old
  }

  /**
   * The may pass of the conjectures [ids]: whether some start state of [block] reaches a
   * conjecture's condition at the exit is [reaches]. A block with an internal cycle ([hasCycle])
   * would have to search its other paths too, as violation conditions do, so it refutes the
   * conjecture; without one the exact condition exists, whatever the sent conditions are made of.
   */
  fun check(
    ids: Collection<Int>,
    block: Block,
    hasCycle: Boolean,
    reaches: (Expr<BoolType>) -> Boolean,
  ): List<DssMessage> =
    ids.distinct().mapNotNull { id ->
      val parts =
        listOfNotNull(obligations[id]?.let { it.condition to it.maxHops }) +
          mayViolations[id]?.values.orEmpty()
      if (parts.isEmpty()) null
      else if (hasCycle) {
        statistics.mayAnalyses++
        failed(block, id)
      } else check(id, Or(parts.map { it.first }), parts.minOf { it.second }, block, reaches)
    }

  private fun check(
    id: Int,
    target: Expr<BoolType>,
    hopsLeft: Int,
    block: Block,
    reaches: (Expr<BoolType>) -> Boolean,
  ): DssMessage? {
    statistics.mayAnalyses++
    val condition =
      recoverDssFailure({
        return failed(block, id)
      }) {
        if (!reaches(target)) return null
        if (block.isRoot || hopsLeft <= 0) return failed(block, id)
        computeViolationCondition(block, mapOf(block.finalLocation to target))
      }
    statistics.mayViolationsSent++
    return DssMayViolationMessage(block.id, id, condition, hopsLeft - 1)
  }

  private fun failed(block: Block, id: Int): DssMessage {
    statistics.conjectureFailures++
    return DssConjectureFailedMessage(block.id, id)
  }

  fun neighborReplaced(oldId: String) {
    mayViolations.values.forEach { it.remove(oldId) }
  }
}
