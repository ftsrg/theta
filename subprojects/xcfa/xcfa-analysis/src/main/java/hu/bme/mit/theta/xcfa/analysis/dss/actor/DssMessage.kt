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
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import java.util.concurrent.atomic.AtomicLong

private val sequence = AtomicLong()

enum class DssMessageType {
  POST_CONDITION,
  VIOLATION_CONDITION,
  EXCEPTION,
  RESULT,
  STATISTIC,
  RESTRICTION,
  CONJECTURE,
  MAY_VIOLATION,
  CONJECTURE_FAILED,
}

enum class DssResult {
  SAFE,
  UNSAFE,
}

/** CPAchecker's `DssMessage`. */
sealed class DssMessage {

  abstract val senderId: String

  /** Keeps equal-priority messages FIFO in [createDssMessageQueue]. */
  val sequenceNumber: Long = sequence.getAndIncrement()

  val type: DssMessageType
    get() =
      when (this) {
        is DssPostConditionMessage -> DssMessageType.POST_CONDITION
        is DssViolationConditionMessage -> DssMessageType.VIOLATION_CONDITION
        is DssExceptionMessage -> DssMessageType.EXCEPTION
        is DssResultMessage -> DssMessageType.RESULT
        is DssStatisticsMessage -> DssMessageType.STATISTIC
        is DssRestrictionMessage -> DssMessageType.RESTRICTION
        is DssConjectureMessage -> DssMessageType.CONJECTURE
        is DssMayViolationMessage -> DssMessageType.MAY_VIOLATION
        is DssConjectureFailedMessage -> DssMessageType.CONJECTURE_FAILED
      }
}

/**
 * Which postcondition this is: the sender's [version] of it, and the [inputs] it was computed from
 * (the version of each predecessor's postcondition), so `DssMeetingActor` can tell a converged
 * region apart.
 */
data class SummaryProvenance(val version: Int, val inputs: Map<String, Int>)

/**
 * [provenance] is set only by blocks that track their summaries (`DssBlockOptions.trackSummaries`).
 * A [restricted] postcondition was computed under an imported invariant, so it is no invariant of
 * the program. An [observerOnly] one is empty, and its successors keep the sender's older states.
 */
data class DssPostConditionMessage(
  override val senderId: String,
  val postconditions: List<Expr<BoolType>> = emptyList(),
  val precision: Set<Expr<BoolType>> = emptySet(),
  val provenance: SummaryProvenance? = null,
  val restricted: Boolean = false,
  val observerOnly: Boolean = false,
) : DssMessage() {

  constructor(
    senderId: String,
    postcondition: Expr<BoolType>,
  ) : this(senderId, listOf(postcondition))

  val postcondition: Expr<BoolType>?
    get() = postconditions.takeIf { it.isNotEmpty() }?.let { Or(it) }
}

/**
 * A condition that [addsPath] is one more error path of its sender (`--dss-violation-messages
 * PER_PATH`): the receiver keeps the sender's earlier ones. Otherwise it replaces them. [origin]:
 * the edges of the path from its error to the sender's entry (`--dss-violation-storage ORIGIN`).
 */
data class DssViolationConditionMessage(
  override val senderId: String,
  val violationCondition: Expr<BoolType>? = null,
  val addsPath: Boolean = false,
  val origin: Set<String> = emptySet(),
) : DssMessage()

/**
 * A formula covering the states of every error path at the entry of [targetIds], which conjoin it
 * to their preconditions. Only `DssMeetingActor` sends it.
 */
data class DssRestrictionMessage(
  override val senderId: String,
  val restriction: Expr<BoolType>,
  val targetIds: Set<String> = emptySet(),
) : DssMessage()

/**
 * The conjectured invariant `!condition` at one location (`DssConjectureActor`), or, if
 * [retracted], its withdrawal. [restrictedIds] start there and conjoin the invariant to their start
 * states; [obligedIds] end there and must not reach [condition] at their exit.
 */
data class DssConjectureMessage(
  override val senderId: String,
  val conjecture: Int,
  val condition: Expr<BoolType>,
  val restrictedIds: Set<String> = emptySet(),
  val obligedIds: Set<String> = emptySet(),
  val maxHops: Int = 0,
  val retracted: Boolean = false,
) : DssMessage()

/**
 * The weakest precondition of reaching [conjecture]'s condition, routed like a violation condition
 * but never a verdict: a root that reaches it refutes the conjecture. [hopsLeft] bounds the chain.
 */
data class DssMayViolationMessage(
  override val senderId: String,
  val conjecture: Int,
  val condition: Expr<BoolType>,
  val hopsLeft: Int,
) : DssMessage()

/** [conjecture]'s condition is reachable from the entry, or a block could not check it. */
data class DssConjectureFailedMessage(override val senderId: String, val conjecture: Int) :
  DssMessage()

data class DssExceptionMessage(override val senderId: String, val error: Throwable) : DssMessage()

data class DssResultMessage(override val senderId: String, val result: DssResult) : DssMessage()

data class DssStatisticsMessage(
  override val senderId: String,
  val stats: Map<String, String> = emptyMap(),
) : DssMessage()
