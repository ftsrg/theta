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

import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import java.util.concurrent.Semaphore

/**
 * CPAchecker's `DssAnalysisWorker`: routes the messages of one block's [behavior]. With [permits],
 * every behavior call that analyzes waits for one; it waits inside the caller's `active` marker, so
 * the block never looks quiescent meanwhile.
 */
class DssBlockActor(
  private var block: Block,
  override val connection: DssConnection,
  private val behavior: DssBlockBehavior,
  private val permits: Semaphore? = null,
) : DssWorker(block.id) {

  private var shutdown = false

  override fun shutdownRequested(): Boolean = shutdown

  /** A cut replaced this block: it handles no more messages, and sends no statistics. */
  fun retire() {
    shutdown = true
  }

  /** A cut replaced the neighbor [oldId] by [replacements]: [newBlock] has the new neighbors. */
  fun neighborReplaced(oldId: String, newBlock: Block, replacements: Set<String>) {
    block = newBlock
    behavior.onNeighborReplaced(oldId, newBlock, replacements)
  }

  private fun <T> withPermit(analysis: () -> T): T {
    val permits = permits ?: return analysis()
    permits.acquire()
    try {
      return analysis()
    } finally {
      permits.release()
    }
  }

  override fun processMessage(message: DssMessage): Collection<DssMessage> =
    when (message) {
      is DssPostConditionMessage -> withPermit { behavior.onPostCondition(message) }
      is DssViolationConditionMessage -> withPermit { behavior.onViolationCondition(message) }
      is DssRestrictionMessage -> withPermit { behavior.onRestriction(message) }
      is DssConjectureMessage -> withPermit { behavior.onConjecture(message) }
      is DssMayViolationMessage -> withPermit { behavior.onMayViolation(message) }
      is DssConjectureFailedMessage,
      is DssStatisticsMessage -> emptyList()
      is DssExceptionMessage,
      is DssResultMessage -> {
        shutdown = true
        listOf(DssStatisticsMessage(id, behavior.statistics()))
      }
    }

  override fun broadcast(messages: Collection<DssMessage>) {
    val broadcaster = connection.broadcaster
    for (message in messages) {
      when (message) {
        is DssPostConditionMessage -> {
          broadcaster.broadcastToObserver(message)
          if (!message.observerOnly) broadcaster.broadcastToIds(message, block.successorIds)
        }
        is DssViolationConditionMessage -> {
          if (block.isRoot) {
            // No shutdown yet: the RESULT must come back through processMessage to emit the
            // STATISTIC the observer waits on.
            broadcaster.broadcastToAll(DssResultMessage(id, DssResult.UNSAFE))
          } else {
            broadcaster.broadcastToObserver(message)
            broadcaster.broadcastToIds(message, block.predecessorIds)
          }
        }
        is DssExceptionMessage,
        is DssResultMessage,
        is DssStatisticsMessage -> {
          broadcaster.broadcastToAll(message)
          shutdown = true
        }
        is DssMayViolationMessage -> {
          // Never a verdict: a root reaching a conjecture's condition reports CONJECTURE_FAILED
          check(!block.isRoot) { "Root ${block.id} cannot send may violations: $message" }
          broadcaster.broadcastToObserver(message)
          broadcaster.broadcastToIds(message, block.predecessorIds)
        }
        is DssConjectureFailedMessage -> broadcaster.broadcastToObserver(message)
        is DssRestrictionMessage,
        is DssConjectureMessage ->
          error("Block ${block.id} cannot send ${message.type} messages: $message")
      }
    }
  }

  fun start(): Boolean {
    // Like processOneMessage: a capped initial analysis may wait for a permit without looking idle
    connection.active.add(id)
    return try {
      broadcast(withPermit { behavior.initialMessages() })
      true
    } catch (e: Throwable) { // CPAchecker catches `Exception | Error` here, too
      // True if a cut absorbed it, so that the other blocks still start
      connection.reportFailure(DssExceptionMessage(id, e))
    } finally {
      connection.active.remove(id)
    }
  }

  override fun run() {
    if (!start()) return
    super.run()
  }
}
