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
package hu.bme.mit.theta.xcfa.analysis.dss.analysis

import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster.Companion.BUDGET_GROWTH

/**
 * Picks the checkers of one block's analyses from its [roster] (see [DssCheckerRoster.forBlock]),
 * and keeps what a block learns about them: the fastest checker, the last one that finished.
 *
 * Without a budget, the roster's strategy picks the checker, and with [fallback] a failing one is
 * retried with the next. With a budget, every checker gets it in turn, growing after each round;
 * with [cutOnTimeout], a round that every checker runs out of asks for the block to be cut instead.
 */
class DssCheckerScheduler(
  private val roster: DssCheckerRoster,
  private val blockId: String,
  private val fallback: Boolean = false,
  private val cutOnTimeout: Boolean = false,
  cuttable: () -> Boolean = { false },
) {

  private val cuttable: Boolean by lazy(cuttable)

  /** The fastest checker of the first analysis ([DssCheckerSelectionStrategy.ranksPerBlock]). */
  private var fastestChecker: Int? = null

  /** The checker that finished the last budgeted analysis; it starts the next one. */
  private var lastFinisher: Int? = null

  fun <T> run(analysis: (CheckerFactory) -> T): T {
    if (roster.budgeted) return runWithBudgets(analysis)
    val leader = fastestChecker
    if (roster.ranksPerBlock && leader == null) return runEveryChecker(analysis)
    val order = leader?.let { listOf(it) + (0 until roster.size).filter { i -> i != it } }
    val attempts = order?.size ?: if (fallback) roster.size else 1
    val failures = Failures()
    repeat(attempts) { attempt ->
      val index = order?.get(attempt)
      try {
        return analysis(if (index != null) roster[index] else roster.next(attempt))
      } catch (e: InterruptedException) {
        throw e
      } catch (e: Exception) {
        failures += e
      }
    }
    failures.rethrow()
  }

  /** There is no unlimited round, so a checker that never finishes cannot starve the others. */
  private fun <T> runWithBudgets(analysis: (CheckerFactory) -> T): T {
    val first = lastFinisher
    val order = listOfNotNull(first) + (0 until roster.size).filter { it != first }
    val failed = BooleanArray(roster.size)
    val failures = Failures()
    var budget = roster.budgetMs
    while (order.any { !failed[it] }) {
      for (index in order) {
        if (failed[index]) continue
        // An executor shutting down interrupts the thread; the rounds would go on forever
        if (Thread.interrupted()) throw InterruptedException()
        try {
          val result = DssDeadline.within(budget) { analysis(roster[index]) }
          lastFinisher = index
          return result
        } catch (e: InterruptedException) {
          throw e
        } catch (e: Exception) {
          if (e.isDssBudgetExceeded()) continue
          failed[index] = true
          failures += e
        }
      }
      if (cutOnTimeout && order.any { !failed[it] } && cuttable) throw DssBlockCutRequest(blockId)
      budget =
        if (budget > Long.MAX_VALUE / 1_000_000 / BUDGET_GROWTH) budget else budget * BUDGET_GROWTH
    }
    failures.rethrow()
  }

  private fun <T> runEveryChecker(analysis: (CheckerFactory) -> T): T {
    val failures = Failures()
    var fastest = -1
    var fastestNanos = Long.MAX_VALUE
    var fastestResult: T? = null
    repeat(roster.size) { index ->
      val start = System.nanoTime()
      try {
        val result = analysis(roster[index])
        val nanos = System.nanoTime() - start
        if (nanos < fastestNanos) {
          fastest = index
          fastestNanos = nanos
          fastestResult = result
        }
      } catch (e: InterruptedException) {
        throw e
      } catch (e: Exception) {
        failures += e
      }
    }
    if (fastest < 0) failures.rethrow()
    fastestChecker = fastest
    @Suppress("UNCHECKED_CAST") return fastestResult as T
  }

  /** The first failure, with the later ones suppressed in it. */
  private class Failures {
    private var first: Exception? = null

    operator fun plusAssign(e: Exception) {
      first?.addSuppressed(e) ?: run { first = e }
    }

    fun rethrow(): Nothing = throw checkNotNull(first)
  }
}
