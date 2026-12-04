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

import hu.bme.mit.theta.core.model.Valuation
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.solver.Interpolant
import hu.bme.mit.theta.solver.ItpMarker
import hu.bme.mit.theta.solver.ItpPattern
import hu.bme.mit.theta.solver.ItpSolver
import hu.bme.mit.theta.solver.Solver
import hu.bme.mit.theta.solver.SolverBase
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.SolverManager
import hu.bme.mit.theta.solver.SolverStatus
import hu.bme.mit.theta.solver.UCSolver
import java.util.concurrent.ScheduledThreadPoolExecutor
import java.util.concurrent.TimeUnit

/** A block checker ran past the budget [DssDeadline] gave it; the next checker gets its turn. */
class DssBudgetExceededException(budgetMs: Long, cause: Throwable? = null) :
  RuntimeException("DSS block analysis exceeded its budget of $budgetMs ms", cause)

/**
 * Every checker of a block analysis ran out of its budget, and the block has a cut: DSS starts over
 * with the block cut (`--dss-cut-on-timeout`). It must reach the run's driver as it is.
 */
class DssBlockCutRequest(val blockId: String, cause: Throwable? = null) :
  RuntimeException("Every checker ran out of its budget on DSS block $blockId", cause)

/** Whether [this] or one of its causes is a [DssBudgetExceededException]. */
fun Throwable.isDssBudgetExceeded(): Boolean =
  generateSequence(this) { it.cause }.any { it is DssBudgetExceededException }

/**
 * Whether [this] steers the run rather than reports a failure: an interrupt, a budget overrun or a
 * cut request must reach the scheduler as it is, never become a result or a checker failure.
 */
fun Throwable.isDssControlFlow(): Boolean =
  this is InterruptedException || this is DssBlockCutRequest || isDssBudgetExceeded()

/** [action], or [onFailure] of what it threw, unless that [isDssControlFlow]. */
inline fun <T> recoverDssFailure(onFailure: (Exception) -> T, action: () -> T): T =
  try {
    action()
  } catch (e: Exception) {
    if (e.isDssControlFlow()) throw e
    onFailure(e)
  }

/**
 * The deadline of the block analysis on this thread, enforced in solver calls:
 * [DeadlineSolverManager] solvers refuse new calls after it, and a watchdog interrupts running
 * ones. Any exception that leaves an expired deadline counts as an overrun, not as a checker
 * failure.
 */
object DssDeadline {

  private class Deadline(val budgetMs: Long) {
    private val endNanos = System.nanoTime() + budgetMs * 1_000_000
    private val running = mutableListOf<Pair<SolverBase, InterruptGuard>>()
    private var ended = false

    val isOver: Boolean
      @Synchronized get() = ended || System.nanoTime() - endNanos > 0

    /** Interrupting under the lock keeps [leave], and so the solver's closing, from overlapping. */
    @Synchronized
    fun end() {
      ended = true
      // Marked first, so that no call after the interrupt reaches the solver
      running.forEach { (solver, guard) ->
        guard.mark(budgetMs)
        solver.interrupt()
      }
    }

    @Synchronized
    fun enter(solver: SolverBase, guard: InterruptGuard) {
      if (isOver) throw DssBudgetExceededException(budgetMs)
      running.add(solver to guard)
    }

    @Synchronized
    fun leave(solver: SolverBase) {
      running.removeAll { it.first === solver }
    }
  }

  private val watchdog =
    ScheduledThreadPoolExecutor(1) { task ->
        Thread(task, "dss-deadline-watchdog").apply { isDaemon = true }
      }
      .apply { removeOnCancelPolicy = true }

  private val current = ThreadLocal<Deadline?>()

  /** Runs [action] with [budgetMs] milliseconds (no limit for null), then restores the old one. */
  fun <T> within(budgetMs: Long?, action: () -> T): T {
    val outer = current.get()
    val deadline = budgetMs?.let(::Deadline)
    val watch = deadline?.let { watchdog.schedule(it::end, it.budgetMs, TimeUnit.MILLISECONDS) }
    current.set(deadline)
    try {
      return action()
    } catch (e: Exception) {
      throw if (deadline != null) overrunOrSelf(deadline, e) else e
    } finally {
      watch?.cancel(false)
      current.set(outer)
    }
  }

  fun check() {
    val deadline = current.get() ?: return
    if (deadline.isOver) throw DssBudgetExceededException(deadline.budgetMs)
  }

  /**
   * Runs [query] on [solver]; the watchdog interrupts [solver] if the deadline passes meanwhile.
   */
  internal fun <T> query(solver: SolverBase, guard: InterruptGuard, query: () -> T): T {
    val deadline = current.get() ?: return guard.answer(query)
    guard.answer {}
    deadline.enter(solver, guard)
    try {
      return query()
    } catch (e: Exception) {
      throw overrunOrSelf(deadline, e)
    } finally {
      deadline.leave(solver)
    }
  }

  private fun overrunOrSelf(deadline: Deadline, e: Exception): Exception =
    if (deadline.isOver && e !is InterruptedException && !e.isDssBudgetExceeded())
      DssBudgetExceededException(deadline.budgetMs, e)
    else e
}

/** Solvers named `dss-deadline:<solver>`: `<solver>`'s, with every query under [DssDeadline]. */
object DeadlineSolverManager : SolverManager() {

  const val PREFIX = "dss-deadline:"

  fun nameFor(solver: String) = PREFIX + solver

  /** [SolverManager.closeAll] unregisters every manager, so this runs before every DSS run. */
  fun ensureRegistered(solver: String) {
    try {
      resolveSolverFactory(nameFor(solver))
    } catch (e: UnsupportedOperationException) {
      if (e.message != "Solver ${nameFor(solver)} not supported") throw e
      registerSolverManager(this)
    }
  }

  override fun managesSolver(name: String): Boolean = name.startsWith(PREFIX)

  override fun getSolverFactory(name: String): SolverFactory =
    DeadlineSolverFactory(resolveSolverFactory(name.removePrefix(PREFIX)))

  override fun close() = Unit
}

/**
 * Marked when the watchdog interrupts the solver: an interrupted native solver may not be used
 * again (MathSAT crashes on a later pop). After it, state changes do nothing and queries throw, so
 * the run unwinds to the next checker; only closing still reaches the solver.
 */
internal class InterruptGuard {
  @Volatile private var budgetMs: Long? = null

  fun mark(budget: Long) {
    budgetMs = budget
  }

  fun skip(action: () -> Unit) {
    if (budgetMs == null) action()
  }

  fun <T> answer(action: () -> T): T {
    budgetMs?.let { throw DssBudgetExceededException(it) }
    return action()
  }
}

class DeadlineSolverFactory(private val inner: SolverFactory) : SolverFactory {
  override fun createSolver(): Solver = DeadlineSolver(inner.createSolver())

  override fun createUCSolver(): UCSolver = DeadlineUCSolver(inner.createUCSolver())

  override fun createItpSolver(): ItpSolver = DeadlineItpSolver(inner.createItpSolver())
}

private class DeadlineSolver(private val inner: Solver) : Solver by inner {
  private val guard = InterruptGuard()

  override fun check(): SolverStatus = DssDeadline.query(inner, guard) { inner.check() }

  override fun add(assertion: Expr<BoolType>) = guard.skip { inner.add(assertion) }

  override fun add(assertions: Iterable<Expr<BoolType>>) = guard.skip { inner.add(assertions) }

  override fun push() = guard.skip { inner.push() }

  override fun pop(n: Int) = guard.skip { inner.pop(n) }

  override fun reset() = guard.skip { inner.reset() }

  override fun getStatus(): SolverStatus = guard.answer { inner.status }

  override fun getModel(): Valuation = guard.answer { inner.model }

  override fun getAssertions(): Collection<Expr<BoolType>> = guard.answer { inner.assertions }

  override fun simplify(expr: Expr<BoolType>): Expr<BoolType> =
    guard.answer { inner.simplify(expr) }

  override fun interrupt() = inner.interrupt()
}

private class DeadlineUCSolver(private val inner: UCSolver) : UCSolver by inner {
  private val guard = InterruptGuard()

  override fun check(): SolverStatus = DssDeadline.query(inner, guard) { inner.check() }

  override fun track(assertion: Expr<BoolType>) = guard.skip { inner.track(assertion) }

  override fun track(assertions: Iterable<Expr<BoolType>>) = guard.skip { inner.track(assertions) }

  override fun push() = guard.skip { inner.push() }

  override fun pop(n: Int) = guard.skip { inner.pop(n) }

  override fun reset() = guard.skip { inner.reset() }

  override fun getStatus(): SolverStatus = guard.answer { inner.status }

  override fun getModel(): Valuation = guard.answer { inner.model }

  override fun getUnsatCore(): Collection<Expr<BoolType>> = guard.answer { inner.unsatCore }

  override fun getAssertions(): Collection<Expr<BoolType>> = guard.answer { inner.assertions }

  override fun simplify(expr: Expr<BoolType>): Expr<BoolType> =
    guard.answer { inner.simplify(expr) }

  override fun interrupt() = inner.interrupt()
}

private class DeadlineItpSolver(private val inner: ItpSolver) : ItpSolver by inner {
  private val guard = InterruptGuard()

  override fun check(): SolverStatus = DssDeadline.query(inner, guard) { inner.check() }

  override fun getInterpolant(pattern: ItpPattern): Interpolant =
    DssDeadline.query(inner, guard) { inner.getInterpolant(pattern) }

  override fun add(marker: ItpMarker, assertion: Expr<BoolType>) =
    guard.skip { inner.add(marker, assertion) }

  override fun add(marker: ItpMarker, assertions: Iterable<Expr<BoolType>>) =
    guard.skip { inner.add(marker, assertions) }

  override fun push() = guard.skip { inner.push() }

  override fun pop(n: Int) = guard.skip { inner.pop(n) }

  override fun reset() = guard.skip { inner.reset() }

  override fun getStatus(): SolverStatus = guard.answer { inner.status }

  override fun getModel(): Valuation = guard.answer { inner.model }

  override fun getAssertions(): Collection<Expr<BoolType>> = guard.answer { inner.assertions }

  override fun simplify(expr: Expr<BoolType>): Expr<BoolType> =
    guard.answer { inner.simplify(expr) }

  override fun interrupt() = inner.interrupt()
}
