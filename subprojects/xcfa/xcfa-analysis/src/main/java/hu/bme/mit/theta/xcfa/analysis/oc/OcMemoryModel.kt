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

import hu.bme.mit.theta.analysis.algorithm.oc.OcChecker
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.model.XCFA

/**
 * A memory model of the OC checkers: what the event graph of a program holds, and how the
 * consistency of an execution is decided. The checkers ask it instead of testing for a model.
 */
internal interface OcMemoryModel {

  /** The preserved program order the event graph is filtered with ([OcPpoModel.filter]). */
  val ppoModel: OcPpoModel

  val eventGraphOptions: EventGraphOptions

  /** Whether a spin loop may be summarised by its effect (`SpinLoopEffectPass`). */
  val spinLoopEffects: Boolean

  /** Whether a read-write lock is one lock word (`MutexToVarPass`). */
  val rwLockWord: Boolean

  /** Whether the auto conflicts, which assume an acyclic `ppo ∪ rf ∪ co ∪ fr`, are sound. */
  val autoConflicts: Boolean

  /** Whether a consistent execution is sequentially consistent, so it gives a trace. */
  val traces: Boolean

  /** The state of the window of graph k-induction ([OcWindow]), or null if it is unsound. */
  val window: WindowState?

  fun supportsProperty(
    property: ErrorDetection,
    decisionProcedure: OcDecisionProcedureType,
  ): Boolean

  /**
   * The consistency checker of a query on the event graph of [program]; the events of the threads
   * [isolated] are the unordered foreign writes of [WindowState.OWN_STATE].
   */
  fun checker(
    decisionProcedure: OcDecisionProcedureType,
    solverFactory: SolverFactory,
    program: XCFA,
    isolated: Set<Int> = setOf(),
  ): OcChecker<E>

  /**
   * Why a consistent execution of the [events] of [program] may not be one of the model, or null if
   * the encoding is exact; [tags] is why the C11 tags of the program are inexact, [order] why the
   * preserved program order of the graph is ([OcPpoModel.filter]).
   */
  fun inexact(events: Collection<E>, program: XCFA, tags: String?, order: String?): String?
}

/** A model given by its preserved program order alone, decided by the [OcDecisionProcedureType]. */
internal class OcPpoMemoryModel(override val ppoModel: OcPpoModel) : OcMemoryModel {

  // the C11 orders matter only where the preserved program order relaxes
  override val eventGraphOptions =
    ppoModel.relaxed.isNotEmpty().let {
      EventGraphOptions(c11Fences = it, rmwFences = it, atomicCells = it, atomicVars = it)
    }

  override val spinLoopEffects = true

  override val rwLockWord = false

  override val autoConflicts = true

  override val traces = ppoModel.isSc

  override val window =
    when {
      !ppoModel.inductive -> null
      ppoModel.pending -> WindowState.PENDING
      else -> WindowState.LAST_WRITES
    }

  override fun supportsProperty(
    property: ErrorDetection,
    decisionProcedure: OcDecisionProcedureType,
  ) = decisionProcedure.supportsProperty(property, ppoModel)

  override fun checker(
    decisionProcedure: OcDecisionProcedureType,
    solverFactory: SolverFactory,
    program: XCFA,
    isolated: Set<Int>,
  ): OcChecker<E> {
    check(isolated.isEmpty()) { "Isolated threads under $ppoModel." }
    return decisionProcedure.checker(solverFactory, ppoModel)
  }

  override fun inexact(events: Collection<E>, program: XCFA, tags: String?, order: String?) =
    if (ppoModel.relaxed.isEmpty()) null else order ?: c11Inexact(events, tags)
}
