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
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.ErrorDetection.ERROR_LOCATION
import hu.bme.mit.theta.xcfa.model.XCFA

/**
 * A memory model of the OC checkers, given by its CAT definition [cat]: what the event graph of a
 * program holds, and how the consistency of an execution is decided. The checkers ask it instead of
 * testing for a model.
 *
 * Consistency is decided by the model's [CatAccelerator] if it has one; otherwise by the native OC
 * checkers ([OcDecisionProcedureType]) on the preserved program order if the model is of their
 * shape ([PpoFragment.native]); otherwise by the generic encoding of the axioms ([CatOcChecker]).
 */
internal class OcMemoryModel(val cat: CatModel) {

  private val fragment = cat.fragment

  private val accelerator = cat.accelerator

  /** The native checkers decide the model. */
  private val native = accelerator == null && fragment?.native == true

  private val isSc = fragment?.isSc == true

  /** The event graph reads only the last own write of a thread, which the model must imply. */
  private val supported = accelerator != null || cat.readsLastOwnWrite

  /** Whether read-from candidates overwritten in program order may be pruned. */
  val prunable: Boolean = accelerator?.prunable ?: (fragment?.prunable == true)

  // the C11 orders and fences matter only where the program order is relaxed
  val eventGraphOptions =
    (!isSc).let {
      EventGraphOptions(
        c11Fences = it,
        rmwFences = it && cat.lockedRmw,
        conditionalWrites = cat.failedCasReads,
        atomicCells = it,
        atomicVars = it,
      )
    }

  /** Whether a spin loop may be summarised by its effect (`SpinLoopEffectPass`). */
  val spinLoopEffects: Boolean = accelerator?.spinLoopEffects ?: (fragment != null)

  /** Whether a read-write lock is one lock word (`MutexToVarPass`). */
  val rwLockWord: Boolean = accelerator?.rwLockWord ?: false

  /** Whether the auto conflicts, which assume an acyclic `ppo ∪ rf ∪ co ∪ fr`, are sound. */
  val autoConflicts: Boolean = native

  /** Whether a consistent execution is sequentially consistent, so it gives a trace. */
  val traces: Boolean = native && isSc

  /**
   * The state of the window of graph k-induction ([OcWindow]), or null if it is unsound: derived
   * from the shape of the model, or as declared by its author.
   */
  val window: WindowState? = fragment?.window ?: cat.declaredWindow

  fun supportsProperty(property: ErrorDetection, decisionProcedure: OcDecisionProcedureType) =
    if (native) decisionProcedure.supportsProperty(property, isSc) else property == ERROR_LOCATION

  /**
   * The preserved program order between blocks and the write serializations the native checkers are
   * given ([PpoOrder]); the other checkers order the events themselves.
   */
  fun filter(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<R>,
    wss: Map<VarDecl<*>, Set<R>>,
    modes: (E) -> C11Mode,
  ): PpoOrder = PpoOrder.of(fragment?.ppo?.takeIf { native && !isSc }, events, pos, wss, modes)

  /**
   * The consistency checker of a query on the event graph of [program]; the events of the threads
   * [isolated] are the unordered foreign writes of [WindowState.OWN_STATE].
   */
  fun checker(
    decisionProcedure: OcDecisionProcedureType,
    solverFactory: SolverFactory,
    program: XCFA,
    isolated: Set<Int> = setOf(),
  ): OcChecker<E> {
    if (!supported)
      throw UnsupportedOperationException("Memory model $cat does not imply read-write coherence.")
    return when {
      accelerator != null -> accelerator.checker(solverFactory, program, isolated)
      native -> {
        check(isolated.isEmpty()) { "Isolated threads under $cat." }
        decisionProcedure.checker(solverFactory, isSc)
      }
      else -> CatOcChecker(solverFactory, cat, c11Modes(program), isolated)
    }
  }

  /**
   * Why a consistent execution of the [events] of [program] may not be one of the model, or null if
   * the encoding is exact; [tags] is why the C11 tags of the program are inexact, [order] why the
   * preserved program order of the graph is ([PpoOrder.inexact]).
   */
  fun inexact(events: Collection<E>, program: XCFA, tags: String?, order: String?): String? =
    when {
      accelerator != null -> accelerator.inexact(events, program, tags)
      isSc -> null
      else -> order ?: c11Inexact(events, tags)
    }

  override fun toString() = cat.name
}
