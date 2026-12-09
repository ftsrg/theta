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

import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DEFAULT_SEMANTIC_UNROLLINGS
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerCombination
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerKind
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssOriginPostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPreconditionHandling
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifiedPredicates
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssTreeAbstraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationConditions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationMessages
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationStorage

/** Legacy Z3: its interpolation handles C integer arithmetic, but it is not thread-safe. */
const val DEFAULT_DSS_SOLVER = "Z3"

/** The solver of the concurrent executor, which needs a thread-safe one. */
const val CONCURRENT_DSS_SOLVER = "Z3:new"

/** The options of a [PredicateBlockBehavior], grouped by the part of the analysis they tune. */
data class DssBlockOptions(
  val precision: DssPrecisionOptions = DssPrecisionOptions(),
  val postcondition: DssPostconditionOptions = DssPostconditionOptions(),
  val violations: DssViolationOptions = DssViolationOptions(),
  val generalization: DssGeneralizationOptions = DssGeneralizationOptions(),
  val preconditionHandling: DssPreconditionHandling = DssPreconditionHandling.THETA,
  /** A checker that fails is retried with the roster's next one. */
  val checkerFallback: Boolean = false,
  /** Versions every postcondition with its inputs, and sends empty ones (`DssMeetingActor`). */
  val trackSummaries: Boolean = false,
  /** A round of budgets that every checker runs out of asks for the block to be cut. */
  val cutOnTimeout: Boolean = false,
  val quantifiedPredicates: DssQuantifiedPredicates = DssQuantifiedPredicates.KEEP,
  /**
   * Experimental: a known error path whose condition cannot be freed of auxiliary variables is
   * excluded by a quantified formula instead of by its instances.
   */
  val quantifiedExclusions: Boolean = false,
  /**
   * Every run's exit gets an edge into the error, with a `false` condition when there is no
   * violation condition: a block-encoded checker drops what cannot reach the error, and the exit's
   * states are the postcondition.
   */
  val exitEdge: Boolean = false,
) {
  init {
    val byOrigin = violations.storage == DssViolationStorage.ORIGIN
    require(
      !byOrigin ||
        (violations.messages == DssViolationMessages.PER_PATH &&
          violations.conditions != DssViolationConditions.ALL_PATHS)
    ) {
      "--dss-violation-storage ORIGIN needs --dss-violation-messages PER_PATH and " +
        "--dss-violation-conditions PATHS or GRAPH_PATHS"
    }
    require(
      violations.originPostcondition == DssOriginPostcondition.KEPT_CONDITIONS ||
        (byOrigin && precision.resetForEveryRun)
    ) {
      "--dss-origin-postcondition NO_CONDITIONS needs --dss-violation-storage ORIGIN and " +
        "--dss-reset-precision"
    }
    require(
      byOrigin ||
        (preconditionHandling == DssPreconditionHandling.THETA && !violations.newOriginFromTop)
    ) {
      "--dss-precondition-handling CPACHECKER and --dss-new-origin-from-top need " +
        "--dss-violation-storage ORIGIN"
    }
  }
}

data class DssPrecisionOptions(
  /** Seed the start precision with every assume condition of the program. */
  val globalPredicatePool: Boolean = true,
  /** Of the global pool, keep only the conditions over a variable of the block. */
  val blockLocalPool: Boolean = false,
  /** CPAchecker's `resetPrecisionForEveryRun`. */
  val resetForEveryRun: Boolean = false,
  /** Add the predicates of the block's earlier runs to its next runs. */
  val reuseBlockPrecision: Boolean = false,
  /** Every run's precision gets the atoms of its start state; CPAchecker adds none. */
  val startStateAtoms: Boolean = true,
)

data class DssPostconditionOptions(
  /** From the paths of a CEGAR checker's tree (`TreePostcondition.kt`) where there is one. */
  val tree: Boolean = false,
  val treeExitPaths: Boolean = false,
  val treeAbstraction: DssTreeAbstraction = DssTreeAbstraction.CARTESIAN,
)

/** How violation conditions are built, sent and kept (`ViolationConditions.kt`). */
data class DssViolationOptions(
  val conditions: DssViolationConditions = DssViolationConditions.ALL_PATHS,
  /** A run that found known paths only is rerun with them excluded, to find another one. */
  val knownPathSearch: Boolean = true,
  val messages: DssViolationMessages = DssViolationMessages.DISJUNCTION,
  val storage: DssViolationStorage = DssViolationStorage.SENDER,
  val originPostcondition: DssOriginPostcondition = DssOriginPostcondition.KEPT_CONDITIONS,
  /**
   * CPAchecker's `seenPrefixes`: a condition with a new origin, in a block with loop predecessors,
   * takes its violation conditions from a run from top instead of from the preconditions.
   */
  val newOriginFromTop: Boolean = false,
)

data class DssGeneralizationOptions(
  /** Failed probes per sender before it is no longer generalized; 0 turns probes off. */
  val gas: Int = 0,
  val generalizers: List<DssGeneralizerKind> = listOf(DssGeneralizerKind.GSPACER),
  val combination: DssGeneralizerCombination = DssGeneralizerCombination.FIRST,
  val semanticUnrollings: Int = DEFAULT_SEMANTIC_UNROLLINGS,
)
