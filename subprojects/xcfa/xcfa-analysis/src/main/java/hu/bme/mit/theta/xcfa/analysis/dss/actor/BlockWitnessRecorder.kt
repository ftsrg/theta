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
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.BlockXcfaExtraction
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.model.XcfaLocation

/**
 * What a block's [DssBlockWitness] is built from: the states its SAFE runs reached, by start state,
 * and the violation conditions it computed and sent.
 */
internal class BlockWitnessRecorder {

  /**
   * The states of a SAFE run, and whether it kept the block's error locations as targets: only then
   * do they exclude the error's states, which a complemented (backward) witness needs.
   */
  private class RecordedStates(
    val states: Map<XcfaLocation, List<Expr<BoolType>>>,
    val keptTargets: Boolean,
  )

  private val byStart = HashMap<Expr<BoolType>, RecordedStates>()
  private val violations = mutableListOf<DssViolationRecord>()
  private val reported = mutableListOf<Expr<BoolType>>()

  /**
   * Records the reached states of a SAFE run from [start] on [extraction], mapped back to the
   * block's locations and passed through [toWitnessState], which may only replace a state by an
   * equivalent one: a backward witness complements them.
   */
  fun recordRun(
    start: Expr<BoolType>,
    block: Block,
    proof: LocationInvariants,
    extraction: BlockXcfaExtraction,
    keptTargets: Boolean,
    toWitnessState: (Expr<BoolType>) -> Expr<BoolType>,
  ) {
    // The entry's states are the preconditions, which the predecessors' exits already cover;
    // a bounded checker's proof may say nothing about them, which would hide the others
    val entry = extraction.entryLocation
    val keepEntry = block.isRoot || entry.incomingEdges.any { it != extraction.preconditionEdge }
    byStart[start] =
      RecordedStates(
        proof
          .getPartitions()
          .entries
          .filter { (clone, _) -> keepEntry || clone != entry }
          .mapNotNull { (clone, states) ->
            extraction.originalLocations[clone]?.let { it to states }
          }
          .groupBy({ it.first }, { it.second })
          .mapValues { (_, states) ->
            states.flatten().map { toWitnessState(it.toExpr()) }.distinct()
          },
        keptTargets,
      )
  }

  fun recordViolation(record: DssViolationRecord) {
    violations += record
  }

  fun recordSent(condition: Expr<BoolType>) {
    reported += condition
  }

  /** The witness of [block]; without invariants if its start states were [restricted]. */
  fun witness(
    block: Block,
    preconditions: PreconditionStore,
    restricted: Boolean,
  ): DssBlockWitness {
    fun invariants(keptTargetsOnly: Boolean) =
      if (restricted) null else invariants(block, preconditions, keptTargetsOnly)
    return DssBlockWitness(
      invariants(keptTargetsOnly = false),
      violations.toList(),
      reported.toList(),
      invariants(keptTargetsOnly = true),
    )
  }

  /**
   * Invariants from start states that cover the block's real entries, else from top; with
   * [keptTargetsOnly], only from runs that kept the error locations as targets.
   */
  private fun invariants(
    block: Block,
    preconditions: PreconditionStore,
    keptTargetsOnly: Boolean,
  ): Map<XcfaLocation, List<Expr<BoolType>>>? {
    val recorded = if (keptTargetsOnly) byStart.filterValues { it.keptTargets } else byStart
    val stored = preconditions.all().map { it.state }.distinct()
    val cover =
      when {
        !block.isRoot &&
          preconditions.hasHeardFromAll(block.predecessorIds) &&
          stored.isNotEmpty() &&
          stored.all { it in recorded } -> stored
        True() in recorded -> listOf(True())
        else -> return null
      }
    return cover
      .flatMap { recorded.getValue(it).states.entries }
      .groupBy({ it.key }, { it.value })
      .mapValues { (_, states) -> states.flatten().distinct() }
  }
}
