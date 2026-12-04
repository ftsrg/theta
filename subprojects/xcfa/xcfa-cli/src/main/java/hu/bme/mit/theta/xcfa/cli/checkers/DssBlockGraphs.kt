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
package hu.bme.mit.theta.xcfa.cli.checkers

import hu.bme.mit.theta.xcfa.analysis.dss.actor.DssRun
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.ProgramReversal
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.reverseBlockGraph
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.BlockGraph
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.CutSizeMeasure
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.DssBlockDecomposition
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.cut
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.cutBlock
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.getStatistics
import hu.bme.mit.theta.xcfa.model.XcfaProcedure

/** Block ids of the backward network, apart from the forward network's. */
private const val BACKWARD_BLOCK_PREFIX = "R."

/**
 * The block graphs of a DSS run: of the [procedure] ([forward]), of its [reversal] ([backward]), or
 * both. A block is cut in the forward graph (in the backward one when there is no forward one), and
 * the backward graph is then rebuilt from the forward one: shared block boundaries are where the
 * two directions can meet.
 */
internal class DssBlockGraphs(
  procedure: XcfaProcedure,
  private val decomposition: DssBlockDecomposition,
  private val cutDecomposition: DssBlockDecomposition,
  val reversal: ProgramReversal?,
  withForward: Boolean,
) {

  var forward: BlockGraph? =
    if (withForward) decomposition.decompose(procedure).also { it.checkConsistency() } else null
    private set

  var backward: BlockGraph? = backwardOf(forward)
    private set

  private val cuts = mutableListOf<String>()

  /** The blocks cut so far, in order, so that a worker process can redo them. */
  val cutIds: List<String>
    get() = cuts.toList()

  val all: List<BlockGraph>
    get() = listOfNotNull(forward, backward)

  /** The network index of [forward] and [backward] in a run on [all]. */
  val forwardIndex: Int?
    get() = if (forward != null) 0 else null

  val backwardIndex: Int?
    get() = if (backward == null) null else if (forward == null) 0 else 1

  init {
    require(withForward || reversal != null) { "DSS needs a forward or a backward block graph" }
  }

  private fun backwardOf(forward: BlockGraph?): BlockGraph? =
    reversal?.let {
      val graph =
        if (forward != null) reverseBlockGraph(forward, it)
        else decomposition.decompose(it.procedure)
      graph.checkConsistency()
      graph.withIdPrefix(BACKWARD_BLOCK_PREFIX)
    }

  /** Cuts block [id] (see the class documentation). */
  fun cut(id: String) {
    val current = forward
    if (current == null) backward = cutOrFail(backward!!, id)
    else {
      forward = cutOrFail(current, id)
      backward = backwardOf(forward)
    }
    cuts += id
  }

  private fun cutOrFail(graph: BlockGraph, id: String): BlockGraph =
    checkNotNull(graph.cut(id, cutDecomposition)) {
      "DSS block $id was to be cut, but it has no cut"
    }

  /**
   * The block that a cut of block [id] cuts, or null if none: a backward block of `BIDIRECTIONAL`
   * keeps the id of the forward block it reverses, with a suffix if that was split.
   */
  fun cutTargetOf(id: String): String? {
    val forward = forward
    if (forward == null || forward.blocks.any { it.id == id }) return id
    val reversed = id.removePrefix(BACKWARD_BLOCK_PREFIX)
    return forward.blocks
      .map { it.id }
      .filter { reversed == it || reversed.startsWith("$it.") }
      .maxByOrNull { it.length }
  }

  /**
   * Whether [block] of [runGraph] (the graph of the run, see [adopt]) can be cut; [inPlace] when
   * the executor replaces it in its own graph, which may have changed since the run started.
   */
  fun hasCut(block: Block, inPlace: Boolean, runGraph: BlockGraph): Boolean {
    if (inPlace) return cutBlock(block, cutDecomposition) != null
    val target = cutTargetOf(block.id) ?: return false
    return cutBlock(runGraph.blocks.single { it.id == target }, cutDecomposition) != null
  }

  /**
   * The graphs the witnesses of [run] are about: [runForward], the forward graph the run's blocks
   * were built from (the instrumented one, see `instrumentBlocks`), and for blocks cut in place,
   * the graph the run ended with.
   */
  fun adopt(run: DssRun, runForward: BlockGraph?) {
    if (runForward != null) forward = runForward
    val graph = run.blockGraphs.singleOrNull() ?: return
    if (forward != null) forward = graph else backward = graph
  }

  fun statistics(): String = all.joinToString(" | ") { "${it.getStatistics()}" }

  /**
   * For `--dss-block-graph-file`: blocks with their ends, successors and edges, by location name.
   */
  fun toJson(): String = all.joinToString(",", "[", "]") { it.toJson() }

  fun blockSizes(): String = all.joinToString(" | ", transform = ::blockSizesOf)
}

internal fun blockSizesOf(graph: BlockGraph): String =
  graph.blocks.joinToString(" ") {
    "${it.id}=${CutSizeMeasure.LOCATIONS.of(it)}/${CutSizeMeasure.LABELS.of(it)}"
  }

private fun BlockGraph.toJson(): String {
  fun str(s: String) = "\"" + s.replace("\\", "\\\\").replace("\"", "\\\"") + "\""
  return blocks
    .sortedBy { it.id }
    .joinToString(",", "[", "]") { block ->
      val edges =
        block.edges.joinToString(",", "[", "]") {
          "[${str(it.source.name)},${str(it.target.name)}]"
        }
      "{\"id\":${str(block.id)},\"initial\":${str(block.initialLocation.name)}," +
        "\"final\":${str(block.finalLocation.name)}," +
        "\"successors\":${block.successorIds.sorted().joinToString(",", "[", "]") { str(it) }}," +
        "\"edges\":$edges}"
    }
}
