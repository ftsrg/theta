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
package hu.bme.mit.theta.xcfa.analysis.dss.decomposition

import hu.bme.mit.theta.xcfa.model.NopLabel
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.utils.getFlatLabels

const val DEFAULT_CUT_BLOCK_COUNT = 2

/** Edge visits of the search, about a few seconds. */
const val DEFAULT_CUT_SEARCH_BUDGET = 200_000_000L

enum class CutLoopHandling(val decompositionName: String) {
  ALLOW("MIN_CUT"),
  ABSORB_SELF_LOOPS("MIN_CUT_ABSORB_SELF_LOOPS"),
  FORBID("MIN_CUT_ACYCLIC"),
}

/** What the size of a block is, for the balance of a cut. */
enum class CutSizeMeasure {
  /** The locations of the block. */
  LOCATIONS,
  /** The labels on the edges of the block, without nops; an edge counts at least once. */
  LABELS;

  fun of(block: Block): Int =
    when (this) {
      LOCATIONS -> block.locations.size
      LABELS ->
        block.edges.sumOf { edge ->
          edge.getFlatLabels().count { it !is NopLabel }.coerceAtLeast(1)
        }
    }
}

/**
 * A cut with the fewest edges between blocks, then the most equal block sizes.
 *
 * A cut whose smallest block has less than [minShare] of the summed block sizes (by [sizeMeasure])
 * is only taken when no cut reaches that share. A cut whose smallest block is still under
 * [minBlockSize] leaves the procedure a single block. With [internalErrorEdges], every block takes
 * the error-only part its locations lead into (see [LinearBlockDecomposition]), so failing checks
 * on both sides of a cut neither forbid it nor end a block there.
 */
class MinCutDecomposition(
  private val blockCount: Int = DEFAULT_CUT_BLOCK_COUNT,
  private val loopHandling: CutLoopHandling = CutLoopHandling.ALLOW,
  private val searchBudget: Long = DEFAULT_CUT_SEARCH_BUDGET,
  private val minShare: Double = 0.0,
  private val sizeMeasure: CutSizeMeasure = CutSizeMeasure.LOCATIONS,
  private val minBlockSize: Int = 0,
  private val internalErrorEdges: Boolean = false,
) : DssBlockDecomposition {

  init {
    require(blockCount >= 1) { "The cut block count must be positive, got $blockCount" }
    require(minShare in 0.0..0.5) { "The minimal block share must be in 0..0.5, got $minShare" }
    require(minBlockSize >= 0) { "The minimal block size must not be negative, got $minBlockSize" }
  }

  override fun decompose(procedure: XcfaProcedure): BlockGraph = cut(procedure).blockGraph

  fun cut(procedure: XcfaProcedure): MinCut {
    val cut = loopAwareCut(procedure)
    if (minBlockSize == 0 || cut.blockGraph.blocks.size < 2) return cut
    val smallest = cut.blockGraph.blocks.minOf(sizeMeasure::of)
    if (smallest >= minBlockSize) return cut
    return MinCut(
      null,
      blockCount,
      SingleBlockDecomposition.decompose(procedure),
      cut.exhaustive,
      cut.fallbackReason,
      singleBlockReason =
        "the smallest block of the cut at ${cut.cutLocations.map { it.name }} has $smallest " +
          "${sizeMeasure.name.lowercase()}, under $minBlockSize",
    )
  }

  private fun loopAwareCut(procedure: XcfaProcedure): MinCut {
    if (loopHandling == CutLoopHandling.ALLOW) return plainCut(procedure)
    val reason =
      try {
        loopHandledCut(procedure)?.let {
          return it
        } ?: notPossibleReason(procedure)
      } catch (e: InterruptedException) {
        throw e
      } catch (e: Exception) {
        "${e.javaClass.simpleName}: ${e.message}"
      }
    return plainCut(procedure)
      .withFallback("${loopHandling.decompositionName} not possible ($reason)")
  }

  private fun plainCut(procedure: XcfaProcedure): MinCut {
    val search =
      CutSearch(
        procedure,
        acyclicOnly = false,
        searchBudget,
        minShare,
        sizeMeasure,
        errorOnly(procedure),
      )
    for (count in blockCount downTo 2) {
      val found = search.best(count - 1) ?: continue
      return MinCut(found, blockCount, found.graph, search.exhaustive)
    }
    return MinCut(
      null,
      blockCount,
      SingleBlockDecomposition.decompose(procedure),
      search.exhaustive,
    )
  }

  private fun loopHandledCut(procedure: XcfaProcedure): MinCut? {
    val acyclicOnly = loopHandling == CutLoopHandling.FORBID
    val search =
      CutSearch(procedure, acyclicOnly, searchBudget, minShare, sizeMeasure, errorOnly(procedure))
    for (count in blockCount downTo 2) {
      // Past a few cuts the exhaustive search runs out of budget on large procedures
      val found =
        search.best(count - 1)
          ?: (if (internalErrorEdges && acyclicOnly) search.spine(count - 1) else null)
          ?: continue
      if (acyclicOnly) return MinCut(found, blockCount, found.graph, search.exhaustive)
      val collapsed = collapseCycles(found.graph, onlySelfLoops = true)
      return if (collapsed.blocks.size < 2) null
      else MinCut(found, blockCount, collapsed, search.exhaustive)
    }
    return null
  }

  private fun errorOnly(procedure: XcfaProcedure): Set<XcfaLocation> =
    if (internalErrorEdges) LinearBlockDecomposition.errorOnlyLocations(procedure) else emptySet()

  private fun notPossibleReason(procedure: XcfaProcedure): String =
    when (loopHandling) {
      CutLoopHandling.FORBID ->
        "no cut of ${procedure.name} into 2..$blockCount blocks has an acyclic block graph"
      else -> "no cut of ${procedure.name} into 2..$blockCount blocks keeps two blocks"
    }
}

class MinCut
internal constructor(
  private val candidate: CutCandidate?,
  val requestedBlockCount: Int,
  val blockGraph: BlockGraph,
  val exhaustive: Boolean,
  val fallbackReason: String? = null,
  /**
   * Why the procedure is a single block although it can be cut (its smallest block is too small).
   */
  val singleBlockReason: String? = null,
) {

  internal fun withFallback(reason: String) =
    MinCut(candidate, requestedBlockCount, blockGraph, exhaustive, reason, singleBlockReason)

  val cutLocations: List<XcfaLocation> = candidate?.cutLocations.orEmpty()
  val cutEdges: List<XcfaEdge> = candidate?.cutEdges.orEmpty()
  val cutBlocks: List<Block> = candidate?.blocks.orEmpty()

  fun describe(): List<String> = buildList {
    val collapsed =
      if (blockGraph.blocks.size != cutBlocks.size.coerceAtLeast(1))
        ", ${blockGraph.blocks.size} blocks after collapsing self loops"
      else ""
    val fallback =
      fallbackReason?.let { ", fell back to MIN_CUT: $it" }.orEmpty() +
        singleBlockReason?.let { ", kept as a single block: $it" }.orEmpty()
    add(
      "DSS min cut: ${cutBlocks.size.coerceAtLeast(1)} blocks (requested $requestedBlockCount), " +
        "${cutEdges.size} cut edges at ${cutLocations.map { it.name }}, " +
        "search ${if (exhaustive) "exhaustive" else "stopped at the budget"}$collapsed$fallback"
    )
    cutEdges.forEach {
      add("DSS min cut edge: ${it.source.name} -> ${it.target.name} (${it.label})")
    }
    cutBlocks.forEachIndexed { index, block ->
      val side =
        when {
          cutBlocks.size != 2 -> ""
          index == 0 -> " (before the cut)"
          else -> " (after the cut)"
        }
      val names = block.locations.map { it.name }.sorted()
      val shown =
        if (names.size <= MAX_LOGGED_LOCATIONS) names.toString()
        else
          names.take(MAX_LOGGED_LOCATIONS).toString() +
            " ... ${names.size - MAX_LOGGED_LOCATIONS} more"
      add(
        "DSS min cut block ${block.id}$side: ${block.initialLocation.name} -> " +
          "${block.finalLocation.name}, ${block.locations.size} locations $shown"
      )
    }
  }

  private companion object {
    const val MAX_LOGGED_LOCATIONS = 40
  }
}

internal class CutCandidate(
  val cutLocations: List<XcfaLocation>,
  val cutEdges: List<XcfaEdge>,
  val blocks: List<Block>,
  val graph: BlockGraph,
  val spread: Int,
  val deviation: Int,
  /** The smallest block's part of the summed block sizes. */
  val share: Double,
)

private class CutSearch(
  private val procedure: XcfaProcedure,
  private val acyclicOnly: Boolean,
  private val budget: Long,
  private val minShare: Double = 0.0,
  private val sizeMeasure: CutSizeMeasure = CutSizeMeasure.LOCATIONS,
  /** Locations no cut may fall on, whose edges every block that reaches them shares. */
  private val errorOnly: Set<XcfaLocation> = emptySet(),
) {

  private val reachableEdges: Set<XcfaEdge> = buildSet {
    val seen = mutableSetOf(procedure.initLoc)
    val waitlist = ArrayDeque(listOf(procedure.initLoc))
    while (waitlist.isNotEmpty()) {
      for (edge in waitlist.removeFirst().outgoingEdges) {
        add(edge)
        if (seen.add(edge.target)) waitlist.addLast(edge.target)
      }
    }
  }

  private fun inDegree(location: XcfaLocation) =
    location.incomingEdges.count { it in reachableEdges }

  private val candidates: List<XcfaLocation> =
    reachableEdges
      .map { it.target }
      .distinct()
      .filter { it != procedure.initLoc && it.outgoingEdges.isNotEmpty() && it !in errorOnly }
      .sortedWith(compareBy({ inDegree(it) }, { it.name }))

  private val costs = candidates.map(::inDegree)
  private var visits = 0L
  var exhaustive = true
    private set

  /**
   * The cheapest valid cut at [cuts] locations, the most balanced of the equally cheap ones. With a
   * [minShare], the cheapest of the cuts that reach the share, or the cheapest one if none does.
   */
  fun best(cuts: Int): CutCandidate? {
    if (cuts > candidates.size) return null
    var best: CutCandidate? = null
    var bestCost = Int.MAX_VALUE
    var balanced: CutCandidate? = null
    var balancedCost = Int.MAX_VALUE
    // The cheapest cut bounds the search, or with a share to reach the cheapest balanced one
    fun bound() = if (minShare > 0.0) balancedCost else bestCost
    fun improves(candidate: CutCandidate, cost: Int, over: CutCandidate?, overCost: Int) =
      over == null || cost < overCost || (cost == overCost && isBetterBalanced(candidate, over))
    val chosen = ArrayList<Int>(cuts)

    fun search(from: Int, cost: Int) {
      if (chosen.size == cuts) {
        if (cost > bound()) return
        val candidate = evaluate(chosen.map(candidates::get)) ?: return
        if (improves(candidate, cost, best, bestCost)) {
          best = candidate
          bestCost = cost
        }
        if (
          minShare > 0.0 &&
            candidate.share >= minShare &&
            improves(candidate, cost, balanced, balancedCost)
        ) {
          balanced = candidate
          balancedCost = cost
        }
        return
      }
      val needed = cuts - chosen.size
      for (index in from..candidates.size - needed) {
        // candidates are sorted by cost, so the rest cost at least as much as this one
        if (cost + costs[index] * needed > bound()) break
        if (visits > budget) {
          exhaustive = false
          return
        }
        chosen.add(index)
        search(index + 1, cost + costs[index])
        chosen.removeAt(chosen.size - 1)
      }
    }

    search(0, 0)
    return balanced ?: best
  }

  /**
   * A cut at [cuts] locations on the spine: those every path to the final location passes, outside
   * every loop, spread evenly by their order. Each such location starts a block the earlier ones
   * cannot reach again, so the block graph is a chain; null if the spine is too short.
   */
  fun spine(cuts: Int): CutCandidate? {
    val target = procedure.finalLoc.orElse(null) ?: return null
    fun successors(location: XcfaLocation) =
      location.outgoingEdges.map { it.target }.filter { it !in errorOnly }
    val order = reversePostorder(procedure.initLoc, ::successors)
    val position = order.withIndex().associate { (index, location) -> location to index }
    if (target !in position) return null
    val idom = dominators(order, position, ::successors)
    val inLoop = cyclicLocations(order, ::successors)
    val chain =
      generateSequence(idom[target]) { location -> idom[location]?.takeIf { it != location } }
        .takeWhile { it != procedure.initLoc }
        .filter { it !in inLoop && it.outgoingEdges.isNotEmpty() }
        .toList()
        .asReversed()
    if (chain.size < cuts) return null
    val picked = mutableListOf<XcfaLocation>()
    for (i in 1..cuts) {
      val goal = order.size * i / (cuts + 1)
      picked +=
        chain.filter { it !in picked }.minBy { kotlin.math.abs(position.getValue(it) - goal) }
    }
    return evaluate(picked.sortedBy(position::getValue))
  }

  private fun isBetterBalanced(a: CutCandidate, b: CutCandidate): Boolean =
    compareValuesBy(a, b, { it.spread }, { it.deviation }) < 0

  private fun evaluate(cutLocations: List<XcfaLocation>): CutCandidate? {
    val cutSet = cutLocations.toSet()
    val owner = HashMap<XcfaEdge, Int>()
    val blocks = ArrayList<Block>()
    for ((index, start) in (listOf(procedure.initLoc) + cutLocations).withIndex()) {
      val locations = linkedSetOf(start)
      val edges = linkedSetOf<XcfaEdge>()
      val exits = linkedSetOf<XcfaLocation>()
      val waitlist = ArrayDeque(listOf(start))
      val expanded = mutableSetOf(start)
      while (waitlist.isNotEmpty()) {
        for (edge in waitlist.removeFirst().outgoingEdges) {
          visits++
          if (edge.target !in errorOnly && owner.putIfAbsent(edge, index) != null) return null
          edges += edge
          val target = edge.target
          locations += target
          if (target in cutSet) exits += target
          else if (expanded.add(target)) waitlist.addLast(target)
        }
      }
      if (exits.size > 1) return null
      val final =
        exits.singleOrNull()
          ?: locations
            .filter { it.outgoingEdges.isEmpty() }
            .minWithOrNull(compareBy({ it.error }, { it.name }))
          ?: locations.firstOrNull { it != start }
          ?: start
      blocks += Block("K$index", start, final, locations, edges)
    }
    val graph = BlockGraph.fromBlocksWithoutEdges(blocks)
    if (acyclicOnly && graph.getStatistics().cyclicSccs > 0) return null
    val wired = blocks.map { block -> graph.blocks.single { it.id == block.id } }
    val sizes = wired.map(sizeMeasure::of)
    return CutCandidate(
      cutLocations,
      reachableEdges
        .filter { it.target in cutSet }
        .sortedBy { "${it.source.name}->${it.target.name}" },
      wired,
      graph,
      spread = sizes.max() - sizes.min(),
      deviation = sizes.sumOf { kotlin.math.abs(it * sizes.size - sizes.sum()) },
      share = if (sizes.sum() == 0) 0.0 else sizes.min().toDouble() / sizes.sum(),
    )
  }
}

internal fun reversePostorder(
  root: XcfaLocation,
  successors: (XcfaLocation) -> List<XcfaLocation>,
): List<XcfaLocation> {
  val post = ArrayList<XcfaLocation>()
  val seen = hashSetOf(root)
  val stack = ArrayDeque(listOf(root to successors(root).iterator()))
  while (stack.isNotEmpty()) {
    val (location, next) = stack.last()
    if (next.hasNext()) {
      val successor = next.next()
      if (seen.add(successor)) stack.addLast(successor to successors(successor).iterator())
    } else {
      post += location
      stack.removeLast()
    }
  }
  return post.asReversed()
}

/** Immediate dominators (Cooper, Harvey and Kennedy); the root is its own. */
internal fun dominators(
  order: List<XcfaLocation>,
  position: Map<XcfaLocation, Int>,
  successors: (XcfaLocation) -> List<XcfaLocation>,
): Map<XcfaLocation, XcfaLocation> {
  val predecessors = HashMap<XcfaLocation, MutableList<XcfaLocation>>()
  for (location in order) {
    for (successor in successors(location)) predecessors.getOrPut(successor, ::mutableListOf) +=
      location
  }
  val idom = hashMapOf(order.first() to order.first())
  fun intersect(a: XcfaLocation, b: XcfaLocation): XcfaLocation {
    var x = a
    var y = b
    while (x != y) {
      while (position.getValue(x) > position.getValue(y)) x = idom.getValue(x)
      while (position.getValue(y) > position.getValue(x)) y = idom.getValue(y)
    }
    return x
  }
  var changed = true
  while (changed) {
    changed = false
    for (location in order.drop(1)) {
      val processed = predecessors[location].orEmpty().filter { it in idom }
      if (processed.isEmpty()) continue
      val dominator = processed.reduce(::intersect)
      if (idom[location] != dominator) {
        idom[location] = dominator
        changed = true
      }
    }
  }
  return idom
}

/** The locations on a cycle. */
internal fun cyclicLocations(
  order: List<XcfaLocation>,
  successors: (XcfaLocation) -> List<XcfaLocation>,
): Set<XcfaLocation> {
  val ids = order.withIndex().associate { (index, location) -> location to "$index" }
  val graph =
    order.associate { ids.getValue(it) to successors(it).mapNotNullTo(hashSetOf(), ids::get) }
  return getSCCs(graph)
    .filter { it.size > 1 || it.single() in graph.getValue(it.single()) }
    .flatMapTo(hashSetOf()) { component -> component.map { order[it.toInt()] } }
}
