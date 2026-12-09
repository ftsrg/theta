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

import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure

/**
 * MIN_CUT_ACYCLIC's spine cut, with every branch region that is larger than a block split into one
 * block per arm. The arm blocks start at the branch location, as port blocks do, and each arm is
 * decomposed the same way, so a loop stays inside one block and the block graph is acyclic.
 *
 * The spine of a region is the locations outside loops on every path from its entry to its exit.
 * Consecutive gaps between them are merged into blocks of about the procedure's size divided by
 * [blockCount]. Edges into the error-only part stay inside the blocks, as with
 * `--dss-internal-error-edges`. A result that is not an acyclic graph with one root falls back to
 * [fallback].
 */
class SpinePortDecomposition(
  private val blockCount: Int,
  private val fallback: DssBlockDecomposition =
    MinCutDecomposition(blockCount, CutLoopHandling.FORBID, internalErrorEdges = true),
) : DssBlockDecomposition {

  init {
    require(blockCount >= 1) { "The cut block count must be positive, got $blockCount" }
  }

  override fun decompose(procedure: XcfaProcedure): BlockGraph {
    val errorOnly = LinearBlockDecomposition.errorOnlyLocations(procedure)
    if (procedure.initLoc.outgoingEdges.none { it.target !in errorOnly }) {
      return fallback.decompose(procedure)
    }
    val graph =
      runCatching { Builder(procedure, errorOnly).build() }
        .getOrNull()
        ?.takeIf { it.getStatistics().cyclicSccs == 0 }
    return graph ?: fallback.decompose(procedure)
  }

  private inner class Builder(
    private val procedure: XcfaProcedure,
    private val errorOnly: Set<XcfaLocation>,
  ) {

    private fun own(location: XcfaLocation) =
      location.outgoingEdges.filter { it.target !in errorOnly }

    private val inLoop: Set<XcfaLocation> =
      reversePostorder(procedure.initLoc) { location -> own(location).map { it.target } }
        .let { order -> cyclicLocations(order) { location -> own(location).map { it.target } } }

    private val target: Int =
      (reversePostorder(procedure.initLoc) { location -> own(location).map { it.target } }.size /
          blockCount)
        .coerceAtLeast(1)

    private val blocks = mutableListOf<Block>()

    fun build(): BlockGraph {
      val exit = procedure.finalLoc.orElse(null)
      region(procedure.initLoc, own(procedure.initLoc), exit, portsAtEntry = false)
      return BlockGraph.fromBlocksWithoutEdges(blocks).also { it.checkConsistency() }
    }

    /** What is reachable from [entry] over [first], not expanding [stop]. */
    private inner class Reach(entry: XcfaLocation, first: List<XcfaEdge>, stop: XcfaLocation?) {
      val edges = linkedSetOf<XcfaEdge>()
      val locations = linkedSetOf(entry)

      init {
        val waitlist = ArrayDeque<XcfaEdge>(first)
        while (waitlist.isNotEmpty()) {
          val edge = waitlist.removeFirst()
          if (!edges.add(edge)) continue
          if (locations.add(edge.target) && edge.target != stop) waitlist.addAll(own(edge.target))
        }
      }

      fun reaches(location: XcfaLocation) = edges.any { it.target == location }
    }

    /** Decomposes what [entry] reaches over [first] before [exit] (to its dead ends if null). */
    private fun region(
      entry: XcfaLocation,
      first: List<XcfaEdge>,
      exit: XcfaLocation?,
      portsAtEntry: Boolean,
    ) {
      val spine = if (exit == null) emptyList() else spine(entry, first, exit)
      val points = listOf(entry) + spine
      var start = entry
      val pending = linkedSetOf<XcfaEdge>()
      var pendingSize = 0
      fun flush(end: XcfaLocation?) {
        if (pending.isEmpty()) return
        emit(start, end, pending)
        pending.clear()
        pendingSize = 0
      }
      for ((index, from) in points.withIndex()) {
        val to = spine.getOrNull(index) ?: exit
        val gapEdges = if (index == 0) first else own(from)
        val gap = Reach(from, gapEdges, to)
        val arms = arms(from, gapEdges, to)
        val splittable =
          arms != null &&
            gap.locations.size > target &&
            (index > 0 || portsAtEntry) &&
            from != procedure.initLoc
        if (splittable) {
          flush(from)
          for ((edge, arm) in arms!!) {
            if (to != null && arm.reaches(to)) region(from, listOf(edge), to, portsAtEntry = false)
            else emit(from, null, arm.edges)
          }
          if (to == null) return
          start = to
        } else {
          if (pending.isEmpty()) start = from
          pending += gap.edges
          pendingSize += gap.locations.size
          if (to != null && pendingSize >= target) {
            flush(to)
            start = to
          }
        }
      }
      flush(exit?.takeIf { pending.any { it.target == exit } })
    }

    /** The spine of [entry]'s region over [first] up to [exit], in order. */
    private fun spine(
      entry: XcfaLocation,
      first: List<XcfaEdge>,
      exit: XcfaLocation,
    ): List<XcfaLocation> {
      fun successors(location: XcfaLocation) =
        when (location) {
          exit -> emptyList()
          entry -> first.map { it.target }
          else -> own(location).map { it.target }
        }
      val order = reversePostorder(entry, ::successors)
      val position = order.withIndex().associate { (index, location) -> location to index }
      if (exit !in position) return emptyList()
      val idom = dominators(order, position, ::successors)
      return generateSequence(idom[exit]) { location -> idom[location]?.takeIf { it != location } }
        .takeWhile { it != entry }
        .filter { it !in inLoop && own(it).isNotEmpty() }
        .toList()
        .asReversed()
    }

    /**
     * The arms of a branch at [from] over [edges], if it has two or more that share no location.
     */
    private fun arms(
      from: XcfaLocation,
      edges: List<XcfaEdge>,
      to: XcfaLocation?,
    ): List<Pair<XcfaEdge, Reach>>? {
      if (edges.size < 2) return null
      val arms = edges.map { it to Reach(from, listOf(it), to) }
      val seen = hashSetOf<XcfaLocation>()
      for ((_, arm) in arms) {
        for (location in arm.locations) {
          if (location == from || location == to) continue
          if (!seen.add(location)) return null
        }
      }
      return arms
    }

    /** A block over [edges] from [start] to [end], or to a dead end, with its error-only part. */
    private fun emit(start: XcfaLocation, end: XcfaLocation?, edges: Set<XcfaEdge>) {
      val all = linkedSetOf<XcfaEdge>().apply { addAll(edges) }
      val locations =
        linkedSetOf(start).apply {
          edges.forEach {
            add(it.source)
            add(it.target)
          }
        }
      val final =
        end
          ?: locations
            .filter { own(it).isEmpty() }
            .minWithOrNull(compareBy({ it.error }, { it.name }))
          ?: locations.last()
      // A final location with successors starts blocks, which take its error edges
      for (location in locations.toList()) {
        if (location == final && location != start && own(location).isNotEmpty()) continue
        val waitlist = ArrayDeque(listOf(location))
        while (waitlist.isNotEmpty()) {
          for (edge in waitlist.removeFirst().outgoingEdges) {
            if (edge.target !in errorOnly || !all.add(edge)) continue
            if (locations.add(edge.target)) waitlist.addLast(edge.target)
          }
        }
      }
      blocks += Block("S${blocks.size}", start, final, locations, all)
    }
  }
}
