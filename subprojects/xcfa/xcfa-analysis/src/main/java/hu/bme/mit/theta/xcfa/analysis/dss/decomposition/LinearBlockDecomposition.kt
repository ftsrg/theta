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
 * CPAchecker's `LINEAR_DECOMPOSITION`: a block ends at every branch, join or dead end.
 *
 * With [internalErrorEdges], the part of the procedure from which every path leads to an error
 * location ([errorOnlyLocations]) is no block boundary: each block also takes the edges from its
 * locations into that part, and the part itself, so a check that fails jumps to an error inside the
 * block instead of ending it. Blocks then share that part's edges, as port blocks share theirs.
 */
class LinearBlockDecomposition(
  private val internalErrorEdges: Boolean = false,
  private val isBlockEnd: ((XcfaLocation) -> Boolean)? = null,
) : DssBlockDecomposition {

  override fun decompose(procedure: XcfaProcedure): BlockGraph {
    // Passes can remove every edge; such a procedure is one empty block, not none
    if (procedure.initLoc.outgoingEdges.isEmpty()) {
      return SingleBlockDecomposition.decompose(procedure)
    }
    val errorOnly = if (internalErrorEdges) errorOnlyLocations(procedure) else emptySet()
    // A procedure that can only fail has no block boundary left to keep
    if (procedure.initLoc.outgoingEdges.all { it.target in errorOnly }) {
      return LinearBlockDecomposition(isBlockEnd = isBlockEnd).decompose(procedure)
    }
    fun XcfaLocation.ownOutgoing() = outgoingEdges.filter { it.target !in errorOnly }
    val blockEnd = isBlockEnd ?: { it.incomingEdges.size != 1 || it.ownOutgoing().size != 1 }
    val errorEdgesFrom = ErrorPart(errorOnly)

    val blocks = mutableListOf<Block>()
    val visitedEdges = mutableSetOf<XcfaEdge>()
    var nextId = 0

    val stack = ArrayDeque<Pair<XcfaEdge, Chain>>()
    for (edge in procedure.initLoc.ownOutgoing()) {
      stack.addLast(edge to Chain(procedure.initLoc))
    }

    while (stack.isNotEmpty()) {
      val (edge, chain) = stack.removeLast()
      if (!visitedEdges.add(edge)) continue

      chain.locations.add(edge.source)
      chain.locations.add(edge.target)
      chain.edges.add(edge)

      if (blockEnd(edge.target)) {
        val successors = edge.target.ownOutgoing()
        // A final location with successors starts blocks, which take its error edges
        for (location in chain.locations.toList()) {
          val startsOthers = location == edge.target && location != chain.initialLocation
          if (!startsOthers || successors.isEmpty()) {
            errorEdgesFrom(location, chain)
          }
        }
        blocks.add(
          Block(
            id = "L${nextId++}",
            initialLocation = chain.initialLocation,
            finalLocation = edge.target,
            locations = chain.locations,
            edges = chain.edges,
          )
        )
        for (next in successors) {
          stack.addLast(next to Chain(edge.target))
        }
      } else {
        stack.addLast(edge.target.ownOutgoing().single() to chain)
      }
    }

    return BlockGraph.fromBlocksWithoutEdges(blocks)
  }

  private class Chain(val initialLocation: XcfaLocation) {

    val locations: MutableSet<XcfaLocation> = mutableSetOf(initialLocation)
    val edges: MutableSet<XcfaEdge> = mutableSetOf()
  }

  /** Adds the edges from a location into the error-only part, and all of that part it reaches. */
  private class ErrorPart(private val errorOnly: Set<XcfaLocation>) {

    operator fun invoke(location: XcfaLocation, chain: Chain) {
      val waitlist = ArrayDeque(listOf(location))
      while (waitlist.isNotEmpty()) {
        for (edge in waitlist.removeFirst().outgoingEdges) {
          if (edge.target !in errorOnly || !chain.edges.add(edge)) continue
          if (chain.locations.add(edge.target)) waitlist.addLast(edge.target)
        }
      }
    }
  }

  companion object {

    fun defaultIsBlockEnd(location: XcfaLocation): Boolean =
      location.incomingEdges.size != 1 || location.outgoingEdges.size != 1

    /** The error locations, and every location with edges whose targets are all such. */
    fun errorOnlyLocations(procedure: XcfaProcedure): Set<XcfaLocation> {
      val errorOnly = procedure.locs.filterTo(hashSetOf()) { it.error }
      val waitlist = ArrayDeque(errorOnly)
      while (waitlist.isNotEmpty()) {
        for (edge in waitlist.removeFirst().incomingEdges) {
          val source = edge.source
          if (source in errorOnly || source == procedure.initLoc) continue
          if (source.outgoingEdges.all { it.target in errorOnly }) {
            errorOnly.add(source)
            waitlist.addLast(source)
          }
        }
      }
      return errorOnly
    }
  }
}
