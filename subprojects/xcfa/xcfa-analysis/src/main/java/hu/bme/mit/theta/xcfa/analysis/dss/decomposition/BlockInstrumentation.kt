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

import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.model.XcfaBuilder
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaGlobalVar
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedure
import hu.bme.mit.theta.xcfa.model.XcfaProcedureBuilder
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import hu.bme.mit.theta.xcfa.passes.changeVars
import java.util.IdentityHashMap
import java.util.Optional

/** The program of [instrumentBlocks], made of its instrumented [graph]. */
class InstrumentedProgram(val xcfa: XCFA, val procedure: XcfaProcedure, val graph: BlockGraph)

/**
 * [graph] with [passes] run on a copy of each block, so that a property's checks are added to the
 * finished blocks and do not shape the decomposition. A block keeps its id, entry and exit, and
 * what the passes add stays inside it; the block ending at the program's final location gets it as
 * its own final location. One [passes] serves every block, so a pass keeps its state (its ghosts,
 * its memory arrays) across them; the globals the passes add become the program's.
 *
 * The program is rebuilt from the instrumented blocks, on copies of the locations ([xcfa] is left
 * as it was). The locations and local variables a pass adds are named after their block: equal
 * locations would be one in a set, and a pass's counters run on in a process that instruments again
 * (a restart after a cut), while a worker process instruments once and must name them the same.
 */
fun instrumentBlocks(
  xcfa: XCFA,
  procedure: XcfaProcedure,
  graph: BlockGraph,
  passes: ProcedurePassManager,
): InstrumentedProgram {
  val owners = graph.blocks.flatMap { block -> block.edges.map { it to block.id } }
  require(owners.size == owners.distinctBy { it.first }.size) {
    "DSS: blocks that share edges (port blocks) cannot be instrumented one by one"
  }
  val programFinal = procedure.finalLoc.orElse(null)
  val programError = procedure.errorLoc.orElse(null)
  val globals = LinkedHashSet<XcfaGlobalVar>(xcfa.globalVars)
  val vars = LinkedHashSet(procedure.vars)
  val programCopies = HashMap<XcfaLocation, XcfaLocation>()
  fun programCopy(original: XcfaLocation) = programCopies.getOrPut(original) { original.copy() }

  val blocks =
    graph.blocks
      .sortedBy { it.id }
      .map { block ->
        val suffix = block.id.replace(Regex("[^A-Za-z0-9]"), "_")
        val copies = block.locations.associateWith { it.copy() }
        val originalOf = IdentityHashMap<XcfaLocation, XcfaLocation>()
        copies.forEach { (original, copy) -> originalOf[copy] = original }
        val builder =
          XcfaProcedureBuilder(
            procedure.name,
            passes,
            procedure.params.toMutableList(),
            procedure.vars.toMutableSet(),
            copies.values.toMutableSet(),
            block.edges.mapTo(linkedSetOf()) { edge ->
              XcfaEdge(copies[edge.source]!!, copies[edge.target]!!, edge.label, edge.metadata)
                .also {
                  it.source.outgoingEdges.add(it)
                  it.target.incomingEdges.add(it)
                }
            },
            prop = procedure.prop,
          )
        builder.copyMetaLocs(
          copies[block.initialLocation]!!,
          Optional.ofNullable(copies[programFinal]?.takeIf { block.finalLocation == programFinal }),
          Optional.ofNullable(programError?.let { copies[it] }),
        )
        val parent = XcfaBuilder(xcfa.name, LinkedHashSet(globals))
        parent.addProcedure(builder)
        val built = parent.build().procedures.single()
        globals.addAll(parent.getVars())

        val added = built.vars.filter { it !in procedure.vars }
        val renamed: Map<VarDecl<*>, VarDecl<*>> =
          added.withIndex().associate { (i, v) ->
            v to Var("${v.name.replace(Regex("[0-9]+"), "")}__${suffix}_$i", v.type)
          }
        vars.addAll(renamed.values)
        val locations = IdentityHashMap<XcfaLocation, XcfaLocation>()
        for (location in built.locs) {
          locations[location] =
            originalOf[location]?.let(::programCopy)
              ?: XcfaLocation(
                "${location.name}__$suffix",
                location.initial,
                location.final,
                location.error,
                location.metadata,
              )
        }
        val edges =
          built.edges.mapTo(linkedSetOf()) { edge ->
            XcfaEdge(
              locations.getValue(edge.source),
              locations.getValue(edge.target),
              edge.label.changeVars(renamed),
              edge.metadata,
            )
          }
        val entry = programCopy(block.initialLocation)
        val exit = programCopy(block.finalLocation)
        val used = edges.flatMapTo(linkedSetOf()) { listOf(it.source, it.target) }
        block.copy(
          initialLocation = entry,
          finalLocation = exit,
          locations = linkedSetOf(entry, exit) + used,
          edges = edges,
        )
      }

  val locations = blocks.flatMapTo(linkedSetOf()) { it.locations }
  val edges = blocks.flatMapTo(linkedSetOf()) { it.edges }
  check(locations.groupBy { it.name }.values.all { it.size == 1 }) {
    "DSS: instrumented location names are not unique"
  }
  // Only the added names: the program may already have equal names (the frontend's per-procedure
  // counters, after inlining)
  val addedNames = vars.filter { it !in procedure.vars }.map { it.name }
  check(
    addedNames.size == addedNames.toSet().size &&
      addedNames.none { name -> procedure.vars.any { it.name == name } }
  ) {
    "DSS: instrumented variable names are not unique"
  }
  edges.forEach {
    it.source.outgoingEdges.add(it)
    it.target.incomingEdges.add(it)
  }
  val instrumented =
    XcfaProcedure(
      name = procedure.name,
      params = procedure.params,
      vars = vars,
      locs = locations,
      edges = edges,
      initLoc = programCopy(procedure.initLoc),
      finalLoc = Optional.ofNullable(programFinal?.let(::programCopy)?.takeIf { it in locations }),
      errorLoc =
        Optional.ofNullable(
          programError?.let(::programCopy)?.takeIf { it in locations }
            ?: locations.firstOrNull { it.error }
        ),
      prop = procedure.prop,
    )
  val program =
    XCFA(
        xcfa.name,
        globals,
        unsafeUnrollUsed = xcfa.unsafeUnrollUsed,
        overApproximatedVars = xcfa.overApproximatedVars,
        overApproximationScratchVars = xcfa.overApproximationScratchVars,
      )
      .recreate(
        setOf(instrumented),
        listOf(instrumented to (xcfa.initProcedures.singleOrNull()?.second ?: emptyList())),
      )
  val instrumentedGraph = BlockGraph(blocks.toCollection(linkedSetOf()))
  instrumentedGraph.checkConsistency()
  return InstrumentedProgram(program, instrumented, instrumentedGraph)
}
