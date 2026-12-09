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
package hu.bme.mit.theta.xcfa.analysis.monolithic

import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.model.Valuation
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.xcfa.model.EmptyMetaData
import hu.bme.mit.theta.xcfa.model.MetaData
import hu.bme.mit.theta.xcfa.model.SequenceLabel
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLabel
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.model.XcfaProcedureBuilder
import hu.bme.mit.theta.xcfa.passes.ProcedurePass
import hu.bme.mit.theta.xcfa.passes.structure.EliminateSelfLoops
import hu.bme.mit.theta.xcfa.passes.structure.LbePass
import hu.bme.mit.theta.xcfa.utils.AssignStmtLabel

/**
 * Block encoding for [XcfaSingleThreadToMonolithicAdapter]: a transition is a whole loop-free path
 * between the locations that full LBE keeps (loop heads, branch points it cannot merge, init,
 * error), so a bound counts blocks instead of edges. A k-induction step then starts at a block
 * boundary, not in the middle of a loop body. Only for error-location reachability: edges that
 * cannot reach the error location are dropped first.
 *
 * LBE merges branches into NondetLabels, and their SMT encoding does not tell which branch a model
 * took. So, before LBE, each branching location stores the index of its taken outgoing edge in a
 * ghost variable, and [expand] follows these choices through the graph recorded before LBE.
 *
 * With [keepExits] (a DSS block, whose states at its exit are its postcondition), dead ends and
 * locations whose edges all enter the error location are kept as well, with the paths to them.
 */
internal class BlockEncoding(parseContext: ParseContext, val keepExits: Boolean = false) {

  private val intType: Type = ctrlType(parseContext)

  private class Recorded(
    val outgoing: Map<String, List<XcfaEdge>>,
    val choices: Map<String, VarDecl<*>>,
  )

  private val recorded = LinkedHashMap<String, Recorded>()
  private var choiceCnt = 0

  val passes: List<ProcedurePass> =
    listOf(
      EliminateSelfLoops(),
      ErrorReachingEdgesPass(),
      RecordChoicesPass(),
      LbePass(parseContext, LbePass.LbeLevel.LBE_FULL, keep = ::keeps),
    )

  /** An exit that [keepExits] keeps: a dead end, or a location that only enters the error. */
  private fun keeps(location: XcfaLocation): Boolean =
    keepExits &&
      !location.error &&
      (location.outgoingEdges.isEmpty() || location.outgoingEdges.all { it.target.error })

  fun isChoiceVar(v: VarDecl<*>): Boolean = v.name.startsWith(CHOICE_PREFIX)

  /** The original labels of [blockEdge] along the path the choices in [post] select. */
  fun expand(procedure: String, blockEdge: XcfaEdge, post: Valuation): XcfaLabel {
    val path = expandEdges(procedure, blockEdge, post)
    return SequenceLabel(
      path.map { it.label }.flatMap { if (it is SequenceLabel) it.labels else listOf(it) },
      path.fold(EmptyMetaData as MetaData) { metadata, edge -> metadata.combine(edge.metadata) },
    )
  }

  /** The original edges of [blockEdge] along the path the choices in [post] select. */
  fun expandEdges(procedure: String, blockEdge: XcfaEdge, post: Valuation): List<XcfaEdge> {
    val graph = recorded[procedure] ?: error("No recorded graph for procedure $procedure")
    val values = post.toMap().mapKeys { it.key.name }
    val path = mutableListOf<XcfaEdge>()
    var current = blockEdge.source.name
    do {
      val out = graph.outgoing[current] ?: error("Location $current was not recorded")
      val next =
        if (out.size == 1) out.single()
        else {
          val choice = graph.choices.getValue(current)
          val value = values[choice.name] as? LitExpr<*> ?: error("No value for ${choice.name}")
          out[value.value]
        }
      path.add(next)
      current = next.target.name
      check(path.size <= graph.outgoing.size) {
        "No block path ${blockEdge.source} -> ${blockEdge.target}"
      }
    } while (current != blockEdge.target.name)
    return path
  }

  /** Keeps only the edges from which the error location (or a kept exit) is reachable. */
  private inner class ErrorReachingEdgesPass : ProcedurePass {
    override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
      val error = builder.errorLoc.orElse(null) ?: return builder
      val keep = HashSet<XcfaEdge>()
      val worklist = ArrayDeque(error.incomingEdges)
      builder.getLocs().filter(::keeps).forEach { worklist.addAll(it.incomingEdges) }
      while (worklist.isNotEmpty()) {
        val edge = worklist.removeFirst()
        if (keep.add(edge)) worklist.addAll(edge.source.incomingEdges)
      }
      builder.getEdges().filter { it !in keep }.forEach(builder::removeEdge)
      return builder
    }
  }

  private inner class RecordChoicesPass : ProcedurePass {
    override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
      val outgoing = LinkedHashMap<String, List<XcfaEdge>>()
      val choices = LinkedHashMap<String, VarDecl<*>>()
      for (loc in builder.getLocs().toList()) {
        val out = loc.outgoingEdges.toList()
        outgoing[loc.name] = out
        if (out.size <= 1) continue
        val choice = Decls.Var(CHOICE_PREFIX + choiceCnt++, intType)
        choices[loc.name] = choice
        builder.addVar(choice)
        out.forEachIndexed { index, edge ->
          val mark = AssignStmtLabel(choice, ctrlLit(intType, index))
          val labels =
            if (edge.label is SequenceLabel) (edge.label as SequenceLabel).labels
            else listOf(edge.label)
          builder.removeEdge(edge)
          builder.addEdge(edge.withLabel(SequenceLabel(listOf(mark) + labels, edge.label.metadata)))
        }
      }
      recorded[builder.name] = Recorded(outgoing, choices)
      return builder
    }
  }

  companion object {
    const val CHOICE_PREFIX = "__theta_block_choice_"
  }
}
