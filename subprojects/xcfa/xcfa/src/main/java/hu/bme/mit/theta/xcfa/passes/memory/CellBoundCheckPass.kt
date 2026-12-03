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
package hu.bme.mit.theta.xcfa.passes.memory

import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ProcedurePass
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.partialElement

/**
 * Decides the flags [hu.bme.mit.theta.xcfa.utils.cellBoundCheck] assigns, once inlining and
 * simplification have propagated the allocation sizes: a block that certainly holds part of a
 * multi-cell struct is refused, so that the program is rebuilt under bytes. The flags are dropped.
 */
class CellBoundCheckPass : ProcedurePass {

  override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
    val checks = builder.cellBoundChecks
    if (checks.isEmpty()) return builder
    for (edge in builder.getEdges().toList()) {
      val labels = edge.getFlatLabels()
      val kept =
        labels.filterNot {
          val stmt = (it as? StmtLabel)?.stmt as? AssignStmt<*> ?: return@filterNot false
          if (stmt.varDecl !in checks) return@filterNot false
          if (ExprUtils.simplify(stmt.expr) == False()) throw partialElement()
          true
        }
      if (kept.size != labels.size) {
        builder.removeEdge(edge)
        builder.addEdge(edge.withLabel(SequenceLabel(kept, edge.label.metadata)))
      }
    }
    return builder
  }
}
