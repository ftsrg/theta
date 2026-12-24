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
package hu.bme.mit.theta.xcfa.passes.library

import com.google.common.base.Preconditions
import hu.bme.mit.theta.core.stmt.Stmts.Assume
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Neq
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ProcedurePass

/**
 * Models `__VERIFIER_assume(c)` as `assume(c != 0)`. It is no longer in the SV-COMP rules, but
 * tasks still call it; left as an unresolved call it would become a no-op, admitting executions the
 * program excludes and so false counterexamples.
 */
class VerifierAssumePass(val parseContext: ParseContext) : ProcedurePass {

  override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
    if (builder.parent.getProcedures().any { it.name == NAME }) return builder
    for (edge in ArrayList(builder.getEdges())) {
      val labels = (edge.label as? SequenceLabel)?.labels ?: continue
      if (labels.none(::isAssume)) continue
      val newLabels = labels.map { if (isAssume(it)) model(it as InvokeLabel) else it }
      builder.removeEdge(edge)
      builder.addEdge(XcfaEdge(edge.source, edge.target, SequenceLabel(newLabels), edge.metadata))
    }
    return builder
  }

  private fun isAssume(label: XcfaLabel) = label is InvokeLabel && label.name == NAME

  private fun model(call: InvokeLabel): XcfaLabel {
    Preconditions.checkState(call.params.size == 2, "$NAME is unary")
    val arg = call.params[1]
    val cond = Neq(arg, CComplexType.getType(arg, parseContext).nullValue)
    return StmtLabel(Assume(cond), metadata = call.metadata)
  }

  private companion object {
    const val NAME = "__VERIFIER_assume"
  }
}
