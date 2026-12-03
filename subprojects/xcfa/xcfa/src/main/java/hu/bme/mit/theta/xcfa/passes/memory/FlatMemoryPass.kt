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
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.stmt.MemoryAssignStmt
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Add
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.core.utils.TypeUtils.cast
import hu.bme.mit.theta.core.utils.TypeUtils.getDefaultValue
import hu.bme.mit.theta.frontend.FlatAddressSpace
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.ArchitectureConfig.MemoryModelType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CPointer
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ProcedurePass
import hu.bme.mit.theta.xcfa.passes.buildMemoryAssign
import java.math.BigInteger

/**
 * Collapses the 2-D `(base, offset)` address of every dereference into a single flat address, as if
 * every object's base were 0: `(deref base offset t)` becomes `(deref 0 (+ base offset) t)`.
 *
 * This is the second half of the [MemoryModelType.flat] model. The first half lives at object
 * creation: every object owns its own slot `[start, start + size + gap)` of the one address line --
 * static objects from [FlatAddressSpace], runtime ones from the bump counter (see
 * [hu.bme.mit.theta.xcfa.utils.bumpAllocate]) -- so `base + offset` never collides across objects.
 * Because a pointer is then a single scalar address, storing one into a memory cell needs no
 * duplication -- the offset rides along inside the value -- which is the whole point of the flat
 * model.
 *
 * Folding here, downstream of [ReferenceElimination], means every memory backend (the monolithic
 * [DereferenceToArrayPass], the ordering-consistency event graph, the CEGAR pointer analysis) sees
 * addresses already normalized to a single scalar, so two syntactically different `(base, offset)`
 * pairs that name the same cell -- `a[j]` as `(deref A j)` and `p = &a[j]; *p` as `(deref A+j 0)`
 * -- alias correctly without any per-backend change.
 */
class FlatMemoryPass(val parseContext: ParseContext) : ProcedurePass {

  companion object {

    /**
     * The base value to mint for the static object with raw id [rawId], occupying [size] address
     * units: its slot's start in [FlatAddressSpace] under flat addressing, the bare id otherwise.
     * Returned as a decimal string for `CComplexType.getValue`.
     */
    fun flatBaseValue(rawId: Int, size: Long, parseContext: ParseContext): String =
      if (parseContext.memoryModel.flatAddressing()) {
        parseContext.flatAddressSpace
          .allocate(BigInteger.valueOf(rawId.toLong()), BigInteger.valueOf(size))
          .toString()
      } else {
        rawId.toString()
      }

    /**
     * [offset] as the signed distance it stands for in a flat address. An offset is unsigned (see
     * the frontend's `dereference`), so `p[-1]` carries 2^w - 1, which, added to an unbounded
     * integer address instead of a wrapping pointer, would leave the object instead of stepping
     * back.
     */
    fun signedOffset(offset: Expr<*>, parseContext: ParseContext): Expr<*> {
      val value = (ExprUtils.simplify(offset) as? IntLitExpr)?.value ?: return offset
      val limit = BigInteger.TWO.pow(CPointer(null, null, parseContext).width())
      return if (value >= limit.shiftRight(1) && value < limit) Int(value - limit) else offset
    }
  }

  override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
    if (!parseContext.memoryModel.flatAddressing()) return builder

    builder.getEdges().toList().forEach { edge ->
      val newLabel = edge.label.foldFlat()
      if (newLabel != edge.label) {
        builder.removeEdge(edge)
        builder.addEdge(edge.withLabel(newLabel))
      }
    }
    return builder
  }

  private fun XcfaLabel.foldFlat(): XcfaLabel =
    when (this) {
      is SequenceLabel -> SequenceLabel(labels.map { it.foldFlat() }, metadata)
      is NondetLabel -> NondetLabel(labels.map { it.foldFlat() }.toSet(), metadata)
      is StmtLabel ->
        StmtLabel(
          when (stmt) {
            is MemoryAssignStmt<*, *, *> -> foldMemoryAssign(stmt)
            is AssignStmt<*> ->
              AssignStmt.of(
                cast(stmt.varDecl, stmt.varDecl.type),
                cast(stmt.expr.foldFlat(), stmt.varDecl.type),
              )
            is AssumeStmt -> AssumeStmt.of(stmt.cond.foldFlat())
            else -> stmt
          },
          choiceType,
          metadata,
        )

      is InvokeLabel -> this.withParams { it.foldFlat() }

      is StartLabel -> StartLabel(name, params.map { it.foldFlat() }, pidVar, metadata, tempLookup)

      is ReturnLabel -> ReturnLabel(enclosedLabel.foldFlat())
      else -> this
    }

  @Suppress("UNCHECKED_CAST")
  private fun foldMemoryAssign(stmt: MemoryAssignStmt<*, *, *>): MemoryAssignStmt<*, *, *> =
    buildMemoryAssign(stmt.deref.foldFlat() as Dereference<*, *, *>, stmt.expr.foldFlat())

  @Suppress("UNCHECKED_CAST")
  private fun <T : Type> Expr<T>.foldFlat(): Expr<T> =
    if (this is Dereference<*, *, *>) {
      val foldedArray = array.foldFlat()
      val foldedOffset = signedOffset(offset.foldFlat(), parseContext)
      val baseType = foldedArray.type
      val flatIndex = Add(cast(foldedArray, baseType), cast(foldedOffset, baseType))
      Dereference.of(getDefaultValue(baseType), cast(flatIndex, baseType), type) as Expr<T>
    } else {
      withOps(ops.map { it.foldFlat() })
    }
}
