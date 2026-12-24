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
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.HavocStmt
import hu.bme.mit.theta.core.stmt.Stmts
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.utils.TypeUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ProcedurePass
import hu.bme.mit.theta.xcfa.utils.typeInterval
import java.math.BigInteger

/**
 * Models `__builtin_clz{,l,ll}` and `__builtin_ctz{,l,ll}` as an if-then-else chain over unsigned
 * comparisons or remainders, valid in both arithmetics. A zero argument gives an over-approximated
 * value (undefined behaviour).
 */
class BitScanBuiltinsPass(val parseContext: ParseContext) : ProcedurePass {

  override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
    for (edge in ArrayList(builder.getEdges())) {
      val labels = (edge.label as? SequenceLabel)?.labels ?: continue
      if (labels.none { it is InvokeLabel && argTypes.containsKey(it.name) }) continue
      val newLabels =
        labels.flatMap {
          if (it is InvokeLabel && argTypes.containsKey(it.name)) model(builder, it) else listOf(it)
        }
      builder.removeEdge(edge)
      builder.addEdge(XcfaEdge(edge.source, edge.target, SequenceLabel(newLabels), edge.metadata))
    }
    return builder
  }

  private val argTypes: Map<String, () -> CComplexType> =
    mapOf(
      "__builtin_clz" to { CComplexType.getUnsignedInt(parseContext) },
      "__builtin_clzl" to { CComplexType.getUnsignedLong(parseContext) },
      "__builtin_clzll" to { CComplexType.getUnsignedLongLong(parseContext) },
      "__builtin_ctz" to { CComplexType.getUnsignedInt(parseContext) },
      "__builtin_ctzl" to { CComplexType.getUnsignedLong(parseContext) },
      "__builtin_ctzll" to { CComplexType.getUnsignedLongLong(parseContext) },
    )

  private var tmpCounter = 0

  private fun model(builder: XcfaProcedureBuilder, call: InvokeLabel): List<XcfaLabel> {
    Preconditions.checkState(call.params.size == 2, "${call.name} is unary")
    val ret = call.params[0]
    Preconditions.checkState(ret is RefExpr<*>)
    val retDecl = (ret as RefExpr<*>).decl as VarDecl<*>
    val retType = CComplexType.getType(ret, parseContext)
    val argType = checkNotNull(argTypes[call.name])()
    val width = argType.width()

    val arg = Var("__bitscan_${call.name}_arg_${tmpCounter++}", argType.smtType)
    builder.addVar(arg)
    parseContext.metadata.create(arg.ref, "cType", argType)
    val a = arg.ref
    fun lit(v: BigInteger): Expr<*> = argType.getValue(v.toString())
    fun cast(e: Expr<*>): Expr<Type> = TypeUtils.cast(e, retDecl.type)
    fun result(k: Int): Expr<Type> = cast(retType.getValue(k.toString()))

    var count: Expr<Type> = result(width - 1)
    if (call.name.startsWith("__builtin_clz")) {
      // the highest set bit is 2^(width-1-k) for clz = k
      for (k in width - 2 downTo 0) {
        val bit = lit(BigInteger.ONE.shiftLeft(width - 1 - k))
        count = cast(AbstractExprs.Ite<Type>(AbstractExprs.Geq(a, bit), result(k), count))
      }
    } else {
      // ctz = k when a is not divisible by 2^(k+1); the top bit is the remaining case
      for (k in width - 2 downTo 0) {
        val modulus = lit(BigInteger.ONE.shiftLeft(k + 1))
        val rem = AbstractExprs.Rem(a, modulus)
        count =
          cast(
            AbstractExprs.Ite<Type>(AbstractExprs.Neq(rem, lit(BigInteger.ZERO)), result(k), count)
          )
      }
    }

    // a zero argument is undefined behaviour: its result is an over-approximated value
    val undefined = Var("__bitscan_${call.name}_zero_${tmpCounter++}", retDecl.type)
    builder.addVar(undefined)
    parseContext.metadata.create(undefined.ref, "cType", retType)
    builder.overApproximatedVars[undefined] = typeInterval(retType, parseContext)

    val value =
      cast(
        AbstractExprs.Ite<Type>(
          AbstractExprs.Eq(a, lit(BigInteger.ZERO)),
          TypeUtils.cast(undefined.ref, retDecl.type),
          count,
        )
      )
    parseContext.metadata.create(value, "cType", retType)
    return listOf(
      StmtLabel(
        Stmts.Assign(
          TypeUtils.cast(arg, arg.type),
          TypeUtils.cast(argType.castTo(call.params[1]), arg.type),
        ),
        metadata = call.metadata,
      ),
      StmtLabel(HavocStmt.of(undefined), metadata = call.metadata),
      StmtLabel(retType.limit(undefined.ref), metadata = call.metadata),
      StmtLabel(
        Stmts.Assign(TypeUtils.cast(retDecl, retDecl.type), value),
        metadata = call.metadata,
      ),
    )
  }
}
