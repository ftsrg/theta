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
package hu.bme.mit.theta.xcfa

import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.*
import hu.bme.mit.theta.core.type.*
import hu.bme.mit.theta.core.type.abstracttype.*
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Geq
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Leq
import hu.bme.mit.theta.core.type.abstracttype.DivExpr
import hu.bme.mit.theta.core.type.abstracttype.EqExpr
import hu.bme.mit.theta.core.type.abstracttype.ModExpr
import hu.bme.mit.theta.core.type.abstracttype.NeqExpr
import hu.bme.mit.theta.core.type.abstracttype.PosExpr
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.IteExpr
import hu.bme.mit.theta.core.type.anytype.PrimeExpr
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayInitExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayReadExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayType
import hu.bme.mit.theta.core.type.arraytype.ArrayWriteExpr
import hu.bme.mit.theta.core.type.booltype.*
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Or
import hu.bme.mit.theta.core.type.bvtype.*
import hu.bme.mit.theta.core.type.fptype.*
import hu.bme.mit.theta.core.type.inttype.*
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntExprs.Mul
import hu.bme.mit.theta.core.type.inttype.IntExprs.Neg
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.type.inttype.IntModExpr
import hu.bme.mit.theta.core.type.inttype.IntToBvExpr
import hu.bme.mit.theta.core.type.inttype.IntToRatExpr
import hu.bme.mit.theta.core.type.rattype.RatLitExpr
import hu.bme.mit.theta.core.type.rattype.RatToIntExpr
import hu.bme.mit.theta.core.utils.BvUtils
import hu.bme.mit.theta.core.utils.FpUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.UnsupportedFrontendElementException
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType.CComplexTypeVisitor
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CArray
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CPointer
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CStruct
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.CInteger
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.cbool.CBool
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.cchar.CChar
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.cint.CSignedInt
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.cint.CUnsignedInt
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.clonglong.CLongLong
import hu.bme.mit.theta.frontend.transformation.model.types.complex.real.CDouble
import hu.bme.mit.theta.frontend.transformation.model.types.complex.real.CFloat
import hu.bme.mit.theta.frontend.transformation.model.types.simple.CSimpleType
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import java.math.BigInteger

private const val arraySize = 10

fun XCFA.toC(
  parseContext: ParseContext,
  arraySupport: Boolean,
  exactArraySupport: Boolean,
  intRangeConstraint: Boolean,
): String =
  """         
    extern void abort();
    extern unsigned short __VERIFIER_nondet_ushort();
    extern char __VERIFIER_nondet_char();
    extern short __VERIFIER_nondet_short();
    extern int __VERIFIER_nondet_int();
    extern _Bool __VERIFIER_nondet__Bool();
    ${nondetDecls(parseContext)}
    extern void reach_error();
    
    ${
    if (procedures.any { it.vars.any { it.type is ArrayType<*, *> } }) if (arraySupport) if (exactArraySupport) """
        // "exact" array support
        typedef long unsigned int size_t;

        void * __attribute__((__cdecl__)) malloc (size_t __size) ;
        void __attribute__((__cdecl__)) free (void *) ;

        
        typedef struct
        {
          int *arr;
          int size;
          int def;
        } int_arr;

        int_arr array_write(int_arr arr, int idx, int val) {
            int_arr ret;
            ret.size = arr.size > idx + 1 ? arr.size : idx + 1;
            ret.arr = malloc(ret.size * sizeof(int));
            ret.def = arr.def;
            for(int i = 0; i < ret.size; ++i) {
                ret.arr[i] = i < arr.size ? arr.arr[i] : ret.def;
            }
            ret.arr[idx] = val;
            return ret;
        }

        int array_read(int_arr arr, int idx) {
            return idx < arr.size ? arr.arr[idx] : arr.def;
        }

        int array_equals(int_arr arr1, int_arr arr2) {
            int i = 0;
            if(arr1.def != arr2.def) return 0;
            for(; i < arr1.size; i++) {
                if(arr1.arr[i] != (i < arr2.size ? arr2.arr[i] : arr2.def)) return 0;
            }
            for(; i < arr2.size; i++) {
                if(arr2.arr[i] != arr1.def) return 0;
            }
            
            return 1;
        }
    """.trimIndent() else """
        // non-exact array support
        
        typedef struct
        {
          int arr[$arraySize];
        } int_arr;

        int_arr array_write(int_arr arr, int idx, int val) {
            arr.arr[idx] = val;
            return arr;
        }

        int array_read(int_arr arr, int idx) {
            return arr.arr[idx];
        }

        int array_equals(int_arr arr1, int_arr arr2) {
            for(int i = 0; i < $arraySize; i++) {
                if(arr1.arr[i] != arr2.arr[i]) return 0;
            }
            return 1;
        }        
    """.trimIndent() else error("Array support not enabled") else ""
}
    
    ${procedures.joinToString("\n\n") { it.decl(parseContext) + ";" }}
    
    ${procedures.joinToString("\n\n") { it.def(parseContext, intRangeConstraint) }}
    
    ${
    if (initProcedures.size != 1) error("Exactly one initial procedure is supported.") else {
        val proc = initProcedures[0]
        val procName = proc.first.name.toC()
        if (procName != "main")
            "int main() { $procName(${proc.second.joinToString(", ") { it.toC(parseContext) }}); }"
        else ""
    }
}

"""
    .trimIndent()

fun XcfaProcedure.decl(parseContext: ParseContext): String =
  if (params.isNotEmpty()) {
    "${CComplexType.getType(params[0].first.ref, parseContext).toC()} ${name.toC()}(${
            params.subList(1, params.size).joinToString(", ") { it.decl(parseContext) }
        })"
  } else {
    "void ${name.toC()}()"
  }

private fun VarDecl<*>.unsafeBounds(parseContext: ParseContext) =
  CComplexType.getType(ref, parseContext)
    .accept(
      object : CComplexTypeVisitor<Unit, Expr<BoolType>?>() {
        override fun visit(type: CInteger, param: Unit): Expr<BoolType>? {
          return Or(Leq(ref, Int(-1_000_000_000)), Geq(ref, Int(1_000_000_000)))
        }

        override fun visit(type: CBool?, param: Unit?): Expr<BoolType>? {
          return null
        }
      },
      Unit,
    )

private fun Set<VarDecl<*>>.unsafeBounds(
  parseContext: ParseContext,
  intRangeConstraint: Boolean,
): String {
  if (!intRangeConstraint) return ""

  val conditions = this.map { (it.unsafeBounds(parseContext))?.toC(parseContext) }.filterNotNull()
  return if (conditions.isNotEmpty()) "if (" + conditions.joinToString(" || ") + ") abort();"
  else ""
}

fun XcfaProcedure.def(parseContext: ParseContext, intRangeConstraint: Boolean): String =
  """
    ${decl(parseContext)} {
        // return parameter
        ${if (params.isNotEmpty()) params[0].decl(parseContext) + ";" else ""}
        
        // variables
        ${(vars - params.map { it.first }.toSet()).joinToString("\n") { it.decl(parseContext) + ";" }}
        
        ${vars.unsafeBounds(parseContext, intRangeConstraint)}
        
        // main logic
        goto ${initLoc.name.toC()};
        
        ${
    locs.joinToString("\n") {
        """
                    ${it.name.toC()}:
                    ${it.toC(parseContext, intRangeConstraint)}
                """.trimIndent()
    }
}
        
        // return expression
        ${if (params.isNotEmpty()) "return " + params[0].first.name.toC() + ";" else ""}
    }
"""
    .trimIndent()

private fun XcfaLocation.toC(parseContext: ParseContext, intRangeConstraint: Boolean): String =
  if (this.error) {
    "reach_error();"
  } else
    when (outgoingEdges.size) {
      0 -> "goto ${name.toC()};"
      1 ->
        outgoingEdges.first().getFlatLabels().joinToString("\n") {
          it.toC(parseContext, intRangeConstraint)
        } + " goto ${outgoingEdges.first().target.name.toC()};"

      2 ->
        """
                switch(__VERIFIER_nondet__Bool()) {
                ${
                outgoingEdges.mapIndexed { index, xcfaEdge ->
                    "case $index: \n" +
                        xcfaEdge.getFlatLabels()
                            .joinToString("\n", postfix = "\n") { it.toC(parseContext, intRangeConstraint) } +
                        "goto ${xcfaEdge.target.name.toC()};\n"
                }.joinToString("\n")
            }
                default: abort();
                }
            """
          .trimIndent()

      else ->
        """
                switch(__VERIFIER_nondet_int()) {
                ${
                outgoingEdges.mapIndexed { index, xcfaEdge ->
                    "case $index: \n" +
                        xcfaEdge.getFlatLabels()
                            .joinToString("\n", postfix = "\n") { it.toC(parseContext, intRangeConstraint) } +
                        "goto ${xcfaEdge.target.name.toC()};\n"
                }.joinToString("\n")
            }
                default: abort();
                }
            """
          .trimIndent()
    }

private fun XcfaLabel.toC(parseContext: ParseContext, intRangeConstraint: Boolean): String =
  when (this) {
    is StmtLabel -> this.toC(parseContext, intRangeConstraint)
    is SequenceLabel -> labels.joinToString("\n") { it.toC(parseContext, intRangeConstraint) }
    is InvokeLabel ->
      "${params[0].toC(parseContext)} = ${name.toC()}(${
            params.subList(1, params.size).map { it.toC(parseContext) }.joinToString(", ")
        });"

    else -> TODO("Not yet supported: $this")
  }

private fun StmtLabel.toC(parseContext: ParseContext, intRangeConstraint: Boolean): String =
  when (stmt) {
    is HavocStmt<*> ->
      "${stmt.varDecl.name.toC()} = ${
            nondetName(CComplexType.getType(stmt.varDecl.ref, parseContext))
        }(); ${setOf(stmt.varDecl).unsafeBounds(parseContext, intRangeConstraint)}"

    is AssignStmt<*> -> "${stmt.varDecl.name.toC()} = ${stmt.expr.toC(parseContext)};"
    is MemoryAssignStmt<*, *, *> ->
      "${stmt.deref.toC(parseContext)} = ${stmt.expr.toC(parseContext)};"
    is AssumeStmt -> "if(!${stmt.cond.toC(parseContext)}) abort();"
    is SkipStmt -> ""
    else -> TODO("Not yet supported: $stmt")
  }

fun Pair<VarDecl<*>, ParamDirection>.decl(parseContext: ParseContext): String =
  //    if(second == ParamDirection.IN) {
  first.decl(parseContext)

//    } else error("Only IN params are supported right now")

fun VarDecl<*>.decl(parseContext: ParseContext): String =
  "${CComplexType.getType(ref, parseContext).toC()} ${name.toC()}"

private fun nondetName(type: CComplexType) = "__VERIFIER_nondet_${type.toC().toC()}"

// Every havocked type needs a declared nondet function, not only the ones the preamble lists.
private fun XCFA.nondetDecls(parseContext: ParseContext): String =
  procedures
    .flatMap { it.edges }
    .flatMap { it.getFlatLabels() }
    .mapNotNull { ((it as? StmtLabel)?.stmt as? HavocStmt<*>)?.varDecl }
    .map { CComplexType.getType(it.ref, parseContext) }
    .filter { it.toC() !in setOf("char", "short", "int", "_Bool") }
    .distinctBy { it.toC() }
    .joinToString("\n") { "extern ${it.toC()} ${nondetName(it)}();" }

private fun CComplexType.toC(): String =
  when (this) {
    is CArray -> "${this.embeddedType.toC()}_arr"
    is CSignedInt -> "int"
    is CUnsignedInt -> "unsigned int"
    is CChar -> "char"
    is CBool -> "_Bool"
    // `typeName` is the type's *internal* canonical name -- the key the architecture's width table
    // is keyed on -- and it is not always C: `long long` is spelled `longlong` there. Printed
    // verbatim it yielded a file that does not parse. It went unnoticed only because the parser
    // used
    // to fall back to a permissive mode, which took `longlong` for a typedef'd type name.
    is CLongLong -> "long long"
    else -> this.typeName
  }

/**
 * Prints an expression in C syntax, naming variables by their Theta names. It is not exact:
 * arithmetic may overflow where the Theta expression does not, and unsupported expressions throw.
 * Use [ExactCPrinter] where the value must be the same.
 */
fun Expr<*>.toC(parseContext: ParseContext) =
  when (this) {
    is NullaryExpr<*> -> this.toC(parseContext)
    is UnaryExpr<*, *> -> this.toC(parseContext)
    is BinaryExpr<*, *> -> this.toC(parseContext)
    is MultiaryExpr<*, *> -> this.toC(parseContext)
    is ArrayWriteExpr<*, *> -> this.toC(parseContext)
    is ArrayReadExpr<*, *> -> this.toC(parseContext)
    is Dereference<*, *, *> -> this.toC(parseContext)
    is IteExpr<*> -> this.toC(parseContext)
    else -> TODO("Not yet supported: $this")
  }

fun Dereference<*, *, *>.toC(parseContext: ParseContext): String = "$array[$offset]"

fun ArrayWriteExpr<*, *>.toC(parseContext: ParseContext): String =
  "array_write(${this.array.toC(parseContext)}, ${this.index.toC(parseContext)}, ${this.elem.toC(parseContext)})"

fun ArrayReadExpr<*, *>.toC(parseContext: ParseContext): String =
  "array_read(${this.array.toC(parseContext)}, ${this.index.toC(parseContext)})"

fun IteExpr<*>.toC(parseContext: ParseContext): String =
  "(${this.cond.toC(parseContext)} ? ${this.then.toC(parseContext)} : ${this.`else`.toC(parseContext)})"

// nullary: ref + lit
fun NullaryExpr<*>.toC(parseContext: ParseContext): String =
  when (this) {
    is RefExpr<*> ->
      if (parseContext.metadata.getMetadataValue(decl.name, "isAnyPrev").isPresent)
        "\\at(${parseContext.metadata.getMetadataValue(decl.name, "cName").get()}, AnyPrev)"
      else decl.name.toC()
    is LitExpr<*> -> (this as LitExpr<*>).toC(parseContext)
    else -> TODO("Not yet supported: $this")
  }

fun LitExpr<*>.toC(parseContext: ParseContext): String =
  when (this) {
    is FalseExpr -> "0"
    is TrueExpr -> "1"
    is IntLitExpr -> this.value.toString()
    is RatLitExpr -> "(${this.num}.0/${this.denom}.0)"
    is FpLitExpr -> FpUtils.fpLitExprToBigFloat(FpRoundingMode.RNE, this).toString()
    is BvLitExpr -> BvUtils.neutralBvLitExprToBigInteger(this).toString()
    else -> TODO("Not yet supported: $this")
  }

/**
 * A C condition stating that [lhs], of C type [type], holds this value: a C11 constant of the
 * type's signedness, or null if the value cannot be written exactly (e.g. long double, pointers).
 */
fun LitExpr<*>.toCConstraint(lhs: String, type: CComplexType?): String? =
  when (type) {
    // pointers are integers in Theta, but a pointer may only be compared to a pointer constant
    is CPointer -> null
    is CInteger -> {
      val value =
        when (this) {
          is IntLitExpr -> this.value
          is BvLitExpr ->
            if (type.isSsigned) BvUtils.signedBvLitExprToBigInteger(this)
            else BvUtils.unsignedBvLitExprToBigInteger(this)
          is TrueExpr -> BigInteger.ONE
          is FalseExpr -> BigInteger.ZERO
          else -> null
        }
      value?.let { cIntegerConstant(it, type.isSsigned) }?.let { "$lhs == $it" }
    }

    is CFloat,
    is CDouble -> {
      val fp = this as? FpLitExpr
      val bigFloat = fp?.let { FpUtils.fpLitExprToBigFloat(FpRoundingMode.RNE, it) }
      val max = if (type is CFloat) "3.4028234663852886e+38f" else "1.7976931348623157e+308"
      when {
        bigFloat == null -> null
        bigFloat.isNaN -> "$lhs != $lhs"
        bigFloat.isInfinite -> if (bigFloat.sign()) "$lhs < -$max" else "$lhs > $max"
        type is CFloat -> "$lhs == ${bigFloat.toFloat()}f"
        else -> "$lhs == ${bigFloat.toDouble()}"
      }
    }

    else -> null
  }

private val INT_MIN = BigInteger.valueOf(Int.MIN_VALUE.toLong())
private val INT_MAX = BigInteger.valueOf(Int.MAX_VALUE.toLong())
private val LONG_MIN = BigInteger.valueOf(Long.MIN_VALUE)
private val LONG_MAX = BigInteger.valueOf(Long.MAX_VALUE)
private val UINT_MAX = BigInteger.ONE.shiftLeft(32).subtract(BigInteger.ONE)
private val ULONG_MAX = BigInteger.ONE.shiftLeft(64).subtract(BigInteger.ONE)

/** A C11 integer constant with the value and signedness; the minimum is not a negated literal. */
private fun cIntegerConstant(value: BigInteger, signed: Boolean): String? =
  if (signed) {
    when {
      value == INT_MIN -> "(-2147483647-1)"
      value in INT_MIN..INT_MAX -> value.toString()
      value == LONG_MIN -> "(-9223372036854775807LL-1)"
      value in LONG_MIN..LONG_MAX -> "${value}LL"
      else -> null
    }
  } else {
    when {
      value.signum() < 0 -> null
      value <= UINT_MAX -> "${value}U"
      value <= ULONG_MAX -> "${value}ULL"
      else -> null
    }
  }

fun UnaryExpr<*, *>.toC(parseContext: ParseContext): String =
  when (this) {
    is IntToRatExpr -> "(${this.op.toC(parseContext)} / 1.0)"
    is RatToIntExpr -> {
      // Emulate SMT-LIB semantics, which rounds towards negative infinity
      val rat = this.op.toC(parseContext)
      val castRat = "((int) $rat)"
      (this.op as? RatLitExpr)?.run {
        if (num.signum() != denom.signum() && num % denom != BigInteger.ZERO) "($castRat - 1)"
        else castRat
      } ?: "($rat < 0.0 && $rat - $castRat < 0 ? $castRat - 1 : $castRat)"
    }
    is BvToIntExpr -> "((int) ${this.op.toC(parseContext)})"
    is NotExpr -> "(! ${this.op.toC(parseContext)})"
    is FpAbsExpr -> {
      val fp = this.op.toC(parseContext)
      "($fp < 0.0f ? (- $fp) : $fp)"
    }
    is FpNegExpr -> "(- ${this.op})"
    is FpToFpExpr -> "(${this.op})"
    is IntToBvExpr,
    is BvNegExpr,
    is BvNotExpr,
    is BvPosExpr,
    is BvSignChangeExpr,
    is FpFromBvExpr,
    is FpToBvExpr,
    is FpIsInfiniteExpr,
    is FpIsZeroExpr,
    is FpPosExpr,
    is FpSqrtExpr,
    is FpIsNanExpr,
    is PrimeExpr -> TODO("Not yet supported: $this")
    else -> "(${this.cOperator()} ${op.toC(parseContext)})"
  }

fun BinaryExpr<*, *>.toC(parseContext: ParseContext): String =
  when {
    leftOp.type is ArrayType<*, *> ->
      "${this.arrayCOperator()}(${leftOp.toC(parseContext)}, ${rightOp.toC(parseContext)})"
    this is FpAssignExpr ->
      "(${leftOp.toC(parseContext)} ${this.cOperator()} ${rightOp.toC(parseContext)})"
    this is EqExpr<*> -> "(${leftOp.toC(parseContext)} == ${rightOp.toC(parseContext)})"
    this is XorExpr -> "(${leftOp.toC(parseContext)} ^ ${rightOp.toC(parseContext)})"
    this is NeqExpr<*> -> "(${leftOp.toC(parseContext)} != ${rightOp.toC(parseContext)})"
    leftOp.type is BvType -> {
      when (this) {
        is BvSubExpr -> "(${leftOp.toC(parseContext)} - ${rightOp.toC(parseContext)})"
        is BvUGeqExpr -> "(${leftOp.toC(parseContext)} >= ${rightOp.toC(parseContext)})"
        is BvUGtExpr -> "(${leftOp.toC(parseContext)} > ${rightOp.toC(parseContext)})"
        is BvULtExpr -> "(${leftOp.toC(parseContext)} < ${rightOp.toC(parseContext)})"
        is BvULeqExpr -> "(${leftOp.toC(parseContext)} <= ${rightOp.toC(parseContext)})"
        else -> TODO("Not yet supported: $this")
      }
    }
    this is FpMaxExpr -> {
      val lhs = leftOp.toC(parseContext)
      val rhs = rightOp.toC(parseContext)
      "($lhs > $rhs ? $lhs : $rhs)"
    }
    this is FpMinExpr -> {
      val lhs = leftOp.toC(parseContext)
      val rhs = rightOp.toC(parseContext)
      "($lhs < $rhs ? $lhs : $rhs)"
    }
    this is ModExpr<*> -> {
      if (this is IntModExpr && this.isDomainBound(parseContext)) {
        leftOp.toC(parseContext)
      } else {
        // Emulate SMT-LIB semantics: always positive
        //  5 mod  3 = 2
        //  5 mod -3 = 2
        // -5 mod  3 = 1
        // -5 mod -3 = 1
        val lhs = leftOp.toC(parseContext)
        val rhs = rightOp.toC(parseContext)
        (rightOp as? IntLitExpr)?.run {
          if (value < BigInteger.ZERO) "( ($lhs % $rhs - $rhs) % $rhs )"
          else "( ($lhs % $rhs + $rhs) % $rhs )"
        } ?: "( ($lhs % $rhs + ($rhs < 0 ? - $rhs : $rhs)) % $rhs )"
      }
    }
    this is RemExpr<*> -> {
      // Emulate SMT-LIB semantics:
      //  5 rem  3 =  2
      //  5 rem -3 = -2
      // -5 rem  3 =  1
      // -5 rem -3 = -1
      val rhs = rightOp.toC(parseContext)
      val mod = ModExpr.create2(leftOp, rightOp).toC(parseContext)
      (rightOp as? IntLitExpr)?.run { if (value < BigInteger.ZERO) "(- $mod)" else mod }
        ?: "($rhs < 0 ? - $mod : $mod)"
    }
    this is DivExpr<*> -> "(${leftOp.toC(parseContext)} / ${rightOp.toC(parseContext)})"
    this is ImplyExpr -> "(! ${leftOp.toC(parseContext)} || ${rightOp.toC(parseContext)})"
    else -> "(${leftOp.toC(parseContext)} ${this.cOperator()} ${rightOp.toC(parseContext)})"
  }

fun MultiaryExpr<*, *>.toC(parseContext: ParseContext): String {
  val join = { sep: String ->
    ops.joinToString(separator = " $sep ", prefix = "(", postfix = ")") { it.toC(parseContext) }
  }
  return when (this) {
    is AndExpr -> join("&&")
    is OrExpr -> join("||")
    is BvAddExpr -> join("+")
    is BvAndExpr -> join("&&")
    is BvMulExpr -> join("*")
    is BvOrExpr -> join("|")
    is BvXorExpr -> join("^")
    is FpAddExpr -> join("+")
    is FpMulExpr -> join("*")
    is ArrayInitExpr<*, *> -> TODO("Not yet supported: $this")
    else -> join(this.cOperator())
  }
}

fun Expr<*>.cOperator() =
  when (this) {
    is EqExpr<*> -> "=="
    is NeqExpr<*> -> "!="
    is OrExpr -> "||"
    is AndExpr -> "&&"
    is NotExpr -> "!"
    // is ModExpr<*> -> "%" // handled above
    is DivExpr<*> -> "/"
    // Unary plus, whatever the type. Only the integer one happens to label itself "+"; the
    // bitvector one says "bvpos", which is not C -- and falling through to `operatorLabel` below
    // would emit it verbatim and produce a file that does not parse.
    is PosExpr<*> -> "+"

    is UnaryExpr<*, *> -> operatorLabel
    is BinaryExpr<*, *> -> operatorLabel
    is MultiaryExpr<*, *> -> operatorLabel
    else -> TODO("Not yet implemented operator label for expr: $this")
  }

fun Expr<*>.arrayCOperator() =
  when (this) {
    is EqExpr<*> -> "array_equals"
    is NeqExpr<*> -> "!array_equals"
    else -> TODO("Not yet implemented array operator label for expr: $this")
  }

fun String.toC() = this.replace(Regex("[^A-Za-z_0-9$]"), "_")

private fun IntModExpr.isDomainBound(parseContext: ParseContext): Boolean {
  val m = rightOp as? IntLitExpr ?: return false

  val type =
    try {
      CComplexType.getType(leftOp, parseContext)
    } catch (e: UnsupportedFrontendElementException) {
      return false
    }

  val width = parseContext.architecture.getBitWidth(type.typeName)
  val minValue = BigInteger.TWO.pow(width - 1).negate()
  val maxValue = BigInteger.TWO.pow(width)

  return if (type.origin?.isSigned == true) m.value == minValue || m.value == maxValue
  else m.value == maxValue
}

/**
 * Prints a Theta expression as a C expression with the same value, or null if it cannot do so
 * exactly. Integers are evaluated in `long long`, or in `unsigned long long` if they are too large
 * and not negative, and bounded, so the C evaluation cannot overflow. Bitvectors are evaluated as
 * their unsigned value in `unsigned long long` and masked to their width, where wraparound is
 * defined; signed comparisons flip the sign bit. Variables are printed by their C name in [names];
 * any other variable makes the result null. Unlike [Expr.toC], the result is a C expression with
 * exactly the value of the Theta one.
 */
class ExactCPrinter(
  private val names: Map<VarDecl<*>, String>,
  private val parseContext: ParseContext,
) {

  companion object {
    private val LLONG_MIN = BigInteger.valueOf(Long.MIN_VALUE)
    private val LLONG_MAX = BigInteger.valueOf(Long.MAX_VALUE)
    private val ULLONG_MAX = BigInteger.TWO.pow(64).dec()

    private val UNSIGNED_TYPES =
      mapOf(
          8 to "unsigned char",
          16 to "unsigned short",
          32 to "unsigned int",
          64 to "unsigned long long",
        )
        .mapKeys { BigInteger.TWO.pow(it.key) }

    /**
     * The C integer type the frontend gave [decl], unless it is wider than 64 bits or the variable
     * holds an address.
     */
    fun cIntegerType(decl: VarDecl<*>, parseContext: ParseContext): CInteger? {
      // not CComplexType.getType: without metadata it guesses a type from the Theta type
      val type =
        when (val cType = parseContext.metadata.getMetadataValue(decl.ref, "cType").orElse(null)) {
          is CComplexType -> cType
          is CSimpleType -> cType.actualType
          else -> null
        }
      return (type as? CInteger)?.takeIf {
        it !is CPointer && it !is CArray && it !is CStruct && it.width() in 1..64
      }
    }

    /** The values of the C integer type of [decl], see [cIntegerType]. */
    fun typeRange(decl: VarDecl<*>, parseContext: ParseContext): Pair<BigInteger, BigInteger>? {
      val type = cIntegerType(decl, parseContext) ?: return null
      val width = type.width()
      return if (type.isSsigned)
        BigInteger.ONE.shiftLeft(width - 1).negate() to BigInteger.ONE.shiftLeft(width - 1).dec()
      else BigInteger.ZERO to BigInteger.ONE.shiftLeft(width).dec()
    }

    private fun mask(width: Int): String = BigInteger.ONE.shiftLeft(width).dec().toString() + "ULL"

    private fun signBit(width: Int): String = BigInteger.ONE.shiftLeft(width - 1).toString() + "ULL"
  }

  /** A term of type `long long` if [max] fits, and of type `unsigned long long` otherwise. */
  private class IntTerm(val text: String, val min: BigInteger, val max: BigInteger) {
    val signed = max <= LLONG_MAX
  }

  fun print(expr: Expr<BoolType>): String? = bool(expr)

  private fun bool(e: Expr<*>): String? =
    when (e) {
      is TrueExpr -> "1"
      is FalseExpr -> "0"
      is NotExpr -> bool(e.op)?.let { "!$it" }
      is AndExpr -> nary(e.ops, " && ", "1")
      is OrExpr -> nary(e.ops, " || ", "0")
      is ImplyExpr -> bool(e.leftOp)?.let { l -> bool(e.rightOp)?.let { r -> "(!$l || $r)" } }
      is IffExpr -> bool(e.leftOp)?.let { l -> bool(e.rightOp)?.let { r -> "(!$l == !$r)" } }
      is XorExpr -> bool(e.leftOp)?.let { l -> bool(e.rightOp)?.let { r -> "(!$l != !$r)" } }
      is IteExpr<*> -> if (e.type is BoolType) ite(e.cond, bool(e.then), bool(e.`else`)) else null
      is IntEqExpr ->
        pointerCompare(e.leftOp, "==", e.rightOp) ?: intCompare(e.leftOp, "==", e.rightOp)
      is IntNeqExpr ->
        pointerCompare(e.leftOp, "!=", e.rightOp) ?: intCompare(e.leftOp, "!=", e.rightOp)
      is IntLtExpr -> intCompare(e.leftOp, "<", e.rightOp)
      is IntLeqExpr -> intCompare(e.leftOp, "<=", e.rightOp)
      is IntGtExpr -> intCompare(e.leftOp, ">", e.rightOp)
      is IntGeqExpr -> intCompare(e.leftOp, ">=", e.rightOp)
      is BvEqExpr ->
        pointerCompare(e.leftOp, "==", e.rightOp) ?: bvCompare(e.leftOp, "==", e.rightOp)
      is BvNeqExpr ->
        pointerCompare(e.leftOp, "!=", e.rightOp) ?: bvCompare(e.leftOp, "!=", e.rightOp)
      is BvULtExpr -> bvCompare(e.leftOp, "<", e.rightOp)
      is BvULeqExpr -> bvCompare(e.leftOp, "<=", e.rightOp)
      is BvUGtExpr -> bvCompare(e.leftOp, ">", e.rightOp)
      is BvUGeqExpr -> bvCompare(e.leftOp, ">=", e.rightOp)
      is BvSLtExpr -> bvCompare(e.leftOp, "<", e.rightOp, signed = true)
      is BvSLeqExpr -> bvCompare(e.leftOp, "<=", e.rightOp, signed = true)
      is BvSGtExpr -> bvCompare(e.leftOp, ">", e.rightOp, signed = true)
      is BvSGeqExpr -> bvCompare(e.leftOp, ">=", e.rightOp, signed = true)
      else -> null
    }

  private fun nary(ops: List<Expr<*>>, separator: String, empty: String): String? {
    if (ops.isEmpty()) return empty
    val printed = ops.map { bool(it) ?: return null }
    return printed.joinToString(separator, "(", ")")
  }

  private fun ite(cond: Expr<*>, then: String?, otherwise: String?): String? =
    bool(cond)?.let { c -> then?.let { t -> otherwise?.let { o -> "($c ? $t : $o)" } } }

  private fun pointerCompare(left: Expr<*>, op: String, right: Expr<*>): String? {
    val l = pointer(left) ?: return null
    val r = pointer(right) ?: return null
    return "($l $op $r)"
  }

  /** A pointer variable or the null pointer. */
  private fun pointer(e: Expr<*>): String? =
    when (e) {
      is RefExpr<*> ->
        names[e.decl]
          ?.takeIf { CComplexType.getType(e.decl.ref, parseContext) is CPointer }
          ?.let { "((void *)$it)" }
      is IntLitExpr -> "((void *)0)".takeIf { e.value.signum() == 0 }
      is BvLitExpr -> "((void *)0)".takeIf { e.value.none { bit -> bit } }
      else -> null
    }

  private fun intCompare(left: Expr<*>, op: String, right: Expr<*>): String? {
    val l = int(left)
    val r = int(right)
    if (l != null && r != null && comparable(l, r)) return "(${l.text} $op ${r.text})"
    // compare without the subtractions, which may overflow
    val (subtracted, added) =
      (summands(left) + summands(right).map { Neg(it) }).partition { negated(it) != null }
    val greater = sum(added) ?: return null
    val smaller = sum(subtracted.map { negated(it)!! }) ?: return null
    return if (comparable(greater, smaller)) "(${greater.text} $op ${smaller.text})" else null
  }

  /** Whether the conversion of the operands to a common type keeps the values. */
  private fun comparable(a: IntTerm, b: IntTerm) =
    a.signed && b.signed || minOf(a.min, b.min).signum() >= 0

  @Suppress("UNCHECKED_CAST")
  private fun summands(e: Expr<*>): List<Expr<IntType>> =
    if (e is IntAddExpr) e.ops.flatMap(::summands) else listOf(e as Expr<IntType>)

  /** The term, or null if neither `long long` nor `unsigned long long` has all its values. */
  private fun intTerm(text: String, min: BigInteger, max: BigInteger): IntTerm? =
    if (min >= LLONG_MIN && max <= LLONG_MAX || min.signum() >= 0 && max <= ULLONG_MAX)
      IntTerm(text, min, max)
    else null

  /** The term `a op b` with the given range, evaluated in a type without overflow. */
  private fun binary(
    a: IntTerm,
    op: String,
    b: IntTerm,
    min: BigInteger,
    max: BigInteger,
  ): IntTerm? {
    if (a.signed && b.signed && max <= LLONG_MAX)
      return intTerm("(${a.text} $op ${b.text})", min, max)
    if (minOf(a.min, b.min, min).signum() < 0) return null
    val text = "((unsigned long long)${a.text} $op ${b.text})"
    return intTerm(if (max <= LLONG_MAX) "((long long)$text)" else text, min, max)
  }

  private fun int(e: Expr<*>): IntTerm? =
    when (e) {
      is IntLitExpr -> {
        val v = e.value
        val text =
          if (v == LLONG_MIN) "(-9223372036854775807LL - 1)"
          else if (v > LLONG_MAX) "${v}ULL" else if (v.signum() < 0) "(${v}LL)" else "${v}LL"
        intTerm(text, v, v)
      }
      is RefExpr<*> -> {
        val decl = e.decl as? VarDecl<*> ?: return null
        val name = names[decl] ?: return null
        val (min, max) = typeRange(decl, parseContext) ?: return null
        intTerm(
          if (max <= LLONG_MAX) "((long long)$name)" else "((unsigned long long)$name)",
          min,
          max,
        )
      }
      is IntPosExpr -> int(e.op)
      is IntNegExpr -> int(e.op)?.let(::neg)
      is IntAddExpr -> sum(e.ops)
      is IntSubExpr -> {
        val l = int(e.leftOp) ?: return null
        val r = int(e.rightOp) ?: return null
        sub(l, r)
      }
      is IntMulExpr ->
        negated(e)?.let { positive -> int(positive)?.let(::neg) }
          ?: e.ops.map { int(it) ?: return null }.reduceOrNull { a, b -> mul(a, b) ?: return null }
      is IntModExpr -> conversion(e.leftOp, e.rightOp) ?: mod(int(e.leftOp), int(e.rightOp))
      // for a positive divisor, the remainder is the modulo
      is IntRemExpr -> conversion(e.leftOp, e.rightOp) ?: mod(int(e.leftOp), int(e.rightOp))
      is IntDivExpr -> div(int(e.leftOp), int(e.rightOp))
      is IteExpr<*> -> {
        val c = bool(e.cond) ?: return null
        val t = int(e.then) ?: return null
        val o = int(e.`else`) ?: return null
        intTerm("($c ? ${t.text} : ${o.text})", t.min.min(o.min), t.max.max(o.max))
      }
      else -> null
    }

  /**
   * The term `t` if [e] is `-t` or has a negative constant factor. Solvers can be far slower on a
   * multiplication by a negative constant than on the equal subtraction, so those are not printed.
   */
  private fun negated(e: Expr<*>): Expr<IntType>? =
    when (e) {
      is IntNegExpr -> e.op
      is IntLitExpr -> if (e.value.signum() < 0) Int(e.value.negate()) else null
      is IntMulExpr -> {
        val factor = e.ops.filterIsInstance<IntLitExpr>().singleOrNull { it.value.signum() < 0 }
        val rest = e.ops.filter { it !== factor }
        when {
          factor == null -> null
          factor.value != BigInteger.ONE.negate() -> Mul(listOf(Int(factor.value.negate())) + rest)
          rest.size == 1 -> rest.single()
          else -> Mul(rest)
        }
      }
      else -> null
    }

  /** The sum of [ops], with the positive terms first and the negative ones subtracted. */
  private fun sum(ops: List<Expr<IntType>>): IntTerm? {
    if (ops.isEmpty()) return int(Int(0))
    val (subtracted, added) = ops.partition { negated(it) != null }
    var acc = added.map { int(it) ?: return null }.reduceOrNull { a, b -> add(a, b) ?: return null }
    for (op in subtracted) {
      val term = int(negated(op)!!) ?: return null
      acc = (if (acc == null) neg(term) else sub(acc, term)) ?: return null
    }
    return acc
  }

  private fun add(a: IntTerm, b: IntTerm) = binary(a, "+", b, a.min + b.min, a.max + b.max)

  private fun sub(a: IntTerm, b: IntTerm) = binary(a, "-", b, a.min - b.max, a.max - b.min)

  private fun neg(a: IntTerm): IntTerm? =
    if (a.signed && a.min > LLONG_MIN) intTerm("(-${a.text})", a.max.negate(), a.min.negate())
    else null

  private fun mul(a: IntTerm, b: IntTerm): IntTerm? {
    val products = listOf(a.min * b.min, a.min * b.max, a.max * b.min, a.max * b.max)
    return binary(a, "*", b, products.min(), products.max())
  }

  /** The nonnegative remainder, whereas `%` in C takes the sign of [a]; positive [b] only. */
  private fun mod(a: IntTerm?, b: IntTerm?): IntTerm? {
    if (a == null || b == null || b.min.signum() <= 0) return null
    if (a.min.signum() >= 0 && a.max < b.min) return a
    val max = b.max.dec()
    if (a.min.signum() >= 0) return binary(a, "%", b, BigInteger.ZERO, max.min(a.max))
    if (max + b.max > LLONG_MAX) return null
    return intTerm("((${a.text} % ${b.text} + ${b.text}) % ${b.text})", BigInteger.ZERO, max)
  }

  /** The quotient rounded down, whereas `/` in C rounds towards zero; positive [b] only. */
  private fun div(a: IntTerm?, b: IntTerm?): IntTerm? {
    if (a == null || b == null || b.min.signum() <= 0) return null
    val multiple = if (a.min.signum() >= 0) a else sub(a, mod(a, b) ?: return null) ?: return null
    val quotients = listOf(multiple.min / b.min, multiple.min / b.max, a.max / b.min, a.max / b.max)
    return binary(multiple, "/", b, quotients.min(), quotients.max())
  }

  /** [e] modulo the number of values of an unsigned type, which is the conversion to that type. */
  private fun conversion(e: Expr<*>, modulus: Expr<*>): IntTerm? {
    val values = (modulus as? IntLitExpr)?.value ?: return null
    val type = UNSIGNED_TYPES[values] ?: return null
    int(e)
      ?.takeIf { it.min.signum() >= 0 && it.max < values }
      ?.let {
        return it
      }
    val converted = "($type)${wrapping(e) ?: return null}"
    return if (values <= LLONG_MAX)
      IntTerm("((long long)$converted)", BigInteger.ZERO, values.dec())
    else IntTerm("($converted)", BigInteger.ZERO, values.dec())
  }

  /** A C expression that is congruent to [e] modulo 2^64, and may thus wrap around. */
  private fun wrapping(e: Expr<*>): String? {
    int(e)?.let {
      return it.text
    }
    fun nary(separator: String): String? {
      val ops = e.ops.map { "(unsigned long long)${wrapping(it) ?: return null}" }
      return ops.joinToString(separator, "(", ")")
    }
    return when (e) {
      is IntLitExpr -> "${e.value.mod(BigInteger.TWO.pow(64))}ULL"
      is IntAddExpr -> nary(" + ")
      is IntSubExpr -> nary(" - ")
      is IntMulExpr -> nary(" * ")
      else -> null
    }
  }

  private fun bvCompare(
    left: Expr<*>,
    op: String,
    right: Expr<*>,
    signed: Boolean = false,
  ): String? {
    val width = (left.type as BvType).size
    val l = bv(left) ?: return null
    val r = bv(right) ?: return null
    return if (signed) "(($l ^ ${signBit(width)}) $op ($r ^ ${signBit(width)}))" else "($l $op $r)"
  }

  /** An `unsigned long long` expression whose value is the unsigned value of [e]. */
  private fun bv(e: Expr<*>): String? {
    val width = (e.type as? BvType)?.size ?: return null
    if (width !in 1..64) return null
    fun masked(text: String) = if (width == 64) text else "($text & ${mask(width)})"
    return when (e) {
      is BvLitExpr -> "${BvUtils.unsignedBvLitExprToBigInteger(e)}ULL"
      is RefExpr<*> -> {
        val decl = e.decl as? VarDecl<*> ?: return null
        val name = names[decl] ?: return null
        val type = cIntegerType(decl, parseContext) ?: return null
        if (type.width() != width) return null
        if (!type.isSsigned || width == 64) "((unsigned long long)$name)"
        else {
          val unsigned =
            when (width) {
              8 -> "unsigned char"
              16 -> "unsigned short"
              32 -> "unsigned int"
              else -> return null
            }
          "((unsigned long long)($unsigned)$name)"
        }
      }
      is BvPosExpr -> bv(e.op)
      is BvSignChangeExpr -> bv(e.op)
      is BvZExtExpr -> bv(e.op)
      is BvSExtExpr -> {
        val from = e.op.type.size
        val a = bv(e.op) ?: return null
        masked("((($a ^ ${signBit(from)}) - ${signBit(from)}))")
      }
      is BvExtractExpr -> {
        val a = bv(e.bitvec) ?: return null
        val from = e.from.value.toInt()
        masked(if (from == 0) a else "($a >> $from)")
      }
      is BvConcatExpr ->
        e.ops
          .map { (bv(it) ?: return null) to (it.type as BvType).size }
          .reduceOrNull { (acc, _), (next, nextWidth) ->
            "(($acc << $nextWidth) | $next)" to nextWidth
          }
          ?.first
      is BvAddExpr -> bvNary(e.ops, " + ")?.let(::masked)
      is BvMulExpr -> bvNary(e.ops, " * ")?.let(::masked)
      is BvSubExpr -> {
        val l = bv(e.leftOp) ?: return null
        val r = bv(e.rightOp) ?: return null
        masked("($l - $r)")
      }
      is BvNegExpr -> bv(e.op)?.let { masked("(0ULL - $it)") }
      is BvNotExpr -> bv(e.op)?.let { masked("(~$it)") }
      is BvAndExpr -> bvNary(e.ops, " & ")
      is BvOrExpr -> bvNary(e.ops, " | ")
      is BvXorExpr -> bvNary(e.ops, " ^ ")
      // shifting by the width or more is undefined in C, but zero in SMT
      is BvShiftLeftExpr -> {
        val a = bv(e.leftOp) ?: return null
        val b = bv(e.rightOp) ?: return null
        "($b < ${width}ULL ? ${masked("($a << $b)")} : 0ULL)"
      }
      is BvLogicShiftRightExpr -> {
        val a = bv(e.leftOp) ?: return null
        val b = bv(e.rightOp) ?: return null
        "($b < ${width}ULL ? ($a >> $b) : 0ULL)"
      }
      // division by zero is undefined in C, but defined in SMT
      is BvUDivExpr -> {
        val a = bv(e.leftOp) ?: return null
        val b = bv(e.rightOp) ?: return null
        "($b == 0ULL ? ${mask(width)} : ($a / $b))"
      }
      is BvURemExpr -> {
        val a = bv(e.leftOp) ?: return null
        val b = bv(e.rightOp) ?: return null
        "($b == 0ULL ? $a : ($a % $b))"
      }
      is IteExpr<*> -> {
        val c = bool(e.cond) ?: return null
        val t = bv(e.then) ?: return null
        val o = bv(e.`else`) ?: return null
        "($c ? $t : $o)"
      }
      else -> null
    }
  }

  private fun bvNary(ops: List<Expr<*>>, separator: String): String? =
    if (ops.isEmpty()) null else ops.map { bv(it) ?: return null }.joinToString(separator, "(", ")")
}
