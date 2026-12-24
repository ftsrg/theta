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
package hu.bme.mit.theta.xcfa.passes.concurrency

import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Add
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Neq
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Sub
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.Exprs.Dereference
import hu.bme.mit.theta.core.type.anytype.Exprs.Ite
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.anytype.Reference
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.bvtype.BvExprs
import hu.bme.mit.theta.core.type.bvtype.BvType
import hu.bme.mit.theta.core.utils.TypeUtils.cast
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.UnsupportedFrontendElementException
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CArray
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CPointer
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.cbool.CBool
import hu.bme.mit.theta.xcfa.model.AtomicBeginLabel
import hu.bme.mit.theta.xcfa.model.AtomicEndLabel
import hu.bme.mit.theta.xcfa.model.EmptyMetaData
import hu.bme.mit.theta.xcfa.model.InvokeLabel
import hu.bme.mit.theta.xcfa.model.MetaData
import hu.bme.mit.theta.xcfa.model.NopLabel
import hu.bme.mit.theta.xcfa.model.SequenceLabel
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLabel
import hu.bme.mit.theta.xcfa.model.XcfaProcedureBuilder
import hu.bme.mit.theta.xcfa.passes.ProcedurePass
import hu.bme.mit.theta.xcfa.passes.splitIf
import hu.bme.mit.theta.xcfa.utils.AssignStmtLabel
import hu.bme.mit.theta.xcfa.utils.asConstantBigInteger

/**
 * Lowers the GCC `__atomic_*` builtins and their C11 `<stdatomic.h>` `atomic_*` spellings into
 * memory operations wrapped in an atomic block, so that a read-modify-write cannot be interleaved.
 * The frontend cannot express these type-generic macros in the grammar, so it emits them as
 * ordinary calls ([InvokeLabel]s, `params[0]` the return variable, `params[1..]` the arguments) and
 * this pass — running in the same group as [CLibraryFunctionsPass], before
 * [UnresolvedInvokeToHavocPass] — turns each into its statement sequence between an
 * [AtomicBeginLabel] and an [AtomicEndLabel].
 *
 * Memory orders do not change the lowering; they are kept for weak-memory analyses as the
 * [C11AccessMode] of the block's [AtomicBeginLabel], and a fence becomes an empty block with a
 * [C11Fence]. A pointer argument is used as an expression (not restricted to a base variable like
 * `CLibraryFunctionsPass.getParam`), so `__atomic_load_n(&a[i], …)` and `&s.f` work. A call to a
 * function the program defines under one of these names is left alone.
 */
class AtomicFunctionsPass(val parseContext: ParseContext) : ProcedurePass {

  private var casCounter = 0

  private enum class BitOp {
    ADD,
    SUB,
    OR,
    AND,
    XOR,
    NAND,
  }

  private val loadNames =
    setOf("__atomic_load_n", "__atomic_load", "atomic_load", "atomic_load_explicit")
  private val storeNames =
    setOf(
      "__atomic_store_n",
      "__atomic_store",
      "atomic_store",
      "atomic_store_explicit",
      "atomic_init",
    )
  private val exchangeNames =
    setOf("__atomic_exchange_n", "__atomic_exchange", "atomic_exchange", "atomic_exchange_explicit")
  // desired is a *value* for these; `__atomic_compare_exchange` (no `_n`) takes a *pointer* to it.
  private val casValueNames =
    setOf(
      "__atomic_compare_exchange_n",
      "atomic_compare_exchange_strong",
      "atomic_compare_exchange_weak",
      "atomic_compare_exchange_strong_explicit",
      "atomic_compare_exchange_weak_explicit",
    )
  private val casPtrNames = setOf("__atomic_compare_exchange")
  // The frontend resolves an `atomic_flag` argument to the address of its flag byte.
  private val testAndSetNames =
    setOf("__atomic_test_and_set", "atomic_flag_test_and_set", "atomic_flag_test_and_set_explicit")
  private val clearNames =
    setOf("__atomic_clear", "atomic_flag_clear", "atomic_flag_clear_explicit")
  // fetch_op: return the old value. op_fetch: return the new value.
  private val fetchOldOps =
    mapOf(
      "__atomic_fetch_add" to BitOp.ADD,
      "__atomic_fetch_sub" to BitOp.SUB,
      "__atomic_fetch_or" to BitOp.OR,
      "__atomic_fetch_and" to BitOp.AND,
      "__atomic_fetch_xor" to BitOp.XOR,
      "__atomic_fetch_nand" to BitOp.NAND,
      "atomic_fetch_add" to BitOp.ADD,
      "atomic_fetch_sub" to BitOp.SUB,
      "atomic_fetch_or" to BitOp.OR,
      "atomic_fetch_and" to BitOp.AND,
      "atomic_fetch_xor" to BitOp.XOR,
      "atomic_fetch_add_explicit" to BitOp.ADD,
      "atomic_fetch_sub_explicit" to BitOp.SUB,
      "atomic_fetch_or_explicit" to BitOp.OR,
      "atomic_fetch_and_explicit" to BitOp.AND,
      "atomic_fetch_xor_explicit" to BitOp.XOR,
    )
  private val opFetchNew =
    mapOf(
      "__atomic_add_fetch" to BitOp.ADD,
      "__atomic_sub_fetch" to BitOp.SUB,
      "__atomic_or_fetch" to BitOp.OR,
      "__atomic_and_fetch" to BitOp.AND,
      "__atomic_xor_fetch" to BitOp.XOR,
      "__atomic_nand_fetch" to BitOp.NAND,
    )
  // Fences: a no-op under sequential consistency (nothing may be reordered around them anyway).
  private val fenceNames =
    setOf(
      "__atomic_thread_fence",
      "__atomic_signal_fence",
      "atomic_thread_fence",
      "atomic_signal_fence",
      "atomic_fence",
      "atomic_fence_rlx",
      "atomic_fence_rel",
      "atomic_fence_acq",
      "atomic_fence_acq_rel",
      "atomic_fence_seq_cst",
    )

  /** A fence that orders nothing between threads: a relaxed one, or a signal fence. */
  private fun relaxedFence(name: String, args: List<Expr<*>>): Boolean =
    "signal" in name ||
      name == "atomic_fence_rlx" ||
      (name.endsWith("thread_fence") && args.getOrNull(0)?.asConstantBigInteger()?.toInt() == 0)

  private fun handled(name: String) =
    name in loadNames ||
      name in storeNames ||
      name in exchangeNames ||
      name in casValueNames ||
      name in casPtrNames ||
      name in fetchOldOps ||
      name in opFetchNew ||
      name in fenceNames ||
      name in testAndSetNames ||
      name in clearNames

  override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
    val defined = builder.parent.getProcedures().mapNotNull { it.name }.toSet()
    val predicate = { label: XcfaLabel ->
      label is InvokeLabel && handled(label.name) && label.name !in defined
    }
    for (edge in ArrayList(builder.getEdges())) {
      val edges = edge.splitIf(predicate)
      if (
        edges.size > 1 ||
          (edges.size == 1 && predicate((edges[0].label as SequenceLabel).labels[0]))
      ) {
        builder.removeEdge(edge)
        edges.forEach {
          val first = (it.label as SequenceLabel).labels[0]
          if (predicate(first)) {
            val invoke = first as InvokeLabel
            val labels = lower(invoke, builder)
            builder.addEdge(
              XcfaEdge(it.source, it.target, SequenceLabel(labels), it.label.metadata)
            )
          } else {
            builder.addEdge(it.withLabel(SequenceLabel(it.label.labels)))
          }
        }
      }
    }
    return builder
  }

  /** The C type the pointer argument points at, i.e. the type of the cell the operation touches. */
  private fun pointeeOf(ptr: Expr<*>): CComplexType =
    when (val t = CComplexType.getType(ptr, parseContext)) {
      is CPointer -> t.embeddedType
      is CArray -> t.embeddedType
      else ->
        throw UnsupportedFrontendElementException(
          "Atomic operation on a non-pointer argument of type $t"
        )
    }

  /** `*ptr` as a [Dereference] of the pointee type at offset 0. */
  private fun deref(ptr: Expr<*>, pointee: CComplexType): Dereference<*, *, *> {
    val offset = CComplexType.getSignedLong(parseContext).nullValue
    return Dereference(cast(ptr, ptr.type), cast(offset, ptr.type), pointee.smtType)
  }

  /**
   * If [ptr] is the address of a plain variable (`&x`), returns a ref expression to `x` itself, so
   * it can be read/assigned directly. Returns null otherwise (e.g. `&a->f`, `&a[i]`).
   */
  private fun directVar(ptr: Expr<*>): Expr<*>? =
    if (ptr is Reference<*, *>) ptr.expr as? RefExpr<*> else null

  /** The cell `*ptr`: the variable itself when `ptr` is the address of one, else a dereference. */
  private fun cell(ptr: Expr<*>, pointee: CComplexType = pointeeOf(ptr)): Expr<*> =
    directVar(ptr) ?: deref(ptr, pointee)

  @Suppress("UNCHECKED_CAST")
  private fun bitwise(op: BitOp, old: Expr<*>, operand: Expr<*>, pointee: CComplexType): Expr<*> {
    val a = pointee.castTo(old)
    val b = pointee.castTo(operand)
    return when (op) {
      BitOp.ADD -> Add(a, b)
      BitOp.SUB -> Sub(a, b)
      BitOp.OR,
      BitOp.AND,
      BitOp.XOR,
      BitOp.NAND -> {
        if (pointee.smtType !is BvType)
          throw UnsupportedFrontendElementException(
            "Atomic bitwise fetch needs bitvector arithmetic, got ${pointee.smtType}"
          )
        val x = cast(a, pointee.smtType) as Expr<BvType>
        val y = cast(b, pointee.smtType) as Expr<BvType>
        when (op) {
          BitOp.OR -> BvExprs.Or(listOf(x, y))
          BitOp.AND -> BvExprs.And(listOf(x, y))
          BitOp.XOR -> BvExprs.Xor(listOf(x, y))
          else -> BvExprs.Not(BvExprs.And(listOf(x, y))) // NAND
        }
      }
    }
  }

  /**
   * Wraps a read-modify-write's statements in an atomic block. The block is what marks the accesses
   * atomic for the multi-threaded race detector (which tracks atomicity by the begin/end fences)
   * and keeps them uninterleavable. In a single-threaded program there is nothing to interleave and
   * no race to detect, so the fences are pure redundancy — and worse, the single-thread monolithic
   * adapter rejects any label that is not a plain statement; the whole edge is one atomic
   * transition there anyway, so emit the bare statements. `multiThreading` is set at parse time on
   * any `pthread` call, before this pass runs.
   */
  private fun atomic(body: List<XcfaLabel>, mode: MetaData): List<XcfaLabel> =
    if (parseContext.multiThreading)
      listOf(AtomicBeginLabel(mode)) + body + listOf(AtomicEndLabel())
    else body

  /**
   * The memory order of the builtin [name] called with [args], as a [C11AccessMode] (empty if the
   * operated-on cell is not a plain variable, or if another pointer argument also points at it). A
   * tag weaker than the order is noted on [builder] ([C11AccessMode.INEXACT]).
   */
  private fun accessMode(
    name: String,
    args: List<Expr<*>>,
    builder: XcfaProcedureBuilder,
  ): MetaData {
    if (name == "atomic_init") return EmptyMetaData // an initialization, not an atomic access
    val rmw =
      name in exchangeNames ||
        name in casValueNames ||
        name in casPtrNames ||
        name in fetchOldOps ||
        name in opFetchNew ||
        name in testAndSetNames
    fun untagged(): MetaData {
      builder.parent.metaData[C11AccessMode.INEXACT] = "$name on a memory cell"
      return if (rmw) C11AccessMode(null, false, false, rmw = true) else EmptyMetaData
    }
    val location = (directVar(args[0]) as? RefExpr<*>)?.decl as? VarDecl<*> ?: return untagged()
    if (args.drop(1).any { (directVar(it) as? RefExpr<*>)?.decl == location }) return untagged()
    val explicit = name.startsWith("__atomic") || name.endsWith("_explicit")
    fun order(index: Int): Int? =
      if (explicit) args.getOrNull(index)?.asConstantBigInteger()?.toInt()
      else C11AccessMode.SEQ_CST
    val cas = name in casValueNames || name in casPtrNames
    val success = order(args.size - if (cas) 2 else 1)
    val failure = if (cas) order(args.size - 1) else success
    val acquire =
      name !in storeNames &&
        name !in clearNames &&
        C11AccessMode.acquires(success) &&
        C11AccessMode.acquires(failure)
    val release = name !in loadNames && C11AccessMode.releases(success)
    val sc = C11AccessMode.seqCst(success) && C11AccessMode.seqCst(failure)
    if (
      C11AccessMode.weakened(success) ||
        C11AccessMode.weakened(failure) ||
        C11AccessMode.acquires(success) != C11AccessMode.acquires(failure) ||
        C11AccessMode.seqCst(success) != C11AccessMode.seqCst(failure)
    )
      builder.parent.metaData[C11AccessMode.INEXACT] = "$name with an order its tag weakens"
    return C11AccessMode(location, acquire, release, sc, rmw)
  }

  /**
   * The [C11Fence] of the (non-relaxed) fence [name]; an unknown or consume order is noted as
   * inexact.
   */
  private fun fenceMode(
    name: String,
    args: List<Expr<*>>,
    builder: XcfaProcedureBuilder,
  ): C11Fence {
    val order =
      when (name) {
        "atomic_fence_acq" -> C11AccessMode.ACQUIRE
        "atomic_fence_rel" -> C11AccessMode.RELEASE
        "atomic_fence_acq_rel" -> C11AccessMode.ACQ_REL
        "atomic_fence",
        "atomic_fence_seq_cst" -> C11AccessMode.SEQ_CST
        else -> args.getOrNull(0)?.asConstantBigInteger()?.toInt()
      }
    if (C11AccessMode.weakened(order))
      builder.parent.metaData[C11AccessMode.INEXACT] = "fence $name"
    return C11Fence(
      C11AccessMode.acquires(order),
      C11AccessMode.releases(order),
      C11AccessMode.seqCst(order),
    )
  }

  private fun lower(invoke: InvokeLabel, builder: XcfaProcedureBuilder): List<XcfaLabel> {
    val name = invoke.name
    val ret = invoke.params[0] // params[0] is the (possibly unused, for void ops) return variable
    val args = invoke.params.drop(1)

    if (name in fenceNames) {
      if (relaxedFence(name, args)) return listOf(NopLabel)
      return atomic(listOf(), fenceMode(name, args, builder))
    }
    val mode = accessMode(name, args, builder)

    if (name in loadNames) {
      // ret = *p  -- a single memory read, already atomic; the block keeps it uniform.
      // __atomic_load(p, ret_ptr, order) returns it by pointer instead: *ret_ptr = *p.
      val p = args[0]
      val target = if (name == "__atomic_load") cell(args[1]) else ret
      return atomic(listOf(AssignStmtLabel(target, cell(p))), mode)
    }

    if (name in storeNames) {
      // *p = v ; void.  __atomic_store(p, &v, order) passes v by pointer, __atomic_store_n by
      // value.
      val p = args[0]
      val pointee = pointeeOf(p)
      val value = if (name == "__atomic_store") cell(args[1]) else args[1]
      return atomic(listOf(AssignStmtLabel(cell(p, pointee), pointee.castTo(value))), mode)
    }

    if (name in exchangeNames) {
      // ret = *p ; *p = v.  __atomic_exchange (no _n) passes v and ret by pointer.
      val p = args[0]
      val pointee = pointeeOf(p)
      return if (name == "__atomic_exchange") {
        // __atomic_exchange(p, val_ptr, ret_ptr, order): *ret_ptr = *p ; *p = *val_ptr
        val valPtr = args[1]
        val retPtr = args[2]
        atomic(
          listOf(
            AssignStmtLabel(cell(retPtr), cell(p, pointee)),
            AssignStmtLabel(cell(p, pointee), pointee.castTo(cell(valPtr))),
          ),
          mode,
        )
      } else {
        atomic(
          listOf(
            AssignStmtLabel(ret, cell(p, pointee)),
            AssignStmtLabel(cell(p, pointee), pointee.castTo(args[1])),
          ),
          mode,
        )
      }
    }

    fetchOldOps[name]?.let { op ->
      // old = *p ; *p = old <op> v ; ret = old.  ret carries the old value.
      val p = args[0]
      val pointee = pointeeOf(p)
      return atomic(
        listOf(
          AssignStmtLabel(ret, cell(p, pointee)),
          AssignStmtLabel(cell(p, pointee), pointee.castTo(bitwise(op, ret, args[1], pointee))),
        ),
        mode,
      )
    }

    opFetchNew[name]?.let { op ->
      // *p = *p <op> v ; ret = the new value.
      val p = args[0]
      val pointee = pointeeOf(p)
      val newValue = pointee.castTo(bitwise(op, cell(p, pointee), args[1], pointee))
      return atomic(
        listOf(AssignStmtLabel(cell(p, pointee), newValue), AssignStmtLabel(ret, cell(p, pointee))),
        mode,
      )
    }

    if (name in testAndSetNames || name in clearNames) {
      // test-and-set: ret = *p != 0 ; *p = 1.  clear: *p = 0.  Both act on one byte.
      val p = args[0]
      val pointee = pointeeOf(p)
      if (pointee !is CBool && pointee.width() != 8)
        throw UnsupportedFrontendElementException("$name on a non-byte object of type $pointee")
      if (name in clearNames)
        return atomic(listOf(AssignStmtLabel(cell(p, pointee), pointee.nullValue)), mode)
      val retType = CComplexType.getType(ret, parseContext)
      val wasSet =
        Neq(cast(cell(p, pointee), pointee.smtType), cast(pointee.nullValue, pointee.smtType))
      val retWasSet =
        Ite(
          cast(wasSet, BoolType.getInstance()),
          cast(retType.unitValue, retType.smtType),
          cast(retType.nullValue, retType.smtType),
        )
      return atomic(
        listOf(
          AssignStmtLabel(ret, retWasSet),
          AssignStmtLabel(cell(p, pointee), pointee.unitValue),
        ),
        mode,
      )
    }

    if (name in casValueNames || name in casPtrNames) {
      return lowerCas(invoke, builder, name in casValueNames, mode)
    }

    error("AtomicFunctionsPass: unhandled atomic builtin $name")
  }

  /**
   * `compare_exchange(p, expected, desired, …)`: if `*p == *expected`, store `desired` into `*p`
   * and return true; otherwise load `*p` into `*expected` and return false. Modelled branch-free
   * inside one atomic block with [Ite]s so it stays a straight-line label sequence. The current
   * values are captured into temporaries *first*, so the two stores below cannot re-read a cell one
   * of them has already changed (and it stays correct even if `p` and `expected` alias):
   * ```
   *   old = *p ; exp = *expected
   *   *p        = old == exp ? desired : old
   *   *expected = old == exp ? exp     : old      (write the current value back on failure)
   *   ret       = old == exp ? 1       : 0
   * ```
   */
  @Suppress("UNCHECKED_CAST")
  private fun lowerCas(
    invoke: InvokeLabel,
    builder: XcfaProcedureBuilder,
    desiredIsValue: Boolean,
    mode: MetaData,
  ): List<XcfaLabel> {
    val ret = invoke.params[0]
    val args = invoke.params.drop(1)
    val p = args[0]
    val expectedPtr = args[1]
    val pointee = pointeeOf(p)
    val expPointee = pointeeOf(expectedPtr)

    val oldVar = Decls.Var("__theta_atomic_cas_old_${casCounter++}", pointee.smtType)
    val expVar = Decls.Var("__theta_atomic_cas_exp_${casCounter++}", expPointee.smtType)
    builder.addVar(oldVar)
    builder.addVar(expVar)
    val old: Expr<*> = oldVar.ref
    val exp: Expr<*> = expVar.ref

    val desired = if (desiredIsValue) args[2] else cell(args[2])
    val success =
      cast(Eq(cast(old, pointee.smtType), cast(exp, pointee.smtType)), BoolType.getInstance())

    val newAtP =
      Ite(success, cast(pointee.castTo(desired), pointee.smtType), cast(old, pointee.smtType))
    val newAtExpected = Ite(success, cast(exp, expPointee.smtType), cast(old, expPointee.smtType))
    val retType = CComplexType.getType(ret, parseContext)
    val retSuccess =
      Ite(
        success,
        cast(retType.unitValue, retType.smtType),
        cast(retType.nullValue, retType.smtType),
      )

    return atomic(
      listOf(
        AssignStmtLabel(oldVar, cell(p, pointee)),
        AssignStmtLabel(expVar, cell(expectedPtr, expPointee)),
        AssignStmtLabel(cell(p, pointee), pointee.castTo(newAtP)),
        AssignStmtLabel(cell(expectedPtr, expPointee), expPointee.castTo(newAtExpected)),
        AssignStmtLabel(ret, retSuccess),
      ),
      mode,
    )
  }
}
