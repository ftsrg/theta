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

import com.google.common.base.Preconditions.checkState
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.*
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Add
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Geq
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Gt
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Leq
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Lt
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Neg
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Neq
import hu.bme.mit.theta.core.type.abstracttype.AddExpr
import hu.bme.mit.theta.core.type.abstracttype.EqExpr
import hu.bme.mit.theta.core.type.abstracttype.GeqExpr
import hu.bme.mit.theta.core.type.abstracttype.GtExpr
import hu.bme.mit.theta.core.type.abstracttype.LeqExpr
import hu.bme.mit.theta.core.type.abstracttype.LtExpr
import hu.bme.mit.theta.core.type.abstracttype.NegExpr
import hu.bme.mit.theta.core.type.abstracttype.NeqExpr
import hu.bme.mit.theta.core.type.abstracttype.PosExpr
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.Exprs.Dereference
import hu.bme.mit.theta.core.type.anytype.Exprs.Reference
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.anytype.Reference
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Or
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.inttype.IntExprs
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.type.inttype.IntModExpr
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.core.utils.TypeUtils.cast
import hu.bme.mit.theta.core.utils.TypeUtils.getDefaultValue
import hu.bme.mit.theta.frontend.FlatAddressSpace
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.grammar.function.FunctionVisitor
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CArray
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CPointer
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CStruct
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.ObjectLayout
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.Fitsall
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ProcedurePass
import hu.bme.mit.theta.xcfa.passes.structure.DeterministicPass
import hu.bme.mit.theta.xcfa.passes.structure.NormalizePass
import hu.bme.mit.theta.xcfa.utils.AssignStmtLabel
import hu.bme.mit.theta.xcfa.utils.POINTER_BASE_CLASSES
import hu.bme.mit.theta.xcfa.utils.SubObjects
import hu.bme.mit.theta.xcfa.utils.bumpAllocate
import hu.bme.mit.theta.xcfa.utils.collectVars
import hu.bme.mit.theta.xcfa.utils.ensureMallocVar
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.mallocVar
import hu.bme.mit.theta.xcfa.utils.references
import java.math.BigInteger

/**
 * Signals that the base/offset pointer splitting of `--memory-model multi` ran into a pattern it
 * cannot represent (a split variable read or assigned as a whole, instead of through a
 * dereference).
 *
 * This is a limitation of the splitting machinery, not of the input program: under `--memory-model
 * flat` a pointer is a single scalar address, nothing is ever split into a base/offset pair, and
 * the very same program builds fine. That is why the CLI recognises this exact failure and
 * transparently rebuilds the frontend with the flat model instead of reporting a frontend failure.
 *
 * It stays an [IllegalStateException] so that everything catching the `error(...)` it replaced
 * keeps behaving identically.
 */
class UnsupportedPointerSplitException(message: String) : IllegalStateException(message)

/**
 * Removes all references in favor of creating arrays instead.
 *
 * With [beforeInlining], a procedure with a pointer parameter is not base/offset-split: that split
 * has to assume the parameter points to offset 0, while the caller may pass a mid-object address
 * such as one past the end of an array. The run after inlining splits it with the binding in view.
 */
class ReferenceElimination(
  val parseContext: ParseContext,
  private val beforeInlining: Boolean = false,
) : ProcedurePass {

  companion object {

    private var cnt = 2 // counts upwards, uses 3k+2 (see POINTER_BASE_CLASSES)
      get() = field.also { field += POINTER_BASE_CLASSES }

    private val ptrVars: MutableMap<XcfaBuilder, VarDecl<*>> = mutableMapOf()

    private fun XcfaBuilder.ptrVar(parseContext: ParseContext) =
      ptrVars.getOrPut(this) { Var("__sp", CPointer(null, null, parseContext).smtType) }
  }

  private lateinit var currentBuilder: XcfaProcedureBuilder
  private var tmpRefCnt = 0

  override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
    currentBuilder = builder
    removeUnusedLifetimeMarkers(builder)
    val references =
      builder.getEdges().flatMap { it.label.getFlatLabels().flatMap { it.references } }

    // Case 1: no reference concerns this procedure, so this pass must be a no-op.
    // A global referred in *another* procedure concerns us even without a local reference:
    // every access to it must go through the shared dereference, and the init procedure
    // must seed the pointer variables (e.g. `main` calling pthread_create on a thread whose
    // body takes `&y` — the `&t` handle was already consumed by CLibraryFunctionsPass).
    // A global that is base/offset-split *elsewhere* also concerns us: this procedure may only
    // dereference it, with no reference of its own, and skipping it here would leave those
    // dereferences on the original variable that nothing assigns any more (see
    // runComplexReferenceElimination).
    if (
      references.isEmpty() &&
        globalReferredVars(builder).isEmpty() &&
        (parseContext.memoryModel.flatAddressing() ||
          globalSplitVars(builder).keys.none { it in builder.usedVars() })
    ) {
      return builder
    }

    // Case 2: simple elimination first.
    // Summary: for references to VarDecls (`(ref x)`), keep the old behavior:
    // - create synthetic pointer variable `x*`
    // - replace each use of `x` with `(deref x* 0)`
    // - replace `(ref x)` with `x*`
    val simpleChanged = runSimpleReferenceElimination(builder)

    // Case 3: complex elimination second.
    // Summary: for references to dereferences (`(ref (deref B O))`), keep base/offset pairs
    // explicit:
    // - normalize nested ref-to-deref occurrences with temporary vars
    // - split pointer-carrying vars to `<v>_base` and `<v>_offset`
    // - rewrite dereferences through split vars to `(deref v_base (+ v_offset off))`
    //
    // Under the flat memory model the split is unnecessary: a pointer is a single scalar address,
    // so `(ref (deref B O))` is just `B + O` and no `_base`/`_offset` pair is ever introduced. This
    // is what lets a pointer value be stored into a memory cell with no duplication (the offset
    // rides along inside the value); the address itself is later folded to base 0 by
    // [FlatMemoryPass].
    val complexChanged =
      if (parseContext.memoryModel.flatAddressing()) {
        runFlatReferenceElimination(builder)
      } else if (beforeInlining && builder.hasPointerParams()) {
        false
      } else {
        runComplexReferenceElimination(builder)
      }

    if (simpleChanged || complexChanged) {
      return DeterministicPass().runChecked(NormalizePass().runChecked(builder))
    }
    return builder
  }

  private fun XcfaProcedureBuilder.hasPointerParams(): Boolean =
    getParams().any { (param, direction) ->
      direction != ParamDirection.OUT &&
        CComplexType.getType(param.ref, parseContext).let { it is CPointer || it is CArray }
    }

  /** Atomic lowering can consume the last real address use, leaving only lifetime markers. */
  private fun removeUnusedLifetimeMarkers(builder: XcfaProcedureBuilder) {
    fun marker(label: XcfaLabel): Boolean =
      label is InvokeLabel &&
        (label.name == FunctionVisitor.SCOPE_START || label.name == FunctionVisitor.SCOPE_END)
    val addressed =
      builder
        .getEdges()
        .flatMap { it.getFlatLabels() }
        .filterNot(::marker)
        .flatMap { it.references }
        .mapNotNull(::getDirectReferencedDecl)
        .toSet()
    for (edge in builder.getEdges().toList()) {
      val labels = edge.getFlatLabels()
      val kept =
        labels.filterNot { label ->
          if (!marker(label)) false
          else {
            val address = (label as InvokeLabel).params.getOrNull(1) as? Reference<*, *>
            val variable = address?.let(::getDirectReferencedDecl)
            if (variable == null || variable in addressed) false
            else {
              val type = CComplexType.getType(variable.ref, parseContext)
              type !is CArray && type !is CStruct
            }
          }
        }
      if (kept.size != labels.size) {
        builder.removeEdge(edge)
        builder.addEdge(edge.withLabel(SequenceLabel(kept, edge.label.metadata)))
      }
    }
  }

  @Suppress("UNCHECKED_CAST")
  private fun globalReferredVars(
    builder: XcfaProcedureBuilder
  ): Map<VarDecl<*>, Pair<VarDecl<Type>, SequenceLabel>> {
    val globalReferredVars =
      builder.parent.metaData.computeIfAbsent("references") {
        builder.parent
          .getProcedures()
          .flatMap { p ->
            p.getEdges().flatMap { it -> it.label.getFlatLabels().flatMap { it.references } }
          }
          .mapNotNull(::getDirectReferencedDecl)
          .toSet()
          .filter {
            builder.parent.getVars().any { global ->
              global.wrappedVar == it && !global.threadLocal
            }
          }
          .associateWith {
            val ptrType = CPointer(null, CComplexType.getType(it.ref, parseContext), parseContext)
            val varDecl = Var(it.name + "*", ptrType.smtType)
            val objectBase = cnt // capture: reading cnt hands out this base and advances it
            val lit =
              CComplexType.getType(varDecl.ref, parseContext)
                .getValue(
                  FlatMemoryPass.flatBaseValue(
                    objectBase,
                    referencedUnits(ptrType.embeddedType),
                    parseContext,
                  )
                )
            // The referred object is atomic when the *variable's own type* is (`_Atomic int v`,
            // `int * _Atomic p`); the global var already carries that flag, which is more reliable
            // than the referred ref's recorded C type (address-taken scalars can lose the atomic
            // level of that type). Taking its address does not make it any less atomic: every
            // access
            // to it now goes through this pointer, so the pointer has to carry the fact.
            val referredAtomic =
              builder.parent.getVars().firstOrNull { g -> g.wrappedVar == it }?.atomic == true
            builder.parent.addVar(
              XcfaGlobalVar(
                varDecl,
                lit,
                pointsToAtomic = ptrType.embeddedType.isAtomic || referredAtomic,
              )
            )
            recordReferencedObjectAtomicity(objectBase, ptrType.embeddedType, referredAtomic)
            parseContext.metadata.create(varDecl.ref, "cType", ptrType)
            val assign = AssignStmtLabel(varDecl, lit)
            val labels =
              if (parseContext.isCheckMemsafety) {
                val assign2 =
                  builder.parent.allocateReferenced(parseContext, varDecl.ref, ptrType.embeddedType)

                listOf(assign, assign2)
              } else {
                listOf(assign)
              }
            Pair(varDecl, SequenceLabel(labels))
          }
      }
    checkState(globalReferredVars is Map<*, *>, "ReferenceElimination needs info on references")
    return globalReferredVars as Map<VarDecl<*>, Pair<VarDecl<Type>, SequenceLabel>>
  }

  private fun cellsAreAtomic(type: CComplexType): Boolean =
    type.isAtomic || (type is CArray && cellsAreAtomic(type.embeddedType))

  /**
   * Records which cells of an address-taken object are `_Atomic` against the base id its storage
   * was given here, mirroring what the frontend builder does for objects that keep their
   * compile-time base. Address-taken objects are re-based to this pointer's id, so a struct-field
   * or pointee access through `&s` lands on this base, and the race check resolves atomicity from
   * it.
   */
  private fun recordReferencedObjectAtomicity(
    base: Int,
    embeddedType: CComplexType,
    referredAtomic: Boolean,
  ) {
    val baseId = BigInteger.valueOf(base.toLong())
    if (referredAtomic || cellsAreAtomic(embeddedType)) {
      parseContext.markObjectFullyAtomic(baseId)
    } else if (embeddedType is CStruct) {
      embeddedType.fields.forEach { field ->
        if (cellsAreAtomic(field.get2())) {
          parseContext.markObjectAtomicCell(baseId, embeddedType.unitOffsetOf(field.get1()))
        }
      }
    }
  }

  private fun runSimpleReferenceElimination(builder: XcfaProcedureBuilder): Boolean {
    val ptrVar = builder.parent.ptrVar(parseContext)
    val globalReferredVars = globalReferredVars(builder)

    val referredVars =
      builder
        .getEdges()
        .flatMap { e -> e.label.getFlatLabels().flatMap { it.references } }
        .mapNotNull(::getDirectReferencedDecl)
        .toSet()
        .filter { !globalReferredVars.containsKey(it) }
        // still global before ThreadLocalVarPass, which makes them locals this pass can handle
        .filter { v -> builder.parent.getVars().none { it.wrappedVar == v && it.threadLocal } }
        .associateWith { v ->
          val ptrType = CPointer(null, CComplexType.getType(v.ref, parseContext), parseContext)

          if (parseContext.memoryModel.flatAddressing()) {
            // Each activation takes the next runtime slot, so recursive frames and threads get
            // distinct addresses.
            builder.parent.ensureMallocVar(parseContext, ptrType)
            val varDecl = Var(v.name + "*", ptrType.smtType)
            builder.addVar(varDecl)
            parseContext.metadata.create(varDecl.ref, "cType", ptrType)
            val units = ptrType.getValue(referencedUnits(ptrType.embeddedType).toString())
            val labels =
              builder.parent.bumpAllocate(parseContext, varDecl.ref, units, heap = false) +
                if (parseContext.isCheckMemsafety)
                  listOf(
                    builder.parent.allocateReferenced(
                      parseContext,
                      varDecl.ref,
                      ptrType.embeddedType,
                    )
                  )
                else listOf()
            return@associateWith Pair(varDecl, SequenceLabel(labels))
          }
          if (builder.parent.getVars().none { it.wrappedVar == ptrVar }) { // initial creation
            // Address-taken locals are handed bases from this counter (multi model only).
            val rawId = cnt // reading hands out this id and advances the counter
            val initVal = ptrType.getValue("$rawId")
            builder.parent.addVar(XcfaGlobalVar(ptrVar, initVal, atomic = true))
            val initProc = builder.parent.getInitProcedures().map { it.first }
            checkState(initProc.size == 1, "Multiple start procedure are not handled well")
            initProc.forEach { proc ->
              val initAssign = AssignStmtLabel(ptrVar, initVal)
              val newEdges =
                proc.initLoc.outgoingEdges.map {
                  it.withLabel(
                    SequenceLabel(listOf(initAssign) + it.label.getFlatLabels(), it.label.metadata)
                  )
                }
              proc.initLoc.outgoingEdges.forEach(proc::removeEdge)
              newEdges.forEach(proc::addEdge)
            }
          }
          // Three raw ids apart: the 3k+2 residue class.
          val step = ptrType.getValue("$POINTER_BASE_CLASSES")
          val assign1 = AssignStmtLabel(ptrVar, Add(ptrVar.ref, step), ptrType.smtType)
          val varDecl = Var(v.name + "*", ptrType.smtType)
          builder.addVar(varDecl)
          parseContext.metadata.create(varDecl.ref, "cType", ptrType)
          val assign2 = AssignStmtLabel(varDecl, ptrVar.ref)
          val labels =
            if (parseContext.isCheckMemsafety) {
              val assign3 =
                builder.parent.allocateReferenced(parseContext, varDecl.ref, ptrType.embeddedType)

              listOf(assign1, assign2, assign3)
            } else {
              listOf(assign1, assign2)
            }
          Pair(varDecl, SequenceLabel(labels))
        }

    val allReferredVars = referredVars + globalReferredVars
    if (allReferredVars.isNotEmpty()) {
      val edges = LinkedHashSet(builder.getEdges())
      for (edge in edges) {
        builder.removeEdge(edge)
        builder.addEdge(
          edge.withLabel(edge.label.changeReferredVars(allReferredVars, parseContext))
        )
      }
      if (builder.parent.getInitProcedures().any { it.first == builder }) {
        addRefInitializations(builder, globalReferredVars) // we only need this for main
      }
      addRefInitializations(builder, referredVars)
      if (parseContext.isCheckMemsafety) lowerLifetimes(builder, referredVars)
      return true
    }
    return false
  }

  /**
   * Gives a local a fresh base on each entry to its block, so a release does not outlive the block,
   * and releases escaping addresses at procedure exit. Block-end releases remain necessary for
   * aliases used later in the same procedure.
   */
  private fun lowerLifetimes(
    builder: XcfaProcedureBuilder,
    referredVars: Map<VarDecl<*>, Pair<VarDecl<Type>, SequenceLabel>>,
  ) {
    val escaping = escapingLocalAddresses(builder, referredVars.values.map { it.first }.toSet())
    val allocations: Map<Any?, List<XcfaLabel>> =
      referredVars.values.associate { (pointer, labels) -> pointer to labels.labels }
    fun lifetimeOnly(label: XcfaLabel): Boolean =
      label is NopLabel ||
        (label is StmtLabel && label.stmt is SkipStmt) ||
        (label is InvokeLabel &&
          (label.name == FunctionVisitor.SCOPE_END || label.name == MAIN_THREAD_EXIT))
    // The frontend also puts scope ends on the common return path. Keep block exits from which
    // the procedure can still use a local alias, even when that alias never leaves the procedure.
    val returnTail = builder.finalLoc.map { mutableSetOf(it) }.orElseGet { mutableSetOf() }
    do {
      val added =
        builder.getLocs().filter { location ->
          location !in returnTail &&
            location.outgoingEdges.isNotEmpty() &&
            location.outgoingEdges.all { edge ->
              edge.target in returnTail && edge.getFlatLabels().all(::lifetimeOnly)
            }
        }
      returnTail.addAll(added)
    } while (added.isNotEmpty())
    for (edge in LinkedHashSet(builder.getEdges())) {
      val labels = edge.getFlatLabels()
      if (
        labels.none {
          it is InvokeLabel &&
            (it.name == FunctionVisitor.SCOPE_START || it.name == FunctionVisitor.SCOPE_END)
        }
      )
        continue
      val lowered =
        labels.flatMapIndexed { index, label ->
          val pointer = ((label as? InvokeLabel)?.params?.getOrNull(1) as? RefExpr<*>)?.decl
          when {
            label !is InvokeLabel -> listOf(label)
            label.name == FunctionVisitor.SCOPE_START -> allocations[pointer] ?: listOf(label)
            label.name == FunctionVisitor.SCOPE_END &&
              pointer in allocations &&
              pointer !in escaping &&
              edge.target in returnTail &&
              labels.drop(index + 1).all(::lifetimeOnly) -> emptyList()
            else -> listOf(label)
          }
        }
      builder.removeEdge(edge)
      builder.addEdge(edge.withLabel(SequenceLabel(lowered, edge.label.metadata)))
    }
    val releases = escaping.map { builder.parent.deallocate(parseContext, it.ref) }
    for (edge in builder.lifetimeEndEdges()) {
      builder.removeEdge(edge)
      builder.addEdge(
        edge.withLabel(SequenceLabel(edge.getFlatLabels() + releases, edge.label.metadata))
      )
    }
  }

  /**
   * Follows address values through local copies. Reading a cell consumes its address rather than
   * exporting it; storing an address, returning it, or passing it to a call may let it outlive us.
   */
  private fun escapingLocalAddresses(
    builder: XcfaProcedureBuilder,
    pointers: Set<VarDecl<Type>>,
  ): Set<VarDecl<Type>> {
    val aliases = mutableMapOf<VarDecl<*>, MutableSet<VarDecl<Type>>>()
    pointers.forEach { aliases[it] = mutableSetOf(it) }
    fun addresses(expr: Expr<*>): Set<VarDecl<Type>> =
      when (expr) {
        is RefExpr<*> -> aliases[expr.decl] ?: emptySet()
        is Reference<*, *> -> {
          val cell = expr.expr as? Dereference<*, *, *>
          if (cell != null) (addresses(cell.array) + addresses(cell.offset))
          else addresses(expr.expr)
        }
        is Dereference<*, *, *> -> emptySet()
        else -> expr.ops.flatMap { addresses(it) }.toSet()
      }
    val labels = builder.getEdges().flatMap { it.getFlatLabels() }
    val assignments = labels.filterIsInstance<StmtLabel>().filter { it.ghostWriteIndex == null }
    var changed: Boolean
    do {
      changed = false
      for (label in assignments) {
        val stmt = label.stmt as? AssignStmt<*> ?: continue
        val sources = addresses(stmt.expr)
        if (sources.isNotEmpty()) {
          changed = aliases.getOrPut(stmt.varDecl) { mutableSetOf() }.addAll(sources) || changed
        }
      }
    } while (changed)
    val outputs =
      builder.parent.getVars().map { it.wrappedVar }.toSet() +
        builder.getParams().filter { it.second != ParamDirection.IN }.map { it.first }
    return buildSet {
      for (label in labels) {
        when (label) {
          is StmtLabel -> {
            if (label.ghostWriteIndex != null) continue
            when (val stmt = label.stmt) {
              is AssignStmt<*> -> if (stmt.varDecl in outputs) addAll(addresses(stmt.expr))
              is MemoryAssignStmt<*, *, *> -> addAll(addresses(stmt.expr))
              else -> Unit
            }
          }
          is InvokeLabel ->
            if (
              label.name != FunctionVisitor.SCOPE_START && label.name != FunctionVisitor.SCOPE_END
            )
              label.params.forEach { addAll(addresses(it)) }
          is StartLabel -> label.params.forEach { addAll(addresses(it)) }
          else -> Unit
        }
      }
    }
  }

  private fun addRefInitializations(
    builder: XcfaProcedureBuilder,
    referredVars: Map<VarDecl<*>, Pair<VarDecl<Type>, SequenceLabel>>,
  ) {
    if (referredVars.isEmpty()) return
    val initLabels = referredVars.values.flatMap { it.second.labels }
    val initEdges = builder.initLoc.outgoingEdges
    val newInitEdges =
      initEdges.map {
        val labels = it.label.getFlatLabels()
        val sizeInit = labels.filter { it.isGhostArrayInit() }
        // The counter the allocations below draw from: `__malloc` under flat addressing.
        val counter =
          if (parseContext.memoryModel.flatAddressing()) builder.parent.mallocVar(parseContext)
          else builder.parent.ptrVar(parseContext)
        val spInit =
          labels.find { it is StmtLabel && it.stmt is AssignStmt<*> && it.stmt.varDecl == counter }
        val touchedParams =
          builder.getParams().filter {
            it.second != ParamDirection.OUT && referredVars.containsKey(it.first)
          }
        val paramMapping =
          if (touchedParams.isNotEmpty()) {
            touchedParams.map {
              val type = referredVars[it.first]!!.first.type
              val cType = CComplexType.getType(it.first.ref, parseContext)
              // An aggregate parameter's value is already the base of its (by-value) copy, which
              // the rebound uses must address directly, see VarDecl.changeReferredVars.
              if (cType is CStruct || cType is CArray)
                AssignStmtLabel(referredVars[it.first]!!.first, cast(it.first.ref, type))
              else
                StmtLabel(
                  MemoryAssignStmt.create(
                    Dereference(
                      cast(referredVars[it.first]!!.first.ref, type),
                      cast(CComplexType.getSignedLong(parseContext).nullValue, type),
                      it.first.type,
                    ),
                    it.first.ref,
                  )
                )
            }
          } else listOf()
        val newLabelOrder =
          listOfNotNull(spInit) +
            sizeInit +
            initLabels +
            paramMapping +
            labels.filter { it !in sizeInit && it != spInit }
        it.withLabel(SequenceLabel(newLabelOrder, it.label.metadata))
      }
    initEdges.forEach(builder::removeEdge)
    newInitEdges.forEach(builder::addEdge)
  }

  private fun getDirectReferencedDecl(reference: Reference<*, *>): VarDecl<*>? =
    (reference.expr as? RefExpr<*>)?.decl as? VarDecl<*>

  /**
   * The number of flat cells an object of [type] occupies, or null when it is not statically sized
   * (a VLA or a flexible array member). An array multiplies its constant dimensions through its
   * element's cell count -- matching `FrontendXcfaBuilder.flatArraySize` and
   * `ExpressionVisitor#rowOf`, which lay `int a[3][4]` out as twelve cells `arrays[a][i*4 + j]`.
   */
  /**
   * How many address units an address-taken object of [type] spans under flat addressing: bytes
   * under the bytes model, cells otherwise. A statically unsized one gets the unknown-extent slot.
   */
  private fun referencedUnits(type: CComplexType): Long =
    if (parseContext.memoryModel.byteAddressed()) {
      val units = ((ObjectLayout.sizeBits(type, parseContext.architecture) + 7) / 8).toLong()
      // The slot of an address-taken array holds the array's base, whatever the array's own size.
      if (type is CArray) maxOf(units, CPointer(null, null, parseContext).width() / 8L) else units
    } else
      when (type) {
        is CStruct -> if (type.isUnion) unionCells(type).toLong() else type.unitCount.toLong()
        else -> flatCellCount(type)?.toLong() ?: FlatAddressSpace.UNKNOWN_EXTENT.toLong()
      }

  private fun flatCellCount(type: CComplexType): Int? =
    when (type) {
      is CArray -> {
        val dim = ObjectLayout.constantDimension(type) ?: return null
        val element = type.embeddedType
        // an array element union keeps one cell, as in SubObjects.flatArraySize
        val elem =
          if (element is CStruct && element.isUnion) 1 else flatCellCount(element) ?: return null
        dim * elem
      }
      is CStruct -> if (type.isUnion) unionCells(type) else type.unitCount
      else -> 1
    }

  /** A union spans the cells its initialization writes: one, or its bytes if byte-laid-out. */
  private fun unionCells(type: CStruct) = SubObjects(parseContext).unionCellCount(type)

  /**
   * Sizes the object a taken address points to. An array is aliased with its own first element (`&a
   * == a == &a[0]`), so the pointer the reference machinery hands out has to span the array's
   * cells, not one: allocating a single unit made `arr[i]` for any `i > 0` -- reached through `(int
   * **)&arr` and the like -- a spurious out-of-bounds `valid-deref`. A struct keeps its historical
   * one-cell-per-field size except under flat addressing; a scalar is one cell.
   */
  private fun XcfaBuilder.allocateReferenced(
    parseContext: ParseContext,
    base: Expr<*>,
    embeddedType: CComplexType,
  ): StmtLabel {
    val cells =
      when {
        // In bytes, as the object's own initialization records it; cells would shrink it.
        parseContext.memoryModel.byteAddressed() -> referencedUnits(embeddedType).toInt()
        // flat addressing lays nested members out cell by cell: a field count would cut off the
        // trailing fields
        embeddedType is CStruct && parseContext.memoryModel.flatAddressing() ->
          flatCellCount(embeddedType)
        embeddedType is CStruct ->
          if (embeddedType.isUnion) unionCells(embeddedType) else embeddedType.fields.size
        embeddedType is CArray -> flatCellCount(embeddedType)
        else -> 1
      }
    return if (cells != null)
      allocate(parseContext, base, Fitsall(null, parseContext).getValue("$cells"))
    else allocateUnit(parseContext, base)
  }

  private data class SplitVarPair(val base: VarDecl<Type>, val offset: VarDecl<Type>)

  private enum class SplitChannel {
    BASE,
    OFFSET,
  }

  /**
   * A pointer cast to a same-or-wider integer and back is a `Pos` no-op (the cast visitor's
   * width-preserving path emits no modulo), so a split pointer routed through an integer -- as CIL
   * does, `q = (unsigned long)p; ... (T *)q` -- arrives wrapped in `Pos`. Look through it to find
   * the split variable the base/offset machinery tracks.
   */
  private fun Expr<*>.stripPos(): Expr<*> = if (this is PosExpr<*>) op.stripPos() else this

  /**
   * The flat-model counterpart of [runComplexReferenceElimination]: it never splits. Every `(ref
   * (deref B O))` -- how the frontend spells `&a[i]`, `p + i`, `p++`, and every other computed
   * address -- becomes the single scalar `B + O`, so a pointer stays one value that can be copied,
   * compared, differenced, stored, and loaded with no `_base`/`_offset` bookkeeping. Simple
   * references (`(ref x)`) were already turned into flat-based pointer variables by
   * [runSimpleReferenceElimination]; anything left is a ref-to-deref this collapses.
   */
  private fun runFlatReferenceElimination(builder: XcfaProcedureBuilder): Boolean {
    var changed = false
    builder.getEdges().toList().forEach { edge ->
      val newLabel = edge.label.flattenReferences()
      if (newLabel != edge.label) {
        changed = true
        builder.removeEdge(edge)
        builder.addEdge(edge.withLabel(newLabel))
      }
    }
    return changed
  }

  private fun XcfaLabel.flattenReferences(): XcfaLabel =
    when (this) {
      is SequenceLabel -> SequenceLabel(labels.map { it.flattenReferences() }, metadata)
      is NondetLabel -> NondetLabel(labels.map { it.flattenReferences() }.toSet(), metadata)
      is StmtLabel -> StmtLabel(stmt.flattenReferences(), choiceType, metadata)
      is InvokeLabel -> this.withParams { it.flattenReferences() }
      is StartLabel ->
        StartLabel(name, params.map { it.flattenReferences() }, pidVar, metadata, tempLookup)
      is ReturnLabel -> ReturnLabel(enclosedLabel.flattenReferences())
      is FenceLabel -> withLock(lock.flattenReferences())
      else -> this
    }

  @Suppress("UNCHECKED_CAST")
  private fun Stmt.flattenReferences(): Stmt =
    when (this) {
      is AssignStmt<*> ->
        AssignStmt.of(cast(varDecl, varDecl.type), cast(expr.flattenReferences(), varDecl.type))
      is MemoryAssignStmt<*, *, *> -> {
        val d = (deref as Expr<*>).flattenReferences() as Dereference<*, *, *>
        MemoryAssignStmt.create(d, cast(expr.flattenReferences(), d.type))
      }
      is AssumeStmt -> AssumeStmt.of(cond.flattenReferences())
      else -> this
    }

  @Suppress("UNCHECKED_CAST")
  private fun <T : Type> Expr<T>.flattenReferences(): Expr<T> =
    if (this is Reference<*, *> && this.expr is Dereference<*, *, *>) {
      val innerDeref = this.expr as Dereference<*, *, *>
      val base = innerDeref.array.flattenReferences()
      val off = innerDeref.offset.flattenReferences()
      cast(Add(cast(base, base.type), cast(signedStep(off), base.type)), this.type) as Expr<T>
    } else {
      withOps(ops.map { it.flattenReferences() })
    }

  private fun runComplexReferenceElimination(builder: XcfaProcedureBuilder): Boolean {
    val hasRefToDeref =
      builder.getEdges().any { edge ->
        edge.label.getFlatLabels().flatMap { it.references }.any { it.expr is Dereference<*, *, *> }
      }
    // A *global* split anywhere concerns every procedure that touches it, even one containing no
    // reference of its own: `p = &q[1]` in main splits p into p_base/p_offset and rewrites main's
    // accesses onto them, but a callee doing `return *p` was skipped here and kept dereferencing
    // the original p -- which nothing assigns any more. p is then unconstrained, so the solver may
    // alias it with anything, and a trivially safe program gets a counterexample (all 278
    // `hardness_wrappers_*` false `false(unreach-call)` results, plus everything else that reads a
    // global element pointer from a function).
    if (!hasRefToDeref && globalSplitVars(builder).keys.none { it in builder.usedVars() }) {
      return false
    }

    // A thread parameter is bound to one value, which has no room for a base and an offset.
    builder
      .getEdges()
      .flatMap { it.label.getFlatLabels() }
      .filterIsInstance<StartLabel>()
      .forEach {
        if (it.params.any { param -> param.stripPos() is Reference<*, *> }) {
          throw UnsupportedPointerSplitException(
            "Unsupported pointer arithmetic: mid-object thread argument of ${it.name}"
          )
        }
      }
    var changed = normalizeNestedReferenceAssignments(builder)
    val splitVars = discoverSplitVars(builder)
    if (splitVars.isEmpty()) return changed
    val edges = LinkedHashSet(builder.getEdges())
    for (edge in edges) {
      builder.removeEdge(edge)
      builder.addEdge(edge.withLabel(edge.label.changeComplexReferredVars(splitVars)))
    }
    seedSplitParams(builder, splitVars)
    return true
  }

  /**
   * A pointer parameter that gets split still enters the procedure as the single value the caller
   * bound to it. This pass runs per-procedure, *before* inlining, so it never sees that binding: it
   * splits the parameter `p` into `p_base`/`p_offset` and rewrites the body onto them, but nothing
   * ever gives them a value. Inlining then binds the (now unused) original `p`, leaving `p_base`
   * and `p_offset` unconstrained -- so the solver is free to pick an out-of-range offset and walk
   * off the object, a false `valid-deref` on every `str*`-style callee that increments its
   * argument.
   *
   * Seed the halves at the procedure entry from the still-bound parameter: `p_base = p`, `p_offset
   * = 0`. When inlining later binds a mid-object address to `p`, the next run of this pass splits
   * `p` and through the copy `p_base` too, so the offset reaches every access.
   */
  private fun seedSplitParams(
    builder: XcfaProcedureBuilder,
    splitVars: Map<VarDecl<*>, SplitVarPair>,
  ) {
    val splitParams =
      builder.getParams().filter { it.second != ParamDirection.OUT && it.first in splitVars.keys }
    if (splitParams.isEmpty()) return
    val seeds =
      splitParams.flatMap { (param, _) ->
        val split = splitVars[param]!!
        listOf(
          AssignStmtLabel(split.base, param.ref, split.base.type),
          AssignStmtLabel(
            split.offset,
            CComplexType.getSignedLong(parseContext).nullValue,
            split.offset.type,
          ),
        )
      }
    val initEdges = builder.initLoc.outgoingEdges.toList()
    val newEdges =
      initEdges.map {
        it.withLabel(SequenceLabel(seeds + it.label.getFlatLabels(), it.label.metadata))
      }
    initEdges.forEach(builder::removeEdge)
    newEdges.forEach(builder::addEdge)
  }

  private fun normalizeNestedReferenceAssignments(builder: XcfaProcedureBuilder): Boolean {
    var changed = false
    val edges = LinkedHashSet(builder.getEdges())
    for (edge in edges) {
      val rewritten = edge.label.normalizeNestedReferenceAssignments(builder)
      if (rewritten != edge.label) {
        changed = true
        builder.removeEdge(edge)
        builder.addEdge(edge.withLabel(rewritten))
      }
    }
    return changed
  }

  /** Every variable this procedure reads or writes, including inside dereferences. */
  private fun XcfaProcedureBuilder.usedVars(): Set<VarDecl<*>> =
    getEdges().flatMap { edge -> edge.label.getFlatLabels().flatMap { it.collectVars() } }.toSet()

  /**
   * The globals that get base/offset-split anywhere in the XCFA, with the *same* [SplitVarPair] for
   * every procedure.
   *
   * The split has to be program-wide for a global: a pointer assigned `&q[i]` in one procedure and
   * dereferenced in another must be rewritten onto one pair of halves, or the two procedures end up
   * talking about different variables. Computed once and cached on the parent, exactly like the
   * simple-reference map above, so each procedure's own discovery starts from it rather than
   * inventing a second pair of `_base`/`_offset` decls under the same names.
   */
  private fun globalSplitVars(builder: XcfaProcedureBuilder): MutableMap<VarDecl<*>, SplitVarPair> {
    @Suppress("UNCHECKED_CAST")
    return builder.parent.metaData.computeIfAbsent("complexSplitGlobals") {
      val shared = linkedMapOf<VarDecl<*>, SplitVarPair>()
      val globals = builder.parent.getVars().map { it.wrappedVar }.toSet()
      var changed: Boolean
      do {
        changed = false
        builder.parent.getProcedures().forEach { proc ->
          proc.getEdges().forEach { edge ->
            edge.label.getFlatLabels().forEach { label ->
              if (label is StmtLabel && label.stmt is AssignStmt<*>) {
                val stmt = label.stmt as AssignStmt<*>
                val lhs = stmt.varDecl
                if (lhs !in globals) return@forEach
                val rhs = stmt.expr
                when {
                  rhs is Reference<*, *> && rhs.expr is Dereference<*, *, *> -> {
                    val deref = rhs.expr as Dereference<*, *, *>
                    changed =
                      ensureSplitVar(proc, shared, lhs, deref.array.type, deref.offset.type) ||
                        changed
                  }
                  rhs.stripPos().let { it is RefExpr<*> && it.decl in shared.keys } -> {
                    val src = shared[(rhs.stripPos() as RefExpr<*>).decl]!!
                    changed =
                      ensureSplitVar(proc, shared, lhs, src.base.type, src.offset.type) || changed
                  }
                }
              }
            }
          }
        }
      } while (changed)
      shared
    } as MutableMap<VarDecl<*>, SplitVarPair>
  }

  private fun discoverSplitVars(
    builder: XcfaProcedureBuilder
  ): MutableMap<VarDecl<*>, SplitVarPair> {
    // Start from the program-wide global splits so every procedure agrees on their halves.
    val splitVars = linkedMapOf<VarDecl<*>, SplitVarPair>()
    splitVars.putAll(globalSplitVars(builder))
    var changed: Boolean
    do {
      changed = false
      builder.getEdges().forEach { edge ->
        edge.label.getFlatLabels().forEach { label ->
          if (label is StmtLabel && label.stmt is AssignStmt<*>) {
            val stmt = label.stmt as AssignStmt<*>
            val lhs = stmt.varDecl
            val rhs = stmt.expr
            when {
              rhs is Reference<*, *> && rhs.expr is Dereference<*, *, *> -> {
                val deref = rhs.expr as Dereference<*, *, *>
                changed =
                  ensureSplitVar(builder, splitVars, lhs, deref.array.type, deref.offset.type) ||
                    changed
              }
              rhs.stripPos().let { it is RefExpr<*> && it.decl in splitVars.keys } -> {
                val src = splitVars[(rhs.stripPos() as RefExpr<*>).decl]!!
                changed =
                  ensureSplitVar(builder, splitVars, lhs, src.base.type, src.offset.type) || changed
              }
            }
          }
        }
      }
    } while (changed)
    return splitVars
  }

  private fun ensureSplitVar(
    builder: XcfaProcedureBuilder,
    splitVars: MutableMap<VarDecl<*>, SplitVarPair>,
    original: VarDecl<*>,
    baseType: Type,
    offsetType: Type,
  ): Boolean {
    val existing = splitVars[original]
    if (existing != null) {
      checkState(
        existing.base.type == baseType,
        "Inconsistent base type for split var ${original.name}",
      )
      checkState(
        existing.offset.type == offsetType,
        "Inconsistent offset type for split var ${original.name}",
      )
      return false
    }

    // The caller binds the returned value to the original variable, which the split leaves unused.
    if (builder.getParams().any { it.first == original && it.second != ParamDirection.IN }) {
      throw UnsupportedPointerSplitException(
        "Unsupported pointer arithmetic: mid-object pointer returned by ${builder.name}"
      )
    }
    val baseVar = Var("${original.name}_base", baseType)
    val offsetVar = Var("${original.name}_offset", offsetType)
    val isGlobal = builder.parent.getVars().any { it.wrappedVar == original }
    if (builder.parent.getVars().any { it.wrappedVar == original && it.threadLocal }) {
      throw UnsupportedPointerSplitException(
        "Unsupported pointer arithmetic: mid-object pointer in thread-local ${original.name}"
      )
    }
    if (isGlobal) {
      builder.parent.splitPointers[original] = baseVar to offsetVar
      if (builder.parent.getVars().none { it.wrappedVar == baseVar }) {
        builder.parent.addVar(XcfaGlobalVar(baseVar))
      }
      if (builder.parent.getVars().none { it.wrappedVar == offsetVar }) {
        builder.parent.addVar(XcfaGlobalVar(offsetVar))
      }
    } else {
      if (builder.getVars().none { it == baseVar }) builder.addVar(baseVar)
      if (builder.getVars().none { it == offsetVar }) builder.addVar(offsetVar)
    }
    splitVars[original] = SplitVarPair(baseVar, offsetVar)
    return true
  }

  private fun XcfaLabel.normalizeNestedReferenceAssignments(
    builder: XcfaProcedureBuilder
  ): XcfaLabel =
    when (this) {
      is InvokeLabel -> this
      is NondetLabel ->
        NondetLabel(
          labels.map { it.normalizeNestedReferenceAssignments(builder) }.toSet(),
          metadata,
        )
      is SequenceLabel ->
        SequenceLabel(labels.map { it.normalizeNestedReferenceAssignments(builder) }, metadata)
      is StartLabel -> this
      is StmtLabel -> {
        val stmts = stmt.normalizeNestedReferenceAssignments(builder)
        SequenceLabel(stmts.map { StmtLabel(it, metadata = metadata, choiceType = choiceType) })
          .let { if (it.labels.size == 1) it.labels[0] else it }
      }
      is FenceLabel -> {
        val nestedLockRefs = lock.collectRefToDerefExprs()
        if (nestedLockRefs.isEmpty()) {
          this
        } else {
          val replacements = linkedMapOf<Reference<*, *>, Expr<*>>()
          val preAssigns = mutableListOf<Stmt>()
          nestedLockRefs.forEach { refExpr ->
            val tmp = Var("__theta_ref_tmp_${tmpRefCnt++}", refExpr.type)
            builder.addVar(tmp)
            replacements[refExpr] = tmp.ref
            preAssigns += AssignStmt.of(cast(tmp, tmp.type), cast(refExpr, tmp.type))
          }
          val newFenceLabel = withLock(lock.replaceRefExprs(replacements))
          SequenceLabel(preAssigns.map { StmtLabel(it, metadata = metadata) } + newFenceLabel)
        }
      }
      else -> this
    }

  private fun Stmt.normalizeNestedReferenceAssignments(builder: XcfaProcedureBuilder): List<Stmt> {
    when (this) {
      is AssignStmt<*> -> {
        val rhs = this.expr
        val nestedRefs = rhs.collectRefToDerefExprs().toMutableList()
        if (nestedRefs.isEmpty()) return listOf(this)
        if (rhs is Reference<*, *> && rhs.expr is Dereference<*, *, *>) return listOf(this)

        val replacements = linkedMapOf<Reference<*, *>, Expr<*>>()
        val preAssigns = mutableListOf<Stmt>()
        nestedRefs.forEach { refExpr ->
          val tmp = Var("__theta_ref_tmp_${tmpRefCnt++}", refExpr.type)
          builder.addVar(tmp)
          replacements[refExpr] = tmp.ref
          preAssigns += AssignStmt.of(cast(tmp, tmp.type), cast(refExpr, tmp.type))
        }
        val newRhs = rhs.replaceRefExprs(replacements)
        val newAssign =
          AssignStmt.of(cast(this.varDecl, this.varDecl.type), cast(newRhs, this.varDecl.type))
        return preAssigns + newAssign
      }

      is MemoryAssignStmt<*, *, *> -> {
        val nestedRefs =
          (deref.collectRefToDerefExprs() + expr.collectRefToDerefExprs()).toMutableList()
        if (nestedRefs.isEmpty()) return listOf(this)

        val replacements = linkedMapOf<Reference<*, *>, Expr<*>>()
        val preAssigns = mutableListOf<Stmt>()
        nestedRefs.forEach { refExpr ->
          val tmp = Var("__theta_ref_tmp_${tmpRefCnt++}", refExpr.type)
          builder.addVar(tmp)
          replacements[refExpr] = tmp.ref
          preAssigns += AssignStmt.of(cast(tmp, tmp.type), cast(refExpr, tmp.type))
        }
        val newDeref = deref.replaceRefExprs(replacements)
        val newExpr = expr.replaceRefExprs(replacements)
        return preAssigns + MemoryAssignStmt.create(newDeref as Dereference<*, *, *>, newExpr)
      }

      is AssumeStmt -> {
        val nestedRefs = cond.collectRefToDerefExprs().toMutableList()
        if (nestedRefs.isEmpty()) return listOf(this)

        val replacements = linkedMapOf<Reference<*, *>, Expr<*>>()
        val preAssigns = mutableListOf<Stmt>()
        nestedRefs.forEach { refExpr ->
          val tmp = Var("__theta_ref_tmp_${tmpRefCnt++}", refExpr.type)
          builder.addVar(tmp)
          replacements[refExpr] = tmp.ref
          preAssigns += AssignStmt.of(cast(tmp, tmp.type), cast(refExpr, tmp.type))
        }
        return preAssigns + AssumeStmt.of(cast(cond.replaceRefExprs(replacements), cond.type))
      }

      else -> return listOf(this)
    }
  }

  private fun Expr<*>.collectRefToDerefExprs(): List<Reference<*, *>> {
    val nested = ops.flatMap { it.collectRefToDerefExprs() }
    return if (this is Reference<*, *> && this.expr is Dereference<*, *, *>) listOf(this) + nested
    else nested
  }

  @Suppress("UNCHECKED_CAST")
  private fun <T : Type> Expr<T>.replaceRefExprs(
    replacements: Map<Reference<*, *>, Expr<*>>
  ): Expr<T> {
    val direct = (this as? Reference<*, *>)?.let { replacements[it] }
    if (direct != null) return cast(direct, this.type)
    return this.withOps(this.ops.map { (it as Expr<Type>).replaceRefExprs(replacements) })
      as Expr<T>
  }

  private fun XcfaLabel.changeComplexReferredVars(
    splitVars: Map<VarDecl<*>, SplitVarPair>
  ): XcfaLabel =
    when (this) {
      is InvokeLabel -> this.withParams { it.asCallArgument(name, splitVars) }
      is NondetLabel ->
        NondetLabel(labels.map { it.changeComplexReferredVars(splitVars) }.toSet(), metadata)
      is SequenceLabel ->
        SequenceLabel(labels.map { it.changeComplexReferredVars(splitVars) }, metadata)
      is StartLabel ->
        StartLabel(name, params.map { it.changeComplexReferredVars(splitVars) }, pidVar, metadata)
      is StmtLabel ->
        SequenceLabel(
            stmt.changeComplexReferredVars(splitVars).map {
              StmtLabel(it, metadata = metadata, choiceType = choiceType)
            }
          )
          .let { if (it.labels.size == 1) it.labels[0] else it }
      is FenceLabel -> withLock(lock.changeComplexReferredVars(splitVars))
      else -> this
    }

  private fun Stmt.changeComplexReferredVars(splitVars: Map<VarDecl<*>, SplitVarPair>): List<Stmt> =
    when (this) {
      is AssignStmt<*> -> changeComplexAssign(splitVars)
      is MemoryAssignStmt<*, *, *> -> {
        // A split variable in the stored *value* is a pointer being written to memory, whose base
        // and offset go to two separate memory channels. A split variable in the *address* is only
        // the pointer we write through: `deref.changeComplexReferredVars` (below) already folds it
        // to `deref(base, offset)`, so it must not be channel-split -- otherwise `*p = 5` would
        // write to both `p_base[0]` and `deref(p_offset, 0)` (i.e. to whatever object id the offset
        // happens to equal) instead of the single cell `deref(p_base, p_offset)`.
        val hasSplitRefs = expr.containsSplitRefs(splitVars)

        if (hasSplitRefs) {
          // A pointer value occupies exactly one memory cell, so it has to be stored as one value
          // -- and a `(base, offset)` pair is two. There is no second channel to put the offset
          // in: `multi` has one memory array and one `__theta_ptr_size`.
          //
          // This used to emit two `MemoryAssignStmt`s, one per channel, on the claim that they were
          // separate channels. They are not. When the address is an ordinary cell -- the common
          // `struct { T *p; }` field -- both dereferences are *identical*, so the second store
          // clobbers the first and the cell ends up holding the bare offset with the base lost:
          // `ptr_size[1] == 0` and the next read through it is reported as an invalid dereference.
          // Eight lines were enough (`struct C { int *p; } c; c.p = &a[1]; return *c.p;`), and
          // `memsafety-ext3/test27-1` has the shape twice. When the address *is* split it is worse:
          // the second store goes to whatever object id the offset happens to equal.
          //
          // Refusing hands the program to `--memory-model flat`, where a mid-object pointer is a
          // single scalar address and needs no channels at all -- which is precisely the shape that
          // cannot be expressed here. The CLI rebuilds on this exception (see ExecuteConfig).
          throw UnsupportedPointerSplitException(
            "Unsupported pointer arithmetic: storing a mid-object pointer into memory"
          )
        } else {
          listOf(
            MemoryAssignStmt.create(
              deref.changeComplexReferredVars(splitVars) as Dereference<*, *, *>,
              expr.changeComplexReferredVars(splitVars),
            )
          )
        }
      }
      is AssumeStmt -> listOf(AssumeStmt.of(cond.changeComplexReferredVars(splitVars)))
      is SequenceStmt ->
        listOf(SequenceStmt.of(stmts.flatMap { it.changeComplexReferredVars(splitVars) }))
      is SkipStmt -> listOf(this)
      is HavocStmt<*> -> {
        // A havoc has no expression to rewrite. If the havoced variable itself was split, both
        // halves
        // become non-deterministic; otherwise it passes through untouched.
        val split = splitVars[varDecl]
        if (split != null) listOf(HavocStmt.of(split.base), HavocStmt.of(split.offset))
        else listOf(this)
      }
      else -> TODO("Not yet implemented ($this)")
    }

  private fun Expr<*>.containsSplitRefs(splitVars: Map<VarDecl<*>, SplitVarPair>): Boolean =
    when {
      this is RefExpr<*> -> this.decl in splitVars.keys
      // A dereference reads a value *through* a pointer. A split var in its address is the pointer
      // we
      // read through -- the deref rewriting folds it to `deref(base, offset)` -- not a pointer
      // *value*
      // being stored, and the value it reads is a single memory cell (a scalar, for `*to = *from`;
      // a
      // single base id for a pointer in memory), never a split var. Recursing into it counted the
      // address as if it were a stored pointer, so `*to = *from` (a char copy through two split
      // pointers) was wrongly channel-split into `arrays[to_offset][…] := arrays[from_offset][…]`,
      // whose bounds check then read `ptr_size[offset]` -- unallocated -- and false-alarmed.
      this is Dereference<*, *, *> -> false
      else -> this.ops.any { (it as Expr<Type>).containsSplitRefs(splitVars) }
    }

  @Suppress("UNCHECKED_CAST")
  private fun <T : Type> Expr<T>.replaceSplitRefs(
    splitVars: Map<VarDecl<*>, SplitVarPair>,
    channel: SplitChannel,
  ): Expr<T> {
    if (this is RefExpr<*> && this.decl in splitVars.keys) {
      val split = splitVars[this.decl]!!
      val replacement = if (channel == SplitChannel.BASE) split.base.ref else split.offset.ref
      return cast(replacement, this.type)
    }

    val ret = this.withOps(this.ops.map { (it as Expr<Type>).replaceSplitRefs(splitVars, channel) })
    return ret as Expr<T>
  }

  @Suppress("UNCHECKED_CAST")
  private fun AssignStmt<*>.changeComplexAssign(
    splitVars: Map<VarDecl<*>, SplitVarPair>
  ): List<Stmt> {
    val lhs = varDecl
    val rhs = expr
    if (rhs is Reference<*, *> && rhs.expr is Dereference<*, *, *>) {
      val split = splitVars[lhs] ?: error("Split vars not found for ${lhs.name}")
      val deref = rhs.expr as Dereference<*, *, *>
      val array = deref.array
      val offsetExpr = deref.offset.changeComplexReferredVars(splitVars)
      if (array is RefExpr<*> && array.decl in splitVars.keys) {
        // Chained pointer arithmetic: the base is itself a split pointer, as in `p = q + i` after
        // `q = r + j`. Compose rather than re-address -- `p_base = q_base`, `p_offset = q_offset +
        // i` -- so the offset accumulates instead of the bare split `q` being used as an address.
        val src = splitVars[array.decl]!!
        return listOf(
          AssignStmt.of(cast(split.base, split.base.type), cast(src.base.ref, split.base.type)),
          AssignStmt.of(
            cast(split.offset, split.offset.type),
            cast(
              Add(
                cast(src.offset.ref, split.offset.type),
                cast(signedStep(offsetExpr), split.offset.type),
              ),
              split.offset.type,
            ),
          ),
        )
      }
      val baseExpr = array.changeComplexReferredVars(splitVars)
      return listOf(
        AssignStmt.of(cast(split.base, split.base.type), cast(baseExpr, split.base.type)),
        AssignStmt.of(cast(split.offset, split.offset.type), cast(offsetExpr, split.offset.type)),
      )
    }
    val strippedRhs = rhs.stripPos()
    if (strippedRhs is RefExpr<*> && strippedRhs.decl in splitVars.keys) {
      // A plain copy, or the same pointer routed through a width-preserving integer cast (which the
      // cast visitor leaves as a `Pos` no-op): the base and the offset travel together.
      val src = splitVars[strippedRhs.decl]!!
      val dst = splitVars[lhs] ?: error("Split vars not found for ${lhs.name}")
      return listOf(
        AssignStmt.of(cast(dst.base, dst.base.type), cast(src.base.ref, dst.base.type)),
        AssignStmt.of(cast(dst.offset, dst.offset.type), cast(src.offset.ref, dst.offset.type)),
      )
    }
    if (lhs in splitVars.keys) {
      // Only a *flat* pointer value: a plain (never-split) variable, a constant such as `NULL`
      // (LP64's `(void *)0` is a sign-extended int zero), either converted to a pointer type
      // ([isPointerCast]), or a load: storing a mid-object pointer is refused, so memory holds no
      // offset, and an unsplit loaded pointer is a base at offset 0 too.
      val flatPointerValue =
        !rhs.containsSplitRefs(splitVars) &&
          (strippedRhs is RefExpr<*> ||
            strippedRhs is LitExpr<*> ||
            strippedRhs is Dereference<*, *, *> ||
            strippedRhs.isPointerCast() ||
            ExprUtils.simplify(strippedRhs) is LitExpr<*>)
      if (flatPointerValue) {
        // `p = s` where `p` became split (through later arithmetic) but `s` never did: a plain
        // pointer value is a base id at offset 0. Seed the halves accordingly -- `p_base = s`,
        // `p_offset = 0` -- so the later `p++`/`p - s` operate on a well-defined origin. This is
        // the
        // same shape `seedSplitParams` gives a pointer parameter, applied to a local copy. A null
        // pointer (`p = 0`) lands here too and is correctly (base 0, offset 0).
        val dst = splitVars[lhs]!!
        val baseExpr = rhs.changeComplexReferredVars(splitVars)
        return listOf(
          AssignStmt.of(cast(dst.base, dst.base.type), cast(baseExpr, dst.base.type)),
          AssignStmt.of(
            cast(dst.offset, dst.offset.type),
            cast(getDefaultValue(dst.offset.type), dst.offset.type),
          ),
        )
      }
      throw UnsupportedPointerSplitException(
        "Unsupported pointer arithmetic: assignment to split pointer variable ${lhs.name}"
      )
    }
    val rewrittenRhs = rhs.changeComplexReferredVars(splitVars)
    return listOf(AssignStmt.of(cast(lhs, lhs.type), cast(rewrittenRhs, lhs.type)))
  }

  /**
   * `x mod 2^w` for a plain variable or literal `x`, with `w` the pointer width: integer arithmetic
   * spells a conversion to a pointer type (an array passed as `(int *)a`) this way. Its value is
   * still a flat pointer, which is what an inlined parameter binding assigns.
   */
  private fun Expr<*>.isPointerCast(): Boolean {
    if (this !is IntModExpr) return false
    val value = leftOp.stripPos()
    val modulus = (rightOp as? IntLitExpr)?.value ?: return false
    return (value is RefExpr<*> || value is LitExpr<*>) &&
      modulus == BigInteger.TWO.pow(CComplexType.getUnsignedLong(parseContext).width())
  }

  /**
   * Re-signs a pointer step that was encoded as a large *unsigned* literal.
   *
   * Offsets are counted in the pointer-sized unsigned type, so `p--` reaches the pass as `&*(p +
   * 4294967295)` under ILP32. Under **bitvector** arithmetic that is exactly `p - 1`, because the
   * addition wraps by construction. Under **integer** arithmetic the operands are unbounded, so
   * nothing wraps and the address ends up 2^32 too large: `MemsafetyPass` then recovers a nonsense
   * object from it and reports a false invalid dereference on the very next read. Every backwards
   * walk over a buffer was a false `valid-deref` alarm
   * (`array-memsafety/openbsd_cmemrchr-alloca-2`, and the `cmemrchr` idiom generally), while the
   * sibling `n--` in the same loop stayed correct -- the frontend had wrapped *that* one.
   *
   * Re-signing the literal rather than wrapping the sum in a modulo is deliberate. Both are
   * correct; the modulo costs a `Mod` on **every** pointer step, which is enough to turn a
   * three-second forward-scan proof into a timeout. `p + (-1)` stays linear and the solver keeps
   * its cheap arithmetic.
   *
   * Only literals are re-signed. A symbolic offset is left alone: its value is an index, which is
   * non-negative in every shape this reconstructs, and guessing otherwise would cost the modulo
   * again for no gain.
   */
  private fun signedStep(offset: Expr<*>): Expr<*> {
    if (offset.type !is IntType) return offset // bitvector: the addition already wraps
    // Through the simplifier: the step arrives wrapped in the frontend's casts (a `Pos`, or the
    // modulo of a fold), not as a bare literal.
    val literal = ExprUtils.simplify(offset) as? IntLitExpr ?: return offset
    val width = CComplexType.getUnsignedLong(parseContext).width()
    val modulus = BigInteger.TWO.pow(width)
    val half = BigInteger.TWO.pow(width - 1)
    return if (literal.value >= half) IntExprs.Int(literal.value.subtract(modulus)) else offset
  }

  private fun Expr<*>.splitPairOf(splitVars: Map<VarDecl<*>, SplitVarPair>): SplitVarPair? {
    val resolved = stripPos()
    return if (resolved is RefExpr<*> && resolved.decl in splitVars.keys) splitVars[resolved.decl]
    else null
  }

  /**
   * The base-id channel of an operand in a pointer comparison. A split pointer contributes its own
   * `base`; anything else -- a null literal, or a plain pointer/array variable that was never split
   * -- denotes a base id at offset 0, so it contributes its (rewritten) value.
   */
  private fun Expr<*>.pointerBaseChannel(
    splitVars: Map<VarDecl<*>, SplitVarPair>,
    baseType: Type,
  ): Expr<*> {
    pointerSum(splitVars)?.let { (pointer, _) ->
      return pointer.pointerBaseChannel(splitVars, baseType)
    }
    val split = splitPairOf(splitVars)
    return if (split != null) cast(split.base.ref, baseType)
    else cast(this.changeComplexReferredVars(splitVars), baseType)
  }

  /**
   * The offset channel of an operand in a pointer comparison or difference. A split pointer
   * contributes its `offset`; a plain pointer value is at offset 0.
   */
  private fun Expr<*>.pointerOffsetChannel(
    splitVars: Map<VarDecl<*>, SplitVarPair>,
    offsetType: Type,
  ): Expr<*> {
    pointerSum(splitVars)?.let { (pointer, steps) ->
      val summands =
        listOf(pointer.pointerOffsetChannel(splitVars, offsetType)) +
          steps.map { cast(it.changeComplexReferredVars(splitVars), offsetType) }
      return Add(summands)
    }
    val split = splitPairOf(splitVars)
    return if (split != null) cast(split.offset.ref, offsetType) else getDefaultValue(offsetType)
  }

  /**
   * An inline pointer step `p + k` (the frontend's pointer arithmetic: one pointer operand, the
   * rest integer terms already scaled to cells), as the pointer and its steps. Its value is not
   * `p`'s value plus `k` here but `p` moved `k` cells within its object, so a comparison against a
   * split pointer (`&a[2] == a + 2`) has to take its base from `p` and add `k` to the offset.
   */
  private fun Expr<*>.pointerSum(
    splitVars: Map<VarDecl<*>, SplitVarPair>
  ): Pair<Expr<*>, List<Expr<*>>>? {
    val sum = stripPos() as? AddExpr<*> ?: return null
    val subtracted = sum.ops.mapNotNull { (it.stripPos() as? NegExpr<*>)?.op }
    if (subtracted.any { it.isPointerOperand(splitVars) || it.pointerSum(splitVars) != null }) {
      return null // a pointer difference, not a pointer
    }
    val pointers =
      sum.ops.filter { it.isPointerOperand(splitVars) || it.pointerSum(splitVars) != null }
    if (pointers.size != 1) return null
    return pointers[0] to sum.ops.filter { it !== pointers[0] }
  }

  /**
   * Uses of a split pointer that stay *scalar* -- a comparison or a pointer difference -- rather
   * than dereferencing or re-addressing it. The split model keeps a pointer as `(base, offset)`,
   * so:
   * - `p == q` is `base_p == base_q && off_p == off_q` (well-defined across objects: two pointers
   *   into different objects compare unequal), and `!=` is its negation;
   * - `p < q` (and `<=`, `>`, `>=`) is defined by C only within one object, so it is `off_p <
   *   off_q` -- a different-object comparison is undefined and any answer is sound;
   * - `p - q` is `off_p - off_q`, in cells; the frontend divides it by the element's cells. The
   *   frontend spells a difference as an `Add` whose split bases cancel (`Add(p, Neg(q))`, or
   *   `Add(p, Neg(1), Neg(s1))` for `p - 1 - s1`); a net non-zero base means a mid-object pointer
   *   *value* is escaping into a scalar context, which the split model cannot carry, so that falls
   *   through to the bare-use error.
   *
   * Returns the decomposed expression, or `null` when the shape is not one of these (so the caller
   * proceeds with its ordinary rewriting, including the loud refusal of an unsupported bare use).
   */
  @Suppress("UNCHECKED_CAST")
  private fun <T : Type> Expr<T>.decomposeScalarPointerOp(
    splitVars: Map<VarDecl<*>, SplitVarPair>
  ): Expr<T>? {
    if (
      this is EqExpr<*> ||
        this is NeqExpr<*> ||
        this is LtExpr<*> ||
        this is LeqExpr<*> ||
        this is GtExpr<*> ||
        this is GeqExpr<*>
    ) {
      val left = ops[0]
      val right = ops[1]
      fun splitPairIn(e: Expr<*>): SplitVarPair? =
        e.splitPairOf(splitVars) ?: e.pointerSum(splitVars)?.let { splitPairIn(it.first) }
      val ref = splitPairIn(left) ?: splitPairIn(right) ?: return null
      val baseType = ref.base.type
      val offsetType = ref.offset.type
      val baseL = left.pointerBaseChannel(splitVars, baseType)
      val baseR = right.pointerBaseChannel(splitVars, baseType)
      val offL = left.pointerOffsetChannel(splitVars, offsetType)
      val offR = right.pointerOffsetChannel(splitVars, offsetType)
      // Ordering compares offsets only when BOTH sides are pointers -- that is the one case C
      // defines, and within an object the bases are equal. Against a plain integer it is not a
      // pointer-vs-pointer comparison at all but a constraint on the pointer *value*, most often
      // the
      // range assume the frontend emits for a declaration (`0 <= us <= 4294967295`). Decomposing
      // that onto the offset read the integer bound as "a pointer at offset 0" and collapsed the
      // assume to `us_offset in [0,0]`, pinning the offset instead of stating a tautology. Such a
      // constraint belongs on the base, the pointer's principal component.
      fun isPointer(e: Expr<*>) = e.isPointerOperand(splitVars) || e.pointerSum(splitVars) != null
      val bothPointers = isPointer(left) && isPointer(right)
      val ordL = if (bothPointers) offL else baseL
      val ordR = if (bothPointers) offR else baseR
      val decomposed: Expr<BoolType> =
        when (this) {
          is EqExpr<*> -> And(Eq(baseL, baseR), Eq(offL, offR))
          is NeqExpr<*> -> Or(Neq(baseL, baseR), Neq(offL, offR))
          is LtExpr<*> -> Lt(ordL, ordR)
          is LeqExpr<*> -> Leq(ordL, ordR)
          is GtExpr<*> -> Gt(ordL, ordR)
          else -> Geq(ordL, ordR)
        }
      return cast(decomposed, this.type)
    }
    if (this is AddExpr<*>) {
      val signed =
        ops.map { op -> op.stripPos().let { if (it is NegExpr<*>) it.op to true else op to false } }
      // Only a *split* pointer forces a decomposition here; without one the ordinary rewriting is
      // fine (and a difference of two never-split pointers is not something this pass created).
      val split = signed.firstOrNull { it.first.splitPairOf(splitVars) != null } ?: return null
      // A difference is an Add whose pointer operands cancel: the bases drop out and only the
      // element offsets remain. A net non-zero base means a mid-object pointer *value* is escaping
      // into a scalar context, which the split model cannot carry -- fall through to the bare-use
      // error rather than silently dropping the base.
      val pointerTerms = signed.filter { it.first.isPointerOperand(splitVars) }
      if (pointerTerms.count { !it.second } != pointerTerms.count { it.second }) return null
      val offsetType = split.first.splitPairOf(splitVars)!!.offset.type
      val summands =
        signed.map { (term, negative) ->
          // A split pointer contributes its offset; a plain pointer sits at offset 0; a plain
          // integer term (`- 1`) contributes its own value.
          val channel =
            when {
              term.splitPairOf(splitVars) != null ->
                cast(term.splitPairOf(splitVars)!!.offset.ref, offsetType)
              term.isPointerOperand(splitVars) -> getDefaultValue(offsetType)
              else -> cast(term.changeComplexReferredVars(splitVars), offsetType)
            }
          if (negative) Neg(channel) else channel
        }
      return cast(Add(summands), this.type) as Expr<T>
    }
    return null
  }

  /**
   * Whether an operand denotes a pointer value: a split pointer, or a plain variable declared with
   * a pointer/array C type. Used to decide which operands of an `Add` are the bases that must
   * cancel for it to be a scalar pointer difference.
   */
  private fun Expr<*>.isPointerOperand(splitVars: Map<VarDecl<*>, SplitVarPair>): Boolean {
    if (splitPairOf(splitVars) != null) return true
    val resolved = stripPos()
    if (resolved is RefExpr<*>) {
      val cType = CComplexType.getType((resolved.decl as VarDecl<*>).ref, parseContext)
      return cType is CPointer || cType is CArray
    }
    return false
  }

  /**
   * Rewrites this expression for the split variables, carrying its C type onto the rebuilt node.
   *
   * `FrontendMetadata` is keyed by object *identity*, so a rebuilt expression -- even a
   * structurally identical one -- arrives with no `cType` at all. That matters far beyond this
   * pass: once a procedure has any split variable, [runComplexReferenceElimination] rewrites
   * **every** edge in it, so every arithmetic node in the procedure lost its type, and
   * [OverflowDetectionPass], which only instruments nodes whose `cType` is a signed integer, then
   * silently emitted **no checks at all** -- `no-overflow` became vacuously true for the whole
   * procedure, with no warning. A single `int *pa = &p->a;` was enough (ldv-regression/test22-2,
   * add_last-alloca-1, the stroeder pair: four missed bugs). The *simple* reference-elimination
   * path in this same file has always propagated the metadata; the complex one never did.
   */
  private fun <T : Type> Expr<T>.changeComplexReferredVars(
    splitVars: Map<VarDecl<*>, SplitVarPair>
  ): Expr<T> {
    val rewritten = rewriteComplexReferredVars(splitVars)
    if (rewritten !== this && parseContext.metadata.getMetadataValue(this, "cType").isPresent) {
      parseContext.metadata.create(rewritten, "cType", CComplexType.getType(this, parseContext))
    }
    return rewritten
  }

  /**
   * A split pointer passed to a procedure of this program is spelled like any computed address,
   * `ref(deref(base, offset))`: inlining turns it into an assignment the next run of this pass
   * splits, so the offset survives the call. Other callees take one value, and are refused below.
   */
  @Suppress("UNCHECKED_CAST")
  private fun Expr<*>.asCallArgument(
    callee: String,
    splitVars: Map<VarDecl<*>, SplitVarPair>,
  ): Expr<*> {
    val split = splitPairOf(splitVars)
    if (split == null || currentBuilder.parent.getProcedures().none { it.name == callee }) {
      return changeComplexReferredVars(splitVars)
    }
    val cell =
      Dereference(split.base.ref as Expr<Type>, split.offset.ref as Expr<Type>, split.base.type)
    return Reference(cell, type).also {
      parseContext.metadata.create(it, "cType", CComplexType.getType(this, parseContext))
    }
  }

  @Suppress("UNCHECKED_CAST")
  private fun <T : Type> Expr<T>.rewriteComplexReferredVars(
    splitVars: Map<VarDecl<*>, SplitVarPair>
  ): Expr<T> {
    decomposeScalarPointerOp(splitVars)?.let {
      return it
    }
    if (this is RefExpr<*> && this.decl in splitVars.keys) {
      throw UnsupportedPointerSplitException(
        "Unsupported pointer arithmetic: bare use of split variable ${this.decl.name}"
      )
    }
    if (this is Dereference<*, *, *>) {
      // The address may have come back through a width-preserving integer cast (`*(T *)q` after
      // `q = (unsigned long)p`), which the cast visitor leaves as a `Pos` no-op.
      val arr = this.array.stripPos()
      val rewrittenOffset = this.offset.changeComplexReferredVars(splitVars)
      if (arr is Reference<*, *> && arr.expr is Dereference<*, *, *>) {
        val innerDeref = arr.expr as Dereference<*, *, *>
        val rewrittenBase = innerDeref.array.changeComplexReferredVars(splitVars)
        val rewrittenInnerOffset = innerDeref.offset.changeComplexReferredVars(splitVars)
        val newOffset =
          Add(
            cast(rewrittenInnerOffset, innerDeref.offset.type),
            cast(rewrittenOffset, innerDeref.offset.type),
          )
        return Dereference(
          cast(rewrittenBase, innerDeref.array.type),
          cast(newOffset, innerDeref.offset.type),
          this.type,
        )
          as Expr<T>
      }
      if (arr is RefExpr<*> && arr.decl in splitVars.keys) {
        val split = splitVars[arr.decl]!!
        val newOffset =
          Add(cast(split.offset.ref, split.offset.type), cast(rewrittenOffset, split.offset.type))
        return Dereference(
          cast(split.base.ref, split.base.type),
          cast(newOffset, split.offset.type),
          this.type,
        )
          as Expr<T>
      }
      val rewrittenArray = arr.changeComplexReferredVars(splitVars)
      return this.withOps(listOf(rewrittenArray, rewrittenOffset)) as Expr<T>
    }
    val ret = this.withOps(this.ops.map { (it as Expr<Type>).changeComplexReferredVars(splitVars) })
    return ret as Expr<T>
  }

  @JvmOverloads
  fun XcfaLabel.changeReferredVars(
    varLut: Map<VarDecl<*>, Pair<VarDecl<Type>, SequenceLabel>>,
    parseContext: ParseContext,
  ): XcfaLabel =
    if (varLut.isNotEmpty())
      when (this) {
        is InvokeLabel ->
          this.withParams { it.changeReferredVars(varLut, parseContext) }
            .copy(tempLookup = emptyMap())

        is NondetLabel ->
          NondetLabel(
            labels.map { it.changeReferredVars(varLut, parseContext) }.toSet(),
            metadata = metadata,
          )

        is SequenceLabel ->
          SequenceLabel(
            labels.map { it.changeReferredVars(varLut, parseContext) },
            metadata = metadata,
          )

        is StartLabel ->
          StartLabel(
            name,
            params.map { it.changeReferredVars(varLut, parseContext) },
            pidVar,
            metadata = metadata,
          )

        is StmtLabel ->
          SequenceLabel(
              stmt.changeReferredVars(varLut, parseContext).map {
                StmtLabel(it, metadata = metadata, choiceType = this.choiceType)
              }
            )
            .let { if (it.labels.size == 1) it.labels[0] else it }

        is FenceLabel -> withLock(lock.changeReferredVars(varLut, parseContext))

        else -> this
      }
    else this

  @JvmOverloads
  fun Stmt.changeReferredVars(
    varLut: Map<VarDecl<*>, Pair<VarDecl<Type>, XcfaLabel>>,
    parseContext: ParseContext,
  ): List<Stmt> {
    val stmts =
      when (this) {
        is AssignStmt<*> ->
          if (this.varDecl in varLut.keys) {
            val newVar = varLut[this.varDecl]!!.first
            val deref =
              Dereference(
                cast(newVar.ref, newVar.type),
                cast(CComplexType.getSignedLong(parseContext).nullValue, newVar.type),
                this.expr.type,
              )
            listOf(
              MemoryAssignStmt.create(deref, this.expr.changeReferredVars(varLut, parseContext))
            )
          } else {
            listOf(
              AssignStmt.of(
                cast(this.varDecl, this.varDecl.type),
                cast(this.expr.changeReferredVars(varLut, parseContext), this.varDecl.type),
              )
            )
          }

        is MemoryAssignStmt<*, *, *> ->
          listOf(
            MemoryAssignStmt.create(
              deref.changeReferredVars(varLut, parseContext) as Dereference<*, *, *>,
              expr.changeReferredVars(varLut, parseContext),
            )
          )

        is AssumeStmt -> listOf(AssumeStmt.of(cond.changeReferredVars(varLut, parseContext)))
        is SequenceStmt ->
          listOf(
            SequenceStmt.of(this.stmts.flatMap { it.changeReferredVars(varLut, parseContext) })
          )

        is SkipStmt -> listOf(this)
        is HavocStmt<*> -> listOf(this) // no expression to rewrite; the havoced var is not referred
        else -> TODO("Not yet implemented ($this)")
      }
    val metadataValue = parseContext?.metadata?.getMetadataValue(this, "sourceStatement")
    if (metadataValue?.isPresent == true) {
      for (stmt in stmts) {
        parseContext.metadata.create(stmt, "sourceStatement", metadataValue.get())
      }
    }
    return stmts
  }

  @JvmOverloads
  fun <T : Type> Expr<T>.changeReferredVars(
    varLut: Map<VarDecl<*>, Pair<VarDecl<Type>, XcfaLabel>>,
    parseContext: ParseContext? = null,
  ): Expr<T> =
    if (this is RefExpr<T>) {
      (decl as VarDecl<T>).changeReferredVars(varLut)
    } else if (this is Reference<*, *>) {
      when (val target = this.expr) {
        is RefExpr<*> ->
          (varLut[target.decl]?.first?.ref as? Expr<T>)
            ?: run {
              val ret = this.withOps(this.ops.map { it.changeReferredVars(varLut, parseContext) })
              if (parseContext?.metadata?.getMetadataValue(this, "cType")?.isPresent == true) {
                parseContext.metadata.create(ret, "cType", CComplexType.getType(this, parseContext))
              }
              ret
            }

        else -> {
          val ret = this.withOps(this.ops.map { it.changeReferredVars(varLut, parseContext) })
          if (parseContext?.metadata?.getMetadataValue(this, "cType")?.isPresent == true) {
            parseContext.metadata.create(ret, "cType", CComplexType.getType(this, parseContext))
          }
          ret
        }
      }
    } else {
      val ret = this.withOps(this.ops.map { it.changeReferredVars(varLut, parseContext) })
      if (parseContext?.metadata?.getMetadataValue(this, "cType")?.isPresent == true) {
        parseContext.metadata?.create(ret, "cType", CComplexType.getType(this, parseContext))
      }
      ret
    }

  private fun <T : Type> VarDecl<T>.changeReferredVars(
    varLut: Map<VarDecl<*>, Pair<VarDecl<Type>, XcfaLabel>>
  ): Expr<T> =
    varLut[this]?.first?.let {
      val cType = CComplexType.getType(this.ref, parseContext)
      if (cType is CStruct || cType is CArray) {
        // Struct/array variables already denote their own base id (a struct variable's value IS
        // its base, see FrontendXcfaBuilder's ptrCnt init and
        // ExpressionVisitor#visitPostfixExpressionMemberAccess). A bare use of such a variable must
        // therefore resolve exactly like `&v` does above -- the referred-var pointer's raw value,
        // with no extra indirection -- so that `m.field` (Deref(m, i)) and `a->field` (a = &m,
        // Deref(a, i)) address the same cell.
        cast(it.ref, this.type)
      } else {
        Dereference(
          cast(it.ref, it.type),
          // The offset is an offset into the pointed-to object, so it is pointer-wide -- like at
          // every other pointer site here. `int` only happens to work under ILP32, where a pointer
          // is 32 bits too; under LP64 it is 32 bits against a 64-bit pointer, and since `cast` is
          // a checked cast rather than a conversion, every pointer dereference then fails.
          cast(CComplexType.getSignedLong(parseContext).nullValue, it.type),
          this.type,
        )
          as Expr<T>
      }
    } ?: this.ref
}
