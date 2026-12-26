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
@file:Suppress("DuplicatedCode")

package hu.bme.mit.theta.c2xcfa

import com.google.common.base.Preconditions
import com.google.common.base.Preconditions.checkState
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.stmt.AssumeStmt
import hu.bme.mit.theta.core.stmt.HavocStmt
import hu.bme.mit.theta.core.stmt.MemoryAssignStmt
import hu.bme.mit.theta.core.stmt.SkipStmt
import hu.bme.mit.theta.core.stmt.Stmts
import hu.bme.mit.theta.core.stmt.Stmts.Assume
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.abstracttype.*
import hu.bme.mit.theta.core.type.abstracttype.PosExpr
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.Exprs.Dereference
import hu.bme.mit.theta.core.type.anytype.Exprs.Reference
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayLitExpr
import hu.bme.mit.theta.core.type.arraytype.ArrayType
import hu.bme.mit.theta.core.type.booltype.BoolExprs
import hu.bme.mit.theta.core.type.booltype.BoolExprs.*
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.bvtype.BvConcatExpr
import hu.bme.mit.theta.core.type.bvtype.BvExprs
import hu.bme.mit.theta.core.type.bvtype.BvExtractExpr
import hu.bme.mit.theta.core.type.bvtype.BvLitExpr
import hu.bme.mit.theta.core.type.bvtype.BvSExtExpr
import hu.bme.mit.theta.core.type.bvtype.BvType
import hu.bme.mit.theta.core.type.bvtype.BvZExtExpr
import hu.bme.mit.theta.core.type.fptype.FpExprs
import hu.bme.mit.theta.core.type.fptype.FpLitExpr
import hu.bme.mit.theta.core.type.fptype.FpToIeeeBvExpr
import hu.bme.mit.theta.core.type.fptype.FpType
import hu.bme.mit.theta.core.type.inttype.IntExprs
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.core.utils.BvUtils
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.core.utils.TypeUtils.cast
import hu.bme.mit.theta.frontend.FlatAddressSpace
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.UnsupportedFrontendElementException
import hu.bme.mit.theta.frontend.transformation.grammar.expression.UnsupportedInitializer
import hu.bme.mit.theta.frontend.transformation.model.declaration.CDeclaration
import hu.bme.mit.theta.frontend.transformation.model.declaration.FunctionIds
import hu.bme.mit.theta.frontend.transformation.model.statements.*
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CVoid
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.BitfieldSlice
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.ByteInitializer
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.ByteUnionSlice
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CArray
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CPointer
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.CStruct
import hu.bme.mit.theta.frontend.transformation.model.types.complex.compound.ObjectLayout
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.Fitsall
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.cchar.CUnsignedChar
import hu.bme.mit.theta.frontend.transformation.model.types.complex.integer.cshort.CUnsignedShort
import hu.bme.mit.theta.frontend.transformation.model.types.complex.real.CReal
import hu.bme.mit.theta.frontend.transformation.model.types.simple.CSimpleTypeFactory
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.CPasses
import hu.bme.mit.theta.xcfa.passes.loopHeads
import hu.bme.mit.theta.xcfa.passes.memory.FlatMemoryPass
import hu.bme.mit.theta.xcfa.passes.memory.UnsupportedPointerSplitException
import hu.bme.mit.theta.xcfa.utils.ALLOCATION_STATIC_BASE_LIMIT
import hu.bme.mit.theta.xcfa.utils.AssignStmtLabel
import hu.bme.mit.theta.xcfa.utils.HavocStmtLabel
import hu.bme.mit.theta.xcfa.utils.SubObjects
import hu.bme.mit.theta.xcfa.utils.asConstantBigInteger
import hu.bme.mit.theta.xcfa.utils.dereferences
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.strongLiveVars
import java.math.BigInteger
import java.util.IdentityHashMap

class FrontendXcfaBuilder(
  val parseContext: ParseContext,
  val property: XcfaProperty,
  val uniqueWarningLogger: Logger,
) : CStatementVisitorBase<FrontendXcfaBuilder.ParamPack, XcfaLocation>() {

  private val locationLut: MutableMap<String, XcfaLocation> = LinkedHashMap()
  // Counts up, uses 3k+1 -- compile-time bases, for single-instance globals. Read through [ptrCnt],
  // which hands out the current value and advances; read directly only to report the high-water
  // mark to the allocation counter (see [ALLOCATION_STATIC_BASE_LIMIT]).
  private var staticBaseCursor = 1
  private val ptrCnt: Int
    get() = staticBaseCursor.also { staticBaseCursor += 3 }

  // The compile-time base each global object's expression was given, keyed by identity.
  private val staticObjectBases = IdentityHashMap<Expr<*>, Int>()
  private val staticObjects = HashMap<Int, StaticObject>()

  /** Which cells of a global object its initialization writes. */
  private enum class InitMode {
    ALL,
    ACCESSED,
    NONE,
  }

  private class StaticObject(val type: CComplexType, val mode: InitMode)

  private var structArgCnt =
    0 // names the per-call temporaries a by-value struct argument copies into

  private var fpBitsCnt = 0 // names the bits of float union member writes

  /**
   * If a compound statement has pre-statements, the metadata has to appear before the pre-list, but
   * evaluation of statement has to happen afterwards. i.e., statement metadata should be added only
   * once, before pre-statements and should not be re-added later when evaluated, so we collect it
   * here and filter its metadata out in/after pre-statements
   */
  val alreadyHandledStatements: MutableSet<CStatement> = LinkedHashSet()

  private fun getLoc(
    builder: XcfaProcedureBuilder,
    name: String?,
    metadata: MetaData,
  ): XcfaLocation {
    if (name == null) return getAnonymousLoc(builder, metadata = metadata)
    locationLut.putIfAbsent(name, XcfaLocation(name, metadata = metadata))
    val location = locationLut[name]
    builder.addLoc(checkNotNull(location))
    return location
  }

  private fun getAnonymousLoc(builder: XcfaProcedureBuilder, metadata: MetaData): XcfaLocation {
    return getLoc(builder, "__loc_" + XcfaLocation.uniqueCounter(), metadata)
  }

  /**
   * Why an assignment's left-hand side could not be lowered, naming the shape rather than the
   * object. The old message interpolated the CAssignment, whose toString is `CAssignment@4f8b199b`
   * -- it identifies the failure but not the C construct behind it, so a whole family of failures
   * collapses into one unclassifiable bucket.
   */
  /** One storage cell a bitfield store has to touch, and where the field sits inside it. */
  private data class BitfieldCellWrite(
    val cell: Dereference<*, *, *>,
    /** bit offset of the written slice within this cell */
    val cellOffset: Int,
    /** bit offset of the written slice within the field's value */
    val valueOffset: Int,
    val width: Int,
  )

  /**
   * The cells a bitfield store must write, recovered from the left-hand side's *shape*.
   *
   * [BitfieldSlice.read] builds `SignChange(ZExt|SExt(Extract(unit, off, off + width)))`, and an
   * lvalue picks up C's integer promotion on top, so the `Extract` carries the field's bounds. The
   * `unit` is a bare dereference for a field inside one cell, and a **`Concat` of byte cells** when
   * the declared unit is assembled from several -- intel-tdx-module's fields are 52 bits wide over
   * seven byte dereferences, which is why every single-cell design refused them.
   *
   * The concat's operand list *is* the address mapping, and it was built by the read path, which is
   * correct. Taking each operand's own bit range from it means the store never has to reason about
   * byte addresses or endianness independently -- the one way this could silently write the right
   * bits to the wrong byte.
   *
   * Only cells the field actually overlaps are returned, so neighbouring bytes are not rewritten (a
   * spurious write would also invent a data race). Null when the field overlaps anything that is
   * not a dereference -- concat padding is not storage -- rather than dropping those bits.
   */
  private fun structuralBitfieldWrites(lValue: Expr<*>): List<BitfieldCellWrite>? {
    val extract = peelWidthWrappers(lValue) as? BvExtractExpr ?: return null
    var from = extract.from.value.toInt()
    var until = extract.until.value.toInt()
    if (until <= from) return null
    var unit = peelWidthWrappers(extract.bitvec)
    // The cell is often reached through further NARROWINGS, not directly: reading a bitfield out
    // of a 64-bit cell slices the cell to 32 bits first, and the field is then extracted from
    // that. `extract(extract(X, a, b), c, d)` is just bits [a+c, a+d) of X, so fold the chain down
    // to the cell rather than giving up on it. Without it a bitfield store reached through a
    // narrowing is refused, because the operand is an extract where this expects a dereference.
    var depth = 0
    while (unit is BvExtractExpr && depth++ < 8) {
      val innerFrom = unit.from.value.toInt()
      val innerUntil = unit.until.value.toInt()
      // The inner extract only exposes bits [innerFrom, innerUntil); a field reaching past that
      // is not a narrowing of one cell and must not be folded into one.
      if (innerFrom + until > innerUntil) return null
      from += innerFrom
      until += innerFrom
      unit = peelWidthWrappers(unit.bitvec)
    }
    if (unit is Dereference<*, *, *>) {
      // Never write past the end of the cell the chain landed on.
      val cellWidth = (unit.type as? BvType)?.size ?: return null
      if (until > cellWidth) return null
      return listOf(BitfieldCellWrite(unit, from, 0, until - from))
    }
    if (unit !is BvConcatExpr) return null
    val writes = mutableListOf<BitfieldCellWrite>()
    // Concat's FIRST operand holds the HIGH bits, so walk the operands from the last one up.
    var low = 0
    for (part in unit.ops.reversed()) {
      val partWidth = (part.type as? BvType)?.size ?: return null
      val overlapLow = maxOf(from, low)
      val overlapHigh = minOf(until, low + partWidth)
      if (overlapLow < overlapHigh) {
        val cell = peelWidthWrappers(part) as? Dereference<*, *, *> ?: return null
        writes.add(
          BitfieldCellWrite(
            cell = cell,
            cellOffset = overlapLow - low,
            valueOffset = overlapLow - from,
            width = overlapHigh - overlapLow,
          )
        )
      }
      low += partWidth
    }
    return writes.ifEmpty { null }
  }

  /**
   * The C type to splice a value into [cell] at: the type of the cell's own storage.
   *
   * That is not always the type [recorded] on the cell. A union member that is one packed word of
   * bitfields is stamped with the *struct's* C type, so that `u.parts.f` can resolve `f` as a field
   * at all (see `ExpressionVisitor#directMemberAccess`), and every aggregate type reports the same
   * pointer-width placeholder as its `smtType` rather than the cell's storage width. Casting the
   * right-hand side to that hands a 64-bit value to a 32-bit cell -- intel-tdx-module's
   * `keyid_ctrl.command = 1` on `union { struct { uint32_t command:8, ...; }; uint32_t raw; }`
   * under LP64, and every ILP32 `_LARGE_INTEGER` write once the cell is read at its true width.
   *
   * When the recorded type does not have the cell's own sort, splice at the unsigned integer type
   * that does: only the low `width` bits of the value are ever stored, so signedness cannot change
   * what is written. If no C type has that width, keep the recorded one and let the mismatch be
   * reported rather than guessing.
   */
  private fun cellSpliceType(cell: Expr<*>, recorded: CComplexType): CComplexType {
    if (recorded.smtType == cell.type) return recorded
    val bits = (cell.type as? BvType)?.size ?: return recorded
    return unsignedTypeOfWidth(bits) ?: recorded
  }

  /** Peels the width/signedness wrappers a bitfield read and an integer promotion leave behind. */
  private fun peelWidthWrappers(expr: Expr<*>): Expr<*> {
    var current: Expr<*> = expr
    var depth = 0
    while (depth++ < 8) {
      current =
        when (current) {
          is BvZExtExpr -> current.ops[0]
          is BvSExtExpr -> current.ops[0]
          // BvSignChangeExpr is a PosExpr, as is the `+` a cast can leave on an operand.
          is PosExpr<*> -> current.ops[0]
          else -> return current
        }
    }
    return current
  }

  /**
   * The SMT sorts alone do not say what the program meant: every aggregate reports the same
   * pointer-width sort, so `(Bv 32) = (Bv 32)` covers a struct copy, a bitfield splice and a plain
   * store alike. The C types are what separate them -- the pointer-to-struct lvalue this branch
   * used to refuse was indistinguishable from a scalar store without them -- so name both.
   */
  private fun unhandledLhs(lValue: Expr<*>, target: Expr<*>, rExpression: Expr<*>): String =
    "Could not handle left-hand side of assignment: lhs is a ${lValue.javaClass.simpleName}" +
      " [$lValue] of type ${lValue.type} (C type ${cTypeName(target)})" +
      (if (target !== lValue)
        ", which peels to a ${target.javaClass.simpleName} of type ${target.type}"
      else "") +
      ", rhs type ${rExpression.type} (C type ${cTypeName(rExpression)})"

  /**
   * The C type of [expr] as a readable name, or `unknown` when the metadata did not survive.
   *
   * A struct is named by its FIELDS, not just as `CStruct`: two different structs print the same
   * class name, and "both sides are CStruct" was exactly the misleading reading that hid the
   * `Toc->TrackData[0] = Toc->TrackData[i]` case -- the two sides were the outer struct and the
   * element struct, which are not the same type at all.
   */
  private fun cTypeName(expr: Expr<*>): String =
    runCatching { describe(CComplexType.getType(expr, parseContext)) }.getOrElse { "unknown" }

  private fun describe(t: CComplexType): String =
    when (t) {
      is CStruct ->
        (if (t.isUnion) "union" else "struct") + t.fields.joinToString(",", "{", "}") { it.get1() }
      is CPointer -> "ptr -> " + describe(t.embeddedType)
      is CArray -> "array of " + describe(t.embeddedType)
      else -> t.javaClass.simpleName
    }

  /**
   * The metadata of a label built for [source]. [fullExprSource] is the C full expression the label
   * evaluates, e.g. the guard of a loop whose labels otherwise carry the body's position.
   */
  private fun getMetadata(source: CStatement, fullExprSource: CStatement = source): MetaData =
    CMetaData(
      lineNumberStart = source.lineNumberStart.takeIf { it != -1 },
      lineNumberStop = source.lineNumberStop.takeIf { it != -1 },
      colNumberStart = source.colNumberStart.takeIf { it != -1 },
      colNumberStop = source.colNumberStop.takeIf { it != -1 },
      offsetStart = source.offsetStart.takeIf { it != -1 },
      offsetEnd = source.offsetEnd.takeIf { it != -1 },
      sourceText = source.sourceText,
      astNodes = listOf(source),
      functionName = source.functionName.takeIf { it != "" },
      notStatementStart = alreadyHandledStatements.contains(source),
      fullExpression = fullExprSource.fullExpression.orElse(null),
    )

  /**
   * Builds [guard] up to its decision and returns where the decision is taken. If every path there
   * neither blocks nor writes a variable in scope at the loop, the states at that location are the
   * states where the guard is evaluated, so it gets a [LoopHead]. Otherwise, the location where the
   * evaluation starts gets it.
   */
  private fun buildLoopGuard(
    loop: CStatement,
    variablesAtGuard: Map<String, VarDecl<*>>,
    guard: CStatement,
    param: ParamPack,
  ): XcfaLocation {
    val testEnd = buildWithoutPostStatement(guard, param)
    val transparent = isTransparent(param.lastLoc, testEnd, variablesAtGuard.values.toSet())
    val location = if (transparent) testEnd else param.lastLoc
    val head = addLoopHead(loop, variablesAtGuard, location, param.builder)
    return if (transparent) head else testEnd
  }

  /** Adds a location with a [LoopHead] between [location] and the edges that leave it. */
  private fun addLoopHead(
    loop: CStatement,
    variablesAtGuard: Map<String, VarDecl<*>>,
    location: XcfaLocation,
    builder: XcfaProcedureBuilder,
  ): XcfaLocation {
    val metadata =
      (getMetadata(loop) as CMetaData).copy(
        loopHead = LoopHead(loop, variablesAtGuard, builder.name)
      )
    val head = getAnonymousLoc(builder, metadata = metadata)
    for (edge in location.outgoingEdges.toList()) {
      builder.removeEdge(edge)
      builder.addEdge(edge.withSource(head))
    }
    builder.addEdge(XcfaEdge(location, head, metadata = EmptyMetaData))
    return head
  }

  /** Whether every path from [start] reaches [end] with no assumption, call or write to [vars]. */
  private fun isTransparent(
    start: XcfaLocation,
    end: XcfaLocation,
    vars: Set<VarDecl<*>>,
  ): Boolean {
    val visited = HashSet<XcfaLocation>()
    val queue = ArrayDeque(listOf(start))
    while (queue.isNotEmpty()) {
      val loc = queue.removeFirst()
      if (loc === end || !visited.add(loc)) continue
      // the evaluation of a guard is short; a long walk has left it
      if (visited.size > 64 || loc.outgoingEdges.isEmpty()) return false
      for (edge in loc.outgoingEdges) {
        val transparent =
          edge.label.getFlatLabels().all { label ->
            when (val stmt = (label as? StmtLabel)?.stmt) {
              null -> label is NopLabel
              is SkipStmt -> true
              is AssignStmt<*> -> stmt.varDecl !in vars
              is HavocStmt<*> -> stmt.varDecl !in vars
              else -> false
            }
          }
        if (!transparent) return false
        queue.add(edge.target)
      }
    }
    return true
  }

  /** A pointer-indexed, Fitsall-valued memsafety ghost array, zero everywhere at the start. */
  private fun addGhostArray(
    builder: XcfaBuilder,
    name: String,
    initStmtList: MutableList<XcfaLabel>,
  ) {
    val fitsall = Fitsall.getFitsall(parseContext)
    val ptrType = CPointer(null, null, parseContext)
    val arrayType = ArrayType.of(ptrType.smtType as Type, fitsall.smtType as Type)
    val zero = ArrayLitExpr.of(listOf(), fitsall.nullValue as Expr<Type>, arrayType)
    val ghost = XcfaGlobalVar(Var(name, arrayType), zero)
    builder.addVar(ghost)
    initStmtList.add(AssignStmtLabel(ghost.wrappedVar, zero))
  }

  fun buildXcfa(cProgram: CProgram): XcfaBuilder {
    val builder = XcfaBuilder(cProgram.id ?: "")
    val initStmtList: MutableList<XcfaLabel> = ArrayList()
    if (parseContext.isCheckMemsafety) {
      val ghosts =
        if (parseContext.memoryModel.flatAddressing())
          listOf("__theta_ptr_size", OBJ_EXTENT_VAR, OBJ_HEAP_VAR)
        else listOf("__theta_ptr_size")
      ghosts.forEach { addGhostArray(builder, it, initStmtList) }
    }
    for (globalDeclaration in cProgram.globalDeclarations) {
      // A thread-local variable is one object per thread: ThreadLocalVarPass splits it, with its
      // initial value set at each thread's start. Without threads it is simply a global.
      // Read off the specifiers: the array type a declarator builds does not carry the flag.
      if (parseContext.multiThreading && globalDeclaration.get1().type.isThreadLocal) {
        addThreadLocalVar(builder, globalDeclaration.get2(), globalDeclaration.get1())
        continue
      }
      initializeGlobalVariable(
        builder,
        globalDeclaration.get2().ref,
        initStmtList,
        globalDeclaration.get1().initExpr,
        // The *variable* is atomic when its own type is -- its outermost level. `int * _Atomic p`
        // is an atomic variable; `_Atomic int *p` is a plain variable that happens to point at
        // atomic memory, and it is the memory, not `p`, that then cannot be raced on.
        globalDeclaration.get1().actualType.isAtomic,
        globalDeclaration.get1(),
      )
    }
    if (property.witness == null) {
      initStmtList.removeIf { !it.isNeededInitWrite() }
    }
    // Every compile-time base has now been handed out (only globals take one), so publish the
    // high-water mark before any procedure is built: `alloca` mints its bases from the *runtime*
    // counter in the same `3k+1` residue class, and that counter used to start at 0 -- so the very
    // first stack object took base 4, which is the *second* compile-time base. A program with two
    // globals (or one global struct, whose array field gets a subobject of its own) and one local
    // array therefore had two distinct C objects sharing one address, and initialising the local
    // silently overwrote the global. That is a wrong-`false` on programs with no pointers in sight.
    builder.metaData[ALLOCATION_STATIC_BASE_LIMIT] = staticBaseCursor
    // A function whose address is taken gets a variable holding its id, so that assigning it to a
    // function pointer (`fp = f`) stores the id that FunctionPointerCallsPass dispatches on. This
    // is
    // only needed when the program actually calls through a function pointer -- taking a function's
    // address merely to pass it to pthread_create resolves it by name -- so programs without
    // indirect calls are left completely unchanged.
    if (FunctionIds.hasIndirectCall()) {
      // Keyed by variable so that a name reached through both lists (or declared twice) is
      // initialised exactly once -- adding the same global twice is not idempotent.
      val idVars = LinkedHashMap<VarDecl<*>, Int>()
      for (function in cProgram.functions) {
        val id = FunctionIds.getId(function.funcDecl.name) ?: continue
        for (varDecl in function.funcDecl.varDecls) idVars.putIfAbsent(varDecl, id)
      }
      // A function that is only declared here has no body to dispatch into, but its address is a
      // perfectly ordinary value that a function pointer can hold and be compared against. Its
      // variable must therefore carry the same id its references were registered under; leaving it
      // unconstrained would let a pointer holding it satisfy *another* candidate's guard
      // `fp == id(g)` and dispatch into g. It is never itself a candidate: FunctionPointerCallsPass
      // keeps only names that exist as procedures in this XCFA, so a call through a pointer that
      // holds one falls into that pass's catch-all branch and havocs the return value -- the same
      // over-approximation a *direct* call to the same undefined function gets.
      for ((declaration, varDecl) in cProgram.functionDeclarations) {
        val id = FunctionIds.getId(declaration.name) ?: continue
        idVars.putIfAbsent(varDecl, id)
      }
      for ((varDecl, id) in idVars) {
        val idLit = functionIdLiteral(id, varDecl.type)
        builder.addVar(XcfaGlobalVar(varDecl, idLit))
        initStmtList.add(
          AssignStmtLabel(cast(varDecl, varDecl.type), cast(idLit, varDecl.type), varDecl.type)
        )
      }
    }
    for (function in cProgram.functions) {
      val toAdd: XcfaProcedureBuilder = handleFunction(function, initStmtList, builder)
      if (toAdd.name.equals("main")) builder.addEntryPoint(toAdd, listOf())
    }
    return builder
  }

  /**
   * The function's id, as a literal of the variable that holds it.
   *
   * It cannot be built from the variable's *C* type: that is the function's return type, and a
   * `void` function's has no value representation at all. Nor can it just be built as an `int` --
   * that only coincides with the variable's type under integer arithmetic and ILP32. A function
   * returning a `long` gets a 64-bit variable, and a 32-bit literal is then a type error.
   */
  private fun functionIdLiteral(id: Int, type: Type): LitExpr<*> {
    val value = BigInteger.valueOf(id.toLong())
    return when (type) {
      is IntType -> IntExprs.Int(value)
      is BvType ->
        if (type.signed == true) BvUtils.bigIntegerToSignedBvLitExpr(value, type.size)
        else BvUtils.bigIntegerToUnsignedBvLitExpr(value, type.size)
      else -> error("Cannot represent a function id in a variable of type $type")
    }
  }

  private fun handleFunction(
    function: CFunction,
    param: List<XcfaLabel>,
    xcfaBuilder: XcfaBuilder,
  ): XcfaProcedureBuilder {
    locationLut.clear()
    val flatVariables = function.flatVariables
    //    val isAtomic = function.atomicVariables::contains
    val funcDecl = function.funcDecl
    val compound = function.compound
    val builder =
      XcfaProcedureBuilder(funcDecl.name, CPasses(property, parseContext, uniqueWarningLogger))
    xcfaBuilder.addProcedure(builder)
    val initStmtList = ArrayList<XcfaLabel>()
    if (param.size > 0 && builder.name.equals("main")) {
      initStmtList.addAll(param)
    }
    //        builder.setRetType(if (funcDecl.actualType is CVoid) null else
    // funcDecl.actualType.smtType) TODO: we never need the ret type, do we?
    if (funcDecl.actualType !is CVoid) {
      val toAdd: VarDecl<*> = Decls.Var(funcDecl.name + "_ret", funcDecl.actualType.smtType)
      parseContext.metadata.create(toAdd.ref, "cType", funcDecl.actualType)
      builder.addParam(toAdd, ParamDirection.OUT)
    } else {
      // TODO we assume later that there is always a ret var, but this should change
      val toAdd: VarDecl<*> = Decls.Var(funcDecl.name + "_ret", funcDecl.actualType.smtType)
      val signedIntType = CSimpleTypeFactory.NamedType("int", parseContext, uniqueWarningLogger)
      signedIntType.setSigned(true)
      parseContext.metadata.create(toAdd.ref, "cType", signedIntType)
      builder.addParam(toAdd, ParamDirection.OUT)
    }
    for (functionParam in funcDecl.functionParams) {
      Preconditions.checkState(
        functionParam.actualType is CVoid || functionParam.varDecls.size > 0,
        "Function param should have an associated variable!",
      )
      for (varDecl in functionParam.varDecls) {
        if (varDecl != null) builder.addParam(varDecl, ParamDirection.IN)
      }
    }

    for (flatVariable in flatVariables) {
      builder.addVar(flatVariable)
      //      if (isAtomic(flatVariable)) {
      //        builder.setAtomic(flatVariable)
      //      }
      val type = CComplexType.getType(flatVariable.ref, parseContext)
      if ((type is CStruct) && builder.getParams().none { it.first == flatVariable }) {
        allocateStackStruct(flatVariable.ref, type, initStmtList)
      }
    }
    builder.createInitLoc(getMetadata(function))
    var init = builder.initLoc

    // (A multi-dimensional array used to be rejected here. Its rows are now allocated above, the
    // same way a struct's aggregate fields are, so `a[i][j]` reads `arrays[arrays[a][i]][j]`.)

    val endinit = getAnonymousLoc(builder, getMetadata(function))
    builder.addLoc(endinit)
    val initEdge =
      XcfaEdge(init, endinit, SequenceLabel(initStmtList), metadata = getMetadata(function))
    builder.addEdge(initEdge)
    init = endinit
    builder.createFinalLoc(getMetadata(function))
    val ret = builder.finalLoc.get()
    builder.addLoc(ret)
    // Returns lead through the epilogue, so it also runs on an early exit.
    val epilogue = function.epilogue
    val exit =
      if (epilogue == null) ret
      else getAnonymousLoc(builder, getMetadata(function)).also { builder.addLoc(it) }
    val end = compound.accept(this, ParamPack(builder, init, null, null, exit))
    builder.addEdge(XcfaEdge(end, exit, metadata = getMetadata(function)))
    if (epilogue != null) {
      val epilogueEnd = epilogue.accept(this, ParamPack(builder, exit, null, null, ret))
      builder.addEdge(XcfaEdge(epilogueEnd, ret, metadata = getMetadata(function)))
    }
    parseContext.loops[builder.name]?.let { markGotoLoops(it, builder) }
    return builder
  }

  /** Gives each loop of `goto` statements a [LoopHead], and removes the other labels. */
  private fun markGotoLoops(loops: MutableList<CLoop>, builder: XcfaProcedureBuilder) {
    if (loops.none { it is CGotoLoop }) return
    val heads = builder.loopHeads.map { it.name }.toSet()
    val lastLabels = HashSet<String>()
    loops.removeIf { it is CGotoLoop && (it.label !in heads || !lastLabels.add(it.lastLabel)) }
    val gotoLoops = loops.filterIsInstance<CGotoLoop>()
    if (gotoLoops.isEmpty()) return
    val live = strongLiveVars(builder)
    for (loop in gotoLoops) {
      val location = checkNotNull(locationLut[loop.lastLabel])
      addLoopHead(loop, loop.variablesAtGuard, location, builder)
      // such loops often see every variable of a function, but only live ones matter there
      val liveAtHead = live.getValue(location)
      loop.variablesAtGuard =
        loop.variablesAtGuard.filterValues { "::" !in it.name || it in liveAtHead }
    }
  }

  /**
   * Records a *global* struct object's size and gives every struct-typed field of it storage of its
   * own, at a compile-time base. A global is a single object -- there is only ever one activation
   * of it -- so a constant base cannot alias anything, and it stays cheaper than an allocation.
   * Stack objects need a base per activation and go through [allocateStackStruct] instead.
   *
   * A struct variable's value IS its base id, and `s.f` reads `__arrays_T[s][i]`. A field that is
   * itself a struct holds a base id in turn -- `o.in.x` is `__arrays[__arrays[o][0]][0]` -- but
   * only *declared* variables were ever given one, so `o.in`'s base stayed unconstrained and the
   * solver could pick any value it liked for it, including one already in use. `struct Out o, p;
   * o.in.x = 1; p.in.x = 2;` then read `o.in.x` back as 2: the inner structs of two distinct
   * objects aliased. That is unsound in both directions -- a write through one object shows up in
   * an unrelated one (a false alarm), and two objects the program keeps apart can be conflated
   * (hiding a real bug).
   *
   * C has no struct that contains itself by value -- a recursive type has to go through a pointer,
   * which is a scalar field here -- so the recursion terminates.
   *
   * Unions are left as they are: their members all start at offset 0, so walking them by member
   * index does not describe their layout, and [CStruct.isUnion] accesses that would need a faithful
   * one are already refused.
   */
  /**
   * Whether every cell of an object of this type is `_Atomic` (the whole object, or every element
   * of an array whose elements are). A struct with only *some* atomic fields is not, and is
   * recorded per cell instead.
   */
  private fun cellsAreAtomic(type: CComplexType): Boolean =
    type.isAtomic || (type is CArray && cellsAreAtomic(type.embeddedType))

  /**
   * Records, against the object's compile-time base id, which of its cells are `_Atomic`, so the
   * data-race check can exclude accesses to them (see [ParseContext.isAtomicObjectCell]). An access
   * to such a cell is a bare `(deref base offset)` by analysis time, its C type long gone, so the
   * fact is pinned to the base id -- which survives by value -- here where the id is minted.
   */
  private fun recordObjectAtomicity(base: Int, type: CComplexType) {
    val baseId = BigInteger.valueOf(base.toLong())
    if (cellsAreAtomic(type)) {
      parseContext.markObjectFullyAtomic(baseId)
    } else if (type is CStruct) {
      type.fields.forEach { field ->
        if (cellsAreAtomic(field.get2())) {
          parseContext.markObjectAtomicCell(baseId, type.unitOffsetOf(field.get1()))
        }
      }
    }
  }

  private fun recordStaticObject(
    base: Int,
    type: CComplexType,
    objectExpr: Expr<*>,
    parent: Pair<Int, Int?>?,
  ) {
    staticObjectBases[objectExpr] = base
    staticObjects[base] = StaticObject(type, initModeOf(type, parent))
    parseContext.recordStaticObject(
      BigInteger.valueOf(base.toLong()),
      type is CStruct && type.isUnion,
      parent?.let { BigInteger.valueOf(it.first.toLong()) },
    )
    recordObjectAtomicity(base, type)
    val unit = parent?.second
    if (unit != null && !parseContext.memoryModel.byteAddressed()) {
      parseContext.recordStaticSubObjectAddress(
        staticAddress(parent.first),
        BigInteger.valueOf(unit.toLong()),
        staticAddress(base),
      )
    }
  }

  private fun staticAddress(base: Int) =
    BigInteger(
      FlatMemoryPass.flatBaseValue(
        base,
        objectUnits(staticObjects.getValue(base).type),
        parseContext,
      )
    )

  /** The static object, and the cell of it, that [objectExpr] is stored in, if any. */
  private fun parentCell(objectExpr: Expr<*>): Pair<Int, Int?>? {
    val cell = objectExpr as? Dereference<*, *, *> ?: return null
    val parent = staticObjectBases[cell.array] ?: return null
    return parent to cell.offset.asConstantBigInteger()?.toInt()
  }

  /**
   * Only the members the program accesses are initialized, along with everything they contain. A
   * union is initialized as a whole if any of its members is accessed, and not at all otherwise.
   */
  private fun initModeOf(type: CComplexType, parent: Pair<Int, Int?>?): InitMode {
    val parentObject = parent?.let { staticObjects[it.first] }
    val union = (type as? CStruct)?.takeIf { it.isUnion }
    return when {
      parentObject != null && parentObject.mode != InitMode.ACCESSED -> parentObject.mode
      parentObject?.needsCell(parent?.second) == false -> InitMode.NONE
      union == null -> InitMode.ACCESSED
      parentObject?.type is CStruct || parseContext.isAnyMemberAccessed(union) -> InitMode.ALL
      else -> InitMode.NONE
    }
  }

  private fun StaticObject.needsCell(unit: Int?): Boolean {
    // Under the bytes model the offset is a byte, not a unit: keep every write of a used object.
    if (mode != InitMode.ACCESSED || unit == null || parseContext.memoryModel.byteAddressed())
      return mode != InitMode.NONE
    val struct =
      type as? CStruct
        ?: ((type as? CArray)?.embeddedType as? CStruct)?.takeIf(::isFlatScalarStruct)
        ?: return true
    if (struct.isUnion || struct.unitCount == 0) return true
    val structUnit = if (type is CArray) unit % struct.unitCount else unit
    if (struct.inlinesAggregates()) {
      // A cell inside an inline member belongs to that member; keep it whole.
      val field =
        struct.fields.lastOrNull { struct.unitOffsetOf(it.get1()) <= structUnit } ?: return true
      return CStruct.isInlineAggregate(field.get2()) ||
        parseContext.isMemberAccessed(struct, field.get1())
    }
    return struct.fields.any {
      struct.unitOffsetOf(it.get1()) == structUnit &&
        parseContext.isMemberAccessed(struct, it.get1())
    }
  }

  /** Sizing a sub-object reads its base from a cell, so it has to go along with that cell. */
  private fun XcfaLabel.isNeededInitWrite(): Boolean {
    val cells =
      ((this as? StmtLabel)?.stmt as? MemoryAssignStmt<*, *, *>)?.let { listOf(it.deref) }
        ?: ghostWriteIndex?.dereferences
        ?: return true
    return cells.all { deref ->
      val obj = staticObjectBases[deref.array]?.let(staticObjects::get)
      obj == null || obj.needsCell(deref.offset.asConstantBigInteger()?.toInt())
    }
  }

  private fun giveStructObjectStorage(
    builder: XcfaBuilder,
    objectExpr: Expr<*>,
    type: CStruct,
    initStmtList: MutableList<XcfaLabel>,
    parentBase: Int,
  ) {
    if (parseContext.isCheckMemsafety) {
      val fitsall = Fitsall(null, parseContext)
      val size = if (type.isUnion) unionCellCount(type) else type.unitCount
      initStmtList.add(builder.allocate(parseContext, objectExpr, fitsall.getValue("$size")))
    }
    if (type.isUnion) return
    // Arrays keep the historical path here: only a struct-typed cell gets a static sub-object.
    subObjectCells(type).forEach { (unitOffset, fieldType) ->
      if (fieldType is CStruct) {
        val subObjectBase = ptrCnt // capture: reading ptrCnt advances it
        val deref =
          Dereference(
            cast(objectExpr, objectExpr.type),
            cast(type.getValue("$unitOffset"), objectExpr.type),
            fieldType.smtType,
          )
        parseContext.metadata.create(deref, "cType", fieldType)
        initStmtList.add(
          StmtLabel(
            MemoryAssignStmt.create(
              deref,
              cast(
                fieldType.getValue(
                  FlatMemoryPass.flatBaseValue(subObjectBase, objectUnits(fieldType), parseContext)
                ),
                deref.type,
              ),
            )
          )
        )
        parseContext.recordSubObjectCell(
          BigInteger.valueOf(parentBase.toLong()),
          unitOffset,
          BigInteger.valueOf(subObjectBase.toLong()),
        )
        recordStaticObject(subObjectBase, fieldType, deref, parentBase to unitOffset)
        giveStructObjectStorage(builder, deref, fieldType, initStmtList, subObjectBase)
      }
    }
  }

  private val subObjects = SubObjects(parseContext)

  /**
   * Gives a *stack-allocated* struct a fresh runtime base, and its sub-objects theirs (see
   * [SubObjects.allocateStruct]). Globals stay on the compile-time path
   * ([giveStructObjectStorage]): a global is a single object, so a constant base cannot alias
   * anything.
   */
  private fun allocateStackStruct(target: Expr<*>, type: CStruct, labels: MutableList<XcfaLabel>) =
    subObjects.allocateStruct(target, type, labels)

  private fun allocateArrayElements(target: Expr<*>, type: CArray, labels: MutableList<XcfaLabel>) =
    subObjects.allocateArrayElements(target, type, labels)

  private fun subObjectCells(type: CStruct) = subObjects.subObjectCells(type)

  private fun subobjectCell(
    parent: Expr<*>,
    parentType: CComplexType,
    index: Int,
    subobjectType: CComplexType,
  ) = subObjects.subobjectCell(parent, parentType, index, subobjectType)

  /**
   * The IEEE bits of [value]: `a := value; havoc b; assume to_fp(b) = a` (SMT `=`). This is exact
   * for a number. SMT-LIB has a single NaN without fixed bits, so for a NaN `b` is any NaN pattern:
   * an over-approximation of the payload. Thus `b` is recorded in `overApproximatedVars`, and `a`
   * and `b` are scratch variables (the real bits satisfy the assumption too).
   */
  private fun ieeeBitsOf(
    builder: XcfaProcedureBuilder,
    value: Expr<*>,
    type: CComplexType,
    metadata: MetaData,
  ): Pair<Expr<BvType>, List<XcfaLabel>> {
    @Suppress("UNCHECKED_CAST") val fpValue = value as Expr<FpType>
    val bits = Var(FP_BITS_PREFIX + fpBitsCnt++, BvType.of(FpToIeeeBvExpr.bitWidth(fpValue.type)))
    val arg = Var("${bits.name}_value", fpValue.type)
    builder.addVar(bits)
    builder.addVar(arg)
    parseContext.metadata.create(arg.ref, "cType", type)
    builder.overApproximatedVars[bits] = null
    builder.overApproximationScratchVars += listOf(arg, bits)
    return bits.ref to
      listOf(
        StmtLabel(Stmts.Assign(arg, fpValue), metadata = metadata),
        StmtLabel(HavocStmt.of(bits), metadata = metadata),
        StmtLabel(
          Assume(FpExprs.FpAssign(FpExprs.FromIeeeBv(bits.ref, fpValue.type), arg.ref)),
          metadata = metadata,
        ),
      )
  }

  private fun fixedArraySize(type: CArray) = subObjects.fixedArraySize(type)

  private fun flatArraySize(type: CArray) = subObjects.flatArraySize(type)

  /**
   * Whether assigning [rExpression] to a variable of this type is a struct copy.
   *
   * The right-hand side has to be a struct of the same type: an expression whose recorded C type
   * was lost reads back as the plain integer its base id is stored as, and is left to the ordinary
   * assignment below rather than walked as if it had fields.
   *
   * Unions are excluded, and go on assigning the base as before. Their members all start at offset
   * 0 rather than at successive indices, so copying them member by member does not describe their
   * layout -- the same reason [giveStructObjectStorage] does not walk into them.
   */
  private fun CComplexType.isCopiedStruct(rExpression: Expr<*>): Boolean =
    copiedStructOrNull(rExpression) != null

  /**
   * The struct being copied by `<this-typed lvalue> = rExpression`, or null if this is not a struct
   * copy.
   *
   * The lvalue's own type is usually the struct itself. It is a **pointer to** the struct when the
   * assignment writes through a dereference -- `*(p + i) = s`, which is how CIL spells a struct
   * element copy and how the `ldv-linux-*` and `ntdrivers` sources all write one. A struct-shaped
   * region has no value distinct from its address (`&a == a == &a[0]`), so dereferencing a struct
   * pointer yields the element's *address*, and the cType riding on that address expression is the
   * pointer's rather than the pointee's. Reading only the outer type therefore saw `CPointer` where
   * the program meant `struct eni_free`, decided this was not a copy, and the whole file was
   * refused with "Could not handle left-hand side of assignment". `*(list + index) = *(list + len)`
   * is the archetype.
   *
   * The pointee is only accepted when the right-hand side is that same struct, so `p = q` between
   * two struct pointers is still an ordinary pointer assignment and not a copy.
   */
  private fun CComplexType.copiedStructOrNull(rExpression: Expr<*>): CStruct? {
    val candidate =
      when (this) {
        is CStruct -> this
        is CPointer -> this.embeddedType as? CStruct
        else -> null
      } ?: return null
    // NOT widened to an untyped right-hand side ("the lvalue is a struct, so C says the rhs must
    // be too"): a derived type is indistinguishable from a real one, so that rule also swallowed
    // pointer assignments and sent them into structCopy, which threw ClassCastException.
    return candidate.takeIf { it == CComplexType.getType(rExpression, parseContext) }
  }

  /**
   * Copies a struct object's contents into another, field by field.
   *
   * A struct variable's value is a base id, so `b = a` assigned *a's base* to `b` -- after which
   * the two names denoted one object, and a later write to `a` was read back through `b`. C copies
   * here, so `b` has to keep its own storage and receive a's values:
   * ```c
   * struct T a, b; a.len = 1; b = a; a.len = 2;   /* b.len is still 1 */
   * ```
   *
   * The copy is deep. A field that is itself a struct or an array is a subobject, not a reference
   * to one, so its *contents* are copied and the destination keeps the base it was allocated
   * ([allocateStackStruct], or [giveStructObjectStorage] for a global); copying the base instead
   * would alias the two objects and reintroduce the same bug one level down. An array is copied
   * element by element for the same reason.
   *
   * A flexible array member (no bound) has no element count to copy over, so it falls back to a
   * base assignment -- the pre-existing limitation for a member whose size the declaration omits.
   */
  /** The unsigned integer C type whose storage is exactly [bits] wide, if there is one. */
  private fun unsignedTypeOfWidth(bits: Int): CComplexType? =
    listOf(
        CUnsignedChar(null, parseContext),
        CUnsignedShort(null, parseContext),
        CComplexType.getUnsignedInt(parseContext),
        CComplexType.getUnsignedLong(parseContext),
        CComplexType.getUnsignedLongLong(parseContext),
        CComplexType.getUnsigned128(parseContext),
      )
      .firstOrNull { it.width() == bits }

  /**
   * Copies a union by **re-initialising its storage** from the source's.
   *
   * A struct is copied member by member, but a union's members alias one region, so copying them
   * one by one would write the same storage several times through different type views -- which is
   * why unions were excluded from the copy path outright, and why `lookup_context->field_id =
   * ...field_id` (a plain union assignment, `md_field_id_t` being a `uint64_t` overlaid with a
   * bitfield struct) was refused as an unhandled left-hand side. It is ordinary C; only the
   * representation makes it look odd, since an aggregate's value is its base address and so an
   * aggregate lvalue arrives as `base + offset` rather than as a dereference.
   *
   * The cells copied here are exactly the ones `ExpressionVisitor` reads members out of: a
   * word-sliceable union is ONE cell at offset 0, typed at the union's cell width (members are bit
   * slices of it); a byte-laid-out one is its [unionCellCount] byte cells. Copying any other cell
   * would write an array nothing reads -- a silent no-op rather than an error -- so this mirrors
   * the reader rather than inventing a layout.
   */
  private fun unionCopy(
    target: Expr<*>,
    source: Expr<*>,
    type: CStruct,
    metadata: MetaData,
  ): List<XcfaLabel>? {
    if (parseContext.memoryModel.byteAddressed()) return byteCopy(target, source, type, metadata)
    val width = type.unionCellWidth()
    val cellType =
      if (width != null) unsignedTypeOfWidth(width) ?: return null
      else CUnsignedChar(null, parseContext)
    val cells = if (width != null) 1 else unionCellCount(type)
    return (0 until cells).map { i ->
      val offset = offsetLiteral(i.toLong())
      val to = Dereference(cast(target, target.type), cast(offset, target.type), cellType.smtType)
      val from = Dereference(cast(source, source.type), cast(offset, source.type), cellType.smtType)
      parseContext.metadata.create(to, "cType", cellType)
      parseContext.metadata.create(from, "cType", cellType)
      StmtLabel(MemoryAssignStmt.create(to, cast(from, to.type)), metadata = metadata)
    }
  }

  /**
   * Copies one aggregate object's contents into another: a union by storage, a struct by member.
   */
  private fun aggregateCopy(
    target: Expr<*>,
    source: Expr<*>,
    type: CStruct,
    metadata: MetaData,
  ): List<XcfaLabel>? =
    if (type.isUnion) unionCopy(target, source, type, metadata)
    else structCopy(target, source, type, metadata)

  private fun structCopy(
    target: Expr<*>,
    source: Expr<*>,
    type: CStruct,
    metadata: MetaData,
  ): List<XcfaLabel> =
    if (parseContext.memoryModel.byteAddressed()) byteCopy(target, source, type, metadata)
    else if (type.inlinesAggregates()) inlineCopy(target, source, type, type, 0, metadata)
    // Bitfields sharing a storage unit map to the same cell, so the copy of that cell is simply
    // repeated -- idempotent, and it carries all the packed fields at once.
    else
      type.fields.flatMap { field ->
        val fieldType = field.get2()
        if (fieldType is CStruct || fieldType is CArray) parseContext.markAggregateMemberCopied()
        val unit = type.unitOffsetOf(field.get1())
        copySubobject(
          subobjectCell(target, type, unit, fieldType),
          subobjectCell(source, type, unit, fieldType),
          fieldType,
          metadata,
        )
      }

  /**
   * Copies the part of an inline-laid-out [parentType] object that holds a [type] at cell [offset]:
   * leaf by leaf, since a nested struct or array has no base of its own to copy through. A union
   * still keeps its own storage and is copied into it.
   */
  private fun inlineCopy(
    target: Expr<*>,
    source: Expr<*>,
    parentType: CStruct,
    type: CComplexType,
    offset: Int,
    metadata: MetaData,
  ): List<XcfaLabel> =
    when {
      type is CStruct && !type.isUnion ->
        type.fields.flatMap {
          inlineCopy(
            target,
            source,
            parentType,
            it.get2(),
            offset + type.unitOffsetOf(it.get1()),
            metadata,
          )
        }
      type is CArray -> {
        val stride = CStruct.inlineCells(type.embeddedType)
        (0 until (ObjectLayout.constantDimension(type) ?: 0)).flatMap {
          inlineCopy(target, source, parentType, type.embeddedType, offset + it * stride, metadata)
        }
      }
      else ->
        copySubobject(
          subobjectCell(target, parentType, offset, type),
          subobjectCell(source, parentType, offset, type),
          type,
          metadata,
        )
    }

  /**
   * Copies an aggregate under the bytes model, where it is one object of bytes: every cell of its
   * layout (see [ByteInitializer.cells]) at its byte offset, nested aggregates included.
   */
  private fun byteCopy(
    target: Expr<*>,
    source: Expr<*>,
    type: CStruct,
    metadata: MetaData,
  ): List<XcfaLabel> =
    ByteInitializer(parseContext).cells(type, null).flatMap {
      copyScalar(
        subobjectCell(target, type, it.byteOffset, it.type),
        subobjectCell(source, type, it.byteOffset, it.type),
        metadata,
      )
    }

  /** Copies an array object's elements into another, element by element. */
  private fun arrayCopy(
    target: Expr<*>,
    source: Expr<*>,
    type: CArray,
    metadata: MetaData,
  ): List<XcfaLabel> {
    val size = fixedArraySize(type) ?: return copyScalar(target, source, metadata)
    val elementType = type.embeddedType
    return (0 until size).flatMap { index ->
      copySubobject(
        subobjectCell(target, type, index, elementType),
        subobjectCell(source, type, index, elementType),
        elementType,
        metadata,
      )
    }
  }

  private fun copySubobject(
    to: Expr<*>,
    from: Expr<*>,
    type: CComplexType,
    metadata: MetaData,
  ): List<XcfaLabel> =
    when {
      type is CStruct && !type.isUnion -> structCopy(to, from, type, metadata)
      type is CStruct -> unionCopy(to, from, type, metadata) ?: copyScalar(to, from, metadata)
      type is CArray -> arrayCopy(to, from, type, metadata)
      else -> copyScalar(to, from, metadata)
    }

  private fun copyScalar(to: Expr<*>, from: Expr<*>, metadata: MetaData): List<XcfaLabel> =
    listOf(
      StmtLabel(
        MemoryAssignStmt.create(to as Dereference<*, *, *>, cast(from, to.type)),
        metadata = metadata,
      )
    )

  /**
   * Passes a struct argument *by value*: copies it into a fresh object and hands the callee that.
   *
   * A struct's value is its base id, so passing the variable passed *the caller's object* -- the
   * callee's parameter took the same base, and a write to a by-value parameter was read back by the
   * caller (`void f(struct T t){ t.len = 9; }` mutated the argument). C copies at the call, so the
   * argument is copied into a new object here and the callee is given that object's base instead.
   *
   * The object is a stack allocation like any other local ([allocateStackStruct]), held by a
   * per-call temporary: its base comes from the runtime counter, so two threads calling the
   * function at once copy into distinct objects rather than a shared constant one. The copy is
   * deep. The parameter is pure IN -- a by-value struct is never copied back out -- so the
   * temporary is only ever written here and read by the callee's binding.
   *
   * Returns the temporary's ref to pass and the labels that allocate and fill it, to run before the
   * call.
   */
  private fun copyStructArgument(
    builder: XcfaProcedureBuilder,
    argExpr: Expr<*>,
    type: CStruct,
    metadata: MetaData,
  ): Pair<Expr<*>, List<XcfaLabel>> {
    val tmp = Var("__theta_structarg" + structArgCnt++, type.smtType)
    parseContext.metadata.create(tmp.ref, "cType", type)
    builder.addVar(tmp)
    val labels: MutableList<XcfaLabel> = ArrayList()
    allocateStackStruct(tmp.ref, type, labels)
    labels.addAll(structCopy(tmp.ref, argExpr, type, metadata))
    return tmp.ref to labels
  }

  private fun addThreadLocalVar(
    builder: XcfaBuilder,
    variable: VarDecl<*>,
    declaration: CDeclaration,
  ) {
    val type = declaration.actualType
    // C requires a constant initializer here: the value every thread starts with
    val init =
      unwrapScalarInitializer(declaration.initExpr)
        ?.takeIf { it.expression !is UnsupportedInitializer }
        ?.let { ExprUtils.simplify(type.castTo(it.expression.asPointerValue(type, parseContext))) }
    if (
      type is CArray ||
        type is CStruct ||
        type.isAtomic ||
        (declaration.initExpr != null && init !is LitExpr<*>)
    ) {
      throw UnsupportedFrontendElementException(
        "Only non-atomic scalar thread-local variables with a constant initializer are supported" +
          " in multithreaded programs: ${declaration.name}"
      )
    }
    builder.addVar(
      XcfaGlobalVar(variable, init as LitExpr<*>? ?: type.nullValue, threadLocal = true)
    )
  }

  private fun initializeGlobalVariable(
    builder: XcfaBuilder,
    globalDeclaration: Expr<*>,
    initStmtList: MutableList<XcfaLabel>,
    initExpr: CStatement? = null,
    isAtomic: Boolean = false,
    declaration: CDeclaration? = null,
    storageGiven: Boolean = false,
  ) {
    val type = CComplexType.getType(globalDeclaration, parseContext)
    if (type is CVoid) {
      return
    }
    if (globalDeclaration is RefExpr<*>) {
      // `_Atomic int *p` makes the *pointee* atomic, not p, so it is `pointsToAtomic` that the
      // declaration sets -- and it is what a memory access through p has to ask. Leaving it false
      // meant an access through a pointer declared to point at atomic data was checked for races
      // like any other, which is how the `_Atomic int *A; A = (_Atomic int*)malloc(...); A[i]++;`
      // shape (popl20/weaver) got a race reported on data that is atomic by construction. This is
      // the *access path's* atomicity -- the object itself is untouched, so a second access to the
      // same memory through a plain `int *` is still checked, which marking the object would have
      // silently excluded.
      val pointeeAtomic =
        when (type) {
          is CPointer -> type.embeddedType?.isAtomic == true
          is CArray -> type.embeddedType?.isAtomic == true
          else -> false
        }
      builder.addVar(
        XcfaGlobalVar(
          globalDeclaration.decl as VarDecl<*>,
          type.nullValue,
          atomic = isAtomic,
          pointsToAtomic = pointeeAtomic,
        )
      )
    }
    if (parseContext.memoryModel.byteAddressed() && (type is CArray || type is CStruct)) {
      initializeByteObject(builder, globalDeclaration, type, initStmtList, initExpr, declaration)
      return
    }
    if (type is CArray) {
      // `extern T a[];` is a *declaration*, not a definition: with `extern` and no initializer it
      // is not even a tentative definition (C17 6.9.2p2), and an array type with no size is
      // incomplete (6.7.6.2p4). The definition -- and with it the extent -- lives in another
      // translation unit, which is not part of this task, so the extent is not merely missing here,
      // it is unknowable. Every use the standard permits on an incomplete array (`&a`, `a` decaying
      // to `T *`, `a[i]`) needs only the *element* type; the ones that need the extent (`sizeof a`)
      // are constraint violations a compiler rejects. Demanding one therefore refused valid C,
      // e.g. `extern unsigned char const _ctype[];`.
      val extentUnknown =
        declaredElsewhere(declaration) && type.arrayDimension == null && initExpr == null
      val units =
        when {
          !parseContext.memoryModel.flatAddressing() -> 0L // unused: multi bases are bare ids
          extentUnknown -> FlatAddressSpace.UNKNOWN_EXTENT.toLong()
          else -> staticUnits(type.embeddedType, getArraySize(type, initExpr, declaration).toLong())
        }
      val objectBase = ptrCnt // reading ptrCnt hands out this base and advances it -- capture once
      initStmtList.add(
        AssignStmtLabel(
          globalDeclaration,
          type.getValue(FlatMemoryPass.flatBaseValue(objectBase, units, parseContext)),
        )
      )
      recordStaticObject(objectBase, type, globalDeclaration, parentCell(globalDeclaration))
      if (parseContext.isCheckMemsafety) {
        // Sized or initializer-sized, the count comes from getArraySize; re-materializing the
        // literal through getValue types it for the *current* arithmetic. The stored dimension
        // expression cannot be used directly: types registered by the early typedef pass carry
        // dimension literals typed for the default arithmetic, not the decided one.
        //
        // Scaled by the element's *flat cell count*, because that is the unit accesses index in:
        // `a[i].f` lands at `a[i * unitCount + f]` (see ExpressionVisitor#rowOf). Registering the
        // bare element count made the recorded size smaller than the object's own addressable
        // range, so the valid-deref bound `size <= offset` was satisfiable for perfectly good
        // accesses to later elements -- `struct Item arr[3]` recorded 3 for a 6-cell object, and
        // every `arr[2].b` was reported as an invalid dereference.
        //
        // An object of unknown extent gets the whole slot reserved for it instead. Any concrete
        // bound would be invented, and inventing a small one is how a wrong `false(valid-deref)`
        // gets produced: `_ctype[c]` indexes a 256-entry table this file never sees defined.
        val cells =
          if (extentUnknown) FlatAddressSpace.UNKNOWN_EXTENT.toLong()
          else getArraySize(type, initExpr, declaration).toLong() * cellsOf(type.embeddedType)
        val bounds = CComplexType.getUnsignedLong(parseContext).getValue(cells.toString())
        initStmtList.add(builder.allocate(parseContext, globalDeclaration, bounds))
      }
      if (extentUnknown) {
        // No initialization sweep, for want of anything true to write: the cells belong to the
        // defining unit, so C says nothing about their values here -- not even zero, which is what
        // a *definition* with static storage duration would get (6.7.10p10). Leaving them unwritten
        // is the honest encoding and the safe one: an unwritten cell is unconstrained, so a read of
        // it over-approximates whatever the real definition holds, where a zero would have been a
        // claim this file has no basis for.
        return
      }
      val flatElement = type.embeddedType
      if (hasInlineAggregateMember(flatElement)) {
        val count = getArraySize(type, initExpr, declaration)
        initializeInline(builder, globalDeclaration, 0, type, initExpr, initStmtList, count)
        return
      }
      val innermost = scalarElementOf(type)
      if (innermost is CStruct && !isFlatScalarStruct(innermost)) {
        val count = getArraySize(type, initExpr, declaration)
        initializeInlineElements(builder, type, count, globalDeclaration, 0, initExpr, initStmtList)
        return
      }
      if (
        initExpr != null &&
          (flatElement is CArray || (flatElement is CStruct && isFlatScalarStruct(flatElement)))
      ) {
        // A multi-dimensional array is one contiguous object, so its initializer has to be written
        // straight into the flat cells. Recursing per row -- the one-dimensional path below --
        // would give every row a base of its own and initialise *those* instead, storage no read
        // ever looks at, since accesses go to arrays[a][i*stride + j]. The array would come back
        // uninitialised, silently. (This case used to be refused outright, as "Not handling init
        // expression of high dimsension array".)
        //
        // The same is true of an array whose elements are (scalar-field) structs: `S a[N]` stores
        // each element inline at `a[i*unitCount + f]` (see flatArraySize /
        // ExpressionVisitor#rowOf),
        // so the initializer must be laid flat too. The old per-element path gave every element its
        // own base id, which the inline access never dereferences -- every `a[i].f` read the base
        // id
        // itself, and elements silently aliased (their bases happening to differ only by the base
        // counter). Restricted to structs of plain scalars so the flat cell types are unambiguous;
        // bitfields, nested aggregates and unions take [initializeInlineElements] above.
        initializeFlatArray(type, initExpr, globalDeclaration, initStmtList)
        return
      }
      if (
        initExpr == null &&
          (flatElement is CArray || (flatElement is CStruct && isFlatScalarStruct(flatElement)))
      ) {
        // The same reasoning with *no* initializer. A global without one is zero-initialized by C,
        // and the per-element path below would give every element its own base id and zero those
        // separate objects instead of the flat cells the accesses read -- so `arr[0].a` came back
        // holding element 0's *base id* as integer data, and later cells were never written at all.
        // Zero the flat cells directly. (Scalar-element arrays are unaffected: one cell per
        // element,
        // so the per-element path already writes the cells that are read.)
        val total = flatArraySize(type) ?: 0
        for (index in 0 until total) {
          val cellType = cellTypeAt(type, index)
          val cell = Dereference(globalDeclaration, offsetLiteral(index.toLong()), cellType.smtType)
          parseContext.metadata.create(cell, "cType", cellType)
          initStmtList.add(AssignStmtLabel(cell, cellType.nullValue))
        }
        return
      }
      initializeCompound(
        builder,
        getArraySize(type, initExpr, declaration),
        { type.embeddedType },
        initExpr,
        initStmtList,
        globalDeclaration,
      )
    } else if (type is CStruct) {
      // A struct field of a struct already got its base from [giveStructObjectStorage], which
      // recorded it as the sub-object cell; minting another here would orphan that record.
      if (!storageGiven) {
        // reading ptrCnt hands out this base and advances it -- capture once
        val objectBase = ptrCnt
        initStmtList.add(
          AssignStmtLabel(
            globalDeclaration,
            type.getValue(FlatMemoryPass.flatBaseValue(objectBase, objectUnits(type), parseContext)),
          )
        )
        recordStaticObject(objectBase, type, globalDeclaration, parentCell(globalDeclaration))
        giveStructObjectStorage(builder, globalDeclaration, type, initStmtList, objectBase)
      } else {
        // This cell expression names the sub-object recorded there; register it so the writes
        // through it can be dropped like those of any other unread member.
        parentCell(globalDeclaration)?.let { (parent, unit) ->
          parseContext.subObjectBaseAt(BigInteger.valueOf(parent.toLong()), unit)?.let {
            staticObjectBases[globalDeclaration] = it.toInt()
          }
        }
      }
      if (hasInlineAggregateMember(type)) {
        initializeInline(builder, globalDeclaration, 0, type, initExpr, initStmtList)
        return
      }
      if (type.isUnion) initializeUnion(type, globalDeclaration, initExpr, initStmtList)
      else
        initializeStructUnits(
          builder,
          type,
          globalDeclaration,
          0,
          initExpr,
          initStmtList,
          unitsHaveStorage = true,
        )
    } else {
      // C permits a scalar to be braced -- `int x = {5}`, and, more to the point, a scalar leaf of
      // a
      // deeply nested aggregate initializer like `{{{{{0U}}}}}` in the kernel headers. Now that
      // nested braces build genuine nested lists (before, they collapsed to one
      // UnsupportedInitializer
      // that the guards swallowed), the scalar has to be unwrapped out of them; asking a
      // CInitializerList for its single .expression throws.
      val scalarInit = unwrapScalarInitializer(initExpr)
      if (scalarInit != null && scalarInit.expression !is UnsupportedInitializer) {
        val value = scalarInit.expression.asPointerValue(type, parseContext)
        initStmtList.add(AssignStmtLabel(globalDeclaration, type.castTo(value)))
      } else if (declaredElsewhere(declaration)) {
        initStmtList.add(HavocStmtLabel(globalDeclaration))
      } else {
        initStmtList.add(AssignStmtLabel(globalDeclaration, type.nullValue))
      }
    }
  }

  /**
   * A global aggregate under the bytes model: one object of its byte size, with nested aggregates
   * as regions of it, whose initializer -- or the zero C gives it -- is written at the layout's
   * byte offsets (see [ByteInitializer]).
   */
  private fun initializeByteObject(
    builder: XcfaBuilder,
    target: Expr<*>,
    type: CComplexType,
    initStmtList: MutableList<XcfaLabel>,
    initExpr: CStatement?,
    declaration: CDeclaration?,
  ) {
    // An `extern T a[];` declared here and defined elsewhere: see the CArray branch below.
    val extentUnknown =
      type is CArray &&
        declaredElsewhere(declaration) &&
        type.arrayDimension == null &&
        initExpr == null
    val count =
      (type as? CArray)?.takeIf { !extentUnknown }?.let { getArraySize(it, initExpr, declaration) }
    val bytes =
      when {
        extentUnknown -> FlatAddressSpace.UNKNOWN_EXTENT.toLong()
        type is CArray -> staticUnits(type.embeddedType, count!!.toLong())
        else -> staticUnits(type, 1)
      }
    val objectBase = ptrCnt // reading ptrCnt hands out this base and advances it -- capture once
    initStmtList.add(
      AssignStmtLabel(
        target,
        type.getValue(FlatMemoryPass.flatBaseValue(objectBase, bytes, parseContext)),
      )
    )
    recordStaticObject(objectBase, type, target, parentCell(target))
    if (parseContext.isCheckMemsafety) {
      val size = CComplexType.getUnsignedLong(parseContext).getValue(bytes.toString())
      initStmtList.add(builder.allocate(parseContext, target, size))
    }
    if (extentUnknown) return
    val layout = ByteInitializer(parseContext)
    val leaves = layout.leaves(type, initExpr)
    val covered =
      leaves
        .filter { !it.isBitfield && it.type !is CStruct && it.type !is CArray }
        .map { it.byteOffset to it.type.width() }
        .toSet()
    fun cell(offset: Int, cellType: CComplexType): Expr<*> =
      Dereference(target, offsetLiteral(offset.toLong()), cellType.smtType).also {
        parseContext.metadata.create(it, "cType", cellType)
      }
    layout
      .cells(type, count)
      .filter { (it.byteOffset to it.type.width()) !in covered }
      .forEach {
        initStmtList.add(AssignStmtLabel(cell(it.byteOffset, it.type), it.type.nullValue))
      }
    for (leaf in leaves) {
      if (leaf.type is CStruct || leaf.type is CArray) {
        throw UnsupportedFrontendElementException(
          "A global initialized with a whole aggregate value is not supported under the bytes model."
        )
      }
      val unitType =
        if (leaf.isBitfield) ByteInitializer.storageUnitType(leaf.type, parseContext) else leaf.type
      val cell = cell(leaf.byteOffset, unitType)
      val value = leaf.type.castTo(leaf.value.expression)
      initStmtList.add(
        AssignStmtLabel(
          cell,
          if (leaf.isBitfield)
            unitType.castTo(
              BitfieldSlice.write(cell, unitType.castTo(value), leaf.bitInUnit, leaf.width)
            )
          else value,
        )
      )
    }
  }

  /**
   * The scalar initializer inside any number of braces, or null when there is nothing usable. `5`,
   * `{5}` and `{{5}}` all yield `5`; an empty `{}` or a designated/multi-element list that is not a
   * plain scalar wrapper yields null, so the caller falls back to the zero value.
   */
  private fun unwrapScalarInitializer(initExpr: CStatement?): CStatement? {
    var current = initExpr
    while (current is CInitializerList) {
      current = current.statements.singleOrNull()?.get2() ?: return null
    }
    return current
  }

  /** Whether [type] lays a nested struct or array out inline (see [CStruct.inlinesAggregates]). */
  private fun hasInlineAggregateMember(type: CComplexType): Boolean =
    when (type) {
      is CArray -> hasInlineAggregateMember(type.embeddedType)
      is CStruct ->
        type.inlinesAggregates() && type.fields.any { CStruct.isInlineAggregate(it.get2()) }
      else -> false
    }

  /**
   * Initializes the [type]-typed part of the static object [base] at cell [offset], when nested
   * aggregates are laid out inline: every scalar leaf is a cell of [base] itself, and a union keeps
   * a sub-object of its own. [count] overrides the element count of an array whose declaration
   * leaves it to the initializer.
   */
  private fun initializeInline(
    builder: XcfaBuilder,
    base: Expr<*>,
    offset: Int,
    type: CComplexType,
    initExpr: CStatement?,
    initStmtList: MutableList<XcfaLabel>,
    count: Int? = null,
  ) {
    // A bare scalar for an aggregate initializes its first leaf (brace elision, C17 6.7.9p20).
    val positions =
      if (initExpr != null && initExpr !is CInitializerList) mapOf(0 to initExpr)
      else elementPositions(initExpr)
    when {
      type is CStruct && !type.isUnion -> {
        val slotOf = { field: Int -> type.slotOf(type.fields[field].get1())!! }
        type.fields.indices
          .groupBy { slotOf(it).unitIndex() }
          .forEach { (unit, members) ->
            val unitOffset = offset + type.cellOfUnit(unit)
            val first = type.fields[members[0]].get2()
            if (members.size == 1 && !slotOf(members[0]).bitfield()) {
              initializeInline(
                builder,
                base,
                unitOffset,
                first,
                positions[members[0]],
                initStmtList,
              )
              return@forEach
            }
            // Packed bitfields share one cell: fold their values onto zero, as
            // initializePackedStruct.
            val cell = Dereference(base, offsetLiteral(unitOffset.toLong()), first.smtType)
            parseContext.metadata.create(cell, "cType", first)
            var value: Expr<*> = first.nullValue
            for (field in members) {
              val element = unwrapScalarInitializer(positions[field]) ?: continue
              val slot = slotOf(field)
              value =
                BitfieldSlice.write(
                  value,
                  first.castTo(element.expression),
                  slot.bitOffset(),
                  slot.width(),
                )
            }
            initStmtList.add(AssignStmtLabel(cell, first.castTo(value)))
          }
      }
      type is CArray -> {
        val stride = CStruct.inlineCells(type.embeddedType)
        val elements = count ?: ObjectLayout.constantDimension(type) ?: 0
        for (i in 0 until elements) {
          val element = type.embeddedType
          initializeInline(builder, base, offset + i * stride, element, positions[i], initStmtList)
        }
      }
      else -> {
        val cell = Dereference(base, offsetLiteral(offset.toLong()), type.smtType)
        parseContext.metadata.create(cell, "cType", type)
        initializeGlobalVariable(builder, cell, initStmtList, initExpr)
      }
    }
  }

  /**
   * Initializes the units of a struct stored from cell [firstCell] of [target] on: 0 for a struct
   * object of its own, `i*unitCount` for element `i` of an array the struct is laid inline in.
   */
  private fun initializeStructUnits(
    builder: XcfaBuilder,
    type: CStruct,
    target: Expr<*>,
    firstCell: Int,
    initExpr: CStatement?,
    initStmtList: MutableList<XcfaLabel>,
    unitsHaveStorage: Boolean = false,
  ) {
    // Storage is per unit, not per member: packed bitfields share a cell. For a bitfield-free
    // struct every member is its own unit, so this is the historical field-indexed iteration.
    val unitTypes =
      (0 until type.unitCount).map { unit ->
        type.fields.first { type.unitOffsetOf(it.get1()) == unit }.get2()
      }
    // Brace elision has already given every struct element its own list (CInitializerList#braced).
    if (type.unitCount != type.fields.size && initExpr is CInitializerList) {
      // A brace initializer names members, which no longer map one-to-one onto cells.
      initializePackedStruct(
        builder,
        type,
        { unitTypes[it] },
        initExpr,
        initStmtList,
        target,
        firstCell,
        unitsHaveStorage,
      )
    } else {
      initializeCompound(
        builder,
        type.unitCount,
        { unitTypes[it] },
        initExpr,
        initStmtList,
        target,
        firstCell,
        unitsHaveStorage,
      )
    }
  }

  /**
   * Scalar bits an initializer stores into a union: [width] bits at [bitOffset], null if unknown.
   */
  private data class UnionLeaf(val bitOffset: Int, val width: Int, val value: Expr<*>?)

  /**
   * Initializes a union in the cells its members are read from, the ones [unionCopy] copies: the
   * single word of a word-sliceable union, or the byte cells of a byte-laid-out one. The storage
   * starts out zero (C17 6.7.10p10), then the scalars of the initialized member are placed at the
   * bit offsets the member reads use.
   *
   * The bytes of a non-zero floating-point member are left unwritten, i.e. unconstrained: storing
   * its bits needs the IEEE reinterpretation that byte-laid-out unions refuse.
   */
  private fun initializeUnion(
    type: CStruct,
    target: Expr<*>,
    initExpr: CStatement?,
    initStmtList: MutableList<XcfaLabel>,
  ) {
    val wordWidth = type.unionCellWidth()
    val leaves = mutableListOf<UnionLeaf>()
    collectUnionLeaves(type, initExpr, 0, 0, wordWidth != null, leaves)
    val (cellType, cells) =
      if (wordWidth != null) unionWordCell(wordWidth, leaves) else unionByteCells(type, leaves)
    cells.forEachIndexed { i, value ->
      if (value == null) return@forEachIndexed
      val offset = offsetLiteral(i.toLong())
      val cell = Dereference(cast(target, target.type), cast(offset, target.type), cellType.smtType)
      parseContext.metadata.create(cell, "cType", cellType)
      initStmtList.add(AssignStmtLabel(cell, cast(value, cell.type)))
    }
  }

  private fun unionWordCell(
    wordWidth: Int,
    leaves: List<UnionLeaf>,
  ): Pair<CComplexType, List<Expr<*>?>> {
    // The type ExpressionVisitor#unsignedIntegerOfWidth reads a union's word at.
    val wordType =
      unsignedTypeOfWidth(wordWidth)
        ?: CComplexType.getUnsignedLong(parseContext).takeIf { it.width() >= wordWidth }
        ?: CComplexType.getUnsignedLongLong(parseContext)
    // A non-zero float initializer has no bits here (see collectUnionLeaves): the word stays
    // unconstrained, as the bytes of a byte-laid-out union do.
    if (leaves.any { it.value == null }) return wordType to listOf(null)
    // A member filling the whole word keeps its own representation, which a read of a member
    // sharing it takes as is (the two differ for a negative value under integer arithmetic).
    val whole =
      leaves.singleOrNull()?.value?.takeIf {
        leaves[0].bitOffset == 0 && leaves[0].width == wordWidth && it.type == wordType.smtType
      }
    val value =
      whole
        ?: wordType.castTo(
          leaves.fold(wordType.nullValue as Expr<*>) { word, leaf ->
            val bits = wordType.castTo(checkNotNull(leaf.value))
            BitfieldSlice.write(word, bits, leaf.bitOffset, leaf.width)
          }
        )
    return wordType to listOf(value)
  }

  private fun unionByteCells(
    type: CStruct,
    leaves: List<UnionLeaf>,
  ): Pair<CComplexType, List<Expr<*>?>> {
    val byteType = CUnsignedChar(null, parseContext)
    val bytes = MutableList<Expr<*>?>(unionCellCount(type)) { byteType.nullValue }
    for (leaf in leaves) {
      val first = leaf.bitOffset / 8
      val last = (leaf.bitOffset + leaf.width - 1) / 8
      if (leaf.value == null) {
        for (k in first..last) bytes[k] = null
      } else if (leaf.bitOffset % 8 == 0 && leaf.width % 8 == 0) {
        // Widened to its storage first: a `_Bool` is one bit wide, but takes a whole byte.
        val value = unsignedTypeOfWidth(leaf.width)?.castTo(leaf.value) ?: leaf.value
        ByteUnionSlice.toBytes(value, leaf.width / 8).forEachIndexed { j, byte ->
          bytes[first + j] = byte
        }
      } else {
        // A bitfield: splice its bits into each byte it spans.
        for (k in first..last) {
          val from = maxOf(leaf.bitOffset, 8 * k)
          val until = minOf(leaf.bitOffset + leaf.width, 8 * k + 8)
          val part = BitfieldSlice.read(leaf.value, from - leaf.bitOffset, until - from, false)
          bytes[k] =
            bytes[k]?.let {
              BitfieldSlice.write(it, byteType.castTo(part), from - 8 * k, until - from)
            }
        }
      }
    }
    return byteType to bytes
  }

  /**
   * Collects the scalars [init] stores into a [type] object lying [bitOffset] bits into a union's
   * storage, [width] bits wide. Offsets follow the member reads: the slices of the word for a
   * word-sliceable union ([CStruct.unionSlotOf], [CStruct.overlaySlotOf]), the [ObjectLayout]
   * offsets for a byte-laid-out one.
   */
  private fun collectUnionLeaves(
    type: CComplexType,
    init: CStatement?,
    bitOffset: Int,
    width: Int,
    word: Boolean,
    out: MutableList<UnionLeaf>,
  ) {
    if (init == null) return
    // A bare scalar for a whole aggregate (`union U u = raw;`) initializes its first leaf.
    val entries =
      if (init is CInitializerList) elementPositions(init).toList() else listOf(0 to init)
    when (type) {
      is CStruct -> {
        // Of a union's members only the last one initialized is stored (C17 6.7.10p19).
        for ((position, value) in if (type.isUnion) entries.takeLast(1) else entries) {
          if (position !in type.fields.indices) continue
          val name = type.fields[position].get1()
          val (offset, memberWidth) =
            if (word) {
              val slot = if (type.isUnion) type.unionSlotOf(name) else type.overlaySlotOf(name)
              slot.bitOffset() to slot.width()
            } else {
              val field =
                ObjectLayout.of(type, parseContext.architecture).field(name)
                  ?: throw UnsupportedFrontendElementException(
                    "Initializing a union: the layout of member [$name] could not be determined."
                  )
              field.bitOffset() to field.bitWidth()
            }
          val memberType = type.fields[position].get2()
          collectUnionLeaves(memberType, value, bitOffset + offset, memberWidth, word, out)
        }
      }
      is CArray -> {
        val count = ObjectLayout.constantDimension(type) ?: return
        val elementBits = ObjectLayout.sizeBits(type.embeddedType, parseContext.architecture)
        for ((index, value) in entries) {
          if (index !in 0 until count) continue
          val elementOffset = bitOffset + index * elementBits
          collectUnionLeaves(type.embeddedType, value, elementOffset, elementBits, word, out)
        }
      }
      else -> {
        val scalar = unwrapScalarInitializer(init)?.expression ?: return
        if (scalar is UnsupportedInitializer) return
        if (type is CReal) {
          if (!isZeroBitsLiteral(scalar)) out.add(UnionLeaf(bitOffset, width, null))
          return
        }
        out.add(UnionLeaf(bitOffset, width, type.castTo(scalar)))
      }
    }
  }

  /** Whether [expr] is a constant whose representation is all zero bits: `0`, `0.0`, not `-0.0`. */
  private fun isZeroBitsLiteral(expr: Expr<*>): Boolean =
    when (val literal = ExprUtils.simplify(expr)) {
      is FpLitExpr -> literal.isPositiveZero
      is IntLitExpr -> literal.value.signum() == 0
      is BvLitExpr -> literal.value.none { it }
      else -> false
    }

  /**
   * Initializes an array whose innermost elements are structs laid inline -- `a[i].f` at cell
   * `i*unitCount + f`, see `ExpressionVisitor#rowOf` -- but not cell by cell as
   * [initializeFlatArray] does, because a unit packs bitfields or holds the base of a nested
   * struct/array. Each element's units are written in place, so such a base is minted into the very
   * cell accesses read, as [allocateArrayElements] does for a local array. A union element is such
   * a base itself, in the element's one cell.
   */
  private fun initializeInlineElements(
    builder: XcfaBuilder,
    type: CArray,
    count: Int,
    target: Expr<*>,
    firstCell: Int,
    initExpr: CStatement?,
    initStmtList: MutableList<XcfaLabel>,
  ) {
    val elementType = type.embeddedType
    val stride = cellsOf(elementType)
    val initExprs = elementPositions(initExpr)
    for (i in 0 until count) {
      val start = firstCell + i * stride
      if (elementType is CArray) {
        val rowCount = fixedArraySize(elementType) ?: 0
        initializeInlineElements(
          builder,
          elementType,
          rowCount,
          target,
          start,
          initExprs[i],
          initStmtList,
        )
      } else if ((elementType as CStruct).isUnion) {
        val cell = Dereference(target, offsetLiteral(start.toLong()), elementType.smtType)
        parseContext.metadata.create(cell, "cType", elementType)
        initializeGlobalVariable(builder, cell, initStmtList, initExprs[i])
      } else {
        initializeStructUnits(builder, elementType, target, start, initExprs[i], initStmtList)
      }
    }
  }

  private fun initializeCompound(
    builder: XcfaBuilder,
    dimension: Int,
    embeddedType: (Int) -> CComplexType,
    initExpr: CStatement?,
    initStmtList: MutableList<XcfaLabel>,
    globalDeclaration: Expr<*>,
    firstCell: Int = 0,
    storageGiven: Boolean = false,
  ) {
    val initExprs = elementPositions(initExpr)
    for (i in 0 until dimension) {
      val et = embeddedType(i)
      val embeddedDeclaration =
        Dereference(globalDeclaration, offsetLiteral((firstCell + i).toLong()), et.smtType)
      parseContext.metadata.create(embeddedDeclaration, "cType", et)
      initializeGlobalVariable(
        builder,
        embeddedDeclaration,
        initStmtList,
        initExprs[i],
        storageGiven = storageGiven,
      )
    }
  }

  private fun unionCellCount(type: CStruct) = subObjects.unionCellCount(type)

  private fun staticUnits(type: CComplexType, count: Long) = subObjects.staticUnits(type, count)

  private fun objectUnits(type: CComplexType) = subObjects.objectUnits(type)

  private fun cellsOf(type: CComplexType) = subObjects.cellsOf(type)

  /**
   * Whether [type]'s cells hold only plain scalars, one per unit: no bitfield packing (units would
   * not map one-to-one to fields), no union (members overlap at offset 0), and no nested aggregate
   * field (which takes its own base id rather than an inline cell). Only such a struct can be
   * initialized flat cell-by-cell to match how its array elements are accessed inline; any other
   * non-union struct is initialized unit by unit in place ([initializeInlineElements]).
   */
  private fun isFlatScalarStruct(type: CStruct): Boolean =
    !type.isUnion &&
      type.unitCount == type.fields.size &&
      type.fields.all { it.get2() !is CStruct && it.get2() !is CArray }

  /** The scalar type the cells of a (possibly nested) array hold. */
  private fun scalarElementOf(type: CArray): CComplexType {
    var element: CComplexType = type.embeddedType
    while (element is CArray) {
      element = element.embeddedType
    }
    return element
  }

  /**
   * The scalar type stored in flat cell [offset] of [type]'s layout: the array element's type at
   * `offset % stride` recursively, and -- for a struct laid inline -- the field whose unit range
   * covers [offset]. Lets a flat initializer of a struct array give each cell the right type
   * instead of assuming one uniform scalar (which only holds for a scalar array).
   */
  private fun cellTypeAt(type: CComplexType, offset: Int): CComplexType =
    when (type) {
      is CArray -> {
        val stride = cellsOf(type.embeddedType)
        cellTypeAt(type.embeddedType, if (stride > 0) offset % stride else 0)
      }
      is CStruct ->
        if (type.isUnion) type
        else
          type.fields
            .firstOrNull { f ->
              val u = type.unitOffsetOf(f.get1())
              offset >= u && offset < u + cellsOf(f.get2())
            }
            ?.let { cellTypeAt(it.get2(), offset - type.unitOffsetOf(it.get1())) } ?: type
      else -> type
    }

  /**
   * Writes a multi-dimensional array's brace initializer into its flat cells.
   *
   * Brace elision has already been resolved ([CInitializerList.braced]), so `float w[2][3] =
   * {{1,2,3},{4,5,6}}` and the brace-elided `float w[2][3] = {1,2,3,4,5,6}` arrive identical and
   * fill cells 0..5. Cells the initializer does not reach keep the zero C promises them.
   */
  private fun initializeFlatArray(
    type: CArray,
    initExpr: CStatement,
    target: Expr<*>,
    initStmtList: MutableList<XcfaLabel>,
  ) {
    val total = flatArraySize(type) ?: return
    val values = LinkedHashMap<Int, CStatement>()
    fillFlat(type, initExpr, 0, values)
    for (index in 0 until total) {
      val cellType = cellTypeAt(type, index)
      val cell = Dereference(target, offsetLiteral(index.toLong()), cellType.smtType)
      parseContext.metadata.create(cell, "cType", cellType)
      val value = values[index]
      initStmtList.add(
        AssignStmtLabel(
          cell,
          if (value == null) cellType.nullValue else cellType.castTo(value.expression),
        )
      )
    }
  }

  /**
   * Collects the scalars of a fully braced initializer by the flat cell they land in: an array
   * element at `start + i*stride`, and a field of a struct laid inline in an array's cells at
   * `start + unitOffset(f)` -- the very cell `arr[i].f` reads. Only reached for the scalar-field
   * structs the routing allows (bitfields and nested aggregates take initializeInlineElements).
   */
  private fun fillFlat(
    type: CComplexType,
    init: CStatement?,
    start: Int,
    out: MutableMap<Int, CStatement>,
  ) {
    val positions = elementPositions(init)
    when {
      type is CStruct && !type.isUnion ->
        positions.forEach { (idx, value) ->
          val field = type.fields.getOrNull(idx) ?: return@forEach
          fillFlat(field.get2(), value, start + type.unitOffsetOf(field.get1()), out)
        }
      type is CArray -> {
        val stride = cellsOf(type.embeddedType)
        positions.forEach { (idx, value) ->
          fillFlat(type.embeddedType, value, start + idx * stride, out)
        }
      }
      else -> unwrapScalarInitializer(init)?.let { out[start] = it }
    }
  }

  /**
   * The initializer elements by the position they write: a designator sets the position, anything
   * else takes the next one. For a struct the position is a *field* index (see
   * `DeclarationVisitor#designatedPosition`), which stops being the storage cell once bitfields
   * pack.
   */
  private fun elementPositions(initExpr: CStatement?): Map<Int, CStatement> =
    (initExpr as? CInitializerList)
      ?.statements
      ?.mapIndexed { i, it -> Pair(designatedIndex(it.get1()) ?: i, it.get2()) }
      ?.toMap() ?: emptyMap()

  /** A member offset as a literal of the current arithmetic's pointer-sized type. */
  private fun offsetLiteral(x: Long): Expr<*> =
    if (CComplexType.getUnsignedLong(parseContext).smtType is IntType)
      IntLitExpr.of(BigInteger.valueOf(x))
    else
      BvUtils.bigIntegerToNeutralBvLitExpr(
        BigInteger.valueOf(x),
        (CComplexType.getUnsignedLong(parseContext).smtType as BvType).size,
      )

  /**
   * Initialize a struct whose bitfields pack into shared storage units.
   *
   * A brace initializer names members, but storage is per unit, so several elements can land in one
   * cell: `struct { unsigned a:4, b:4; } s = {1, 2}` is one cell holding `0x21`, not two cells.
   * Each unit's value is folded from its members' initializers at their bit offsets -- the same
   * splice as an assignment to a bitfield ([BitfieldSlice.write]) -- and the cell is assigned once.
   * Members the initializer omits keep the zero they fold onto, which is what C guarantees them.
   *
   * A unit holding a single ordinary member keeps the recursive path, so a nested struct or array
   * member still initializes element-wise rather than being squeezed into an integer.
   */
  private fun initializePackedStruct(
    builder: XcfaBuilder,
    type: CStruct,
    unitType: (Int) -> CComplexType,
    initExpr: CInitializerList,
    initStmtList: MutableList<XcfaLabel>,
    globalDeclaration: Expr<*>,
    firstCell: Int = 0,
    storageGiven: Boolean = false,
  ) {
    val initExprs = elementPositions(initExpr)
    val slotOf = { field: Int -> type.slotOf(type.fields[field].get1())!! }
    for (unit in 0 until type.unitCount) {
      val cellType = unitType(unit)
      val offset = offsetLiteral((firstCell + unit).toLong())
      val cell = Dereference(globalDeclaration, offset, cellType.smtType)
      parseContext.metadata.create(cell, "cType", cellType)
      val members = type.fields.indices.filter { slotOf(it).unitIndex() == unit }
      if (members.size == 1 && !slotOf(members[0]).bitfield()) {
        initializeGlobalVariable(
          builder,
          cell,
          initStmtList,
          initExprs[members[0]],
          storageGiven = storageGiven,
        )
        continue
      }
      // Fold onto zero rather than onto a read of the cell: the object was just created, and none
      // of its cells is assigned before this point.
      var value: Expr<*> = cellType.nullValue
      for (field in members) {
        val element = initExprs[field] ?: continue
        val slot = slotOf(field)
        value =
          BitfieldSlice.write(
            value,
            cellType.castTo(element.expression),
            slot.bitOffset(),
            slot.width(),
          )
      }
      initStmtList.add(AssignStmtLabel(cell, cellType.castTo(value)))
    }
  }

  /** The position a designated element writes, or null for take-the-next-slot. */
  private fun designatedIndex(designator: java.util.Optional<CStatement>): Int? =
    designator.map { (it.expression as IntLitExpr).value.toInt() }.orElse(null)

  /**
   * Whether [declaration] only *declares* its object, leaving the definition -- and anything the
   * definition alone fixes, such as an array's extent -- to another translation unit. That is
   * `extern` with no initializer, and nothing else: `extern T a[] = {...}` at file scope *is* the
   * definition (C17 6.9.2p1), and a bare `T a[];` is a tentative definition this file completes.
   */
  private fun declaredElsewhere(declaration: CDeclaration?): Boolean =
    declaration?.type?.isExtern == true && declaration.initExpr == null

  private fun getArraySize(type: CArray, initExpr: CStatement?, declaration: CDeclaration?): Int {
    if (type.arrayDimension == null) {
      if (initExpr is CInitializerList) {
        // `[9] = x` extends the array: the size is the highest written position + 1.
        return initExpr.statements
          .mapIndexed { i, it -> designatedIndex(it.get1()) ?: i }
          .maxOrNull()
          ?.plus(1) ?: 0
      } else {
        // Name the declaration. `CArray` has no toString of its own, so this used to print
        // `...compound.CArray@1f9ba906`, which says nothing about which declaration is at fault --
        // and, being long, was what the benchmark's status column truncated on, which is how a
        // 112-run family stayed untriaged. The declaration's own type and name are the C text.
        val what =
          declaration?.let { "`${it.type} ${it.name}[]`" }
            ?: "this array of ${type.embeddedType.javaClass.simpleName}"
        throw UnsupportedFrontendElementException(
          "Array with unspecified size must have initializer list: the extent of $what can" +
            " be inferred only from a brace initializer, and the declaration has" +
            " ${if (initExpr == null) "none" else "a ${initExpr.javaClass.simpleName} instead"}."
        )
      }
    }
    // No castTo here: only the literal's value is needed, and the dimension expression may be
    // typed for the wrong arithmetic (types registered by the early typedef pass carry
    // default-arithmetic literals; casting one with the bitvector visitor throws).
    val bounds = ExprUtils.simplify(type.arrayDimension.expression)
    checkState(
      bounds is IntLitExpr || bounds is BvLitExpr,
      "Only IntLit and BvLit expression expected here.",
    )
    val literalValue =
      if (bounds is IntLitExpr) bounds.value.toInt()
      else BvUtils.neutralBvLitExprToBigInteger(bounds as BvLitExpr).toInt()
    return literalValue
  }

  override fun visit(statement: CAssignment, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val lValue = statement.getlValue()
    val rValue = statement.getrValue()
    var initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    var xcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    val location = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(location)
    initLoc = rValue.accept(this, ParamPack(builder, initLoc, breakLoc, continueLoc, returnLoc))
    // A local union's initializer (see FunctionVisitor#initializeObject), written as a global's.
    val unionType = (CComplexType.getType(lValue, parseContext) as? CStruct)?.takeIf { it.isUnion }
    if (rValue is CInitializerList && unionType != null) {
      val labels = mutableListOf<XcfaLabel>()
      initializeUnion(unionType, lValue, rValue, labels)
      val label = SequenceLabel(labels, metadata = getMetadata(statement))
      builder.addEdge(XcfaEdge(initLoc, location, label, metadata = getMetadata(statement)))
      return location
    }
    val rExpression = statement.getrExpression()
    // Assigning to a packed bitfield writes only its own bits: read the shared cell, splice the
    // new value in, and store the cell back. Without this the neighbouring fields in the same
    // storage unit would be clobbered.
    val bitfieldCell =
      parseContext.metadata.getMetadataValue(lValue, BitfieldSlice.CELL).orElse(null)
        as? Dereference<*, *, *>
    // The metadata is identity-keyed and does not survive the lvalue being rebuilt, which is what
    // happens to every bitfield store in the intel-tdx-module sources. Recover the cells from the
    // expression's shape instead; see [structuralBitfieldWrites].
    val structuralWrites = if (bitfieldCell == null) structuralBitfieldWrites(lValue) else null
    // Assigning to a byte-laid-out union member (AD7, the intractable half -- see
    // ExpressionVisitor#byteScalarRead): unlike a bitfield there is no single cell to
    // read-modify-write, so the right-hand side is split into its own one-byte cells and each is
    // written outright to the union's own byte-cell array. A single unsigned byte never reaches
    // here -- it is a bare Dereference (see ByteUnionSlice#WIDTH), handled by the ordinary
    // `is Dereference` branch below like any other scalar lvalue.
    val byteUnionBase =
      parseContext.metadata.getMetadataValue(lValue, ByteUnionSlice.BASE).orElse(null) as? Expr<*>
    val label: XcfaLabel =
      if (byteUnionBase != null) {
        val byteOffset =
          parseContext.metadata.getMetadataValue(lValue, ByteUnionSlice.OFFSET).orElseThrow()
            as Expr<*>
        val widthBytes =
          (parseContext.metadata.getMetadataValue(lValue, ByteUnionSlice.WIDTH).orElseThrow()
              as Number)
            .toInt()
        val cellCType = CUnsignedChar(null, parseContext)
        val castRExpression = CComplexType.getType(lValue, parseContext).castTo(rExpression)
        val byteValues = ByteUnionSlice.toBytes(castRExpression, widthBytes)
        val op = cast(byteUnionBase, byteUnionBase.type)
        val indexType = CComplexType.getUnsignedLong(parseContext)
        val writes =
          (0 until widthBytes).map { j ->
            val off =
              if (j == 0) cast(byteOffset, op.type)
              else
                AbstractExprs.Add(
                  cast(byteOffset, op.type),
                  cast(indexType.getValue(j.toString()), op.type),
                )
            val deref = Dereference(op, cast(off, op.type), cellCType.smtType)
            parseContext.metadata.create(deref, "cType", CPointer(null, cellCType, parseContext))
            StmtLabel(MemoryAssignStmt.create(deref, cast(byteValues[j], deref.type)))
          }
        SequenceLabel(writes, metadata = getMetadata(statement))
      } else if (structuralWrites != null) {
        val memberType = CComplexType.getType(lValue, parseContext)
        val fieldValue = memberType.castTo(rExpression)
        val writes =
          structuralWrites.map { w ->
            val cellType = cellSpliceType(w.cell, CComplexType.getType(w.cell, parseContext))
            val cellBv = cellType.smtType as BvType
            @Suppress("UNCHECKED_CAST") val valueBv = fieldValue as Expr<BvType>
            // The slice of the stored value that lands in this cell, moved into the cell's low
            // bits so that BitfieldSlice.write can place it at the cell's own offset.
            val slice =
              BvExprs.ZExt(
                BvExprs.Extract(
                  valueBv,
                  IntExprs.Int(w.valueOffset),
                  IntExprs.Int(w.valueOffset + w.width),
                ),
                cellBv,
              )
            val newCell = BitfieldSlice.write(w.cell, slice, w.cellOffset, w.width)
            val op = cast(w.cell.array, w.cell.array.type)
            val offset = cast(w.cell.offset, op.type)
            val deref = Dereference(op, offset, cellBv)
            parseContext.metadata.create(deref, "cType", CPointer(null, cellType, parseContext))
            StmtLabel(MemoryAssignStmt.create(deref, cast(newCell, deref.type)))
          }
        SequenceLabel(writes, metadata = getMetadata(statement))
      } else if (bitfieldCell != null) {
        val bitOffset =
          (parseContext.metadata.getMetadataValue(lValue, BitfieldSlice.OFFSET).orElseThrow()
              as Number)
            .toInt()
        val fieldWidth =
          (parseContext.metadata.getMetadataValue(lValue, BitfieldSlice.WIDTH).orElseThrow()
              as Number)
            .toInt()
        val cellType =
          cellSpliceType(bitfieldCell, CComplexType.getType(bitfieldCell, parseContext))
        // A floating-point union member: the value spliced in is the right-hand side's raw IEEE
        // bit pattern, not an integer cast of it. For a full-width float, offset 0 and width ==
        // cell width, so the splice replaces the whole cell.
        val isIeeeFloat =
          parseContext.metadata.getMetadataValue(lValue, BitfieldSlice.IEEE_FLOAT).isPresent
        val memberType = CComplexType.getType(lValue, parseContext)
        val memberValue = memberType.castTo(rExpression)
        val fpBits =
          if (isIeeeFloat) ieeeBitsOf(builder, memberValue, memberType, getMetadata(statement))
          else null
        // Convert to the member's own type first: a `_Bool` member stored in a wider cell must
        // take `x != 0`, not the low bit of `x`.
        val spliced = fpBits?.first ?: cellType.castTo(memberValue)
        val newCell = BitfieldSlice.write(bitfieldCell, spliced, bitOffset, fieldWidth)
        val op = cast(bitfieldCell.array, bitfieldCell.array.type)
        val offset = cast(bitfieldCell.offset, op.type)
        val deref = Dereference(op, offset, cellType.smtType)
        parseContext.metadata.create(deref, "cType", CPointer(null, cellType, parseContext))
        val write =
          StmtLabel(
            MemoryAssignStmt.create(deref, cast(newCell, deref.type)),
            metadata = getMetadata(statement),
          )
        if (fpBits == null) write
        else SequenceLabel(fpBits.second + write, metadata = getMetadata(statement))
      } else
      // Dispatch on the lvalue with its width/sign wrappers PEELED. An integer promotion or a
      // signedness change can leave a `BvPosExpr`/`BvSignChangeExpr` (both `PosExpr`), or a
      // `BvZExt`/`BvSExt`, sitting on the left-hand side; none of them names different storage,
      // so the assignment belongs to whatever is underneath. Peeling here rather than at
      // `lValue`'s binding is deliberate: the bitfield-write path ABOVE inspects the unpeeled
      // left-hand side, and peeling it there broke the byte-addressed-union and bitfield
      // lowering (4 c2xcfa tests caught it).
      //
      // Dispatching the whole `when` on the peeled form -- rather than handling a couple of
      // shapes in a `PosExpr` branch -- routes a wrapped dereference, a wrapped struct-array
      // element (`AddExpr`) and a wrapped variable each to the branch that already knows how to
      // assign to it.
      when (val target = peelWidthWrappers(lValue)) {
          is Dereference<*, *, *> -> {
            val op = cast(target.array, target.array.type)
            val offset = cast(target.offset, op.type)
            // An aggregate member is a COPY, not a base assignment. A struct- or union-typed
            // member's cell holds the sub-object's own base id (see giveStructObjectStorage), so
            // storing the right-hand side's base here would make the two names denote one object --
            // `h.id = src` followed by a write to `src` was read back through `h.id`. Copy into the
            // storage the cell already points at instead, leaving its base intact. The same check
            // exists on the RefExpr branch below for `t = a[i]`; a member lvalue arrives here.
            val memberType = CComplexType.getType(target, parseContext)
            if (memberType is CStruct && memberType.isCopiedStruct(rExpression)) {
              SequenceLabel(
                aggregateCopy(target, rExpression, memberType, getMetadata(statement))
                  ?: error(unhandledLhs(lValue, target, rExpression)),
                metadata = getMetadata(statement),
              )
            } else {
              val castRExpression =
                memberType.castTo(rExpression.asPointerValue(memberType, parseContext))
              val type = CComplexType.getType(castRExpression, parseContext)

              val deref = Dereference(op, offset, type.smtType)

              val memassign = MemoryAssignStmt.create(deref, castRExpression)

              parseContext.metadata.create(deref, "cType", CPointer(null, type, parseContext))
              StmtLabel(memassign, metadata = getMetadata(statement))
            }
          }

          is RefExpr<*> -> {
            val lhsType = CComplexType.getType(target, parseContext)
            // Resolved, never cast: [copiedStructOrNull] accepts a **pointer to** the aggregate as
            // well as the aggregate itself, so the lvalue's own type is not necessarily the CStruct
            // being copied, so `lhsType as CStruct` threw ClassCastException as soon as a
            // pointer-typed lvalue reached it. The Dereference branch above resolves the type the
            // same way; the two agree.
            val copiedAggregate = lhsType.copiedStructOrNull(rExpression)
            if (copiedAggregate != null) {
              // Checked before the pointer-arithmetic rewrite below, because `t = a[i]` on an array
              // of structs satisfies both: the element is now an offset into the array (`a + i*k`),
              // so it *has* arithmetic, but assigning one struct to another of the same type is a
              // copy, not a pointer assignment. Rewriting it to `t = &a[i]` instead made `t` an
              // alias of the element -- and left it a split variable, which then failed outright on
              // the next bare use of `t`.
              SequenceLabel(
                aggregateCopy(target, rExpression, copiedAggregate, getMetadata(statement))
                  ?: error(unhandledLhs(lValue, target, rExpression)),
                metadata = getMetadata(statement),
              )
            } else if (
              (lhsType is CPointer || lhsType is CArray || lhsType is CStruct) &&
                rExpression !is hu.bme.mit.theta.core.type.anytype.Reference<*, *> &&
                rExpression.hasArithmetic()
            ) {
              // A pointer *value* is an object id: memory is `arrays[base][offset]`, so the offset
              // has nowhere to live in the pointer itself. `p = q + i` is therefore rewritten to
              // `p = &q[i]` (`ref(deref(q, i))`): ReferenceElimination splits `p` into `p_base` /
              // `p_offset` and gives the offset a home, exactly as `*(q + i)` keeps the index at
              // the
              // dereference. This is how CIL spells array and field access (`tmp = base + idx;
              // *tmp`).
              // Only a `pointer + integer(s)` shape is handled; anything else -- a pointer
              // difference,
              // or a pointer buried under a multiply -- is still refused rather than answered
              // wrongly.
              //
              // An already-explicit `&expr` (a bare Reference) is excluded above rather than routed
              // through this rewrite: `asPointerArithReference` finds its *one* base by looking for
              // a
              // pointer/array-typed leaf, but `&u.qwords[0]` on a byte-laid-out union's own base
              // `u`
              // is a CStruct leaf, so it would find none and refuse a perfectly good address purely
              // because of the byte-offset arithmetic nested inside it (see ByteUnionSlice). A
              // Reference is already a complete address value -- built by directMemberAccess's own
              // Dereference, or by `&` elsewhere -- and needs no further reinterpretation here.
              val asReference = rExpression.asPointerArithReference(lhsType, parseContext)
              if (asReference == null && parseContext.memoryModel.flatAddressing()) {
                // Under flat/bytes addressing a pointer *is* a single scalar address, so `p = <ptr
                // arithmetic>` of any shape is just scalar arithmetic -- assign it directly, with
                // no
                // base/offset split and none of the reference rewrite's `pointer + integer(s)`
                // shape
                // restriction (which refuses a pointer difference or a pointer under a multiply,
                // both
                // fine once the address is one scalar). This is what unblocks the pointer
                // arithmetic
                // the intel-tdx-module firmware does that the 2-D model cannot split.
                AssignStmtLabel(
                  target,
                  cast(lhsType.castTo(rExpression), target.type),
                  metadata = getMetadata(statement),
                )
              } else {
                AssignStmtLabel(
                  target,
                  cast(
                    asReference
                      // A *multi-model-only* limitation, not a limitation of the program: the
                      // branch above shows flat addressing assigns any pointer-arithmetic shape
                      // directly, because there a pointer is one scalar address. Reporting it as a
                      // generic frontend failure gave up on the task entirely; throwing the
                      // splitting-specific exception instead lets the CLI transparently rebuild
                      // under `flat` (see ExecuteConfig / XcfaParser, which look for exactly this
                      // exception in the cause chain), which is what already happens for the other
                      // shapes the base/offset split cannot represent.
                      ?: throw UnsupportedPointerSplitException(
                        "Pointer arithmetic not supported: $target = $rExpression"
                      ),
                    target.type,
                  ),
                  metadata = getMetadata(statement),
                )
              }
            } else {
              // TODO: check if assignment to arrays (stack AND heap) are value- or pointer-based
              AssignStmtLabel(
                target,
                cast(lhsType.castTo(rExpression), target.type),
                metadata = getMetadata(statement),
              )
            }
          }

          // `a[i] = t` on an array of structs: the element is an offset into the array (`a + i*k`),
          // so the left-hand side is a sum rather than a variable or a dereference. It still names
          // a
          // struct-shaped region, and assigning a struct to it is a copy -- [subobjectCell] folds
          // the
          // sum back into base and offset for each field.
          is AddExpr<*> -> {
            val copied = CComplexType.getType(target, parseContext).copiedStructOrNull(rExpression)
            if (copied != null) {
              SequenceLabel(
                aggregateCopy(target, rExpression, copied, getMetadata(statement))
                  ?: error(unhandledLhs(lValue, target, rExpression)),
                metadata = getMetadata(statement),
              )
            } else {
              error(unhandledLhs(lValue, target, rExpression))
            }
          }

          else -> {
            error(unhandledLhs(lValue, target, rExpression))
          }
        }

    // Giving a local array its base is the moment its elements can be allocated: a declared array
    // gets that base from the `alloca` the frontend emits at its declaration, and an array is not
    // otherwise assignable in C, so this fires exactly once per array. Elements that are
    // aggregates need objects of their own -- see [allocateArrayElements].
    val lhsType = CComplexType.getType(lValue, parseContext)
    val elementLabels = mutableListOf<XcfaLabel>()
    if (lValue is RefExpr<*> && lhsType is CArray) {
      allocateArrayElements(lValue, lhsType, elementLabels)
    }
    val edgeLabel =
      if (elementLabels.isEmpty()) label
      else SequenceLabel(listOf(label) + elementLabels, metadata = getMetadata(statement))

    xcfaEdge = XcfaEdge(initLoc, location, edgeLabel, metadata = getMetadata(statement))
    builder.addEdge(xcfaEdge)
    return location
  }

  override fun visit(statement: CAssume, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    var xcfaEdge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    val location = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(location)
    val assume =
      StmtLabel(
        statement.assumeStmt,
        choiceType = ChoiceType.NONE,
        metadata = getMetadata(statement),
      )
    val label =
      statement.havocked
        .map<XcfaLabel> {
          val havoc = StmtLabel(HavocStmt.of(it), metadata = getMetadata(statement))
          SequenceLabel(listOf(havoc, assume), metadata = getMetadata(statement))
        }
        .orElse(assume)
    xcfaEdge = XcfaEdge(initLoc, location, label, metadata = getMetadata(statement))
    builder.addEdge(xcfaEdge)
    return location
  }

  override fun visit(statement: CBreak, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    var edge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData)
    builder.addEdge(edge)
    check(breakLoc != null)
    edge = XcfaEdge(initLoc, breakLoc, metadata = EmptyMetaData)
    val unreachableLoc =
      XcfaLocation("Unreachable" + XcfaLocation.uniqueCounter(), metadata = getMetadata(statement))
    builder.addLoc(unreachableLoc)
    builder.addEdge(edge)
    return unreachableLoc
  }

  override fun visit(statement: CCall, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val ret = statement.ret
    val myParams = statement.params
    var initLoc = getLoc(builder, statement.id, EmptyMetaData)
    builder.addLoc(initLoc)
    var xcfaEdge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    val location = getAnonymousLoc(builder, metadata = EmptyMetaData)
    builder.addLoc(location)
    val params: MutableList<Expr<*>> = ArrayList()
    builder.addVar(ret)
    params.add(ret.ref)
    for (cStatement in myParams) {
      initLoc =
        cStatement.accept(this, ParamPack(builder, initLoc, breakLoc, continueLoc, returnLoc))
    }
    val prepLabels: MutableList<XcfaLabel> = ArrayList()
    for (cStatement in myParams) {
      val argExpr = cStatement.expression
      val argType = CComplexType.getType(argExpr, parseContext)
      if (argType is CStruct && !argType.isUnion) {
        val (byValue, prep) = copyStructArgument(builder, argExpr, argType, getMetadata(statement))
        prepLabels.addAll(prep)
        params.add(byValue)
      } else if (
        !parseContext.memoryModel.flatAddressing() &&
          (argType is CPointer || argType is CArray) &&
          argExpr !is hu.bme.mit.theta.core.type.anytype.Reference<*, *> &&
          argExpr.hasArithmetic()
      ) {
        // Passing a pointer is assigning it to the parameter, so it needs the same reading as
        // `p = q + i` (see the assignment above): passed raw, `&a[i]` on an array of structs was
        // the integer `a + i*k`, a base id of no object, and the callee accessed garbage cells.
        params.add(
          argExpr.asPointerArithReference(argType, parseContext)
            ?: throw UnsupportedPointerSplitException("Pointer arithmetic not supported: $argExpr")
        )
      } else {
        params.add(argExpr)
      }
    }
    val call =
      builder.parent
        .getProcedures()
        .find { it.name == statement.functionId }
        ?.let { calledProc -> InvokeLabel(calledProc, params, getMetadata(statement)) }
        ?: InvokeLabel.retFirst(statement.functionId, params, metadata = getMetadata(statement))
    val label =
      if (prepLabels.isEmpty()) call
      else SequenceLabel(prepLabels + call, metadata = getMetadata(statement))
    xcfaEdge = XcfaEdge(initLoc, location, label, metadata = getMetadata(statement))
    builder.addEdge(xcfaEdge)
    return location
  }

  // Labels directly in a switch body are consumed by visit(CSwitch), which gives them their guards.
  override fun visit(statement: CCase, param: ParamPack): XcfaLocation =
    throw UnsupportedFrontendElementException(
      "A case label nested inside a statement of the switch body is not supported"
    )

  override fun visit(statement: CCompound, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    var lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val preStatements = statement.preStatements
    val postStatements = statement.postStatements
    val initLoc = getLoc(builder, statement.id, metadata = EmptyMetaData)
    builder.addLoc(initLoc)
    val (edge, innerStmt) =
      if (
        statement.getcStatementList().size == 1 &&
          (statement.preStatements as? CCompound)?.getcStatementList()?.isNotEmpty() == true
      ) {
        val metadata = getMetadata(statement.getcStatementList()[0])
        Pair(
          XcfaEdge(
            lastLoc,
            initLoc,
            StmtLabel(SkipStmt.getInstance(), metadata = metadata),
            metadata = metadata,
          ),
          statement.getcStatementList()[0],
        )
      } else {
        Pair(XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData), null)
      }
    if (innerStmt != null) alreadyHandledStatements.add(innerStmt)
    builder.addEdge(edge)
    lastLoc = initLoc
    if (preStatements != null)
      lastLoc =
        preStatements.accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
    for (cStatement in statement.getcStatementList()) {
      if (cStatement != null)
        lastLoc =
          cStatement.accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
    }
    if (postStatements != null)
      lastLoc =
        postStatements.accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
    if (innerStmt != null) alreadyHandledStatements.remove(innerStmt)
    return lastLoc
  }

  override fun visit(statement: CContinue, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    var edge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData)
    builder.addEdge(edge)
    check(continueLoc != null)
    edge = XcfaEdge(initLoc, continueLoc, metadata = EmptyMetaData)
    val unreachableLoc: XcfaLocation =
      XcfaLocation("Unreachable" + XcfaLocation.uniqueCounter(), metadata = getMetadata(statement))
    builder.addLoc(unreachableLoc)
    builder.addEdge(edge)
    return unreachableLoc
  }

  // Labels directly in a switch body are consumed by visit(CSwitch), which gives them their guards.
  override fun visit(statement: CDefault, param: ParamPack): XcfaLocation =
    throw UnsupportedFrontendElementException(
      "A default label nested inside a statement of the switch body is not supported"
    )

  override fun visit(statement: CDoWhile, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val body = statement.body
    val guard = statement.guard
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    val endLoc = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val innerEndLoc = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val innerInnerGuard = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val outerInnerGuard = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(endLoc)
    builder.addLoc(innerInnerGuard)
    builder.addLoc(outerInnerGuard)
    builder.addLoc(innerEndLoc)
    builder.addLoc(initLoc)
    var xcfaEdge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    val lastBody = body.accept(this, ParamPack(builder, initLoc, endLoc, innerEndLoc, returnLoc))
    xcfaEdge = XcfaEdge(lastBody, innerEndLoc, metadata = getMetadata(statement))
    builder.addEdge(xcfaEdge)
    val lastPre =
      buildLoopGuard(
        statement,
        statement.variablesAtGuard,
        guard,
        ParamPack(builder, innerEndLoc, null, null, returnLoc),
      )
    // The guard test is re-evaluated on every loop cycle, whereas the `do` statement itself is
    // entered only once. The waypoint location comes from the label's metadata (see
    // TraceToWitness),
    // so the label must carry the body's metadata -- not the whole do-while statement's -- to keep
    // a
    // cycled witness waypoint off the `do` keyword (matching CWhile/CFor).
    val assume =
      StmtLabel(
        Stmts.Assume(
          AbstractExprs.Neq(
            guard.expression,
            CComplexType.getType(guard.expression, parseContext).nullValue,
          )
        ),
        choiceType = ChoiceType.MAIN_PATH,
        metadata = getMetadata(body, fullExprSource = guard),
      )
    xcfaEdge = XcfaEdge(lastPre, innerInnerGuard, assume, metadata = getMetadata(body))
    builder.addEdge(xcfaEdge)
    val assume1 =
      StmtLabel(
        Stmts.Assume(
          AbstractExprs.Eq(
            guard.expression,
            CComplexType.getType(guard.expression, parseContext).nullValue,
          )
        ),
        choiceType = ChoiceType.ALTERNATIVE_PATH,
        metadata = getMetadata(body, fullExprSource = guard),
      )
    xcfaEdge = XcfaEdge(lastPre, outerInnerGuard, assume1, metadata = getMetadata(body))
    builder.addEdge(xcfaEdge)
    val outerLastGuard =
      buildPostStatement(guard, ParamPack(builder, outerInnerGuard, null, null, null))
    val innerLastGuard =
      buildPostStatement(guard, ParamPack(builder, innerInnerGuard, null, null, null))
    xcfaEdge = XcfaEdge(outerLastGuard, endLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    xcfaEdge = XcfaEdge(innerLastGuard, initLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    return endLoc
  }

  override fun visit(statement: CExpr, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    return lastLoc
  }

  override fun visit(statement: CFor, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val increment = statement.increment
    val init = statement.init
    val guard = statement.guard
    val body = statement.body
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    val endLoc = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val endInit = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val startIncrement = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val outerLastTest = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(endLoc)
    builder.addLoc(outerLastTest)
    builder.addLoc(endInit)
    builder.addLoc(initLoc)
    builder.addLoc(startIncrement)
    var xcfaEdge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = getMetadata(statement))
    builder.addEdge(xcfaEdge)
    val lastInit =
      if (init == null) initLoc
      else init.accept(this, ParamPack(builder, initLoc, null, null, returnLoc))
    val lastTest =
      if (guard == null) lastInit
      else
        buildLoopGuard(
          statement,
          statement.variablesAtGuard,
          guard,
          ParamPack(builder, lastInit!!, null, null, returnLoc),
        )
    // The guard-branch edges below are re-traversed on every loop cycle, whereas the `for`
    // statement itself is entered only once. Anchoring them to the body's metadata (as CWhile does)
    // makes a cycled witness waypoint point at the loop body rather than the `for` keyword.
    val bodyMetadata = if (body == null) getMetadata(statement) else getMetadata(body)
    val guardMetadata = getMetadata(body ?: statement, fullExprSource = guard ?: body ?: statement)
    val assume =
      StmtLabel(
        Stmts.Assume(
          if (guard == null) True()
          else
            AbstractExprs.Neq(
              guard.expression,
              CComplexType.getType(guard.expression, parseContext).nullValue,
            )
        ),
        choiceType = ChoiceType.MAIN_PATH,
        metadata = guardMetadata,
      )
    check(lastTest != null)
    xcfaEdge = XcfaEdge(lastTest, endInit, assume, metadata = bodyMetadata)
    builder.addEdge(xcfaEdge)
    val assume1 =
      StmtLabel(
        Stmts.Assume(
          if (guard == null) False()
          else
            AbstractExprs.Eq(
              guard.expression,
              CComplexType.getType(guard.expression, parseContext).nullValue,
            )
        ),
        choiceType = ChoiceType.ALTERNATIVE_PATH,
        metadata = guardMetadata,
      )
    xcfaEdge = XcfaEdge(lastTest, outerLastTest, assume1, metadata = bodyMetadata)
    builder.addEdge(xcfaEdge)
    val innerLastGuard =
      if (guard == null) endInit
      else buildPostStatement(guard, ParamPack(builder, endInit, endLoc, startIncrement, returnLoc))
    val lastBody =
      if (body == null) innerLastGuard
      else body.accept(this, ParamPack(builder, innerLastGuard, endLoc, startIncrement, returnLoc))
    xcfaEdge = XcfaEdge(lastBody, startIncrement, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    if (increment != null) {
      val lastIncrement =
        increment.accept(this, ParamPack(builder, startIncrement, null, null, returnLoc))
      xcfaEdge = XcfaEdge(lastIncrement, lastInit, metadata = EmptyMetaData)
      builder.addEdge(xcfaEdge)
    } else {
      xcfaEdge = XcfaEdge(startIncrement, lastInit, metadata = EmptyMetaData)
      builder.addEdge(xcfaEdge)
    }
    val outerLastGuard =
      if (guard == null) outerLastTest
      else
        buildPostStatement(
          guard,
          ParamPack(builder, outerLastTest, endLoc, startIncrement, returnLoc),
        )
    xcfaEdge = XcfaEdge(outerLastGuard, endLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    return endLoc
  }

  override fun visit(statement: CGoto, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    var edge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = getMetadata(statement))
    builder.addEdge(edge)
    edge =
      XcfaEdge(
        initLoc,
        getLoc(builder, statement.label, metadata = getMetadata(statement)),
        metadata = getMetadata(statement),
      )
    builder.addLoc(getLoc(builder, statement.label, metadata = getMetadata(statement)))
    val unreachableLoc: XcfaLocation =
      XcfaLocation("Unreachable" + XcfaLocation.uniqueCounter(), metadata = getMetadata(statement))
    builder.addLoc(unreachableLoc)
    builder.addEdge(edge)
    return unreachableLoc
  }

  override fun visit(statement: CIf, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val elseStatement = statement.elseStatement
    val body = statement.body
    val guard = statement.guard
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    val endLoc = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val mainBranch = getAnonymousLoc(builder, metadata = getMetadata(statement))
    val elseBranch = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(endLoc)
    builder.addLoc(mainBranch)
    builder.addLoc(elseBranch)
    builder.addLoc(initLoc)
    var xcfaEdge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = getMetadata(statement))
    builder.addEdge(xcfaEdge)
    val endGuard =
      buildWithoutPostStatement(
        guard,
        ParamPack(builder, initLoc, breakLoc, continueLoc, returnLoc),
      )
    val assume =
      StmtLabel(
        Stmts.Assume(
          AbstractExprs.Neq(
            guard.expression,
            CComplexType.getType(guard.expression, parseContext).nullValue,
          )
        ),
        choiceType = ChoiceType.MAIN_PATH,
        metadata = getMetadata(statement, fullExprSource = guard),
      )
    xcfaEdge = XcfaEdge(endGuard, mainBranch, assume, metadata = getMetadata(body))
    builder.addEdge(xcfaEdge)
    val assume1 =
      StmtLabel(
        Stmts.Assume(
          AbstractExprs.Eq(
            guard.expression,
            CComplexType.getType(guard.expression, parseContext).nullValue,
          )
        ),
        choiceType = ChoiceType.ALTERNATIVE_PATH,
        metadata = getMetadata(statement, fullExprSource = guard),
      )
    xcfaEdge = XcfaEdge(endGuard, elseBranch, assume1, metadata = getMetadata(body))
    builder.addEdge(xcfaEdge)
    val mainAfterGuard =
      buildPostStatement(guard, ParamPack(builder, mainBranch, breakLoc, continueLoc, returnLoc))
    val mainEnd =
      body.accept(this, ParamPack(builder, mainAfterGuard, breakLoc, continueLoc, returnLoc))
    if (elseStatement != null) {
      val elseAfterGuard =
        buildPostStatement(guard, ParamPack(builder, elseBranch, breakLoc, continueLoc, returnLoc))
      val elseEnd =
        elseStatement.accept(
          this,
          ParamPack(builder, elseAfterGuard, breakLoc, continueLoc, returnLoc),
        )
      xcfaEdge = XcfaEdge(elseEnd, endLoc, metadata = EmptyMetaData)
      builder.addEdge(xcfaEdge)
    } else {
      val elseAfterGuard =
        buildPostStatement(guard, ParamPack(builder, elseBranch, breakLoc, continueLoc, returnLoc))
      xcfaEdge = XcfaEdge(elseAfterGuard, endLoc, metadata = EmptyMetaData)
      builder.addEdge(xcfaEdge)
    }
    xcfaEdge = XcfaEdge(mainEnd, endLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    return endLoc
  }

  override fun visit(statement: CInitializerList, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    var lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    for (cStatement in statement.statements) {
      lastLoc =
        cStatement
          .get2()
          .accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
    }
    return lastLoc
  }

  override fun visit(statement: CRet, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val expr = statement.expr
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    val xcfaEdge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    val endExpr =
      expr?.accept(this, ParamPack(builder, initLoc, breakLoc, continueLoc, returnLoc)) ?: initLoc
    val endLoc = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(endLoc)
    val key: VarDecl<*> = builder.getParams()[0].first
    check(returnLoc != null)
    val type = CComplexType.getType(key.ref, parseContext)
    val value = (expr?.expression ?: type.nullValue).asPointerValue(type, parseContext)
    val edge =
      XcfaEdge(
        endExpr,
        returnLoc,
        StmtLabel(
          Stmts.Assign(cast(key, key.type), cast(type.castTo(value), key.type)),
          metadata = getMetadata(statement, fullExprSource = expr ?: statement),
        ),
        metadata = getMetadata(statement),
      )
    builder.addEdge(edge)
    return endLoc
  }

  /**
   * `switch (v) case k:` compares the controlling value against each label. C converts the labels
   * to the (promoted) type of the controlling expression, so the two operands may differ in width
   * (`switch` on a `size_t` with `int` labels); comparing them directly asks the core to unify `(Bv
   * 64)` with `(Bv 32)` and throws. Compare in their smallest common type instead.
   */
  private fun switchTestEq(testValue: Expr<*>, caseValue: Expr<*>): Expr<BoolType> {
    val common =
      CComplexType.getSmallestCommonType(
        listOf(
          CComplexType.getType(testValue, parseContext),
          CComplexType.getType(caseValue, parseContext),
        ),
        parseContext,
      )
    return AbstractExprs.Eq(common.castTo(testValue), common.castTo(caseValue))
  }

  override fun visit(statement: CSwitch, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val testValue = statement.testValue
    val body = statement.body
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    val endLoc = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(endLoc)
    val edge: XcfaEdge = XcfaEdge(lastLoc, initLoc, metadata = getMetadata(statement))
    builder.addEdge(edge)
    val endInit =
      buildWithoutPostStatement(
        testValue,
        ParamPack(builder, initLoc, breakLoc, continueLoc, returnLoc),
      )
    Preconditions.checkState(body is CCompound, "Switch body has to be a CompoundStatement!")
    var defaultExpr: Expr<BoolType?>? = True()
    for (cStatement in (body as CCompound).getcStatementList()) {
      for (label in switchLabelChain(cStatement).filterIsInstance<CCase>()) {
        defaultExpr =
          BoolExprs.And(
            defaultExpr,
            BoolExprs.Not(switchTestEq(testValue.expression, label.expr.expression)),
          )
      }
    }
    val hasDefault =
      body.getcStatementList().any { chain -> switchLabelChain(chain).any { it is CDefault } }
    // The labels compare the value of the controlling expression, so as in an `if`, its post
    // statements (the increment of `switch (i++)`) run after the guard.
    val addGuardedEntry = { guard: AssumeStmt, source: CStatement, target: XcfaLocation ->
      val guarded = getAnonymousLoc(builder, metadata = getMetadata(source))
      builder.addLoc(guarded)
      val assume =
        StmtLabel(
          guard,
          choiceType = ChoiceType.MAIN_PATH, // TODO: is this what validators expect for default?
          metadata = getMetadata(source, fullExprSource = testValue),
        )
      builder.addEdge(XcfaEdge(checkNotNull(endInit), guarded, assume, getMetadata(source)))
      val afterGuard =
        buildPostStatement(testValue, ParamPack(builder, guarded, breakLoc, continueLoc, returnLoc))
      builder.addEdge(XcfaEdge(afterGuard, target, metadata = EmptyMetaData))
    }
    var lastLocation: XcfaLocation? = null
    for (cStatement in body.getcStatementList()) {
      val location = getAnonymousLoc(builder, metadata = getMetadata(statement))
      builder.addLoc(location)
      var xcfaEdge: XcfaEdge
      if (lastLocation != null) {
        xcfaEdge = XcfaEdge(lastLocation, location, metadata = EmptyMetaData)
        builder.addEdge(xcfaEdge)
      }
      val chain = switchLabelChain(cStatement)
      for (label in chain.dropLast(1)) {
        val guard =
          if (label is CCase) {
            Stmts.Assume(switchTestEq(testValue.expression, label.expr.expression))
          } else {
            Stmts.Assume(defaultExpr)
          }
        addGuardedEntry(guard, label, location)
      }
      lastLocation =
        chain.last().accept(this, ParamPack(builder, location, endLoc, continueLoc, returnLoc))
    }
    if (lastLocation != null) {
      val xcfaEdge: XcfaEdge = XcfaEdge(lastLocation, endLoc, metadata = EmptyMetaData)
      builder.addEdge(xcfaEdge)
    }
    if (!hasDefault) {
      // No label matching means the whole body is skipped.
      addGuardedEntry(Stmts.Assume(defaultExpr), statement, endLoc)
    }
    return endLoc
  }

  /** The labels of [statement], outermost first, then the statement they label. */
  private fun switchLabelChain(statement: CStatement): List<CStatement> =
    generateSequence(statement) { (it as? CCase)?.statement ?: (it as? CDefault)?.statement }
      .toList()

  override fun visit(statement: CWhile, param: ParamPack): XcfaLocation {
    val builder: XcfaProcedureBuilder = param.builder
    val lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val guard = statement.guard
    val body = statement.body
    var initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    var xcfaEdge: XcfaEdge =
      XcfaEdge(
        lastLoc,
        initLoc,
        label = StmtLabel(SkipStmt.getInstance(), metadata = getMetadata(statement)),
        metadata = getMetadata(statement),
      )
    builder.addEdge(xcfaEdge)
    val endLoc = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(endLoc)
    val outerBeforeGuard = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(outerBeforeGuard)
    val innerLoop = getAnonymousLoc(builder, metadata = getMetadata(statement))
    builder.addLoc(innerLoop)
    val testEndLoc =
      buildLoopGuard(
        statement,
        statement.variablesAtGuard,
        guard,
        ParamPack(builder, initLoc, null, null, returnLoc),
      )
    val assume =
      StmtLabel(
        Assume(
          AbstractExprs.Neq(
            guard.expression,
            CComplexType.getType(guard.expression, parseContext).nullValue,
          )
        ),
        choiceType = ChoiceType.MAIN_PATH,
        metadata = getMetadata(body, fullExprSource = guard),
      )
    xcfaEdge = XcfaEdge(testEndLoc, innerLoop, assume, metadata = getMetadata(body))
    builder.addEdge(xcfaEdge)
    val assume1 =
      StmtLabel(
        Assume(
          AbstractExprs.Eq(
            guard.expression,
            CComplexType.getType(guard.expression, parseContext).nullValue,
          )
        ),
        choiceType = ChoiceType.ALTERNATIVE_PATH,
        metadata = getMetadata(body, fullExprSource = guard),
      )
    xcfaEdge = XcfaEdge(testEndLoc, outerBeforeGuard, assume1, metadata = getMetadata(body))
    builder.addEdge(xcfaEdge)
    val lastGuard =
      buildPostStatement(guard, ParamPack(builder, innerLoop, endLoc, initLoc, returnLoc))
    val lastBody = body.accept(this, ParamPack(builder, lastGuard, endLoc, initLoc, returnLoc))
    xcfaEdge = XcfaEdge(lastBody, initLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    val outerLastGuard =
      buildPostStatement(guard, ParamPack(builder, outerBeforeGuard, null, null, null))
    xcfaEdge = XcfaEdge(outerLastGuard, endLoc, metadata = EmptyMetaData)
    builder.addEdge(xcfaEdge)
    return endLoc
  }

  private fun buildWithoutPostStatement(cStatement: CStatement, param: ParamPack): XcfaLocation {
    Preconditions.checkState(
      cStatement is CCompound,
      "Currently only CCompounds have pre- and post statements!",
    )
    val statement = cStatement as CCompound
    val builder: XcfaProcedureBuilder = param.builder
    var lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val preStatements = statement.preStatements
    val postStatements = statement.postStatements
    val cStatementList = statement.getcStatementList()
    val initLoc = getLoc(builder, statement.id, metadata = getMetadata(statement))
    builder.addLoc(initLoc)
    val edge = XcfaEdge(lastLoc, initLoc, metadata = getMetadata(statement))
    builder.addEdge(edge)
    lastLoc = initLoc
    if (preStatements != null)
      lastLoc =
        preStatements.accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
    for (i in 0 until cStatementList.size - 1) {
      val stmt = cStatementList[i]
      if (stmt != null)
        lastLoc = stmt.accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
    }
    if (cStatementList.size == 0) return lastLoc
    val lastStatement = cStatementList[cStatementList.size - 1]
    lastLoc =
      if (postStatements == null) {
        buildWithoutPostStatement(
          lastStatement,
          ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc),
        )
      } else {
        lastStatement.accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
      }
    return lastLoc
  }

  private fun buildPostStatement(cStatement: CStatement, param: ParamPack): XcfaLocation {
    Preconditions.checkState(
      cStatement is CCompound,
      "Currently only CCompounds have pre- and post statements!",
    )
    val statement = cStatement as CCompound
    val builder: XcfaProcedureBuilder = param.builder
    var lastLoc = param.lastLoc
    val breakLoc = param.breakLoc
    val continueLoc = param.continueLoc
    val returnLoc = param.returnLoc
    val preStatements = statement.preStatements
    val postStatements = statement.postStatements
    val cStatementList = statement.getcStatementList()
    lastLoc =
      if (postStatements != null)
        postStatements.accept(this, ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc))
      else
        buildPostStatement(
          cStatementList[cStatementList.size - 1],
          ParamPack(builder, lastLoc, breakLoc, continueLoc, returnLoc),
        )
    return lastLoc
  }

  class ParamPack(
    builder: XcfaProcedureBuilder,
    lastLoc: XcfaLocation,
    breakLoc: XcfaLocation?,
    continueLoc: XcfaLocation?,
    returnLoc: XcfaLocation?,
  ) {

    val builder: XcfaProcedureBuilder
    val lastLoc: XcfaLocation
    val breakLoc: XcfaLocation?
    val continueLoc: XcfaLocation?
    val returnLoc: XcfaLocation?

    init {
      this.builder = builder
      this.lastLoc = lastLoc
      this.breakLoc = breakLoc
      this.continueLoc = continueLoc
      this.returnLoc = returnLoc
    }
  }

  override fun visit(statement: CNullStatement, param: ParamPack): XcfaLocation {
    return param.lastLoc
  }
}

/**
 * This expression as the value of a pointer of type [type]. Under the cell models a pointer sum
 * names no object, so it has to be a reference, which keeps the base and the offset apart.
 */
private fun Expr<*>.asPointerValue(type: CComplexType, parseContext: ParseContext): Expr<*> {
  if (
    parseContext.memoryModel.flatAddressing() ||
      (type !is CPointer && type !is CArray) ||
      this is hu.bme.mit.theta.core.type.anytype.Reference<*, *> ||
      !hasArithmetic()
  )
    return this
  return asPointerArithReference(type, parseContext)
    ?: throw UnsupportedPointerSplitException("Pointer arithmetic not supported: $this")
}

private fun Expr<*>.hasArithmetic(): Boolean =
  when (this) {
    is AddExpr -> true
    is SubExpr -> true
    is DivExpr -> true
    is MulExpr -> true
    // A Dereference is a value *loaded* from a cell, not a pointer-arithmetic result: the
    // arithmetic in its own offset is how the cell is addressed, and reading `p = *(q + i)` (i.e.
    // `p = deref(q, i)`) as `p = &q[i]` would rebuild the load into `ref(deref(q, deref(0, i)))`,
    // dereferencing a bogus base. The loaded value is already whatever pointer sat in the cell, so
    // stop here rather than descending into the addressing arithmetic.
    is Dereference<*, *, *> -> false
    else -> ops.any { it.hasArithmetic() }
  }

/**
 * Every pointer/array-typed leaf reachable in this expression (a pointer *value*, i.e. a base). A
 * loaded pointer is such a value itself: the variables addressing its cell say nothing about the
 * object it points to.
 */
private fun Expr<*>.pointerLeaves(parseContext: ParseContext): List<Expr<*>> {
  if (this is RefExpr<*> || this is Dereference<*, *, *>) {
    return when (CComplexType.getType(this, parseContext)) {
      is CPointer,
      is CArray -> listOf(this)
      else ->
        if (this is Dereference<*, *, *>) listOf()
        else ops.flatMap { it.pointerLeaves(parseContext) }
    }
  }
  return ops.flatMap { it.pointerLeaves(parseContext) }
}

/**
 * Whether every addition or subtraction on the way to [base] steps over elements of [elemType]. A
 * cast around a sum changes no address, so `(void *)&a[i]` passes while `(T *)((char *)p + k)` does
 * not, whatever its outermost type says.
 */
private fun Expr<*>.stepsOver(
  elemType: CComplexType,
  base: Expr<*>,
  parseContext: ParseContext,
): Boolean {
  if (this == base) return true
  if (this is AddExpr || this is SubExpr) {
    val step = (CComplexType.getType(this, parseContext) as? CPointer)?.embeddedType
    if (step != null && !step.sameElementAs(elemType)) return false
  }
  return ops.all { it.stepsOver(elemType, base, parseContext) }
}

/** This expression with every occurrence of [target] replaced by [replacement]. */
@Suppress("UNCHECKED_CAST")
private fun <T : Type> Expr<T>.replaceExpr(target: Expr<*>, replacement: Expr<*>): Expr<T> =
  if (this == target) replacement as Expr<T>
  else this.withOps(this.ops.map { (it as Expr<Type>).replaceExpr(target, replacement) }) as Expr<T>

/**
 * Whether pointers to these two types step over the same elements: any two scalars (one cell each),
 * or equal aggregates. Pointers are scalars too. A `void *` steps over bytes, not over cells.
 */
private fun CComplexType.sameElementAs(other: CComplexType): Boolean {
  fun CComplexType.aggregate() = this is CStruct || this is CArray
  return when {
    this is CVoid || other is CVoid -> false
    aggregate() || other.aggregate() -> this == other
    else -> true
  }
}

/**
 * Reads a `pointer + integer(s)` expression as the address of an element -- `q + i` as `&q[i]`,
 * i.e. `ref(deref(q, i))` -- so it can be assigned to a pointer variable through
 * [hu.bme.mit.theta.xcfa.passes.ReferenceElimination]'s base/offset split. Subtraction arrives here
 * as `q + (-i)` (the frontend lowers `-` to `+ neg`), so it is covered too, and the arithmetic may
 * be wrapped in the bitvector casts CIL emits (`bvadd (extract q 0 32) i`).
 *
 * The pointer is the one pointer-typed leaf; the offset is the whole expression with that leaf set
 * to zero (so any surrounding casts and constants are preserved). Returns null when the shape is
 * not a single pointer plus an index -- a pointer difference, or no pointer at all -- so the caller
 * refuses it rather than answering wrongly.
 */
@Suppress("UNCHECKED_CAST")
private fun Expr<*>.asPointerArithReference(
  ptrType: CComplexType,
  parseContext: ParseContext,
): Expr<*>? {
  val leaves = pointerLeaves(parseContext)
  if (leaves.size != 1) return null
  val base = leaves[0]
  if (base is hu.bme.mit.theta.core.type.anytype.Reference<*, *>) return null
  val elemType =
    when (val baseType = CComplexType.getType(base, parseContext)) {
      is CPointer -> baseType.embeddedType
      is CArray -> baseType.embeddedType
      else -> return null
    }
  if (elemType is CVoid) return null
  // The index counts elements of the arithmetic's own pointee: in `(char *)p - k` that is bytes,
  // not
  // elements of `p`'s pointee, so reading it as `&p[-k]` lands in the wrong cell. Such a step is
  // refused.
  if (!stepsOver(elemType, base, parseContext)) return null
  // The net index: the arithmetic with the pointer contribution removed. Cast to a *signed* long so
  // subtraction (which arrives as `+ (-i)`) and the accumulated offset of chained arithmetic
  // compose
  // to the right value rather than to `2^w - i` under unbounded-integer arithmetic.
  val zeroedBase = CComplexType.getType(base, parseContext).nullValue
  val offset = (this as Expr<Type>).replaceExpr(base, zeroedBase)
  val index = CComplexType.getSignedLong(parseContext).castTo(offset)
  val deref = Dereference(base as Expr<Type>, index as Expr<Type>, elemType.smtType)
  parseContext.metadata.create(deref, "cType", CPointer(null, elemType, parseContext))
  val ref = Reference(deref, ptrType.smtType)
  parseContext.metadata.create(ref, "cType", ptrType)
  return ref
}
