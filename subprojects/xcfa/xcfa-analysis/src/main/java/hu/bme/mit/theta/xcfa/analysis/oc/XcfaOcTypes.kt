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
package hu.bme.mit.theta.xcfa.analysis.oc

import hu.bme.mit.theta.analysis.algorithm.oc.*
import hu.bme.mit.theta.core.decl.IndexedConstDecl
import hu.bme.mit.theta.core.model.ImmutableValuation
import hu.bme.mit.theta.core.model.Valuation
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.LitExpr
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.bvtype.BvAddExpr
import hu.bme.mit.theta.core.type.bvtype.BvLitExpr
import hu.bme.mit.theta.core.type.bvtype.BvType
import hu.bme.mit.theta.core.type.inttype.IntAddExpr
import hu.bme.mit.theta.core.type.inttype.IntLitExpr
import hu.bme.mit.theta.core.utils.BvUtils
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.javasmt.JavaSMTSolverFactory
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.ErrorDetection.DATA_RACE
import hu.bme.mit.theta.xcfa.ErrorDetection.ERROR_LOCATION
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.passes.concurrency.C11Fence
import java.math.BigInteger
import org.sosy_lab.java_smt.SolverContextFactory.Solvers.Z3

@Suppress("unused")
enum class OcDecisionProcedureType(
  /** The checker of a preserved program order; SC if the flag is set. */
  internal val checker: (SolverFactory, Boolean) -> OcChecker<E>,
  internal val supportsProperty: (ErrorDetection, Boolean) -> Boolean,
) {

  IDL(
    { solver, isSc -> IDLOcChecker(solver, isSc) },
    { property, isSc -> property == ERROR_LOCATION || (property == DATA_RACE && isSc) },
  ),
  BASIC({ solver, _ -> BasicOcChecker(solver) }, { property, _ -> property == ERROR_LOCATION }),
  // The propagator API is implemented by JavaSMT; the CLI requires `Z3:new` for this procedure.
  PROPAGATOR(
    { _, _ -> UserPropagatorOcChecker(JavaSMTSolverFactory.create(Z3, arrayOf())) },
    { property, _ -> property == ERROR_LOCATION },
  ),
}

internal class XcfaEvent(
  const: IndexedConstDecl<*>,
  type: EventType,
  guard: Set<Expr<BoolType>>,
  pid: Int,
  val edge: XcfaEdge,
  clkId: Int = uniqueClkId(),
  val array: Expr<*>? = null,
  val offset: Expr<*>? = null,
  val id: Int = uniqueId(),
) : Event(const, type, guard, pid, clkId) {

  private var arrayStatic: LitExpr<*>? = null
  private var offsetStatic: LitExpr<*>? = null
  private var arrayLit: LitExpr<*>? = null
  private var offsetLit: LitExpr<*>? = null

  /**
   * Over-approximated address values from [XcfaOcValueAnalysis]; null when anything is possible.
   */
  var arrayValues: Set<LitExpr<*>>? = null
    set(value) {
      field = value
      if (value?.size == 1) arrayStatic = value.first()
    }

  var offsetValues: Set<LitExpr<*>>? = null
    set(value) {
      field = value
      if (value?.size == 1) offsetStatic = value.first()
    }

  var inAtomicBlock: Boolean = false

  var raceCandidate: Boolean = false

  /** The C11 fence this event stands for (a write of [C11_FENCE]). */
  var c11Fence: C11Fence? = null

  /** A write that may not happen while the events program-order after it do. */
  var conditional: Boolean = false

  /** An access of a mutex's ownership cell stored in memory, which locking synchronizes on. */
  var mutexCell: Boolean = false

  /** A memory access that may access atomic data (which has no access mode). */
  var atomicCell: Boolean = false

  /** An access of an `_Atomic` variable, which is `seq_cst` without a tag. */
  var atomicVar: Boolean = false

  init {
    check((array == null && offset == null) || (array != null && offset != null)) {
      "Array and offset expressions must be both null or both non-null."
    }
    arrayStatic = tryOrNull { array?.eval(ImmutableValuation.empty()) }
    offsetStatic = tryOrNull { offset?.eval(ImmutableValuation.empty()) }
  }

  companion object {

    private var idCnt: Int = 0
    private var clkCnt: Int = 0

    private fun uniqueId(): Int = idCnt++

    internal fun uniqueClkId(): Int = clkCnt++

    internal fun resetIds() {
      idCnt = 0
      clkCnt = 0
      resetClkSize()
    }

    /** The unconstrained initial write of each memory partition (see `XcfaToEventGraph`). */
    internal var memoryGarbages: Set<IndexedConstDecl<*>> = setOf()
  }

  // A (memory) event is only considered enabled if the array and offset expressions are also known
  override fun enabled(valuation: Valuation): Boolean? {
    when (val e = super.enabled(valuation)) {
      null,
      false -> return e
      true -> {
        if (array != null) {
          arrayLit = tryOrNull { array.eval(valuation) }
          if (arrayLit == null) return null
        }
        if (offset != null) {
          offsetLit = tryOrNull { offset.eval(valuation) }
          if (offsetLit == null) return null
        }
        return true
      }
    }
  }

  override fun sameMemory(other: Event): Boolean {
    other as XcfaEvent
    if (!super.sameMemory(other)) return false
    // (the partition is already known to be the same: super compares the declarations)
    if (const in memoryGarbages || other.const in memoryGarbages) return true
    if (arrayLit != other.arrayLit) return false
    if (offsetLit != other.offsetLit) return false
    return potentialSameMemory(other)
  }

  override fun potentialSameMemory(other: Event): Boolean {
    other as XcfaEvent
    if (!super.sameMemory(other)) return false
    if (const in memoryGarbages || other.const in memoryGarbages) return true
    if (arrayStatic != null && other.arrayStatic != null && arrayStatic != other.arrayStatic)
      return false
    if (offsetStatic != null && other.offsetStatic != null && offsetStatic != other.offsetStatic)
      return false
    if (distinctDisplacements(other)) return false
    return valuesMeet(other)
  }

  /** Whether [other] certainly accesses the same address (in the same partition). */
  fun sameAddress(other: XcfaEvent): Boolean =
    const !in memoryGarbages &&
      other.const !in memoryGarbages &&
      arrayStatic != null &&
      arrayStatic == other.arrayStatic &&
      offsetStatic != null &&
      offsetStatic == other.offsetStatic

  // null also when the term reads a variable (see distinctDisplacements)
  private val offsetSplit by lazy {
    offset?.splitDisplacement()?.takeIf { (base, _) ->
      base.all { ExprUtils.getVars(it).isEmpty() }
    }
  }

  /**
   * Whether the two addresses are the same term plus different constants, as the bytes of one
   * object, or two members reached through one pointer, are. The term must be over constants only:
   * an SSA constant has one value per execution, a variable may differ between the two events.
   */
  private fun distinctDisplacements(other: XcfaEvent): Boolean {
    if (array == null || array != other.array) return false
    val (base, displacement) = offsetSplit ?: return false
    val (otherBase, otherDisplacement) = other.offsetSplit ?: return false
    if (base != otherBase) return false
    val difference = displacement - otherDisplacement
    val type = offset!!.type
    return if (type is BvType) difference.mod(BigInteger.TWO.pow(type.size)) != BigInteger.ZERO
    else difference != BigInteger.ZERO
  }

  private fun valuesMeet(other: XcfaEvent): Boolean =
    arrayValues.meets(other.arrayValues) && offsetValues.meets(other.offsetValues)

  private fun Set<LitExpr<*>>?.meets(other: Set<LitExpr<*>>?): Boolean =
    this == null || other == null || any { it in other }

  override fun interferenceCond(other: Event): Expr<BoolType>? {
    other as XcfaEvent
    array ?: return null
    other.array ?: return null
    if (!valuesMeet(other)) return null

    var arrayEq: Expr<BoolType>? = Eq(array, other.array)
    if (arrayStatic != null && other.arrayStatic != null) {
      if (arrayStatic != other.arrayStatic) return null
      arrayEq = null
    }

    var offsetEq: Expr<BoolType>? = Eq(offset, other.offset)
    if (offsetStatic != null && other.offsetStatic != null) {
      if (offsetStatic != other.offsetStatic) return null
      offsetEq = null
    }

    return listOfNotNull(arrayEq, offsetEq).toAnd()
  }
}

@Suppress("UNCHECKED_CAST")
internal val Reason.from: E
  get() =
    when (this) {
      is RelationReason<*> -> (this as RelationReason<E>).relation.from
      is WriteSerializationReason<*> -> (this as WriteSerializationReason<E>).w
      is FromReadReason<*> -> (this as FromReadReason<E>).rf.to
      else -> error("Unsupported reason type.")
    }

@Suppress("UNCHECKED_CAST")
internal val Reason.to: E
  get() =
    when (this) {
      is RelationReason<*> -> (this as RelationReason<E>).relation.to
      is WriteSerializationReason<*> -> (this as WriteSerializationReason<E>).rf.from
      is FromReadReason<*> -> (this as FromReadReason<E>).w
      else -> error("Unsupported reason type.")
    }

/** [this] as a term plus a literal displacement (0 if there is none); null if it is a literal. */
private fun Expr<*>.splitDisplacement(): Pair<List<Expr<*>>, BigInteger>? {
  val ops =
    when (this) {
      is BvAddExpr -> this.ops
      is IntAddExpr -> this.ops
      is LitExpr<*> -> return null
      else -> return Pair(listOf(this), BigInteger.ZERO)
    }
  val literals = ops.filterIsInstance<LitExpr<*>>()
  val rest = ops.filter { it !is LitExpr<*> }
  if (rest.isEmpty()) return null
  val displacement =
    literals.sumOf {
      when (it) {
        is BvLitExpr -> BvUtils.neutralBvLitExprToBigInteger(it)
        is IntLitExpr -> it.value
        else -> return null
      }
    }
  return Pair(rest, displacement)
}
