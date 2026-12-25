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
package hu.bme.mit.theta.xcfa.passes

import hu.bme.mit.theta.core.decl.Decl
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.*
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.type.anytype.Dereference
import hu.bme.mit.theta.core.type.anytype.RefExpr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.core.utils.TypeUtils.cast
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import java.util.*

/**
 * Splits the edge around the labels [function] accepts. A label that is not a [SequenceLabel]
 * counts as a sequence of one: inlining and recursion expansion leave such edges behind.
 */
fun XcfaEdge.splitIf(function: (XcfaLabel) -> Boolean): List<XcfaEdge> {
  val newLabels = ArrayList<SequenceLabel>()
  var current = ArrayList<XcfaLabel>()

  val singleMetadata = {
    var metadata: MetaData = EmptyMetaData
    current.forEach { c ->
      if (c.metadata != EmptyMetaData) {
        if (metadata != EmptyMetaData && metadata != c.metadata) {
          metadata = EmptyMetaData
          return@forEach
        }
        metadata = c.metadata
      }
    }
    metadata
  }

  for (label in label.getFlatLabels()) {
    if (function(label)) {
      if (current.isNotEmpty()) {
        newLabels.add(SequenceLabel(current, singleMetadata()))
        current = ArrayList()
      }
      newLabels.add(SequenceLabel(listOf(label), label.metadata))
    } else {
      current.add(label)
    }
  }
  if (current.isNotEmpty()) newLabels.add(SequenceLabel(current, singleMetadata()))

  val locations = ArrayList<XcfaLocation>()
  locations.add(source)
  for (i in 2..(newLabels.size)) { // potentially metadata is off-by-one (i-2 might be suitable?)
    locations.add(
      XcfaLocation("loc" + XcfaLocation.uniqueCounter(), metadata = newLabels[i - 1].metadata)
    )
  }
  locations.add(target)

  val newEdges = ArrayList<XcfaEdge>()
  for ((i, label) in newLabels.withIndex()) {
    newEdges.add(XcfaEdge(locations[i], locations[i + 1], label, label.metadata))
  }
  return newEdges
}

fun Stmt.flatten(): List<Stmt> {
  return when (this) {
    is SequenceStmt -> stmts.map { it.flatten() }.flatten()
    is NonDetStmt -> listOf(this) // error prone because it might contain sequence stmts
    else -> listOf(this)
  }
}

@JvmOverloads
fun XcfaLabel.changeVars(
  varLut: Map<out Decl<*>, VarDecl<*>>,
  parseContext: ParseContext? = null,
): XcfaLabel =
  if (varLut.isNotEmpty())
    when (this) {
      is InvokeLabel ->
        this.withParams { it.changeVars(varLut, parseContext) }.copy(tempLookup = emptyMap())

      is JoinLabel -> JoinLabel(pidVar.changeVars(varLut), metadata = metadata)
      is NondetLabel ->
        NondetLabel(labels.map { it.changeVars(varLut, parseContext) }.toSet(), metadata = metadata)

      is SequenceLabel ->
        SequenceLabel(labels.map { it.changeVars(varLut, parseContext) }, metadata = metadata)

      is StartLabel ->
        StartLabel(
          name,
          params.map { it.changeVars(varLut, parseContext) },
          pidVar.changeVars(varLut),
          metadata = metadata,
        )

      is StmtLabel ->
        StmtLabel(
          stmt.changeVars(varLut, parseContext),
          metadata = metadata,
          choiceType = this.choiceType,
        )

      is ReturnLabel -> ReturnLabel(enclosedLabel.changeVars(varLut))

      is FenceLabel -> {
        when (this) {
          is AtomicFenceLabel,
          is MutexLockLabel,
          is MutexUnlockLabel,
          is RWLockReadLockLabel,
          is RWLockWriteLockLabel,
          is RWLockUnlockLabel -> withLock(lock.changeVars(varLut))
          is MutexTryLockLabel ->
            MutexTryLockLabel(lock.changeVars(varLut), successVar.changeVars(varLut), metadata)
        }
      }

      else -> this
    }
  else this

@JvmOverloads
fun Stmt.changeVars(
  varLut: Map<out Decl<*>, VarDecl<*>>,
  parseContext: ParseContext? = null,
): Stmt {
  val stmt =
    when (this) {
      is AssignStmt<*> ->
        AssignStmt.of(
          cast(varDecl.changeVars(varLut), varDecl.type),
          cast(expr.changeVars(varLut, parseContext), varDecl.type),
        )

      is MemoryAssignStmt<*, *, *> ->
        MemoryAssignStmt.create(
          deref.changeVars(varLut) as Dereference<out Type, *, *>,
          expr.changeVars(varLut),
        )

      is HavocStmt<*> -> HavocStmt.of(varDecl.changeVars(varLut))
      is AssumeStmt -> AssumeStmt.of(cond.changeVars(varLut, parseContext))
      is SequenceStmt -> SequenceStmt.of(stmts.map { it.changeVars(varLut, parseContext) })
      is SkipStmt -> this
      else -> TODO("Not yet implemented")
    }
  val metadataValue = parseContext?.getMetadata()?.getMetadataValue(this, "sourceStatement")
  if (metadataValue?.isPresent == true)
    parseContext.getMetadata().create(stmt, "sourceStatement", metadataValue.get())
  return stmt
}

@JvmOverloads
fun <T : Type> Expr<T>.changeVars(
  varLut: Map<out Decl<*>, VarDecl<*>>,
  parseContext: ParseContext? = null,
): Expr<T> =
  if (this is RefExpr<T>) (decl as Decl<T>).changeVars(varLut).ref
  else {
    val ret = this.withOps(this.ops.map { it.changeVars(varLut, parseContext) })
    if (parseContext?.metadata?.getMetadataValue(this, "cType")?.isPresent == true) {
      parseContext.metadata?.create(ret, "cType", CComplexType.getType(this, parseContext))
    }
    ret
  }

fun <T : Type> Decl<T>.changeVars(varLut: Map<out Decl<*>, VarDecl<*>>): Decl<T> =
  (varLut[this] as? Decl<T> ?: this)

fun <T : Type> VarDecl<T>.changeVars(varLut: Map<out Decl<*>, VarDecl<*>>): VarDecl<T> =
  (varLut[this] ?: this) as VarDecl<T>

fun XcfaProcedureBuilder.canInline(): Boolean = canInline(LinkedList())

private fun XcfaProcedureBuilder.canInline(tally: LinkedList<String>): Boolean {
  if (metaData["recursive"] != null) return false
  if (metaData["canInline"] != null) return true

  tally.push(name)
  val recursive =
    getEdges()
      .asSequence()
      .map { it.getFlatLabels() }
      .flatten()
      .filterIsInstance<InvokeLabel>()
      .mapNotNull { parent.getProcedures().find { proc -> proc.name == it.name } }
      .any { tally.contains(it.name) || !it.canInline(tally) }
  tally.pop()
  metaData[if (recursive) "recursive" else "canInline"] = Unit
  return !recursive
}

fun combineMetadata(vararg metaData: MetaData): MetaData = combineMetadata(metaData.toList())

fun combineMetadata(metaData: Collection<MetaData>): MetaData =
  metaData.reduce { i1, i2 -> i1.combine(i2) }

/**
 * Find loop locations and edges starting from the loop head. The loop head is the target of the
 * given backward edge.
 */
fun getLoopElements(backEdge: XcfaEdge): Pair<Set<XcfaLocation>, Set<XcfaEdge>> {
  val loopStart = backEdge.target
  val backSearch: (XcfaLocation) -> Pair<Set<XcfaLocation>, List<XcfaEdge>>? =
    backSearch@{ startLoc ->
      val locs = mutableSetOf<XcfaLocation>()
      val edges = mutableListOf<XcfaEdge>()
      val toVisit = mutableListOf(startLoc)
      while (toVisit.isNotEmpty()) {
        val current = toVisit.removeFirst()
        if (current == loopStart) continue
        if (current.incomingEdges.isEmpty()) return@backSearch null // not part of the loop
        if (locs.add(current)) {
          edges.addAll(current.incomingEdges)
          toVisit.addAll(current.incomingEdges.map { it.source })
        }
      }
      locs to edges
    }

  val locs = mutableSetOf(loopStart)
  val edges = mutableSetOf<XcfaEdge>()
  val nonLoopEdge =
    loopStart.incomingEdges.filter { it != backEdge }.let { if (it.size != 1) null else it.first() }
  loopStart.incomingEdges.forEach { incoming ->
    if (incoming == nonLoopEdge) return@forEach
    val (l, e) = backSearch(incoming.source) ?: return@forEach
    locs.addAll(l)
    edges.addAll(e)
    edges.add(incoming)
  }
  return locs to edges
}

/** The back edges of a depth-first search. Their targets are the loop heads. */
private fun getBackEdges(initLoc: XcfaLocation): List<XcfaEdge> {
  val backEdges = mutableListOf<XcfaEdge>()
  // Identity sets: hashing an edge hashes its whole label, and a stack lookup is linear. They are
  // correct only if each edge endpoint is the object held in `locs`, which
  // XcfaProcedureBuilder.checkEdgesHaveLocations enforces after each pass.
  val visited = Collections.newSetFromMap(IdentityHashMap<XcfaEdge, Boolean>())
  val onStack = Collections.newSetFromMap(IdentityHashMap<XcfaLocation, Boolean>())
  val stack = Stack<XcfaLocation>()
  stack.push(initLoc)
  onStack.add(initLoc)
  while (stack.isNotEmpty()) {
    val loc = stack.peek()
    val edge = loc.outgoingEdges.firstOrNull { it !in visited }
    if (edge == null) {
      onStack.remove(stack.pop())
      continue
    }
    visited.add(edge)
    if (edge.target in onStack) {
      backEdges.add(edge)
    } else {
      stack.push(edge.target)
      onStack.add(edge.target)
    }
  }
  return backEdges
}

private fun getLoopEdges(initLoc: XcfaLocation): Set<XcfaEdge> {
  val loopEdges = mutableSetOf<XcfaEdge>()
  val searched = IdentityHashMap<XcfaLocation, MutableList<XcfaEdge?>>()
  for (edge in getBackEdges(initLoc)) {
    // getLoopElements depends only on the loop head and its single non-loop edge, if any, and a
    // head can have many back edges: search each such pair once.
    val entry = edge.target.incomingEdges.filter { it != edge }.singleOrNull()
    val entries = searched.getOrPut(edge.target) { mutableListOf() }
    if (entries.none { it === entry }) {
      entries.add(entry)
      loopEdges.addAll(getLoopElements(edge).second)
    }
  }
  return loopEdges
}

val XcfaProcedureBuilder.loopHeads: Set<XcfaLocation>
  get() = getBackEdges(initLoc).map { it.target }.toSet()

val XcfaProcedureBuilder.loopEdges: Set<XcfaEdge>
  get() = getLoopEdges(initLoc)

val XcfaProcedure.loopEdges: Set<XcfaEdge>
  get() = getLoopEdges(initLoc)

/** A memory assignment of [expr], cast to the type of [deref]. */
fun <P : Type, O : Type, D : Type> buildMemoryAssign(
  deref: Dereference<P, O, D>,
  expr: Expr<*>,
): MemoryAssignStmt<P, O, D> = MemoryAssignStmt.create(deref, cast(expr, deref.type))

fun ParseContext.recordPassInvariants(location: XcfaLocation, invariant: Expr<BoolType>) {
  recordPassInvariant(location, invariant)
  recordPassInvariant(location.name, invariant) // to handle XCFA copies
}

private fun <T> ParseContext.recordPassInvariant(owner: T, invariant: Expr<BoolType>) =
  metadata
    .getMetadataValue(owner, "passInvariants")
    .ifPresentOrElse(
      { invariants -> (invariants as? MutableList<Expr<BoolType>>)?.add(invariant) },
      { metadata.create(owner, "passInvariants", mutableListOf(invariant)) },
    )

/** Record invariants for dead code: `false` for unreachable, the existing otherwise. */
internal fun recordRemovedLocations(
  builder: XcfaProcedureBuilder,
  removed: Set<XcfaEdge>,
  reachableEdges: Set<XcfaEdge>,
  parseContext: ParseContext,
) {
  builder
    .getLocs()
    .filter { location ->
      location.metadata.keepsLocation() &&
        (location.incomingEdges + location.outgoingEdges).all { it in removed }
    }
    .forEach { location ->
      val reachable = location.initial || location.incomingEdges.any { it in reachableEdges }
      val invariant =
        if (!reachable) False()
        else
          parseContext.metadata
            .getMetadataValue(location, "passInvariants")
            .map { ExprUtils.simplify(And(it as List<Expr<BoolType>>)) }
            .orElse(True())
      parseContext.recordRemovedLocation(location, invariant)
    }
}

private const val REMOVED_LOCATIONS = "__theta_lost_locations"

/**
 * Records an [invariant] for a location that passes must keep ([MetaData.keepsLocation]) but that a
 * pass removed.
 */
fun ParseContext.recordRemovedLocation(location: XcfaLocation, invariant: Expr<BoolType>) =
  metadata
    .getMetadataValue(REMOVED_LOCATIONS, REMOVED_LOCATIONS)
    .ifPresentOrElse(
      { lost ->
        (lost as MutableList<Pair<XcfaLocation, Expr<BoolType>>>) += location to invariant
      },
      {
        metadata.create(REMOVED_LOCATIONS, REMOVED_LOCATIONS, mutableListOf(location to invariant))
      },
    )

fun ParseContext.removedLocations(): List<Pair<XcfaLocation, Expr<BoolType>>> =
  metadata.getMetadataValue(REMOVED_LOCATIONS, REMOVED_LOCATIONS).orElse(null)
    as? List<Pair<XcfaLocation, Expr<BoolType>>> ?: emptyList()
