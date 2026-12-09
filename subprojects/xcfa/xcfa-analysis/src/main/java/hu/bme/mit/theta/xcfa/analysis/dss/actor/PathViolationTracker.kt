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
package hu.bme.mit.theta.xcfa.analysis.dss.actor

import hu.bme.mit.theta.analysis.Trace
import hu.bme.mit.theta.analysis.algorithm.arg.ArgNode
import hu.bme.mit.theta.analysis.ptr.PtrState
import hu.bme.mit.theta.core.decl.Decls.Param
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.model.BasicSubstitution
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Exists
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import hu.bme.mit.theta.xcfa.analysis.XcfaAction
import hu.bme.mit.theta.xcfa.analysis.XcfaState
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.BlockXcfaExtraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPredicateOperators
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUndecidedQueryException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationMessages
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.computePathViolationCondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.describeTies
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.instantiateAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.tiedAuxVars
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withoutAuxVars
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.analysis.proof.ProofTree
import hu.bme.mit.theta.xcfa.analysis.reverseMapping
import hu.bme.mit.theta.xcfa.model.XcfaEdge
import hu.bme.mit.theta.xcfa.model.XcfaLocation
import hu.bme.mit.theta.xcfa.passes.changeVars
import hu.bme.mit.theta.xcfa.utils.collectVars

/** How many instances of one known error path a block excludes before its verdict is unknown. */
private const val MAX_PATH_INSTANCES = 16

private const val MAX_GRAPH_PATHS = 4096

/**
 * One error path through a block: the weakest precondition along it, whether it ends in the
 * received violation condition rather than an error location of the block, and its edges. With
 * [targets], the condition of all of the block's paths to them, not of one path ([edges] are then
 * all of the block's).
 */
internal data class PathViolation(
  val condition: Expr<BoolType>,
  val reachedReceivedViolation: Boolean,
  val edges: List<XcfaEdge>,
  val targets: Map<XcfaLocation, Expr<BoolType>>? = null,
) {
  val exact: Boolean
    get() = targets != null

  fun record(received: List<Pair<String, Expr<BoolType>>>): DssViolationRecord {
    val used = if (reachedReceivedViolation) received else emptyList()
    return if (targets != null) DssAllPathsViolation(condition, targets, used)
    else DssPathViolation(condition, edges, reachedReceivedViolation, used)
  }
}

/**
 * Violation conditions to send; [addPaths] ones each name one more path (PER_PATH), with its origin
 * in [origins] (ORIGIN).
 */
internal data class SentViolations(
  val conditions: List<Expr<BoolType>>,
  val addPaths: Boolean = false,
  val origins: Map<Expr<BoolType>, Set<String>> = emptyMap(),
) {
  companion object {
    val NONE = SentViolations(emptyList())

    fun of(condition: Expr<BoolType>?) = SentViolations(listOfNotNull(condition))
  }
}

/** CPAchecker's origin of a path: its edges, by their end locations. */
internal fun originOf(edges: List<XcfaEdge>): Set<String> =
  edges.mapTo(linkedSetOf()) { "${it.source.name}->${it.target.name}" }

/** The [PathViolation] of a block checker's [cex] on the block program [extraction]. */
internal fun pathViolationOf(
  blockId: String,
  cex: Trace<XcfaState<PtrState<*>>, XcfaAction>,
  extraction: BlockXcfaExtraction,
  programVars: Set<VarDecl<*>>,
): PathViolation {
  val actions = cex.actions
  check(actions.isNotEmpty() && actions.last().target.error) {
    "Block $blockId: counterexample does not end in an error location: $actions"
  }
  val originalOf =
    cex.states
      .flatMap { state -> state.processes.values.flatMap { it.varLookup } }
      .fold(mapOf<VarDecl<*>, VarDecl<*>>()) { acc, lookup -> acc + lookup.reverseMapping() }
  fun XcfaAction.isOn(edge: XcfaEdge?) =
    edge != null && source == edge.source && target == edge.target
  val path = actions.drop(actions.indexOfFirst { it.isOn(extraction.preconditionEdge) } + 1)
  val labels = path.map { it.label.changeVars(originalOf) }
  // Checked on the path, not the condition: the wp turns a havoc into an aux variable, so a
  // checker-local variable (a memory array a pass havocs at the block's start) would vanish
  val unknown =
    labels
      .flatMap { it.collectVars() }
      .distinct()
      .filterNot { it in programVars || DssAuxVars.isAux(it) }
  check(unknown.isEmpty()) {
    "Block $blockId: error path over variables outside the program $unknown: $labels"
  }
  val condition = computePathViolationCondition(labels)
  val clonesByEnds = extraction.originalEdges.keys.groupBy { it.source to it.target }
  val edges =
    path.mapNotNull { action ->
      val clones = clonesByEnds[action.source to action.target].orEmpty()
      val clone =
        clones.singleOrNull()
          ?: clones.firstOrNull { it.label == action.label.changeVars(originalOf) }
      clone?.let(extraction.originalEdges::get)
    }
  return PathViolation(condition, actions.last().isOn(extraction.violationConditionEdge), edges)
}

/**
 * GRAPH_PATHS: the error paths to the target nodes of a CEGAR checker's graph [proof], which may be
 * spurious (abstract paths not refined yet), and whether they are all of them. A path through a
 * covered node goes on in its covering node's subtree: hidden there, it would be lost, as a
 * received condition is not searched again. Incomplete beyond [MAX_GRAPH_PATHS] paths, or, with
 * [stopAtCovering], once a covered node leads to a target.
 */
internal fun graphPathViolationsOf(
  blockId: String,
  proof: LocationInvariants,
  extraction: BlockXcfaExtraction,
  programVars: Set<VarDecl<*>>,
  stopAtCovering: Boolean,
): Pair<List<PathViolation>, Boolean> {
  val tree = proof.tree ?: return emptyList<PathViolation>() to true
  val (traces, complete) = graphTraces(tree, stopAtCovering)
  return traces.map { pathViolationOf(blockId, it, extraction, programVars) } to complete
}

/**
 * Every path of [tree] from a root to a target node, through coverings: a covered node continues in
 * its covering node's subtree. A path enters each covering node at most once, which ends the cycles
 * a block with a loop has.
 */
@Suppress("UNCHECKED_CAST")
private fun graphTraces(
  tree: ProofTree,
  stopAtCovering: Boolean,
): Pair<List<Trace<XcfaState<PtrState<*>>, XcfaAction>>, Boolean> {
  val traces = mutableListOf<Trace<XcfaState<PtrState<*>>, XcfaAction>>()
  var incomplete = false
  fun visit(
    node: ArgNode<XcfaState<PtrState<*>>, XcfaAction>,
    states: List<XcfaState<PtrState<*>>>,
    actions: List<XcfaAction>,
    entered: Set<ArgNode<*, *>>,
  ) {
    if (incomplete) return
    if (node.isTarget) {
      val throughCovering = stopAtCovering && entered.isNotEmpty()
      if (throughCovering || traces.size >= MAX_GRAPH_PATHS) incomplete = true
      else traces += Trace.of(states, actions)
      return
    }
    if (!node.isFeasible) return
    var at = node
    var seen = entered
    while (true) {
      val covering = at.coveringNode.orElse(null) ?: break
      if (covering in seen) return
      seen = seen + covering
      at = covering
    }
    at.outEdges.forEach { edge ->
      visit(edge.target, states + edge.target.state, actions + edge.action, seen)
    }
  }
  tree.nodes
    .filter { !it.parent.isPresent }
    .forEach {
      val root = it as ArgNode<XcfaState<PtrState<*>>, XcfaAction>
      visit(root, listOf(root.state), emptyList(), emptySet())
    }
  return traces to !incomplete
}

/**
 * The per-path violation conditions of a block: every error path found so far. A block with an
 * internal cycle has no exact weakest precondition, so it needs them; `--dss-violation-conditions`
 * asks for them elsewhere.
 *
 * A run yields few paths, and the predecessors may refute every path sent so far, so a known path
 * must not hide the others: [newPathsOf] searches outside the known ones, and [pathsPending] makes
 * the block look again even when its predecessor answers with an unchanged postcondition.
 */
internal class PathViolationTracker(
  private val blockId: String,
  private val operators: DssPredicateOperators,
  private val statistics: DssBlockStatistics,
  private val messages: DssViolationMessages,
  /** Whether a run that found known paths only is rerun to find another one. */
  private val knownPathSearch: Boolean,
  private val quantifiedExclusions: Boolean,
) {

  private val soFar = linkedSetOf<Expr<BoolType>>()

  /**
   * Whether the last analysis found a new error path, so the block's others are still to search;
   * analyses by origin set it from all of their runs at once.
   */
  var pathsPending = false

  /**
   * Instances of the path violation conditions that [withoutAuxVars] cannot free of auxiliary
   * variables, each with concrete values for the tied ones (see [addInstance]).
   */
  private val instances = HashMap<Expr<BoolType>, MutableList<Expr<BoolType>>>()

  /** An analysis that reached no target leaves no path to search. */
  fun noTargetReached() {
    pathsPending = false
  }

  /**
   * Adds [new] to the paths so far. With DISJUNCTION, predecessors keep only the last condition per
   * sender, so refuted paths must stay in; with PER_PATH they keep every path, so only the unknown
   * ones are sent.
   */
  fun accumulate(new: Collection<Expr<BoolType>>, isRoot: Boolean): SentViolations {
    val fresh = new.distinct().filter { it !in soFar }
    soFar += fresh
    pathsPending = !isRoot && fresh.isNotEmpty()
    if (new.isEmpty()) return SentViolations.NONE
    return if (messages == DssViolationMessages.PER_PATH) SentViolations(fresh, addPaths = true)
    else SentViolations.of(Or(soFar))
  }

  /**
   * The paths of [found] not known yet; if all of them are, paths from [start] outside all known
   * ones, unless [knownPathSearch] is off. [findPaths] runs the block from a start state and
   * returns its error paths, null if it reaches none.
   */
  fun newPathsOf(
    start: Expr<BoolType>,
    found: List<PathViolation>,
    findPaths: (Expr<BoolType>) -> List<PathViolation>?,
  ): List<PathViolation> {
    val fresh = found.filter { it.condition !in soFar }
    if (fresh.isNotEmpty() || found.isEmpty() || !knownPathSearch) return fresh
    return newPathsFrom(start, findPaths)
  }

  private fun newPathsFrom(
    start: Expr<BoolType>,
    findPaths: (Expr<BoolType>) -> List<PathViolation>?,
  ): List<PathViolation> {
    var recurring: Expr<BoolType>? = null
    repeat(MAX_PATH_INSTANCES) {
      val exclusions = soFar.flatMap { exclusionsOf(it, start) }
      val outside = And(start, Not(Or(exclusions)))
      val next = findPaths(outside) ?: return emptyList()
      val fresh = next.filter { it.condition !in soFar }
      if (fresh.isNotEmpty()) return fresh
      // Only an instantiated exclusion leaves states of a known path in: exclude more of them
      for (path in next) {
        check(path.condition in instances) {
          "Block $blockId: an excluded error path recurred: ${path.condition}"
        }
        recurring = path.condition
        addInstance(path.condition, outside)
      }
    }
    throw DssUndecidedQueryException(
      IllegalStateException(
        "Block $blockId: a known error path still recurs after $MAX_PATH_INSTANCES instances " +
          "of its nondeterministic values were excluded; " +
          recurring.let { if (it == null) "no recurring path" else describeTies(it) } +
          "; last instances: " +
          recurring?.let { instances[it]?.takeLast(2)?.joinToString(" | ") { i -> "$i".take(600) } }
      )
    )
  }

  /**
   * What to exclude of known path [condition]'s states: the condition itself, freed of auxiliary
   * variables, if that is exact; else its instances so far, at least one (from [start]).
   */
  private fun exclusionsOf(condition: Expr<BoolType>, start: Expr<BoolType>): List<Expr<BoolType>> {
    instances[condition]?.let {
      return it
    }
    withoutAuxVars(condition, operators::uniqueValue) { !operators.isUnsat(it) }
      ?.let {
        return listOf(it)
      }
    if (quantifiedExclusions) return listOf(existentialClosure(condition))
    addInstance(condition, start)
    return instances.getValue(condition)
  }

  /**
   * Adds an instance of [condition]: its tied auxiliary variables (`exists a. P(a)`) take their
   * values in a model of [context] && [condition], giving `P(v)`. `P(v)` implies `exists a. P(a)`,
   * so excluding it excludes only states of the known path, never those of another one, and a model
   * in which the path recurs yields the next instance. Unsatisfiable: the path has no state left.
   */
  private fun addInstance(condition: Expr<BoolType>, context: Expr<BoolType>) {
    statistics.pathInstances++
    val tied = tiedAuxVars(condition)
    val values = operators.modelOf(And(context, condition), tied)
    val instance =
      if (values == null) False()
      else
        checkNotNull(
          withoutAuxVars(instantiateAuxVars(condition, values), operators::uniqueValue) {
            !operators.isUnsat(it)
          }
        ) {
          "Block $blockId: an instance of a path violation condition still ties auxiliary " +
            "variables to program variables: $condition with $values"
        }
    instances.getOrPut(condition) { mutableListOf() } += instance
  }

  /**
   * [condition] with its auxiliary variables bound by an explicit `exists`, which they implicitly
   * are; negated, it excludes the path for every value of them. Experimental: the block checker and
   * the DSS solver then get quantified formulas (only Z3 takes them).
   */
  private fun existentialClosure(condition: Expr<BoolType>): Expr<BoolType> {
    val aux = DssAuxVars.collectVars(condition)
    val params = aux.map { Param("${it.name}_q", it.type) }
    val substitution = BasicSubstitution.builder()
    aux.zip(params).forEach { (decl, param) -> substitution.put(decl, param.ref) }
    return Exists(params, substitution.build().apply(condition))
  }
}
