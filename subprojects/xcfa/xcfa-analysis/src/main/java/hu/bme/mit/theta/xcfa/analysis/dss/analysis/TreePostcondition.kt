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
package hu.bme.mit.theta.xcfa.analysis.dss.analysis

import hu.bme.mit.theta.analysis.algorithm.arg.ArgNode
import hu.bme.mit.theta.analysis.expr.ExprState
import hu.bme.mit.theta.analysis.pred.PredAbstractors
import hu.bme.mit.theta.analysis.pred.PredPrec
import hu.bme.mit.theta.analysis.ptr.PtrState
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.AndExpr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.And
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.core.utils.PathUtils
import hu.bme.mit.theta.core.utils.indexings.VarIndexing
import hu.bme.mit.theta.core.utils.indexings.VarIndexingFactory
import hu.bme.mit.theta.solver.Solver
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.utils.WithPushPop
import hu.bme.mit.theta.xcfa.analysis.XcfaAction
import hu.bme.mit.theta.xcfa.analysis.XcfaProcessState
import hu.bme.mit.theta.xcfa.analysis.XcfaState
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.analysis.reverseMapping
import hu.bme.mit.theta.xcfa.model.XcfaLocation

/** How [packTreePostcondition] abstracts an exit node's exact path onto the predicates. */
enum class DssTreeAbstraction {
  /** Each predicate or its negation, if the path implies it: two queries per predicate. */
  CARTESIAN,
  /**
   * Every combination of the predicates the path allows, as a disjunction of cubes (CPAchecker's
   * Boolean predicate abstraction): one query per cube, so up to exponentially many.
   */
  BOOLEAN,
}

/**
 * A postcondition at [location] from the paths of a CEGAR checker's tree
 * ([LocationInvariants.tree]): CPAchecker's block abstraction, which abstracts once at the block's
 * end. Each uncovered exit node's path from its nearest covering ancestor (or the root) is taken
 * exactly from that ancestor's state and abstracted onto [predicates]; with [exactExits], covered
 * exit nodes count too, from their nearest proper covering ancestor, so paths meeting at the exit
 * stay exact.
 *
 * Sound, as a node that covers no other is reached only along its tree edge, and never weaker than
 * [packPostcondition]'s. Null without a tree (bounded checkers) or with several processes.
 */
fun packTreePostcondition(
  proof: LocationInvariants,
  location: XcfaLocation,
  predicates: Set<Expr<BoolType>>,
  solverFactory: SolverFactory,
  exactExits: Boolean = false,
  abstraction: DssTreeAbstraction = DssTreeAbstraction.CARTESIAN,
): Expr<BoolType>? {
  val nodes = proof.tree?.nodes ?: return null
  // A node past the final location has no process left; one with several is not a block's tree
  if (nodes.any { xcfaState(it).processes.size > 1 }) return null
  val exits =
    nodes.filter { node ->
      (exactExits || !node.isCovered) &&
        !xcfaState(node).bottom &&
        process(node)?.locs?.peek() == location
    }
  if (exits.isEmpty()) return False()
  val solver = withSolverConstructionLock { solverFactory.createSolver() }
  try {
    return Or(exits.mapNotNull { exitPart(solver, it, predicates, exactExits, abstraction) })
  } finally {
    runCatching { solver.close() }
  }
}

/** The abstraction of [exit]'s path from its anchor, or null if that path is infeasible. */
private fun exitPart(
  solver: Solver,
  exit: ArgNode<*, *>,
  predicates: Set<Expr<BoolType>>,
  exactExits: Boolean,
  abstraction: DssTreeAbstraction,
): Expr<BoolType>? {
  val path = ArrayDeque<XcfaAction>()
  var anchor = exit
  // With exactExits, the exit node itself never anchors, even if it covers others
  var ownStep = exactExits
  while (ownStep || anchor.coveredNodes.findAny().isEmpty) {
    ownStep = false
    val edge = anchor.inEdge.orElse(null) ?: break
    path.addFirst(edge.action as XcfaAction)
    anchor = edge.source
  }
  val toChecker = renaming(process(exit)!!)
  val toProgram = toChecker.reverseMapping()
  var indexing: VarIndexing = VarIndexingFactory.indexing(0)
  WithPushPop(solver).use {
    solver.add(PathUtils.unfold(stateExpr(anchor), indexing))
    for (action in path) {
      solver.add(PathUtils.unfold(action.toExpr(), indexing))
      indexing = indexing.add(action.nextIndexing())
    }
    if (solver.check().isUnsat) return null
    val own = ExprUtils.changeDecls(stateExpr(exit), toProgram)
    if (abstraction == DssTreeAbstraction.BOOLEAN) {
      // The path is already on the solver: the abstractor only enumerates the cubes over it
      val inChecker = PredPrec.of(predicates.map { ExprUtils.changeDecls(it, toChecker) })
      val cubes =
        PredAbstractors.booleanSplitAbstractor(solver)
          .createStatesForExpr(True(), indexing, inChecker, indexing)
          .map { ExprUtils.changeDecls(it.toExpr(), toProgram) }
      val cover = Or(cubes)
      // Own atoms outside the predicates cannot be implied by the cubes
      val implied = predicates.containsAll(ExprUtils.getAtoms(own))
      return if (implied) cover else And(cover, own)
    }
    val literals =
      predicates.mapNotNull { predicate ->
        val atEnd = PathUtils.unfold(ExprUtils.changeDecls(predicate, toChecker), indexing)
        when {
          unsatWith(solver, Not(atEnd)) -> predicate
          unsatWith(solver, atEnd) -> Not(predicate)
          else -> null
        }
      }
    val ownLiterals = if (own is AndExpr) own.ops.toSet() else setOf(own)
    return if (literals.containsAll(ownLiterals)) And(literals) else And(literals + own)
  }
}

private fun unsatWith(solver: Solver, expr: Expr<BoolType>): Boolean =
  WithPushPop(solver).use {
    solver.add(expr)
    solver.check().isUnsat
  }

private fun xcfaState(node: ArgNode<*, *>) = node.state as XcfaState<*>

private fun process(node: ArgNode<*, *>): XcfaProcessState? =
  xcfaState(node).processes.values.singleOrNull()

private fun stateExpr(node: ArgNode<*, *>): Expr<BoolType> =
  ((xcfaState(node).sGlobal as PtrState<*>).innerState as ExprState).toExpr()

/** The program's variables to the process's own instances of them. */
private fun renaming(process: XcfaProcessState): Map<VarDecl<*>, VarDecl<*>> =
  if (process.varLookup.isEmpty()) emptyMap()
  else process.varLookup.reversed().reduce { a, b -> a + b }
