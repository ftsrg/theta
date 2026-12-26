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

import hu.bme.mit.theta.analysis.algorithm.oc.BooleanGlobalRelation
import hu.bme.mit.theta.analysis.algorithm.oc.EventType.WRITE
import hu.bme.mit.theta.analysis.algorithm.oc.GlobalRelation
import hu.bme.mit.theta.analysis.algorithm.oc.OcChecker
import hu.bme.mit.theta.analysis.algorithm.oc.Reason
import hu.bme.mit.theta.analysis.algorithm.oc.Relation
import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Bool
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Imply
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.FalseExpr
import hu.bme.mit.theta.core.type.booltype.OrExpr
import hu.bme.mit.theta.core.type.booltype.TrueExpr
import hu.bme.mit.theta.core.type.inttype.IntExprs.Lt
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.solver.AssumingSolver
import hu.bme.mit.theta.solver.Solver
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.SolverStatus

/**
 * The generic encoding of a CAT model ([CatModel]) over an event graph. Each relation is a map from
 * pairs of events to the condition of the pair; an acyclic relation is ordered by an integer clock
 * per atomic unit (so a unit is indivisible, as in the native checkers), `co` is a Boolean per pair
 * of writes of a location, ordered by an integer per write.
 *
 * Relations occur only positively in the axioms, so a condition may be a fresh Boolean implied by
 * the exact one (the solver keeps it false otherwise); only the subtrahend of a difference must be
 * exact, so it must be decided by the two events of a pair ([CatRel.isLocal]). Program order
 * between threads (thread start and join) is program order of the model, between threads.
 */
internal class CatOcChecker(
  solverFactory: SolverFactory,
  private val model: CatModel,
  private val modes: (E) -> C11Mode,
  /** Threads of unordered writes: no program order before or after their events. */
  private val isolated: Set<Int> = setOf(),
) : OcChecker<E>() {

  override val solver: Solver = solverFactory.createSolver()

  private val prefix = "__cat_${instances++}"

  private var prepared = false

  override fun prepare(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<Relation<E>>,
    ppos: BooleanGlobalRelation,
    rfs: Map<VarDecl<*>, Set<Relation<E>>>,
    wss: Map<VarDecl<*>, Set<Relation<E>>>,
  ): Boolean {
    Encoding(events, pos, rfs).encode()
    prepared = true
    return true
  }

  override fun check(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<Relation<E>>,
    ppos: BooleanGlobalRelation,
    rfs: Map<VarDecl<*>, Set<Relation<E>>>,
    wss: Map<VarDecl<*>, Set<Relation<E>>>,
  ): SolverStatus? {
    if (!prepared) prepare(events, pos, ppos, rfs, wss)
    return assumption?.let { (solver as AssumingSolver).checkAssuming(it) } ?: solver.check()
  }

  override fun getHappensBefore(): GlobalRelation? = null

  override fun getPropagatedClauses(): List<Reason> = emptyList()

  private inner class Encoding(
    private val events: Map<VarDecl<*>, Map<Int, List<E>>>,
    private val pos: List<Relation<E>>,
    private val rfs: Map<VarDecl<*>, Set<Relation<E>>>,
  ) {
    private val all = events.values.flatMap { it.values.flatten() }
    private val access = all.associateWith { EventAccess(it, modes(it)) }
    private var fresh = 0

    /** The index of each event in a topological order of its thread's program order. */
    private val idx = HashMap<E, Int>()

    /** The thread of each event: the initial writes and each isolated event are their own. */
    private val tid = HashMap<E, Int>()

    /** The events of each thread with program order, in index order. */
    private val threads: Map<Int, List<E>>

    /** The program order between threads into each event: the earlier events, by condition. */
    private val crossPo = HashMap<E, MutableMap<E, Expr<BoolType>>>()

    init {
      val local = pos.filter { it.from.pid == it.to.pid }
      val succ = local.groupBy({ it.from }, { it.to })
      val indeg = HashMap<E, Int>()
      local.forEach { indeg.merge(it.to, 1, Int::plus) }
      for ((_, list) in all.groupBy { it.pid }) {
        val queue = ArrayDeque(list.filter { (indeg[it] ?: 0) == 0 })
        var next = 1
        while (queue.isNotEmpty()) {
          val e = queue.removeFirst()
          idx[e] = next++
          succ[e]?.forEach { if (indeg.merge(it, -1, Int::plus) == 0) queue.add(it) }
        }
      }
      check(idx.size == all.size) { "Program order is cyclic." }
      var own = -1
      all.forEach {
        tid[it] = if (it.pid in isolated || it.pid == 0 && it.edge.source.initial) own-- else it.pid
      }
      threads =
        all
          .filter { tid.getValue(it) >= 0 }
          .groupBy { tid.getValue(it) }
          .mapValues { (_, l) -> l.sortedBy { idx.getValue(it) } }
      crossThreadPo()
    }

    /**
     * For each order `x → y` between threads, the events up to `x` in its thread (and before them)
     * precede the events from `y` in its thread, when `x` and `y` happen.
     */
    private fun crossThreadPo() {
      val cross =
        pos.filter {
          it.from.pid != it.to.pid && tid.getValue(it.from) >= 0 && tid.getValue(it.to) >= 0
        }
      if (cross.isEmpty()) return
      val into = cross.groupBy { tid.getValue(it.to) }
      // the earlier events of the events from an order's target, by condition
      val memo = HashMap<Relation<E>, Map<E, Expr<BoolType>>>()
      fun before(edge: Relation<E>, visiting: Set<Relation<E>>): Map<E, Expr<BoolType>> =
        memo.getOrPut(edge) {
          val (x, y) = edge.from to edge.to
          val cond = and(x.guardExpr, y.guardExpr)
          val result = HashMap<E, Expr<BoolType>>()
          fun add(e: E, c: Expr<BoolType>) = result.merge(e, c) { a, b -> or(listOf(a, b)) }
          threads.getValue(tid.getValue(x)).forEach {
            if (idx.getValue(it) <= idx.getValue(x)) add(it, cond)
          }
          into[tid.getValue(x)].orEmpty().forEach { inner ->
            if (inner !in visiting && idx.getValue(inner.to) <= idx.getValue(x))
              before(inner, visiting + inner).forEach { (e, c) -> add(e, and(c, cond)) }
          }
          result
        }
      for ((t, edges) in into) for (b in threads.getValue(t)) {
        for (edge in edges) {
          if (idx.getValue(edge.to) > idx.getValue(b)) continue
          before(edge, setOf(edge)).forEach { (a, c) ->
            if (tid.getValue(a) != t)
              crossPo.getOrPut(b) { HashMap() }.merge(a, c) { p, q -> or(listOf(p, q)) }
          }
        }
      }
    }

    /** The condition that [a] precedes [b] in program order (False if never). */
    private fun po(a: E, b: E): Expr<BoolType> =
      when {
        tid.getValue(a) < 0 || tid.getValue(b) < 0 -> lit(false)
        tid.getValue(a) == tid.getValue(b) -> lit(idx.getValue(a) < idx.getValue(b))
        else -> crossPo[b]?.get(a) ?: lit(false)
      }

    /** The condition of a local relation on a pair of events, under their guards. */
    private fun local(rel: CatRel, a: E, b: E): Expr<BoolType> {
      val same = tid.getValue(a) == tid.getValue(b)
      fun at(po: Boolean) =
        rel.local(
          access.getValue(a),
          access.getValue(b),
          CatPair(po, same, a.clkId == b.clkId, a == b),
        )
      val po = po(a, b)
      val cond =
        when (po) {
          is FalseExpr -> at(false)
          is TrueExpr -> at(true)
          else -> {
            val (yes, no) = at(true) to at(false)
            if (yes == no) yes else or(listOf(and(po, yes), and(not(po), no)))
          }
        }
      return if (cond is FalseExpr) cond else and(a.guardExpr, b.guardExpr, cond)
    }

    private val poPairs: List<Pair<E, E>> by lazy {
      threads.values.flatMap { l ->
        l.indices.flatMap { i -> (i + 1 until l.size).map { j -> l[i] to l[j] } }
      } + crossPo.flatMap { (b, before) -> before.keys.map { it to b } }
    }

    private val locPairs: List<Pair<E, E>> by lazy {
      events.values.flatMap { byPid ->
        val evs = byPid.values.flatten()
        evs.flatMap { a -> evs.map { b -> a to b } }
      }
    }

    /** The pairs a local relation may hold on: within program order, a location, or anywhere. */
    private fun support(rel: CatRel): Sequence<Pair<E, E>> =
      when {
        rel.poBounded -> poPairs.asSequence()
        rel == CatRel.Loc -> locPairs.asSequence()
        rel == CatRel.Id || rel is CatRel.Ident -> all.asSequence().map { it to it }
        rel is CatRel.Union -> rel.disjuncts.asSequence().flatMap { support(it) }.distinct()
        rel is CatRel.Inter ->
          listOf(rel.left, rel.right).map { support(it) }.minBy { if (it === allPairs) 1 else 0 }
        rel is CatRel.Diff -> support(rel.left)
        rel is CatRel.Seq && rel.left is CatRel.Ident -> support(rel.right)
        rel is CatRel.Seq && rel.right is CatRel.Ident -> support(rel.left)
        else -> allPairs
      }

    private val allPairs = all.asSequence().flatMap { a -> all.asSequence().map { b -> a to b } }

    private fun boolConst(name: String) = Decls.Const("${prefix}_${name}_${fresh++}", Bool()).ref

    private fun intConst(name: String) =
      Decls.Const("${prefix}_${name}_${fresh++}", hu.bme.mit.theta.core.type.inttype.IntExprs.Int())
        .ref

    /** A disjunction as a fresh Boolean it implies, to keep the joins linear. */
    private fun atom(cond: Expr<BoolType>): Expr<BoolType> =
      if (cond is OrExpr) boolConst("r").also { solver.add(Imply(cond, it)) } else cond

    private val memo = HashMap<CatRel, Map<Pair<E, E>, Expr<BoolType>>>()

    private fun eval(rel: CatRel): Map<Pair<E, E>, Expr<BoolType>> =
      memo[rel]
        ?: evalNew(rel)
          .mapValues { atom(it.value) }
          .filterValues { it !is FalseExpr }
          .also { memo[rel] = it }

    private fun evalNew(rel: CatRel): Map<Pair<E, E>, Expr<BoolType>> =
      when {
        rel.isLocal ->
          support(rel).mapNotNull { (a, b) -> local(rel, a, b).let { (a to b) to it } }.toMap()
        rel == CatRel.Rf ->
          rfs.values.flatten().associate { (it.from to it.to) to it.declRef as Expr<BoolType> }
        rel == CatRel.Co -> co
        rel is CatRel.Union ->
          HashMap<Pair<E, E>, Expr<BoolType>>().also { result ->
            rel.disjuncts.forEach { d ->
              eval(d).forEach { (k, c) -> result.merge(k, c) { p, q -> or(listOf(p, q)) } }
            }
          }
        rel is CatRel.Inter -> {
          val right = eval(rel.right)
          eval(rel.left).mapNotNull { (k, c) -> right[k]?.let { k to and(c, it) } }.toMap()
        }
        rel is CatRel.Diff -> {
          if (!rel.right.isLocal)
            throw UnsupportedOperationException("Difference with a non-local relation: $rel")
          eval(rel.left).mapValues { (k, c) -> and(c, not(local(rel.right, k.first, k.second))) }
        }
        rel is CatRel.Seq -> seq(eval(rel.left), eval(rel.right))
        rel is CatRel.Inverse -> eval(rel.rel).mapKeys { (k, _) -> k.second to k.first }
        rel is CatRel.Plus -> plus(eval(rel.rel))
        else -> error("Unexpected relation $rel")
      }

    private fun seq(
      left: Map<Pair<E, E>, Expr<BoolType>>,
      right: Map<Pair<E, E>, Expr<BoolType>>,
    ): Map<Pair<E, E>, Expr<BoolType>> {
      val from = right.entries.groupBy { it.key.first }
      val result = HashMap<Pair<E, E>, Expr<BoolType>>()
      for ((k, c) in left) for (r in from[k.second].orEmpty()) {
        result.merge(k.first to r.key.second, and(c, r.value)) { p, q -> or(listOf(p, q)) }
      }
      return result
    }

    /** The transitive closure, as Booleans closed under composition with the relation. */
    private fun plus(rel: Map<Pair<E, E>, Expr<BoolType>>): Map<Pair<E, E>, Expr<BoolType>> {
      val succ = rel.keys.groupBy({ it.first }, { it.second })
      val t = HashMap<Pair<E, E>, Expr<BoolType>>()
      for (a in succ.keys) {
        val seen = LinkedHashSet<E>()
        val todo = ArrayDeque(succ.getValue(a))
        while (todo.isNotEmpty()) {
          val b = todo.removeFirst()
          if (seen.add(b)) todo.addAll(succ[b].orEmpty())
        }
        seen.forEach { b -> t[a to b] = boolConst("t") }
      }
      rel.forEach { (k, c) -> solver.add(Imply(c, t.getValue(k))) }
      for ((k, c) in t) for (b in succ[k.second].orEmpty()) {
        solver.add(Imply(and(c, rel.getValue(k.second to b)), t.getValue(k.first to b)))
      }
      return t
    }

    private fun initial(e: E) = tid.getValue(e) < 0 && e.pid !in isolated

    private fun initialInOrder(a: E, b: E) =
      initial(a) && initial(b) && idx.getValue(a) < idx.getValue(b)

    /** The coherence order: a strict total order of the writes of each memory cell. */
    private val co: Map<Pair<E, E>, Expr<BoolType>> by lazy {
      val result = HashMap<Pair<E, E>, Expr<BoolType>>()
      for ((v, byPid) in events) {
        if (v == C11_FENCE) continue
        val writes = byPid.values.flatten().filter { it.type == WRITE }
        val d = writes.associateWith { intConst("d") }
        for ((i, w1) in writes.withIndex()) for (w2 in writes.subList(i + 1, writes.size)) {
          val same = access.getValue(w1).sameLocation(access.getValue(w2))
          if (same is FalseExpr) continue
          val both = and(w1.guardExpr, w2.guardExpr, same)
          val (c12, c21) = boolConst("co") to boolConst("co")
          solver.add(Imply(c12, and(both, Lt(d.getValue(w1), d.getValue(w2)))))
          solver.add(Imply(c21, and(both, Lt(d.getValue(w2), d.getValue(w1)))))
          solver.add(Imply(both, or(listOf(c12, c21))))
          // the initial writes are first, in their program order
          val (i1, i2) = initial(w1) to initial(w2)
          when {
            i1 && i2 -> solver.add(not(if (idx.getValue(w1) < idx.getValue(w2)) c21 else c12))
            i1 -> solver.add(not(c21))
            i2 -> solver.add(not(c12))
          }
          result[w1 to w2] = c12
          result[w2 to w1] = c21
        }
      }
      result
    }

    fun encode() {
      for (rf in rfs.values.flatten()) {
        val same = access.getValue(rf.from).sameLocation(access.getValue(rf.to))
        solver.add(Imply(rf.declRef, same))
      }
      for (axiom in model.axioms) {
        when (axiom) {
          is CatAxiom.Acyclic -> {
            val rel = (axiom.rel as? CatRel.Plus)?.rel ?: axiom.rel
            val clock = HashMap<Int, Expr<IntType>>()
            fun c(e: E) = clock.getOrPut(e.clkId) { intConst("c") }
            eval(rel).forEach { (k, cond) ->
              val (a, b) = k
              when {
                a.clkId != b.clkId -> solver.add(Imply(cond, Lt(c(a), c(b))))
                // an atomic unit is indivisible: only its own order holds within it
                // the initial writes, each its own thread, execute in index order
                a == b || po(a, b) !is TrueExpr && !initialInOrder(a, b) -> solver.add(not(cond))
              }
            }
          }
          is CatAxiom.Irreflexive ->
            eval(axiom.rel).forEach { (k, cond) -> if (k.first == k.second) solver.add(not(cond)) }
          is CatAxiom.Empty -> eval(axiom.rel).values.forEach { solver.add(not(it)) }
        }
      }
      if (!model.indivisibleUnits) isolateUnits()
    }

    /**
     * Strong isolation of the units atomic over several locations: `rf | co | fr` is acyclic with
     * each such unit as one node, so no unit sees another between its accesses to two locations.
     */
    private fun isolateUnits() {
      val units =
        all
          .filter { !initial(it) && it.const.varDecl != C11_FENCE && it.atomicAcrossLocations }
          .groupBy { it.clkId }
          .filterValues { es -> es.map { it.const.varDecl }.toSet().size > 1 }
      if (units.isEmpty()) return
      // a cycle leaves a location only within a unit, so only the locations of the units matter
      val locations = units.values.flatten().map { it.const.varDecl }.toSet()
      val node = HashMap<E, Any>()
      units.forEach { (id, es) -> es.forEach { node[it] = id } }
      val clock = HashMap<Any, Expr<IntType>>()
      fun c(e: E) = clock.getOrPut(node[e] ?: e) { intConst("i") }
      eval(Cat.rf or Cat.co or Cat.fr).forEach { (k, cond) ->
        val (a, b) = k
        if (a.const.varDecl in locations && (node[a] ?: a) != (node[b] ?: b))
          solver.add(Imply(cond, Lt(c(a), c(b))))
      }
    }
  }

  companion object {
    private var instances = 0
  }
}
