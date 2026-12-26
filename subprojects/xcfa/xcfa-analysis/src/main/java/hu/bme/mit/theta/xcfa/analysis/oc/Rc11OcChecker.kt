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
import hu.bme.mit.theta.analysis.algorithm.oc.EventType.READ
import hu.bme.mit.theta.analysis.algorithm.oc.EventType.WRITE
import hu.bme.mit.theta.analysis.algorithm.oc.GlobalRelation
import hu.bme.mit.theta.analysis.algorithm.oc.OcChecker
import hu.bme.mit.theta.analysis.algorithm.oc.Reason
import hu.bme.mit.theta.analysis.algorithm.oc.Relation
import hu.bme.mit.theta.core.decl.ConstDecl
import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Imply
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Or
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.inttype.IntExprs.Add
import hu.bme.mit.theta.core.type.inttype.IntExprs.Eq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Geq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Int
import hu.bme.mit.theta.core.type.inttype.IntExprs.Leq
import hu.bme.mit.theta.core.type.inttype.IntExprs.Lt
import hu.bme.mit.theta.core.type.inttype.IntExprs.Neq
import hu.bme.mit.theta.core.type.inttype.IntType
import hu.bme.mit.theta.solver.AssumingSolver
import hu.bme.mit.theta.solver.Solver
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.solver.SolverStatus
import hu.bme.mit.theta.xcfa.model.StmtLabel
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.utils.MALLOC_VAR_NAME
import hu.bme.mit.theta.xcfa.utils.collectVarsWithAccessType
import hu.bme.mit.theta.xcfa.utils.getFlatLabels
import hu.bme.mit.theta.xcfa.utils.isRead

/**
 * [Rc11OcChecker], declared equivalent to the generic encoding of [OcCatModels.RC11] (which needs
 * the transitive closure of `hb` explicitly), and graph k-induction declared sound under it.
 */
internal object Rc11Accelerator : CatAccelerator {

  // the snapshot read of a spin loop write can close a po ∪ rf cycle
  override val spinLoopEffects = false

  override val prunable = true

  override fun checker(solverFactory: SolverFactory, program: XCFA, isolated: Set<Int>) =
    Rc11OcChecker(solverFactory, c11Modes(program), isolated)

  override fun inexact(events: Collection<E>, program: XCFA, tags: String?) =
    rc11Inexact(events, tags, c11Modes(program))
}

private val SYNC_FLAGS = listOf("__theta_oc_thread_done_", "__theta_win_start", "__theta_win_done_")

/**
 * The access modes of the events of [xcfa]'s event graph: fences and builtins have their C11
 * orders, thread and mutex flags are release-acquire, other `_Atomic` accesses `seq_cst`, the rest
 * relaxed (non-atomic accesses do not race in a program without undefined behaviour).
 */
/** The C11 synchronization of the events of [xcfa]. */
internal fun c11Modes(xcfa: XCFA): (E) -> C11Mode {
  val atomics = xcfa.globalVars.filter { it.atomic }.map { it.wrappedVar }.toSet()
  return { e ->
    val v = e.const.varDecl
    val tags = c11Tags(e)
    val fence = e.c11Fence
    when {
      fence != null -> C11Mode(fence.acquire, fence.release, fence.sc)
      tags.isNotEmpty() ->
        C11Mode(tags.all { it.acquire }, tags.all { it.release }, tags.all { it.sc })
      e.pid == 0 && e.edge.source.initial -> C11Mode.RLX
      SYNC_FLAGS.any { v.name.startsWith(it) } || v.name.startsWith(MUTEX_FLAG) || e.mutexCell ->
        C11Mode.ACQ_REL
      v in atomics -> C11Mode.SC
      else -> C11Mode.RLX
    }
  }
}

/**
 * Why a graph the encoding accepts may be inconsistent under RC11 (inexact builtin [tags], atomic
 * data in memory, [unblockedRmw]), or null if exact.
 */
internal fun rc11Inexact(events: Collection<E>, tags: String?, access: (E) -> C11Mode): String? {
  tags?.let {
    return it
  }
  events
    .firstOrNull { it.array != null && it.atomicCell }
    ?.let {
      return "atomic memory access ${it.const}"
    }
  val units = events.groupBy { it.clkId }
  return events
    .firstOrNull { r ->
      unblockedRmw(r, access) &&
        units.getValue(r.clkId).any { it.type == WRITE && it.const.varDecl == r.const.varDecl }
    }
    ?.let { "read and write of ${it.const.varDecl.name} outside an atomic block" }
}

/**
 * Whether [r] reads an `_Atomic` variable outside an atomic block, so a write of it in the same
 * edge is not atomic with it (`x = x + 1`).
 */
private fun unblockedRmw(r: E, access: (E) -> C11Mode): Boolean =
  r.type == READ && !r.rmwAtomic && access(r).sc

/**
 * Whether a write of the variable of [this] in its edge is atomic with it: in an atomic block, or
 * on a counter of Theta's own (allocation, thread id), whose edges are atomic by design.
 */
private val E.rmwAtomic: Boolean
  get() =
    inAtomicBlock ||
      array == null &&
        const.varDecl.name.let { it.startsWith(THETA_PREFIX) || it == MALLOC_VAR_NAME }

private const val THETA_PREFIX = "__theta_"

/** Whether the edge of [e] reads [v] other than into the snapshot of a spin loop write. */
private fun programRead(e: E, v: VarDecl<*>): Boolean =
  e.edge.getFlatLabels().any { label ->
    val spin = ((label as? StmtLabel)?.stmt as? AssignStmt<*>)?.varDecl?.name?.startsWith(SPIN)
    spin != true && label.collectVarsWithAccessType()[v].isRead
  }

private const val SPIN = "__theta_spin_"

/** The flags of [hu.bme.mit.theta.xcfa.passes.concurrency.MutexToVarPass]. */
private const val MUTEX_FLAG = "__theta_mutex_flag_"

/**
 * Whether [this] must be atomic with the rest of its unit: a lock flag or an atomic block access.
 */
internal val E.atomicAcrossLocations: Boolean
  get() = const.varDecl.name.startsWith(MUTEX_FLAG) || inAtomicBlock && c11Tags(this).isEmpty()

/**
 * Consistency of an event graph under RC11 (Lahav, Vafeiadis, Kang, Hur, Dreyer: "Repairing
 * Sequential Consistency in C/C++11", PLDI 2017): acyclic `po ∪ rf`, coherence, atomicity of the
 * units' read-modify-writes, strong isolation of the units atomic over several locations (Chong,
 * Sorensen, Wickerson: "The Semantics of Transactions and Weak Memory in x86, Power, ARM, and C++",
 * PLDI 2018), and acyclic `psc`. The SMT encoding over integer clocks, with `hb` as a vector clock
 * per event and thread, is our own.
 */
internal class Rc11OcChecker(
  solverFactory: SolverFactory,
  private val access: (E) -> C11Mode,
  /** Threads of unordered relaxed writes: nothing happens before or after them. */
  private val isolated: Set<Int> = setOf(),
) : OcChecker<E>() {

  override val solver: Solver = solverFactory.createSolver()

  private val prefix = "__rc11_${instances++}"

  private var prepared = false

  override fun prepare(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<Relation<E>>,
    ppos: BooleanGlobalRelation,
    rfs: Map<VarDecl<*>, Set<Relation<E>>>,
    wss: Map<VarDecl<*>, Set<Relation<E>>>,
  ): Boolean {
    encode(events, pos, rfs)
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
    if (!prepared) {
      encode(events, pos, rfs)
      prepared = true
    }
    return assumption?.let { (solver as AssumingSolver).checkAssuming(it) } ?: solver.check()
  }

  override fun getHappensBefore(): GlobalRelation? = null

  override fun getPropagatedClauses(): List<Reason> = emptyList()

  private fun clock(name: String): ConstDecl<IntType> = Decls.Const("${prefix}_$name", Int())

  private fun Collection<Expr<BoolType>>.all(): Expr<BoolType> = And(this)

  private fun add(premises: List<Expr<BoolType>?>, conclusion: Expr<BoolType>) {
    val ps = premises.filterNotNull()
    solver.add(if (ps.isEmpty()) conclusion else Imply(ps.all(), conclusion))
  }

  private fun E.guardOrNull(): Expr<BoolType>? = if (guard.isEmpty()) null else guardExpr

  /** The condition that [a] and [b] (of potentially the same memory) access the same cell. */
  private fun sameCell(a: E, b: E): Expr<BoolType>? = a.interferenceCond(b)

  private fun encode(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<Relation<E>>,
    rfs: Map<VarDecl<*>, Set<Relation<E>>>,
  ) {
    val all = events.values.flatMap { it.values.flatten() }
    val pids = all.map { it.pid }.filter { it !in isolated }.toSortedSet()

    // the index of each event in a topological order of its thread's program order (from 1)
    val idx = HashMap<E, Int>()
    run {
      val succ = pos.filter { it.from.pid == it.to.pid }.groupBy({ it.from }, { it.to })
      val indeg = HashMap<E, Int>()
      pos.filter { it.from.pid == it.to.pid }.forEach { indeg.merge(it.to, 1, Int::plus) }
      for ((_, list) in all.groupBy { it.pid }) {
        val queue = ArrayDeque(list.filter { (indeg[it] ?: 0) == 0 })
        var next = 1
        while (queue.isNotEmpty()) {
          val e = queue.removeFirst()
          idx[e] = next++
          succ[e]?.forEach { if (indeg.merge(it, -1, Int::plus) == 0) queue.add(it) }
        }
      }
      check(idx.size == all.size) { "program order is cyclic" }
    }
    fun idx(e: E) = idx.getValue(e)
    // the events of each thread in index order; two active events are ordered by po as by index
    val threads =
      all.filter { it.pid !in isolated }.groupBy { it.pid }.mapValues { it.value.sortedBy(::idx) }
    val units = all.groupBy { it.clkId }
    val rfsTo = rfs.values.flatten().groupBy { it.to }

    // ---- no thin air: ts increases along po and rf
    val ts = HashMap<E, ConstDecl<IntType>>()
    fun ts(e: E) = ts.getOrPut(e) { clock("ts_${ts.size}") }.ref
    pos.forEach { solver.add(Lt(ts(it.from), ts(it.to))) }
    rfs.values.flatten().forEach { add(listOf(it.declRef), Lt(ts(it.from), ts(it.to))) }

    // ---- happens-before: vector clocks with lower bounds only
    val vc = HashMap<Pair<E, Int>, ConstDecl<IntType>>()
    fun vc(e: E, t: Int): Expr<IntType> =
      if (t == e.pid) Int(idx(e)) else vc.getOrPut(e to t) { clock("vc_${vc.size}") }.ref
    fun flows(premises: List<Expr<BoolType>?>, from: (Int) -> Expr<IntType>, to: E) =
      pids.filter { it != to.pid }.forEach { t -> add(premises, Geq(vc(to, t), from(t))) }
    pos.forEach { po -> flows(listOf(po.from.guardOrNull()), { vc(po.from, it) }, po.to) }

    // ---- sw: release sequences, read-modify-writes and fences
    // rcv(w): the clocks w receives as the write of a read-modify-write, from the release
    // sequences of the write its read reads from
    val rcv = HashMap<Pair<E, Int>, ConstDecl<IntType>>()
    fun rcv(w: E, t: Int): Expr<IntType> = rcv.getOrPut(w to t) { clock("rcv_${rcv.size}") }.ref
    fun rmwRead(w: E): E? =
      units
        .getValue(w.clkId)
        .filter { r ->
          r.type == READ &&
            r.inAtomicBlock &&
            r.const.varDecl == w.const.varDecl &&
            idx(r) < idx(w) &&
            r.potentialSameMemory(w) &&
            programRead(r, r.const.varDecl)
        }
        .maxByOrNull(::idx)
    // the clocks that flow to an acquire reading from w, under premises
    val sources = HashMap<E, List<Pair<List<Expr<BoolType>?>, (Int) -> Expr<IntType>>>>()
    fun sources(w: E) =
      sources.getOrPut(w) {
        buildList {
          if (access(w).release) add(listOf<Expr<BoolType>?>() to { t: Int -> vc(w, t) })
          for (e in threads.getValue(w.pid)) {
            if (idx(e) >= idx(w)) break
            val acc = access(e)
            if (!acc.release) continue
            if (e.c11Fence != null) add(listOf(e.guardOrNull()) to { t: Int -> vc(e, t) })
            else if (
              e.type == WRITE && e.const.varDecl == w.const.varDecl && e.potentialSameMemory(w)
            )
              add(listOf(e.guardOrNull(), sameCell(e, w)) to { t: Int -> vc(e, t) })
          }
          if (rmwRead(w) != null) add(listOf<Expr<BoolType>?>() to { t: Int -> rcv(w, t) })
        }
      }
    for (w in all) {
      if (w.type != WRITE || w.pid in isolated) continue
      val r = rmwRead(w) ?: continue
      for (rf in rfsTo[r].orEmpty()) {
        if (rf.from.pid in isolated) continue
        for ((premises, clock) in sources(rf.from)) {
          val all = premises + listOf(rf.declRef, w.guardOrNull(), sameCell(r, w))
          pids.forEach { t -> add(all, Geq(rcv(w, t), clock(t))) }
        }
      }
    }
    for (rf in rfs.values.flatten()) {
      val (w, r) = rf.from to rf.to
      if (w.pid in isolated || r.pid in isolated) continue
      val targets =
        listOfNotNull(r.takeIf { access(r).acquire }) +
          threads.getValue(r.pid).filter {
            it.c11Fence != null && access(it).acquire && idx(it) > idx(r)
          }
      for (target in targets) for ((premises, clock) in sources(w)) {
        flows(premises + listOf(rf.declRef, target.guardOrNull()), clock, target)
      }
    }

    // the premises of hb(a, b) for active a and b (null: never): within a thread, the active
    // events form one program-order chain
    fun hb(a: E, b: E): List<Expr<BoolType>>? =
      if (a.pid in isolated || b.pid in isolated) null
      else if (a.pid == b.pid) {
        if (idx(a) < idx(b)) listOf() else null
      } else listOf(Leq(Int(idx(a)), vc(b, a.pid)))

    // ---- psc between seq_cst accesses: po, po≠loc;hb;po≠loc, hb|loc here, co and fr below
    val sc = threads.mapValues { (_, l) -> l.filter { it.c11Fence == null && access(it).sc } }
    val s = HashMap<E, ConstDecl<IntType>>()
    fun s(e: E) = s.getOrPut(e) { clock("s_${s.size}") }.ref
    // the premise that [c] is at another location than [a] (null: never), and whether it is
    // certainly there
    fun otherLocation(a: E, c: E): Pair<Expr<BoolType>?, Boolean>? =
      when {
        c.c11Fence != null || c.const.varDecl != a.const.varDecl || !a.potentialSameMemory(c) ->
          null to true
        else -> sameCell(a, c)?.let { Not(it) to false }
      }
    fun implied(c: E, a: E) = a.guard.containsAll(c.guard)
    // N(a): the least index of an active event po-after a at another location (upper bounds);
    // Q(b)[T]: the clock of T at the latest such event po-before b (lower bounds)
    val n = HashMap<E, ConstDecl<IntType>>()
    val q = HashMap<Pair<E, Int>, ConstDecl<IntType>>()
    for ((pid, list) in sc) {
      val thread = threads.getValue(pid)
      for (a in list) {
        val na = clock("n_${n.size}").also { n[a] = it }.ref
        for (c in thread.subList(thread.indexOf(a) + 1, thread.size)) {
          val (other, certain) = otherLocation(a, c) ?: continue
          add(listOf(a.guardOrNull(), c.guardOrNull(), other), Leq(na, Int(idx(c))))
          if (certain && implied(c, a)) break
        }
        for (d in thread.subList(0, thread.indexOf(a)).asReversed()) {
          val (other, certain) = otherLocation(a, d) ?: continue
          for (t in pids) {
            if (t == pid) continue
            val qa = q.getOrPut(a to t) { clock("q_${q.size}") }.ref
            add(listOf(a.guardOrNull(), d.guardOrNull(), other), Geq(qa, vc(d, t)))
          }
          if (certain && implied(d, a)) break
        }
      }
      for ((i, a) in list.withIndex()) for (b in list.subList(i + 1, list.size)) {
        add(listOf(a.guardOrNull(), b.guardOrNull()), Lt(s(a), s(b)))
      }
    }
    for ((pa, la) in sc) for ((pb, lb) in sc) {
      if (pa == pb) continue
      for (a in la) for (b in lb) {
        val premises = listOf(a.guardOrNull(), b.guardOrNull())
        q[b to pa]?.let { add(premises + Leq(n.getValue(a).ref, it.ref), Lt(s(a), s(b))) }
        if (a.const.varDecl == b.const.varDecl && a.potentialSameMemory(b))
          add(premises + listOfNotNull(sameCell(a, b)) + hb(a, b)!!, Lt(s(a), s(b)))
      }
    }
    val scAccesses = sc.values.flatten().toSet()
    fun scAcross(a: E, b: E) = a.pid != b.pid && a in scAccesses && b in scAccesses

    // ---- coherence, atomicity, and the co and fr part of psc, per location
    val dOf = HashMap<VarDecl<*>, (E) -> Expr<IntType>>()
    val dAt = HashMap<VarDecl<*>, (E) -> Expr<IntType>>()
    for ((v, byPid) in events) {
      if (v == C11_FENCE) continue
      val evs = byPid.values.flatten()
      // a single thread's accesses are coherent by program order, unless a write may not happen
      // (a failed compare-exchange, or one on a branch: a read after the merge may read from an
      // earlier write) or the location is memory, whose reads may read from any write of a
      // potentially same cell
      if (
        byPid.size < 2 &&
          evs.none {
            it.conditional || it.array != null || it.type == WRITE && it.guard.isNotEmpty()
          }
      )
        continue
      val writes = evs.filter { it.type == WRITE }
      val d = HashMap<E, ConstDecl<IntType>>()
      fun d(e: E) = d.getOrPut(e) { clock("d_${d.size}") }.ref
      if (evs.none { it.array != null }) dOf[v] = ::d
      dAt[v] = ::d

      // hb|x
      for (a in evs) for (b in evs) {
        if (a == b || !a.potentialSameMemory(b)) continue
        val hb = hb(a, b) ?: continue
        add(listOf(a.guardOrNull(), b.guardOrNull(), sameCell(a, b)) + hb, Lt(d(a), d(b)))
      }
      // co is the order of the writes of a cell by d: strict
      for ((i, w1) in writes.withIndex()) for (w2 in writes.subList(i + 1, writes.size)) {
        if (!w1.potentialSameMemory(w2)) continue
        val premises = listOf(w1.guardOrNull(), w2.guardOrNull(), sameCell(w1, w2))
        add(premises, Neq(d(w1), d(w2)))
        if (scAcross(w1, w2)) {
          add(premises + Lt(d(w1), d(w2)), Lt(s(w1), s(w2)))
          add(premises + Lt(d(w2), d(w1)), Lt(s(w2), s(w1)))
        }
      }
      // rf, and fr: a read precedes every write co-after the one it reads from
      for (rf in rfs[v].orEmpty()) {
        add(listOf(rf.declRef), Lt(d(rf.from), d(rf.to)))
        for (w in writes) {
          if (w == rf.from || !rf.to.potentialSameMemory(w)) continue
          val premises =
            listOf(rf.declRef, w.guardOrNull(), sameCell(rf.to, w), Lt(d(rf.from), d(w)))
          add(premises, Lt(d(rf.to), d(w)))
          if (scAcross(rf.to, w)) add(premises, Lt(s(rf.to), s(w)))
        }
      }
      // atomicity: no write of the cell between a read and a later write of the same unit
      for (r in evs.filter { it.type == READ && !unblockedRmw(it, access) }) {
        val unit = units.getValue(r.clkId)
        for (w in unit) {
          if (w.type != WRITE || w.const.varDecl != v) continue
          if (idx(r) >= idx(w) || !r.potentialSameMemory(w)) continue
          for (other in writes) {
            if (other.clkId == r.clkId || !r.potentialSameMemory(other)) continue
            add(
              listOf(
                r.guardOrNull(),
                w.guardOrNull(),
                other.guardOrNull(),
                sameCell(r, w),
                sameCell(r, other),
              ),
              Or(Lt(d(other), d(r)), Lt(d(w), d(other))),
            )
          }
        }
      }
    }

    // ---- strong isolation: rf ∪ co ∪ fr is acyclic with each unit atomic over several locations
    // as one node; between accesses of a cell, not both reads, it is d (or po without d)
    val blocks =
      all
        .filter {
          !(it.pid == 0 && it.edge.source.initial) &&
            it.const.varDecl != C11_FENCE &&
            it.atomicAcrossLocations
        }
        .groupBy { it.clkId }
        .filterValues { es -> es.map { it.const.varDecl }.toSet().size > 1 }
    val node = HashMap<E, Any>()
    blocks.forEach { (id, es) -> es.forEach { node[it] = id } }
    val iso = HashMap<Any, ConstDecl<IntType>>()
    fun iso(e: E) = iso.getOrPut(node[e] ?: e) { clock("i_${iso.size}") }.ref
    for (v in blocks.values.flatten().map { it.const.varDecl }.toSet()) {
      val evs = events.getValue(v).values.flatten()
      val d = dAt[v]
      for (a in evs) for (b in evs) {
        if (a == b || a.type == READ && b.type == READ || !a.potentialSameMemory(b)) continue
        if ((node[a] ?: a) == (node[b] ?: b)) continue
        val order = if (d != null) Lt(d(a), d(b)) else if (idx(a) < idx(b)) null else continue
        add(listOf(a.guardOrNull(), b.guardOrNull(), sameCell(a, b), order), Lt(iso(a), iso(b)))
      }
    }

    // ---- psc with seq_cst fences: psc_F = [Fsc]; (hb ∪ hb; eco; hb); [Fsc], and the fence parts
    // of psc_base. eco(a, b) is K(a) < K(b) for K(w) = 2 d(w) and K(r) = 2 d(rf(r)) + 1
    val fences = threads.values.flatten().filter { it.c11Fence != null && access(it).sc }
    if (fences.isEmpty()) return
    val kr = HashMap<E, ConstDecl<IntType>>()
    fun key(e: E): Expr<IntType>? {
      val d = dOf[e.const.varDecl] ?: return null
      if (e.type == WRITE) return Add(d(e), d(e))
      return kr
        .getOrPut(e) {
          clock("k_${kr.size}").also { k ->
            for (rf in rfsTo[e].orEmpty()) {
              add(listOf(rf.declRef), Eq(k.ref, Add(Add(d(rf.from), d(rf.from)), Int(1))))
            }
          }
        }
        .ref
    }
    // the events of single-thread locations are ordered by po, so eco adds no psc edge there
    val located =
      threads.values.flatten().filter { it.const.varDecl in dOf }.groupBy { it.const.varDecl }
    // after f: Lo(f, x) the least K, M(f, x, T) the least index in T, of an event at x hb-after f;
    // before g: Hi(g, x) (HiW(g, x)) the greatest K of an event (a write) at x hb-before g, and
    // V(g, x, T) the greatest clock of T at such an event of another thread than T
    val lo = HashMap<Pair<E, VarDecl<*>>, Expr<IntType>>()
    val m = HashMap<Triple<E, VarDecl<*>, Int>, Expr<IntType>>()
    val hi = HashMap<Pair<E, VarDecl<*>>, Expr<IntType>>()
    val hiW = HashMap<Pair<E, VarDecl<*>>, Expr<IntType>>()
    val vv = HashMap<Triple<E, VarDecl<*>, Int>, Expr<IntType>>()
    var aux = 0
    fun fresh() = clock("f_${aux++}").ref
    for (f in fences) for ((x, evs) in located) for (a in evs) {
      hb(f, a)?.let { hb ->
        val premises = listOf(f.guardOrNull(), a.guardOrNull()) + hb
        add(premises, Leq(lo.getOrPut(f to x, ::fresh), key(a)!!))
        add(premises, Leq(m.getOrPut(Triple(f, x, a.pid), ::fresh), Int(idx(a))))
      }
      hb(a, f)?.let { hb ->
        val premises = listOf(f.guardOrNull(), a.guardOrNull()) + hb
        add(premises, Geq(hi.getOrPut(f to x, ::fresh), key(a)!!))
        if (a.type == WRITE) add(premises, Geq(hiW.getOrPut(f to x, ::fresh), key(a)!!))
        for (t in pids) {
          if (t != a.pid) add(premises, Geq(vv.getOrPut(Triple(f, x, t), ::fresh), vc(a, t)))
        }
      }
    }
    for (f in fences) for (g in fences) {
      if (f == g) continue
      val premises = listOf(f.guardOrNull(), g.guardOrNull())
      hb(f, g)?.let { add(premises + it, Lt(s(f), s(g))) }
      for (x in located.keys) {
        val l = lo[f to x] ?: continue
        val h = hi[g to x] ?: continue
        add(premises + Lt(l, h), Lt(s(f), s(g)))
      }
    }
    // P(y)[T]: the clock of T at the latest event po-before y (lower bounds); N(y): the least
    // index of an event po-after y (upper bounds)
    for (y in sc.values.flatten()) {
      val thread = threads.getValue(y.pid)
      val p = pids.filter { it != y.pid }.associateWith { fresh() }
      for (d in thread.subList(0, thread.indexOf(y)).asReversed()) {
        p.forEach { (t, pt) -> add(listOf(y.guardOrNull(), d.guardOrNull()), Geq(pt, vc(d, t))) }
        if (implied(d, y)) break
      }
      val ny = fresh()
      for (c in thread.subList(thread.indexOf(y) + 1, thread.size)) {
        add(listOf(y.guardOrNull(), c.guardOrNull()), Leq(ny, Int(idx(c))))
        if (implied(c, y)) break
      }
      val x = y.const.varDecl
      for (f in fences) {
        val premises = listOf(f.guardOrNull(), y.guardOrNull())
        // f → y: f hb? d po y, or f hb a and a (hb|x ∪ co ∪ fr) y
        if (f.pid == y.pid) {
          if (idx(f) < idx(y)) add(premises, Lt(s(f), s(y))) else add(premises, Lt(s(y), s(f)))
          continue
        }
        add(premises + Leq(Int(idx(f)), p.getValue(f.pid)), Lt(s(f), s(y)))
        if (y.type == WRITE) lo[f to x]?.let { add(premises + Lt(it, key(y)!!), Lt(s(f), s(y))) }
        for (t in pids) {
          if (t == y.pid) continue
          m[Triple(f, x, t)]?.let { add(premises + Leq(it, vc(y, t)), Lt(s(f), s(y))) }
        }
        // y → f: y po c hb? f, or y (hb|x ∪ co ∪ fr) b and b hb f
        add(premises + Leq(ny, vc(f, y.pid)), Lt(s(y), s(f)))
        hiW[f to x]?.let { add(premises + Lt(key(y)!!, it), Lt(s(y), s(f))) }
        vv[Triple(f, x, y.pid)]?.let { add(premises + Leq(Int(idx(y)), it), Lt(s(y), s(f))) }
      }
    }
  }

  companion object {
    private var instances = 0
  }
}
