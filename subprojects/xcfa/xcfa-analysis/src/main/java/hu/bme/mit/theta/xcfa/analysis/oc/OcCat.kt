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

import hu.bme.mit.theta.analysis.algorithm.oc.OcChecker
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.And
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Not
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Or
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.FalseExpr
import hu.bme.mit.theta.core.type.booltype.NotExpr
import hu.bme.mit.theta.core.type.booltype.TrueExpr
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.xcfa.model.XCFA

/*
 * Memory models as CAT definitions (Alglave, Maranget, Tautschnig: "Herding Cats", TOPLAS 2014),
 * written in a Kotlin DSL: `acyclic(ppo or rfe or co or fr)` instead of `acyclic ppo | rfe | co |
 * fr`. Every model is decided by the generic encoding ([CatOcChecker]); the shapes the OC
 * checkers and graph k-induction know more about are recognized from the definition
 * ([PpoFragment]), never from the name of the model.
 */

/** The kind of an event of a CAT model. */
internal enum class CatKind {
  READ,
  WRITE,
  FENCE,
}

/** The C11 synchronization an event takes part in ([c11Modes]). */
internal data class C11Mode(val acquire: Boolean, val release: Boolean, val sc: Boolean = false) {
  companion object {
    val RLX = C11Mode(acquire = false, release = false)
    val ACQ_REL = C11Mode(acquire = true, release = true)
    val SC = C11Mode(acquire = true, release = true, sc = true)
  }
}

/**
 * An event as the static relations of a CAT model see it: an event of an event graph, or an access
 * of a label of the window program ([OcWindow]).
 */
internal interface CatAccess {
  val kind: CatKind
  val mode: C11Mode

  /** The condition that this and [other] access the same location (a literal if known). */
  fun sameLocation(other: CatAccess): Expr<BoolType>
}

/** What the static base relations know of a pair of events, besides the events themselves. */
internal data class CatPair(
  val po: Boolean,
  val sameThread: Boolean,
  val sameUnit: Boolean,
  val identical: Boolean,
) {
  companion object {
    /** A pair of different events of one thread, the first before the second. */
    val PO = CatPair(po = true, sameThread = true, sameUnit = false, identical = false)
  }
}

/** A set of events. */
internal class CatSet(private val name: String, val contains: (CatAccess) -> Boolean) {
  infix fun or(other: CatSet) = CatSet("($this | $other)") { contains(it) || other.contains(it) }

  infix fun and(other: CatSet) = CatSet("($this & $other)") { contains(it) && other.contains(it) }

  operator fun minus(other: CatSet) =
    CatSet("($this \\ $other)") { contains(it) && !other.contains(it) }

  override fun toString() = name

  override fun equals(other: Any?) = other is CatSet && other.name == name

  override fun hashCode() = name.hashCode()
}

/** A relation over events; data classes, so that the recognized shapes compare structurally. */
internal sealed class CatRel {
  infix fun or(other: CatRel): CatRel = Union(disjuncts + other.disjuncts)

  infix fun and(other: CatRel): CatRel = Inter(this, other)

  operator fun minus(other: CatRel): CatRel = Diff(this, other)

  /** Sequential composition, CAT's `;`. */
  infix fun then(other: CatRel): CatRel = Seq(this, other)

  val plus: CatRel
    get() = Plus(this)

  val opt: CatRel
    get() = this or Id

  val star: CatRel
    get() = Plus(this).opt

  val inv: CatRel
    get() = Inverse(this)

  open val disjuncts: List<CatRel>
    get() = listOf(this)

  data object Po : CatRel()

  data object Rf : CatRel()

  data object Co : CatRel()

  data object Loc : CatRel()

  /** Pairs of the same thread; the initial writes are a thread of their own. */
  data object Int : CatRel()

  data object Ext : CatRel()

  /** Pairs of the same atomic unit (a block of the program, as `rmw` in CAT). */
  data object Unit : CatRel()

  data object Id : CatRel()

  data class Ident(val set: CatSet) : CatRel()

  data class Cross(val from: CatSet, val to: CatSet) : CatRel()

  data class Union(override val disjuncts: List<CatRel>) : CatRel()

  data class Inter(val left: CatRel, val right: CatRel) : CatRel()

  data class Diff(val left: CatRel, val right: CatRel) : CatRel()

  data class Seq(val left: CatRel, val right: CatRel) : CatRel()

  data class Plus(val rel: CatRel) : CatRel()

  data class Inverse(val rel: CatRel) : CatRel()

  /** No read-from or coherence order: known from the program alone. */
  val static: Boolean
    get() =
      when (this) {
        Rf,
        Co -> false
        is Union -> disjuncts.all { it.static }
        is Inter -> left.static && right.static
        is Diff -> left.static && right.static
        is Seq -> left.static && right.static
        is Plus -> rel.static
        is Inverse -> rel.static
        else -> true
      }

  /** Static, and decided by the two events of a pair alone ([local]). */
  val isLocal: Boolean
    get() =
      when (this) {
        Rf,
        Co,
        is Plus,
        is Inverse -> false
        is Union -> disjuncts.all { it.isLocal }
        is Inter -> left.isLocal && right.isLocal
        is Diff -> left.isLocal && right.isLocal
        is Seq -> (left is Ident || right is Ident) && left.isLocal && right.isLocal
        else -> true
      }

  /**
   * In positive CAT: no difference except from a relation [byLabels], and the atomic units only as
   * [Cat.rmw]. The relation of a sub-graph is then contained in the one of the graph.
   */
  val positive: Boolean
    get() =
      when (this) {
        Cat.rmw -> true
        Int,
        Unit -> false
        is Union -> disjuncts.all { it.positive }
        is Inter -> left.positive && right.positive
        is Diff -> left.positive && right.byLabels
        is Seq -> left.positive && right.positive
        is Plus -> rel.positive
        is Inverse -> rel.positive
        else -> true
      }

  /** Decided by the labels of the two events (kind, mode and location). */
  private val byLabels: Boolean
    get() =
      when (this) {
        Loc,
        is Cross -> true
        is Union -> disjuncts.all { it.byLabels }
        is Inter -> left.byLabels && right.byLabels
        is Diff -> left.byLabels && right.byLabels
        else -> false
      }

  /** Static and within the program order (so its pairs are between units of one thread). */
  val poBounded: Boolean
    get() =
      when (this) {
        Po -> true
        is Union -> disjuncts.all { it.poBounded }
        is Inter -> left.poBounded || right.poBounded
        is Diff -> left.poBounded
        is Seq ->
          (left is Ident && right.poBounded) ||
            (right is Ident && left.poBounded) ||
            (left.poBounded && right.poBounded)
        else -> false
      } && static

  /**
   * Whether a local relation holds for the pair [a], [b], as a condition: a literal unless it
   * depends on whether they access the same memory location.
   */
  fun local(a: CatAccess, b: CatAccess, pair: CatPair): Expr<BoolType> =
    when (this) {
      Po -> lit(pair.po)
      Loc -> a.sameLocation(b)
      Int -> lit(pair.sameThread)
      Ext -> lit(!pair.sameThread)
      Unit -> lit(pair.sameUnit)
      Id -> lit(pair.identical)
      is Ident -> lit(pair.identical && set.contains(a))
      is Cross -> lit(from.contains(a) && to.contains(b))
      is Union -> or(disjuncts.map { it.local(a, b, pair) })
      is Inter -> and(left.local(a, b, pair), right.local(a, b, pair))
      is Diff -> and(left.local(a, b, pair), not(right.local(a, b, pair)))
      is Seq ->
        when {
          left is Ident -> if (left.set.contains(a)) right.local(a, b, pair) else False()
          right is Ident -> if (right.set.contains(b)) left.local(a, b, pair) else False()
          else -> error("not local: $this")
        }
      else -> error("not local: $this")
    }

  override fun toString(): String =
    when (this) {
      Po -> "po"
      Rf -> "rf"
      Co -> "co"
      Loc -> "loc"
      Int -> "int"
      Ext -> "ext"
      Unit -> "unit"
      Id -> "id"
      is Ident -> "[$set]"
      is Cross -> "$from * $to"
      is Union -> disjuncts.joinToString(" | ", "(", ")")
      is Inter -> "($left & $right)"
      is Diff -> "($left \\ $right)"
      is Seq -> "($left; $right)"
      is Plus -> "$rel+"
      is Inverse -> "$rel^-1"
    }
}

/** An axiom of a CAT model. */
internal sealed class CatAxiom {
  abstract val rel: CatRel

  data class Acyclic(override val rel: CatRel) : CatAxiom()

  data class Irreflexive(override val rel: CatRel) : CatAxiom()

  data class Empty(override val rel: CatRel) : CatAxiom()
}

/**
 * A decision procedure written for one model, which its author declares equivalent to the generic
 * encoding of the model's axioms; it may weaken the model only where its [inexact] says so.
 */
internal interface CatAccelerator {
  /** Whether a spin loop may be summarised by its effect (`SpinLoopEffectPass`). */
  val spinLoopEffects: Boolean

  /** Whether read-from candidates overwritten in program order may be pruned. */
  val prunable: Boolean

  fun checker(solverFactory: SolverFactory, program: XCFA, isolated: Set<Int>): OcChecker<E>

  fun inexact(events: Collection<E>, program: XCFA, tags: String?): String?
}

/**
 * A memory model: CAT axioms over the program's events. [declaredWindow] is the window under which
 * the author declares graph k-induction sound, for a model whose soundness is not derived from its
 * definition ([window]); [lockedRmw] makes each read-modify-write a full fence event, as a locked
 * instruction is, and [failedCasReads] makes a failed compare-exchange only read.
 */
internal class CatModel(
  val name: String,
  val axioms: List<CatAxiom>,
  val lockedRmw: Boolean = false,
  val failedCasReads: Boolean = false,
  val declaredWindow: WindowState? = null,
  val accelerator: CatAccelerator? = null,
) {
  /** The shape the fast checkers and the generic window handle, if the model has it. */
  val fragment: PpoFragment? by lazy { PpoFragment.of(this) }

  /**
   * Whether a read never reads a write of its own thread other than the last one before it, as the
   * event graph has it: the model forbids each such execution ([CatExecution.ownReads]).
   */
  val readsLastOwnWrite: Boolean by lazy { CatExecution.ownReads().none { it.allowedBy(this) } }

  /**
   * Every axiom is in positive CAT ([CatRel.positive]), so consistency carries over to the
   * well-formed sub-graphs of a consistent graph, which the own-state window needs.
   */
  val downwardClosed: Boolean by lazy { axioms.all { it.rel.positive } }

  /**
   * Whether an acyclic axiom orders all communication (`rf`, `co`, `fr`, possibly external only),
   * so the clock per atomic unit of [CatOcChecker] makes a unit atomic over all its locations (else
   * it adds that axiom for the units that must be).
   */
  val indivisibleUnits: Boolean by lazy {
    axioms.any { axiom ->
      val ds = ((axiom.rel as? CatRel.Plus)?.rel ?: axiom.rel).disjuncts
      axiom is CatAxiom.Acyclic &&
        listOf(Cat.rf to Cat.rfe, Cat.co to Cat.coe, Cat.fr to Cat.fre).all { (r, re) ->
          r in ds || re in ds
        }
    }
  }

  /**
   * Whether the model forbids thin air: an acyclic axiom orders `po` into writes and `rf` (or the
   * model's shape does, [PpoFragment.prunable]). Only then are the values of the input's runs
   * ([OcValueSets]) an invariant of its consistent executions.
   */
  val noThinAir: Boolean by lazy {
    fragment?.prunable == true ||
      axioms.any { axiom ->
        val ds = ((axiom.rel as? CatRel.Plus)?.rel ?: axiom.rel).disjuncts
        axiom is CatAxiom.Acyclic && Cat.po in ds && Cat.rf in ds
      }
  }

  /**
   * The window of graph k-induction ([OcWindow]), or null if it may be unsound: the one of the
   * model's shape ([PpoFragment.window]), the declared one, or the own-state window.
   */
  val window: WindowState? by lazy {
    fragment?.window ?: declaredWindow ?: WindowState.OWN_STATE.takeIf { downwardClosed }
  }

  override fun toString() = name
}

/**
 * A finite execution to evaluate a model on: the events with their threads (in program order),
 * locations, read-from and coherence order.
 */
internal class CatExecution(
  private val events: List<Concrete>,
  private val rf: Set<Pair<Int, Int>>,
  private val co: Set<Pair<Int, Int>>,
) {
  data class Concrete(
    val tid: Int,
    override val kind: CatKind,
    override val mode: C11Mode,
    val location: Int? = null,
  ) : CatAccess {
    override fun sameLocation(other: CatAccess): Expr<BoolType> =
      lit(location != null && location == (other as Concrete).location)
  }

  private val ids = events.indices

  fun allowedBy(model: CatModel) =
    model.axioms.all { axiom ->
      val pairs = eval(axiom.rel)
      when (axiom) {
        is CatAxiom.Acyclic -> closure(pairs).none { it.first == it.second }
        is CatAxiom.Irreflexive -> pairs.none { it.first == it.second }
        is CatAxiom.Empty -> pairs.isEmpty()
      }
    }

  private fun eval(rel: CatRel): Set<Pair<Int, Int>> =
    when {
      rel.isLocal ->
        ids
          .flatMap { i -> ids.map { j -> i to j } }
          .filter { (i, j) ->
            val (a, b) = events[i] to events[j]
            val pair = CatPair(a.tid == b.tid && i < j, a.tid == b.tid, i == j, i == j)
            rel.local(a, b, pair) is TrueExpr
          }
          .toSet()
      rel == CatRel.Rf -> rf
      rel == CatRel.Co -> co
      rel is CatRel.Union -> rel.disjuncts.flatMap { eval(it) }.toSet()
      rel is CatRel.Inter -> eval(rel.left) intersect eval(rel.right)
      rel is CatRel.Diff -> eval(rel.left) - eval(rel.right)
      rel is CatRel.Seq -> {
        val right = eval(rel.right).groupBy({ it.first }, { it.second })
        eval(rel.left).flatMap { (a, b) -> right[b].orEmpty().map { a to it } }.toSet()
      }
      rel is CatRel.Inverse -> eval(rel.rel).map { it.second to it.first }.toSet()
      rel is CatRel.Plus -> closure(eval(rel.rel))
      else -> error("Unexpected relation $rel")
    }

  private fun closure(pairs: Set<Pair<Int, Int>>): Set<Pair<Int, Int>> {
    val result = pairs.toMutableSet()
    for (k in ids) for (i in ids) for (j in ids) {
      if (i to k in result && k to j in result) result.add(i to j)
    }
    return result
  }

  companion object {
    private val MODES =
      listOf(C11Mode.RLX, C11Mode(true, false), C11Mode(false, true), C11Mode.ACQ_REL, C11Mode.SC)

    /**
     * The executions, under every access mode, of a read of a write of its own thread that it does
     * not see in the event graph: one overwritten before the read, or one after it.
     */
    fun ownReads(): Sequence<CatExecution> = sequence {
      for (m1 in MODES) for (m2 in MODES) for (m3 in MODES) {
        val (w1, w2, r) =
          Triple(
            Concrete(0, CatKind.WRITE, m1, 0),
            Concrete(0, CatKind.WRITE, m2, 0),
            Concrete(0, CatKind.READ, m3, 0),
          )
        yield(CatExecution(listOf(w1, w2, r), setOf(0 to 2), setOf(0 to 1)))
      }
      for (m1 in MODES) for (m2 in MODES) {
        val (r, w) = Concrete(0, CatKind.READ, m1, 0) to Concrete(0, CatKind.WRITE, m2, 0)
        yield(CatExecution(listOf(r, w), setOf(1 to 0), setOf()))
      }
    }
  }
}

/** Builds a [CatModel]: the axioms are the `acyclic`, `irreflexive` and `empty` calls. */
internal class CatBuilder {
  val axioms = mutableListOf<CatAxiom>()

  fun acyclic(rel: CatRel) = axioms.add(CatAxiom.Acyclic(rel))

  fun irreflexive(rel: CatRel) = axioms.add(CatAxiom.Irreflexive(rel))

  fun empty(rel: CatRel) = axioms.add(CatAxiom.Empty(rel))
}

internal fun cat(
  name: String,
  lockedRmw: Boolean = false,
  failedCasReads: Boolean = false,
  declaredWindow: WindowState? = null,
  accelerator: CatAccelerator? = null,
  axioms: CatBuilder.() -> kotlin.Unit,
) =
  CatModel(
    name,
    CatBuilder().apply(axioms).axioms.toList(),
    lockedRmw,
    failedCasReads,
    declaredWindow,
    accelerator,
  )

/** The vocabulary of the DSL. */
internal object Cat {
  val R = CatSet("R") { it.kind == CatKind.READ }
  val W = CatSet("W") { it.kind == CatKind.WRITE }
  val F = CatSet("F") { it.kind == CatKind.FENCE }
  val M = R or W
  val ALL = M or F
  val ACQ = CatSet("ACQ") { it.mode.acquire }
  val REL = CatSet("REL") { it.mode.release }
  val SC = CatSet("SC") { it.mode.sc }

  val po: CatRel = CatRel.Po
  val rf: CatRel = CatRel.Rf
  val co: CatRel = CatRel.Co
  val loc: CatRel = CatRel.Loc
  val int: CatRel = CatRel.Int
  val ext: CatRel = CatRel.Ext
  val unit: CatRel = CatRel.Unit
  val id: CatRel = CatRel.Id
  val fr: CatRel = rf.inv then co
  val rfe: CatRel = rf and ext
  val rfi: CatRel = rf and int
  val coe: CatRel = co and ext
  val fre: CatRel = fr and ext
  val poloc: CatRel = po and loc
  val rmw: CatRel = ident(R) then ((po and loc and unit) then ident(W))

  fun ident(set: CatSet): CatRel = CatRel.Ident(set)

  operator fun CatSet.times(other: CatSet): CatRel = CatRel.Cross(this, other)

  /** SC per location: the shape the event graph assumes for the writes of a thread. */
  val uniproc: CatRel = poloc or rf or co or fr
}

/**
 * The CAT fragment `acyclic(ppo | rf' | co | fr)` with a [ppo] that is local and within `po`, and
 * `rf'` either `rf` or `rfe` ([internalRf]); optionally without `co | fr` ([coherent]), and with
 * the axiom `acyclic(po-loc | rf | co | fr)` ([uniproc]).
 */
internal class PpoFragment(
  val ppo: CatRel,
  val internalRf: Boolean,
  val coherent: Boolean,
  val uniproc: Boolean,
) {
  /** Whether [ppo] certainly holds between every pair of the [from] and [to] events. */
  private fun covers(from: CatSet, to: CatSet, sameLocation: Boolean? = null) =
    UNIVERSE.all { a ->
      UNIVERSE.all { b ->
        !from.contains(a) ||
          !to.contains(b) ||
          (sameLocation?.let { listOf(it) } ?: listOf(true, false)).all { same ->
            ppo.local(a.at(same), b.at(same), CatPair.PO) is TrueExpr
          }
      }
    }

  /** The program order is preserved: the model is SC. */
  val isSc: Boolean by lazy { internalRf && coherent && covers(Cat.ALL, Cat.ALL) }

  /**
   * A read of a thread reads its last write of the location or a write of another thread, as the
   * event graph has it, and the writes of a location are coherent with the program order.
   */
  val ownWritesCoherent: Boolean by lazy {
    uniproc || internalRf && coherent && covers(Cat.W, Cat.M, sameLocation = true)
  }

  /**
   * Coherence and an acyclic `po | rf`, on which pruning read-from candidates relies: every
   * program-order pair into a write is preserved.
   */
  val prunable: Boolean by lazy { coherent && ownWritesCoherent && covers(Cat.M, Cat.W) }

  /** The OC checkers' own encoding is of this shape with the whole `rf`. */
  val native: Boolean by lazy {
    internalRf && coherent && (!uniproc || covers(Cat.M, Cat.M, sameLocation = true))
  }

  /**
   * The window under which graph k-induction is sound for the shape ([OcWindow]): a read after the
   * cut of a write before it reads the last one (by `co | fr`), and only a write may be delayed
   * past a later read of its thread, which the pending phase covers with arbitrary reads.
   */
  val window: WindowState? by lazy {
    when {
      !coherent || !ownWritesCoherent -> null
      isSc -> WindowState.LAST_WRITES
      covers(Cat.M, Cat.W) && covers(Cat.R, Cat.M) -> WindowState.PENDING
      else -> null
    }
  }

  companion object {
    /** Every kind and access mode of an event; [at] gives its location. */
    private val UNIVERSE: List<Probe> =
      listOf(CatKind.READ, CatKind.WRITE, CatKind.FENCE).flatMap { kind ->
        listOf(C11Mode.RLX, C11Mode(true, false), C11Mode(false, true), C11Mode.ACQ_REL, C11Mode.SC)
          .map { Probe(kind, it, null) }
      }

    private data class Probe(
      override val kind: CatKind,
      override val mode: C11Mode,
      val same: Boolean?,
    ) : CatAccess {
      fun at(same: Boolean) = copy(same = same)

      override fun sameLocation(other: CatAccess): Expr<BoolType> =
        lit(kind != CatKind.FENCE && other.kind != CatKind.FENCE && same == true)
    }

    fun of(model: CatModel): PpoFragment? {
      val unions =
        model.axioms.map { if (it is CatAxiom.Acyclic) it.rel.disjuncts else return null }
      val uniproc = unions.filter { it.toSet() == Cat.uniproc.disjuncts.toSet() }
      val main = unions.filter { it !in uniproc }
      if (uniproc.size > 1 || main.size != 1) return null
      val ghb = main.single()
      val rfs = ghb.filter { it == Cat.rf || it == Cat.rfe }
      val com = ghb.filter { it == Cat.co || it == Cat.fr }
      val ppo = ghb - rfs.toSet() - com.toSet()
      if (rfs.size != 1 || com.size == 1 || ppo.isEmpty()) return null
      if (!ppo.all { it.isLocal && it.poBounded }) return null
      return PpoFragment(
        ppo.reduce(CatRel::or),
        rfs.single() == Cat.rf,
        com.size == 2,
        uniproc.isNotEmpty(),
      )
    }
  }
}

internal fun lit(b: Boolean): Expr<BoolType> = if (b) True() else False()

internal fun and(vararg es: Expr<BoolType>): Expr<BoolType> = and(es.toList())

internal fun and(es: List<Expr<BoolType>>): Expr<BoolType> {
  if (es.any { it is FalseExpr }) return False()
  val rest = es.filter { it !is TrueExpr }.distinct()
  return when (rest.size) {
    0 -> True()
    1 -> rest.first()
    else -> And(rest)
  }
}

internal fun or(es: List<Expr<BoolType>>): Expr<BoolType> {
  if (es.any { it is TrueExpr }) return True()
  val rest = es.filter { it !is FalseExpr }.distinct()
  return when (rest.size) {
    0 -> False()
    1 -> rest.first()
    else -> Or(rest)
  }
}

internal fun not(e: Expr<BoolType>): Expr<BoolType> =
  when (e) {
    is TrueExpr -> False()
    is FalseExpr -> True()
    is NotExpr -> e.op
    else -> Not(e)
  }
