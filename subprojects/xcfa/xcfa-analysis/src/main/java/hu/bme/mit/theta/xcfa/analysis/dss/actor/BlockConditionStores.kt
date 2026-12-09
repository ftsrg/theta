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

import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolExprs.False
import hu.bme.mit.theta.core.type.booltype.BoolExprs.True
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.core.type.booltype.SmartBoolExprs.Or
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPredicateOperators
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.combinePredPrecs
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block

/** A block's states at its entry or exit, with the predicates they were computed with. */
internal data class BlockSummary(val state: Expr<BoolType>, val precision: Set<Expr<BoolType>>) {
  val isTop: Boolean
    get() = state == True()
}

/**
 * A state a block analysis starts from. A [speculative] one is top while a predecessor has not sent
 * anything: its run looks for violations only, and its postcondition is dropped.
 */
internal data class StartState(val summary: BlockSummary, val speculative: Boolean = false)

/**
 * The postconditions a block received, by sender: CPAchecker's `AlwaysReplacePreconditionHandler`.
 * A message replaces everything stored from its sender, and every analysis starts from all of it;
 * analyzing only the new states, or skipping one covered by an older one, makes SAFE unsound.
 */
internal class PreconditionStore(private val operators: DssPredicateOperators) {

  private val bySender = LinkedHashMap<String, List<BlockSummary>>()
  private val inputVersions = LinkedHashMap<String, Int>()
  private val restrictedInputs = HashSet<String>()

  val isEmpty: Boolean
    get() = bySender.isEmpty()

  /** The version of every sender's stored postcondition (`DssPostConditionMessage.inputs`). */
  val versions: Map<String, Int>
    get() = inputVersions.toMap()

  /** Whether a stored postcondition was computed under an imported invariant. */
  val hasRestrictedInput: Boolean
    get() = restrictedInputs.isNotEmpty()

  operator fun get(sender: String): List<BlockSummary>? = bySender[sender]

  fun all(): List<BlockSummary> = bySender.values.flatten()

  fun hasHeardFromAll(senders: Collection<String>): Boolean = bySender.keys.containsAll(senders)

  /** Records [message]'s version and whether it is restricted, not its states. */
  fun recordInputs(message: DssPostConditionMessage) {
    message.provenance?.let { inputVersions[message.senderId] = it.version }
    if (message.restricted) restrictedInputs += message.senderId
    else restrictedInputs -= message.senderId
  }

  fun put(sender: String, states: List<BlockSummary>) {
    bySender[sender] = states
  }

  fun remove(sender: String) {
    bySender.remove(sender)
  }

  /** Returns whether the stored states changed, i.e. whether the block should be re-analyzed. */
  fun store(message: DssPostConditionMessage): Boolean {
    val received = message.postconditions.map { BlockSummary(it, message.precision) }
    recordInputs(message)
    val stored = bySender[message.senderId]
    if (stored != null && statesEqual(received, stored)) {
      // The recorded witness states are keyed by the stored states, which the new ones only repeat
      bySender[message.senderId] = stored.map { it.copy(precision = message.precision) }
      return false
    }
    bySender[message.senderId] = received
    return true
  }

  /**
   * Whether both lists cover the same entry states. CPAchecker matches the states pairwise, but
   * Theta's states are not canonical: the same union can arrive split differently every round.
   */
  private fun statesEqual(states1: List<BlockSummary>, states2: List<BlockSummary>): Boolean {
    val union1 = Or(states1.map { it.state })
    val union2 = Or(states2.map { it.state })
    return operators.isLeq(union1, union2) && operators.isLeq(union2, union1)
  }

  /**
   * Every stored precondition, [top] too for the root, and a speculative [top] while a predecessor
   * of [block] has not sent anything. Top comes at most once.
   */
  fun startStates(block: Block, top: BlockSummary): List<StartState> {
    val states = linkedSetOf<BlockSummary>()
    states.addAll(all())
    if (block.isRoot) states.add(top)
    // Non-top first: a top summary would otherwise deduplicate the others away
    val ordered = states.sortedBy { it.isTop }.map { StartState(it) }.toMutableList()
    val speculative =
      !block.isRoot && !hasHeardFromAll(block.predecessorIds) && states.none { it.isTop }
    if (speculative) ordered += StartState(top, speculative = true)
    val firstTop = ordered.indexOfFirst { it.summary.isTop }
    return ordered.filterIndexed { index, start -> !start.summary.isTop || index == firstTop }
  }

  /** The union of the stored precisions, null if nothing is stored. */
  fun combinedPrecision(): Set<Expr<BoolType>>? =
    if (isEmpty) null else combinePredPrecs(all().map { it.precision })

  /** What the replaced [oldId] sent stands for each of its pieces that is a predecessor now. */
  fun neighborReplaced(oldId: String, predecessors: Collection<String>) {
    bySender.remove(oldId)?.let { stored -> predecessors.forEach { bySender[it] = stored } }
    inputVersions.remove(oldId)?.let { version ->
      predecessors.forEach { inputVersions[it] = version }
    }
    if (restrictedInputs.remove(oldId)) restrictedInputs += predecessors
  }
}

/**
 * CPAchecker's precondition handling (`--dss-precondition-handling CPACHECKER`, its
 * `DCPAAlgorithm.runAnalysis`) over [store]. While the stored preconditions may miss entry states
 * ([isComplete]), analyses start from top, so every received condition analyzed from stored ones is
 * rerun then; a change of complete ones reruns them too. A refutation from states the entry has
 * outgrown would make SAFE unsound.
 */
internal class CpacheckerPreconditions(
  private val store: PreconditionStore,
  private val operators: DssPredicateOperators,
  /** The predecessors in the block's strongly connected component (`BlockGraph`). */
  private val loopPredecessorIds: Set<String>,
) {

  /** The loop predecessors that repeated their postcondition or are unreachable. */
  private val soundPredecessors = hashSetOf<String>()

  /** The predecessors that sent a postcondition, `false` included. */
  private val heardPredecessors = hashSetOf<String>()

  /** Whether an analysis started from stored preconditions since the last rerun. */
  private var analyzedFromStored = false

  /**
   * Stores [message]: a postcondition is new only if it does not imply the sender's stored one, and
   * a new one from outside the loop forgets the loop predecessors'. Returns whether the received
   * violation conditions are to be rerun.
   */
  fun receive(message: DssPostConditionMessage, block: Block): Boolean {
    val sender = message.senderId
    store.recordInputs(message)
    val received = message.postconditions.filter { it != False() }
    val isLoopPredecessor = sender in loopPredecessorIds
    heardPredecessors += sender
    var changed = false
    if (received.isEmpty()) {
      store.remove(sender)
      if (isLoopPredecessor) soundPredecessors += sender
    } else {
      val state = Or(received)
      fun impliesStored(): Boolean {
        val stored = store[sender] ?: return false
        return operators.isLeq(state, Or(stored.map { it.state }))
      }
      if (loopPredecessorIds.isNotEmpty() && !isLoopPredecessor && !impliesStored()) {
        changed = true
        loopPredecessorIds.forEach { store.remove(it) }
        soundPredecessors.clear()
      }
      if (isLoopPredecessor && state == True()) {
        store.remove(sender)
        changed = true
        soundPredecessors -= sender
      } else {
        if (!impliesStored()) {
          changed = true
          soundPredecessors -= sender
        } else if (isLoopPredecessor) soundPredecessors += sender
        store.put(sender, received.map { BlockSummary(it, message.precision) })
      }
    }
    val rerun = if (isComplete(block)) changed else analyzedFromStored
    if (rerun) analyzedFromStored = false
    return rerun
  }

  /**
   * Whether the stored preconditions cover every entry state of [block]: not at the root (top is
   * its precondition), every predecessor has sent, and every loop predecessor is sound.
   */
  private fun isComplete(block: Block): Boolean =
    !block.isRoot &&
      heardPredecessors.containsAll(block.predecessorIds) &&
      soundPredecessors.containsAll(loopPredecessorIds)

  /** CPAchecker's `prepareReachedSet`: the stored postconditions once complete, else [top]. */
  fun startStates(block: Block, top: BlockSummary): List<StartState> {
    val stored = store.all().distinct()
    if (!isComplete(block) || stored.isEmpty()) return listOf(StartState(top))
    analyzedFromStored = true
    return stored.map { StartState(it) }
  }

  fun neighborReplaced(oldId: String, predecessors: Collection<String>) {
    if (heardPredecessors.remove(oldId)) heardPredecessors += predecessors
  }
}

/**
 * The violation conditions a block received, by sender: the latest one of each sender, or every
 * path it sent ([addPath], `--dss-violation-messages PER_PATH`), or the ones kept by their origin
 * ([storeByOrigin], `--dss-violation-storage ORIGIN`).
 */
internal class ViolationConditionStore(private val operators: DssPredicateOperators) {

  enum class Outcome {
    /** Unsatisfiable, or a path already stored: nothing new is stored. */
    IGNORED,
    /** Stored, but the same as the sender's earlier condition. */
    REPEATED,
    NEW,
  }

  /** How [storeByOrigin] took a condition: [kept], and whether its origin is [new]. */
  class Receipt(val kept: Boolean, val new: Boolean)

  private val bySender = LinkedHashMap<String, MutableList<Expr<BoolType>>>()

  /** CPACHECKER: the conditions not kept by their origin, by sender; rerun like the kept ones. */
  private val unkept = LinkedHashMap<String, MutableList<Expr<BoolType>>>()

  /** Senders whose stored conditions came from the neighbor they replaced ([neighborReplaced]). */
  private val inherited = hashSetOf<String>()

  /** The origin each received condition arrived with first, and the kept and all origins. */
  private val receivedOrigins = HashMap<Expr<BoolType>, Set<String>>()
  private val keptOrigins = mutableListOf<Set<String>>()
  private val seenOrigins = mutableListOf<Set<String>>()

  val isEmpty: Boolean
    get() = bySender.isEmpty()

  operator fun get(sender: String): List<Expr<BoolType>>? = bySender[sender]

  /** Every stored condition, with its sender. */
  fun all(): List<Pair<String, Expr<BoolType>>> = pairsOf(bySender)

  /** [all], then the conditions set aside as not kept. */
  fun allWithUnkept(): List<Pair<String, Expr<BoolType>>> = all() + pairsOf(unkept)

  private fun pairsOf(stored: Map<String, List<Expr<BoolType>>>) =
    stored.flatMap { (sender, conditions) -> conditions.map { sender to it } }

  /** The origin [condition] arrived with, empty if none. */
  fun originOf(condition: Expr<BoolType>): Set<String> = receivedOrigins[condition].orEmpty()

  /** The sender's [condition] replaces its earlier ones. */
  fun replace(sender: String, condition: Expr<BoolType>): Outcome {
    inherited.remove(sender)
    val old = bySender.remove(sender).orEmpty()
    if (operators.isUnsat(condition)) return Outcome.IGNORED
    bySender[sender] = mutableListOf(condition)
    return if (condition in old) Outcome.REPEATED else Outcome.NEW
  }

  /** [condition] is one more path of the sender; its first own one replaces what it inherited. */
  fun addPath(sender: String, condition: Expr<BoolType>): Outcome {
    if (inherited.remove(sender)) bySender.remove(sender)
    if (operators.isUnsat(condition)) return Outcome.IGNORED
    val stored = bySender.getOrPut(sender) { mutableListOf() }
    if (condition in stored) return Outcome.IGNORED
    stored += condition
    return Outcome.NEW
  }

  /**
   * CPAchecker's `DCPAAlgorithm.errors`: [condition] is kept if its [origin] includes no kept
   * one's; else it is set aside if [keepUnkept]. Null if it is unsatisfiable, or arrived before.
   */
  fun storeByOrigin(
    sender: String,
    condition: Expr<BoolType>,
    origin: Set<String>,
    keepUnkept: Boolean,
  ): Receipt? {
    if (inherited.remove(sender)) {
      bySender.remove(sender)
      unkept.remove(sender)
    }
    if (operators.isUnsat(condition)) return null
    // A sender never sends a path twice, so a repeat is a replayed message (a cut)
    if (condition in receivedOrigins) return null
    receivedOrigins[condition] = origin
    val kept = keptOrigins.none { origin.containsAll(it) }
    if (kept) {
      keptOrigins += origin
      bySender.getOrPut(sender) { mutableListOf() } += condition
    } else if (keepUnkept) unkept.getOrPut(sender) { mutableListOf() } += condition
    val new = seenOrigins.none { origin.containsAll(it) }
    seenOrigins += origin
    return Receipt(kept, new)
  }

  /**
   * What the replaced [oldId] sent stands for each of its pieces that is a successor now, until the
   * piece's own first message replaces it.
   */
  fun neighborReplaced(oldId: String, successors: Collection<String>) {
    for (stored in listOf(bySender, unkept)) {
      stored.remove(oldId)?.let { conditions ->
        successors.forEach { stored[it] = conditions.toMutableList() }
        inherited += successors
      }
    }
    inherited -= oldId
  }
}
