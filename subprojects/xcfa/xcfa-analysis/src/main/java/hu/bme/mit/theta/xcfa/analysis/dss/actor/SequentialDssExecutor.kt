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

import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssBlockCutRequest
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.BlockGraph

private const val SEQUENTIAL_EXECUTOR_ID = "sequential-executor"

/** CPAchecker's `SequentialDssExecutor`: round-robin, SAFE once every queue is empty. */
fun runDssActorsSequentially(
  blockGraph: BlockGraph,
  behaviorFor: (Block) -> DssBlockBehavior,
  visualizationLog: MutableList<DssLogEntry>? = null,
): DssResult =
  runDssNetworksSequentially(listOf(DssNetwork(blockGraph, behaviorFor)), null, visualizationLog)
    .result

private fun executorId(networks: List<DssNetwork>, index: Int) =
  if (networks.size == 1) SEQUENTIAL_EXECUTOR_ID else "$SEQUENTIAL_EXECUTOR_ID-$index"

/**
 * [runDssActorsSequentially] for several [networks]: a network is SAFE once its own queues are
 * empty after a round. With a [cutter] (one network only), a block that asks to be cut is replaced
 * by its pieces while the others keep their state ([InPlaceCut]).
 */
fun runDssNetworksSequentially(
  networks: List<DssNetwork>,
  coordinator: DssCoordinatorFactory? = null,
  visualizationLog: MutableList<DssLogEntry>? = null,
  cutter: DssBlockCutter? = null,
): DssRun {
  val wiring = DssNetworkWiring(networks, coordinator, visualizationLog, mutableSetOf())
  val separate = wiring.separate
  val inboxes = wiring.inboxes
  val broadcaster = wiring.broadcaster
  val observer = wiring.observer
  val blockActors = linkedMapOf<String, DssBlockActor>()
  val pendingStarts = ArrayDeque<String>()
  val inPlace =
    if (cutter == null || separate || coordinator != null || visualizationLog != null) null
    else InPlaceCut(networks.single(), wiring, blockActors, cutter, pendingStarts)
  for (network in networks) {
    for (block in network.blockGraph.blocks) {
      blockActors[block.id] = wiring.blockActor(network, block, cutHandler = inPlace)
    }
  }
  val coordinatorActor = wiring.createCoordinator()

  // The coordinator's own id may differ from its queue's
  fun workerOf(queueId: String): DssWorker =
    blockActors[queueId]
      ?: when (queueId) {
        OBSERVER_ID -> observer
        VISUALIZER_ID -> wiring.visualizer!!
        COORDINATOR_ID -> coordinatorActor!!
        else -> error("No DSS actor reads queue $queueId")
      }

  // A failed start ends its network (a cut restarts the run), so its other blocks need not start.
  // Every other network must start, or its unstarted blocks would look quiet, that is SAFE.
  val failedStarts = mutableSetOf<Int>()
  fun startPending(): Boolean {
    var startedAny = false
    while (pendingStarts.isNotEmpty()) {
      val id = pendingStarts.removeFirst()
      val actor = blockActors[id] ?: continue
      val index = networks.indexOfFirst { id in it.blockIds }.coerceAtLeast(0)
      if (index in failedStarts) continue
      startedAny = true
      if (!actor.start()) failedStarts += index
    }
    return startedAny
  }
  networks.forEach { pendingStarts.addAll(it.blockIds) }
  startPending()

  // Round-robin, so a self-feeding loop block can't starve the others
  fun hasWorkLeft() =
    !observer.shutdownRequested() ||
      inboxes.any { (id, queue) -> !workerOf(id).shutdownRequested() && queue.isNotEmpty() }
  while (hasWorkLeft()) {
    var processedAny = false
    // A cut changes the inboxes meanwhile
    for ((id, queue) in inboxes.entries.map { it.key to it.value }) {
      if (id !in inboxes) continue
      val worker = workerOf(id)
      if (worker.shutdownRequested()) {
        queue.clear()
        continue
      }
      val message = queue.poll() ?: continue
      processedAny = true
      worker.processOneMessage(message)
    }
    // The pieces of a cut block start
    processedAny = startPending() || processedAny
    if (observer.shutdownRequested()) continue
    if (!separate) {
      if (!processedAny) {
        broadcaster.broadcastToAll(DssResultMessage(SEQUENTIAL_EXECUTOR_ID, DssResult.SAFE))
      }
      continue
    }
    // A RESULT already sent sits in every live block's queue, so no network looks quiet then
    val quiet =
      networks.indices.firstOrNull { index ->
        val ids = networks[index].blockIds
        ids.none { blockActors.getValue(it).shutdownRequested() } &&
          ids.all { inboxes.getValue(it).isEmpty() }
      }
    if (quiet != null) {
      broadcaster.broadcastToAll(DssResultMessage(executorId(networks, quiet), DssResult.SAFE))
    } else {
      check(processedAny) { "DSS networks stopped without a verdict" }
    }
  }

  // Cutting needs one network, and the root block that reports a violation may be a new piece
  val network =
    if (inPlace != null) 0
    else networkOf(networks, observer.resultSender) { executorId(networks, it) }
  return DssRun(observer.verdict(), network, listOfNotNull(inPlace?.graph))
}

/**
 * Replaces a block of a single sequential [network] that asked to be cut by its pieces, while the
 * other blocks keep their state. A piece must hear the latest message of every outer neighbor, the
 * neighbors re-key what they stored from the block to the adjacent pieces, and what the block sent
 * that is still queued is dropped: a stale entry under the old id would outlive the block.
 */
private class InPlaceCut(
  private val network: DssNetwork,
  private val wiring: DssNetworkWiring,
  private val blockActors: MutableMap<String, DssBlockActor>,
  private val cutter: DssBlockCutter,
  private val pendingStarts: ArrayDeque<String>,
) : DssCutHandler {

  /** The graph as the cuts so far have changed it. */
  var graph: BlockGraph = network.blockGraph
    private set

  override fun cut(blockId: String, request: DssBlockCutRequest): Boolean {
    val old = graph.blocks.singleOrNull { it.id == blockId } ?: return false
    val cutGraph = cutter.cut(graph, blockId) ?: return false
    val oldIds = graph.blocks.mapTo(hashSetOf()) { it.id }
    val pieces = cutGraph.blocks.filter { it.id !in oldIds }
    val neighbors = (old.predecessorIds + old.successorIds) - old.id

    retire(blockId, neighbors)
    pieces.forEach(::add)
    for (neighbor in cutGraph.blocks) {
      if (neighbor.id !in neighbors) continue
      val before = graph.blocks.single { it.id == neighbor.id }
      val replacements =
        (neighbor.predecessorIds + neighbor.successorIds) -
          (before.predecessorIds + before.successorIds)
      blockActors.getValue(neighbor.id).neighborReplaced(blockId, neighbor, replacements)
    }
    wiring.observer.blockReplaced(blockId, pieces.size)
    replayLastMessages(old, pieces)
    graph = cutGraph
    return true
  }

  private fun retire(blockId: String, neighbors: Set<String>) {
    blockActors.remove(blockId)?.retire()
    wiring.inboxes.remove(blockId)
    wiring.broadcaster.unregister(blockId)
    // What the block sent and is still queued stood for its latest message, which its pieces
    // replace
    neighbors.forEach { id -> wiring.inboxes[id]?.removeIf { it.senderId == blockId } }
  }

  private fun add(piece: Block) {
    val queue = createDssMessageQueue()
    wiring.inboxes[piece.id] = queue
    wiring.broadcaster.register(piece.id, queue)
    blockActors[piece.id] = wiring.blockActor(network, piece, cutHandler = this)
    pendingStarts.add(piece.id)
  }

  /** The pieces start as the block did, then hear what its neighbors last said to it. */
  private fun replayLastMessages(old: Block, pieces: List<Block>) {
    val entries = pieces.filter { it.initialLocation == old.initialLocation }
    val exits = pieces.filter { it.finalLocation == old.finalLocation }
    for (id in old.predecessorIds - old.id) {
      wiring.broadcaster.lastPostCondition(id)?.let { message ->
        entries.forEach { wiring.inboxes.getValue(it.id).add(message) }
      }
    }
    for (id in old.successorIds - old.id) {
      wiring.broadcaster.lastViolationConditions(id).forEach { message ->
        exits.forEach { wiring.inboxes.getValue(it.id).add(message) }
      }
    }
  }
}
