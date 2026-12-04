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

import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.Block
import java.util.concurrent.BlockingQueue
import java.util.concurrent.LinkedBlockingQueue
import java.util.concurrent.Semaphore

internal const val OBSERVER_ID = "__observer__"
internal const val VISUALIZER_ID = "__visualizer__"

/**
 * The inboxes, broadcaster and non-block actors of an in-process run on [networks], which the
 * concurrent and the sequential executor share; each executor only schedules them.
 *
 * Inboxes are in block id order, then the observer, the visualizer and the coordinator. With
 * several networks, a failure reaches only its own network ([connectionOf]'s scope).
 */
internal class DssNetworkWiring(
  val networks: List<DssNetwork>,
  coordinator: DssCoordinatorFactory?,
  visualizationLog: MutableList<DssLogEntry>?,
  /** The ids of the actors processing a message, which no quiescence check may overlook. */
  val active: MutableSet<String>,
) {

  val separate: Boolean = networks.size > 1

  val blockIds: List<String> = networks.flatMap { it.blockIds }

  val inboxes: MutableMap<String, BlockingQueue<DssMessage>>

  val broadcaster: DssMessageBroadcaster

  val observer: DssObserverActor

  val visualizer: DssVisualizationActor?

  private val coordinatorFactory = coordinator

  init {
    checkUniqueBlockIds(networks)
    val extraIds =
      listOfNotNull(
        VISUALIZER_ID.takeIf { visualizationLog != null },
        COORDINATOR_ID.takeIf { coordinator != null },
      )
    inboxes =
      (blockIds.sorted() + OBSERVER_ID + extraIds).associateWithTo(linkedMapOf()) {
        // Arrival order, so the final messages can't end the visualizer's run early
        if (it == VISUALIZER_ID) LinkedBlockingQueue() else createDssMessageQueue()
      }
    val blockIdSet = blockIds.toSet()
    broadcaster =
      DssMessageBroadcaster(
        inboxes.mapValues { (id, queue) ->
          (if (id in blockIdSet) DssActorRole.BLOCK else DssActorRole.OBSERVER) to queue
        }
      )
    observer =
      DssObserverActor(
        OBSERVER_ID,
        connectionOf(OBSERVER_ID),
        blockIds.size,
        if (separate) networks.map { it.blockIds } else emptyList(),
      )
    visualizer =
      visualizationLog?.let {
        DssVisualizationActor(VISUALIZER_ID, connectionOf(VISUALIZER_ID), blockIds.size, it)
      }
  }

  fun connectionOf(
    id: String,
    failureScope: Set<String>? = null,
    cutHandler: DssCutHandler? = null,
  ): DssConnection =
    DssConnection(inboxes.getValue(id), broadcaster, active, failureScope, cutHandler)

  /** The actor of [block] in [network]; [permits] bound the behavior calls running at a time. */
  fun blockActor(
    network: DssNetwork,
    block: Block,
    permits: Semaphore? = null,
    cutHandler: DssCutHandler? = null,
  ): DssBlockActor =
    DssBlockActor(
      block,
      connectionOf(block.id, network.blockIds.takeIf { separate }, cutHandler),
      network.behaviorFor(block),
      permits,
    )

  /**
   * Builds the coordinator, if there is one; after the block actors, as the executors always did. A
   * single network's coordinator takes part in its quiescence (`DssConjectureActor`), which several
   * networks' separate quiescence checks would leave out.
   */
  fun createCoordinator(): DssWorker? =
    coordinatorFactory?.invoke(connectionOf(COORDINATOR_ID))?.also {
      require(!separate || it !is DssConjectureActor) {
        "Conjectures need a single network: each network's quiescence leaves the coordinator out"
      }
    }
}
