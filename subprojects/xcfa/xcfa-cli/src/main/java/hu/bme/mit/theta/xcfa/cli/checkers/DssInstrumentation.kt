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
package hu.bme.mit.theta.xcfa.cli.checkers

import hu.bme.mit.theta.common.exception.NotSolvableException
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.graphsolver.patterns.constraints.MCM
import hu.bme.mit.theta.xcfa.ErrorDetection
import hu.bme.mit.theta.xcfa.XcfaProperty
import hu.bme.mit.theta.xcfa.analysis.XcfaPrec
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.CheckerFactory
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssUnprovenTerminationException
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.XcfaChecker
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withSolverConstructionLock
import hu.bme.mit.theta.xcfa.cli.params.AsgCegarConfig
import hu.bme.mit.theta.xcfa.cli.params.Backend
import hu.bme.mit.theta.xcfa.cli.params.Domain
import hu.bme.mit.theta.xcfa.cli.params.SpecBackendConfig
import hu.bme.mit.theta.xcfa.cli.params.SpecFrontendConfig
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
import hu.bme.mit.theta.xcfa.model.XCFA
import hu.bme.mit.theta.xcfa.passes.ProcedurePassManager
import hu.bme.mit.theta.xcfa.passes.memory.ByteMemoryPass
import hu.bme.mit.theta.xcfa.passes.memory.DereferenceToArrayPass
import hu.bme.mit.theta.xcfa.passes.memory.FlatMemoryPass
import hu.bme.mit.theta.xcfa.passes.procedures.NoSideEffectPass
import hu.bme.mit.theta.xcfa.passes.procedures.UnresolvedInvokeToHavocPass
import hu.bme.mit.theta.xcfa.passes.property.MemsafetyPass
import hu.bme.mit.theta.xcfa.passes.property.OverflowDetectionPass
import hu.bme.mit.theta.xcfa.passes.structure.DeterministicPass
import hu.bme.mit.theta.xcfa.passes.structure.EliminateSelfLoops
import hu.bme.mit.theta.xcfa.passes.structure.HavocPromotionAndRange
import hu.bme.mit.theta.xcfa.passes.structure.NormalizePass

/**
 * Whether [property]'s checks are still to be added to the blocks: the frontend left them out
 * ([XcfaProperty.instrumentPerBlock]). A portfolio's DSS step gets the portfolio's program, which
 * has them already.
 */
internal fun instrumentsBlocks(property: XcfaProperty): Boolean =
  property.deferredInstrumentation && property.verifiedProperty == property.inputProperty

/**
 * The passes `CPasses` leaves to the blocks with [XcfaProperty.instrumentPerBlock], in its order,
 * ending with DSS's conversion of the dereferences to the shared memory arrays
 * (`withSharedMemory`). New instances for every instrumentation of [program], as they keep their
 * state across its blocks.
 */
internal fun dssBlockPasses(
  property: XcfaProperty,
  parseContext: ParseContext,
  program: XCFA,
  logger: Logger,
): ProcedurePassManager {
  // The specification is transformed for the blocks only: the program's stays as the input's
  val blockProperty = property.copy()
  val memsafety =
    if (!property.deferredMemsafety) emptyList()
    else
      listOf(
        MemsafetyPass(
          blockProperty,
          parseContext,
          MemsafetyPass.Stage.BLOCK,
          MemsafetyPass.staticObjectSizes(program, parseContext),
        ),
        NoSideEffectPass(parseContext),
        NormalizePass(),
        DeterministicPass(),
        EliminateSelfLoops(),
        HavocPromotionAndRange(parseContext),
      )
  return ProcedurePassManager(
    listOf(NormalizePass(), DeterministicPass()) +
      memsafety +
      listOf(
        OverflowDetectionPass(blockProperty, parseContext),
        UnresolvedInvokeToHavocPass(parseContext, logger),
        FlatMemoryPass(parseContext),
        ByteMemoryPass(parseContext),
        NormalizePass(),
        DereferenceToArrayPass(),
      )
  )
}

/**
 * [inner], after a liveness check that the block has no non-terminating run from its start states.
 * A block graph without cycles then makes the program terminate. A run the check finds may be
 * spurious, as the start states over-approximate, but no condition is sent back for it: DSS reports
 * an unknown verdict instead ([DssUnprovenTerminationException]).
 */
internal fun checkingTermination(
  inner: CheckerFactory,
  solver: String,
  parseContext: ParseContext,
  mcm: MCM,
  logger: Logger,
): CheckerFactory = { blockXcfa ->
  val reachability = inner(blockXcfa)
  object : XcfaChecker {
    override fun check() = terminating().let { reachability.check() }

    override fun check(input: XcfaPrec<*>?) = terminating().let { reachability.check(input) }

    private fun terminating() {
      val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
      config.inputConfig.property = XcfaProperty(ErrorDetection.TERMINATION)
      config.backendConfig.backend = Backend.LIVENESS_CEGAR
      config.backendConfig.createSpecConfig()
      (config.backendConfig.specConfig as AsgCegarConfig).let {
        // The start states are predicates, which an explicit domain cannot refine towards
        it.abstractorConfig.domain = Domain.PRED_CART
        it.abstractorConfig.abstractionSolver = solver
        it.refinerConfig.refinementSolver = solver
      }
      val liveness = withSolverConstructionLock {
        getAsgCegarChecker(blockXcfa, parseContext, mcm, config, logger)
      }
      val result =
        try {
          liveness.check()
        } catch (e: NotSolvableException) {
          // Its refinement cannot exclude a lasso (a loop that needs a ranking function)
          throw DssUnprovenTerminationException(
            "DSS: the liveness check of block ${blockXcfa.name} is undecided: ${e.message}"
          )
        }
      if (result.isUnsafe) {
        throw DssUnprovenTerminationException(
          "DSS: block ${blockXcfa.name} may not terminate from its start states"
        )
      }
      check(result.isSafe) { "Inconclusive liveness check of block ${blockXcfa.name}: $result" }
    }
  }
}
