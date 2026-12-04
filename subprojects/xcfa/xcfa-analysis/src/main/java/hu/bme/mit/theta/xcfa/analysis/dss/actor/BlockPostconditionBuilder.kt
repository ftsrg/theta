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

import hu.bme.mit.theta.analysis.algorithm.SafetyResult
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.solver.SolverFactory
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.packPostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.packTreePostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.recoverDssFailure
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.model.XcfaLocation

/**
 * The postcondition of a SAFE block run: the abstract states at the exit, or with
 * [DssPostconditionOptions.tree] the paths of a CEGAR checker's tree, abstracted only at the exit.
 */
internal class BlockPostconditionBuilder(
  private val options: DssPostconditionOptions,
  private val solverFactory: SolverFactory,
  private val statistics: DssBlockStatistics,
) {

  fun build(
    result: SafetyResult<LocationInvariants, *>,
    exit: XcfaLocation,
    precision: Set<Expr<BoolType>>,
  ): Expr<BoolType> =
    treePostcondition(result.asSafe().proof, exit, precision) ?: packPostcondition(result, exit)

  /** Null without a tree, or if a query fails: the plain postcondition is just as sound. */
  private fun treePostcondition(
    proof: LocationInvariants,
    exit: XcfaLocation,
    precision: Set<Expr<BoolType>>,
  ): Expr<BoolType>? {
    if (!options.tree || proof.tree == null) return null
    return recoverDssFailure({
      statistics.treePostconditionFailures++
      null
    }) {
      packTreePostcondition(
          proof,
          exit,
          precision,
          solverFactory,
          exactExits = options.treeExitPaths,
          abstraction = options.treeAbstraction,
        )
        ?.also { statistics.treePostconditions++ }
    }
  }
}
