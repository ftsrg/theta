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
import hu.bme.mit.theta.core.decl.VarDecl

internal fun interface MemoryConsistencyModelFilter {
  operator fun invoke(
    events: Map<VarDecl<*>, Map<Int, List<E>>>,
    pos: List<R>,
    wss: Map<VarDecl<*>, Set<R>>,
  ): Pair<
    BooleanGlobalRelation, // ppo
    Map<VarDecl<*>, Set<R>>, // wss
  >
}

/** The memory models of the OC checkers, each a CAT model ([OcPpoModel]). */
@Suppress("unused")
enum class XcfaOcMemoryConsistencyModel(internal val ppoModel: OcPpoModel) {
  SC(OcPpoModel.SC),
  WSC(OcPpoModel.WSC),
  TSO(OcPpoModel.TSO),
  PSO(OcPpoModel.PSO),
}
