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

import hu.bme.mit.theta.analysis.algorithm.oc.EventType.WRITE
import hu.bme.mit.theta.core.decl.Decls
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.type.booltype.BoolExprs.Bool
import hu.bme.mit.theta.core.type.booltype.BoolType
import hu.bme.mit.theta.xcfa.model.AtomicBeginLabel
import hu.bme.mit.theta.xcfa.passes.concurrency.C11AccessMode
import hu.bme.mit.theta.xcfa.utils.getFlatLabels

/** The memory models of the OC checkers ([OcMemoryModel]). */
@Suppress("unused")
enum class XcfaOcMemoryConsistencyModel(cat: CatModel) {
  SC(OcCatModels.SC),
  WSC(OcCatModels.WSC),
  TSO(OcCatModels.TSO),
  PSO(OcCatModels.PSO),
  RR(OcCatModels.RR),
  RW(OcCatModels.RW),
  WW(OcCatModels.WW),
  WR(OcCatModels.WR),
  RMO(OcCatModels.RMO),
  ALPHA(OcCatModels.ALPHA),
  RC11(OcCatModels.RC11),
  RC11_CAT(OcCatModels.RC11_CAT);

  internal val model = OcMemoryModel(cat)
}

internal val C11_FENCE: VarDecl<BoolType> = Decls.Var("__theta_c11_fence", Bool())

/** The [C11AccessMode] tags of the builtin [e] belongs to, for its own variable. */
internal fun c11Tags(e: E): List<C11AccessMode> =
  if (!e.inAtomicBlock) listOf()
  else
    e.edge
      .getFlatLabels()
      .filterIsInstance<AtomicBeginLabel>()
      .mapNotNull { it.metadata as? C11AccessMode }
      .filter { it.location == e.const.varDecl }

/**
 * Why an execution of [events] a hardware model allows may not be allowed under the C11 orders of
 * the program (inexact builtin [tags], stores to atomic memory), or null if they are exact.
 */
internal fun c11Inexact(events: Collection<E>, tags: String?): String? =
  tags
    ?: events
      .firstOrNull { it.type == WRITE && it.array != null && it.atomicCell }
      ?.let { "atomic memory store ${it.const}" }
