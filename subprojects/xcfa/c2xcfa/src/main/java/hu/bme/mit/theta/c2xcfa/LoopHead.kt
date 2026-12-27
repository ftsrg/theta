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
package hu.bme.mit.theta.c2xcfa

import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.frontend.transformation.model.statements.CStatement

/**
 * A C loop, marking the locations where its controlling expression is evaluated, or where this
 * evaluation starts if it has side effects. A loop of `goto` statements marks its label. Inlining
 * copies the marker with the location metadata, so the states of all marked locations together
 * describe every evaluation. When a pass removes or unrolls a marked location, evaluations may pass
 * through unmarked ones, so the loop is no longer [complete].
 */
class LoopHead(
  val loop: CStatement,
  val variablesAtGuard: Map<String, VarDecl<*>>,
  val functionName: String,
) {
  var complete = true
    private set

  fun markIncomplete() {
    complete = false
  }
}
