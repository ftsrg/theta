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
package hu.bme.mit.theta.analysis.pred;

import static hu.bme.mit.theta.core.decl.Decls.Var;
import static hu.bme.mit.theta.core.type.anytype.Exprs.Prime;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.And;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Lt;
import static org.junit.jupiter.api.Assertions.assertEquals;

import hu.bme.mit.theta.analysis.expr.refinement.ItpRefutation;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.type.inttype.IntType;
import org.junit.jupiter.api.Test;

public class ItpRefToPredPrecTest {

    @Test
    public void primedPredicatesAreRejected() {
        final Expr<IntType> x = Var("x", Int()).getRef();
        final Expr<BoolType> unprimed = Lt(x, Int(5));
        final var refutation = ItpRefutation.binary(And(unprimed, Lt(Prime(x), Int(5))), 0, 1);

        final var prec = new ItpRefToPredPrec(ExprSplitters.atoms()).toPrec(refutation, 0);

        assertEquals(PredPrec.of(unprimed), prec);
    }
}
