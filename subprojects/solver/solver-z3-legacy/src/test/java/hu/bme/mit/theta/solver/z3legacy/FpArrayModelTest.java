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
package hu.bme.mit.theta.solver.z3legacy;

import static hu.bme.mit.theta.core.decl.Decls.Const;
import static hu.bme.mit.theta.core.type.arraytype.ArrayExprs.Array;
import static hu.bme.mit.theta.core.type.arraytype.ArrayExprs.Read;
import static hu.bme.mit.theta.core.type.fptype.FpExprs.FpAssign;
import static hu.bme.mit.theta.core.type.fptype.FpExprs.FpType;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import hu.bme.mit.theta.core.decl.ConstDecl;
import hu.bme.mit.theta.core.model.ImmutableValuation;
import hu.bme.mit.theta.core.type.arraytype.ArrayLitExpr;
import hu.bme.mit.theta.core.type.arraytype.ArrayType;
import hu.bme.mit.theta.core.type.fptype.FpLitExpr;
import hu.bme.mit.theta.core.type.fptype.FpType;
import hu.bme.mit.theta.core.type.inttype.IntType;
import hu.bme.mit.theta.core.utils.FpUtils;
import hu.bme.mit.theta.solver.Solver;
import org.junit.jupiter.api.Test;

public final class FpArrayModelTest {

    @Test
    public void arrayOfFloatsExtracts() {
        final FpType single = FpType(8, 24);
        final FpLitExpr value = FpUtils.fromString("1.5", single);
        final ConstDecl<ArrayType<IntType, FpType>> array = Const("fp_arr", Array(Int(), single));
        final Solver solver = Z3LegacySolverFactory.getInstance().createSolver();
        solver.add(FpAssign(Read(array.getRef(), Int(3)), value));
        assertTrue(solver.check().isSat());

        final ArrayLitExpr<IntType, FpType> model =
                (ArrayLitExpr<IntType, FpType>) solver.getModel().eval(array).orElseThrow();
        assertEquals(value, Read(model, Int(3)).eval(ImmutableValuation.empty()));
    }
}
