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
import static hu.bme.mit.theta.core.type.bvtype.BvExprs.BvType;
import static hu.bme.mit.theta.core.type.bvtype.BvExprs.Extract;
import static hu.bme.mit.theta.core.type.bvtype.BvExprs.SDiv;
import static hu.bme.mit.theta.core.type.bvtype.BvExprs.SMod;
import static hu.bme.mit.theta.core.type.bvtype.BvExprs.SRem;
import static hu.bme.mit.theta.core.type.bvtype.BvExprs.UDiv;
import static hu.bme.mit.theta.core.type.bvtype.BvExprs.URem;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;
import static org.junit.jupiter.api.Assertions.assertEquals;
import static org.junit.jupiter.api.Assertions.assertTrue;

import com.microsoft.z3legacy.BitVecExpr;
import com.microsoft.z3legacy.Context;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.bvtype.BvType;
import hu.bme.mit.theta.core.type.fptype.FpType;
import java.util.List;
import org.junit.jupiter.api.Test;

public class Z3TermTransformerTest {

    static {
        Z3LegacySolverFactory.getInstance();
    }

    @Test
    public void internalDivisionsAreTransformedBack() {
        final Expr<BvType> x = Const("x", BvType(8)).getRef();
        final Expr<BvType> y = Const("y", BvType(8)).getRef();
        try (final Context context = new Context()) {
            final var symbols = new Z3SymbolTable();
            final var typeSymbols = new Z3TypeSymbolTable();
            final var toZ3 = new Z3TransformationManager(symbols, typeSymbols, context);
            final var toTheta = new Z3TermTransformer(symbols, typeSymbols);
            for (final Expr<?> expr :
                    List.of(UDiv(x, y), SDiv(x, y), SMod(x, y), URem(x, y), SRem(x, y))) {
                // Simplification introduces the internal variants, e.g., bvudiv_i for bvudiv
                final var term = toZ3.toTerm(expr).simplify();
                assertTrue(term.getFuncDecl().getName().toString().endsWith("_i"));
                assertEquals(expr, toTheta.toExpr(term));
            }
        }
    }

    @Test
    public void nonLiteralFpTermIsTransformedBack() {
        final Expr<BvType> bits = Const("bits", BvType(32)).getRef();
        try (final Context context = new Context()) {
            final var symbols = new Z3SymbolTable();
            final var typeSymbols = new Z3TypeSymbolTable();
            final var toZ3 = new Z3TransformationManager(symbols, typeSymbols, context);
            final var toTheta = new Z3TermTransformer(symbols, typeSymbols);
            final var term =
                    context.mkFP(
                            (BitVecExpr) toZ3.toTerm(Extract(bits, Int(31), Int(32))),
                            (BitVecExpr) toZ3.toTerm(Extract(bits, Int(23), Int(31))),
                            (BitVecExpr) toZ3.toTerm(Extract(bits, Int(0), Int(23))));
            assertEquals(FpType.of(8, 24), toTheta.toExpr(term).getType());
        }
    }
}
