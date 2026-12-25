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
package hu.bme.mit.theta.frontend.transformation.grammar.expression;

import static com.google.common.base.Preconditions.checkState;
import static hu.bme.mit.theta.core.type.anytype.Exprs.Ite;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.And;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Add;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Div;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Eq;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Mod;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Mul;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Sub;

import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.anytype.IteExpr;
import hu.bme.mit.theta.core.type.inttype.IntLitExpr;
import hu.bme.mit.theta.core.type.inttype.IntModExpr;
import hu.bme.mit.theta.core.type.inttype.IntType;
import hu.bme.mit.theta.core.utils.ExprUtils;
import java.math.BigInteger;

/**
 * The bitwise operators of C over integers instead of bitvectors. The results are exact for the
 * two's complement representation. Operands without an exact encoding are rejected.
 */
final class IntegerBitwise {

    private IntegerBitwise() {}

    static Expr<IntType> shiftLeft(final Expr<IntType> op, final Expr<IntType> by, int width) {
        return Mul(op, powerOfTwo(shiftAmount(by, width)));
    }

    static Expr<IntType> shiftRight(final Expr<IntType> op, final Expr<IntType> by, int width) {
        return Div(op, powerOfTwo(shiftAmount(by, width)));
    }

    static Expr<IntType> and(final Expr<IntType> left, final Expr<IntType> right) {
        if (ExprUtils.simplify(right) instanceof IntLitExpr mask) {
            return mask(left, mask.getValue());
        } else if (ExprUtils.simplify(left) instanceof IntLitExpr mask) {
            return mask(right, mask.getValue());
        }
        checkState(
                isBit(left) && isBit(right),
                "Bitwise operators over integers need a constant operand or single bits.");
        return Ite(And(Eq(left, Int(1)), Eq(right, Int(1))), Int(1), Int(0));
    }

    static Expr<IntType> or(final Expr<IntType> left, final Expr<IntType> right) {
        return Sub(Add(left, right), and(left, right));
    }

    static Expr<IntType> xor(final Expr<IntType> left, final Expr<IntType> right) {
        return Sub(Add(left, right), Mul(Int(2), and(left, right)));
    }

    private static int shiftAmount(final Expr<IntType> by, final int width) {
        checkState(
                ExprUtils.simplify(by) instanceof IntLitExpr amount
                        && amount.getValue().signum() >= 0
                        && amount.getValue().compareTo(BigInteger.valueOf(width)) < 0,
                "Shifts over integers need a constant shift amount less than the width.");
        return ((IntLitExpr) ExprUtils.simplify(by)).getValue().intValueExact();
    }

    /** Adds up the parts of {@code op} that the runs of consecutive ones in the mask select. */
    private static Expr<IntType> mask(final Expr<IntType> op, final BigInteger mask) {
        if (mask.signum() < 0) {
            return Sub(op, mask(op, mask.not()));
        }
        Expr<IntType> result = Int(0);
        BigInteger rest = mask;
        while (rest.signum() != 0) {
            final int low = rest.getLowestSetBit();
            final int length = rest.shiftRight(low).not().getLowestSetBit();
            final Expr<IntType> run = Mod(Div(op, powerOfTwo(low)), powerOfTwo(length));
            result = Add(result, Mul(run, powerOfTwo(low)));
            rest = rest.shiftRight(low + length).shiftLeft(low + length);
        }
        return ExprUtils.simplify(result);
    }

    private static Expr<IntType> powerOfTwo(final int exponent) {
        return Int(BigInteger.TWO.pow(exponent));
    }

    private static boolean isBit(final Expr<?> expr) {
        final Expr<?> simplified = ExprUtils.simplify(expr);
        if (simplified instanceof IntLitExpr literal) {
            return literal.getValue().signum() >= 0 && literal.getValue().bitLength() <= 1;
        } else if (simplified instanceof IteExpr<?> ite) {
            return isBit(ite.getThen()) && isBit(ite.getElse());
        }
        return simplified instanceof IntModExpr mod
                && mod.getRightOp() instanceof IntLitExpr divisor
                && (divisor.getValue().equals(BigInteger.TWO) || isBit(mod.getLeftOp()));
    }
}
