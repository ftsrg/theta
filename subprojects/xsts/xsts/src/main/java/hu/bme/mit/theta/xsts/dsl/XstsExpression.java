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
package hu.bme.mit.theta.xsts.dsl;

import static com.google.common.base.Preconditions.checkArgument;
import static com.google.common.base.Preconditions.checkNotNull;
import static hu.bme.mit.theta.common.Utils.head;
import static hu.bme.mit.theta.common.Utils.tail;
import static hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.*;
import static hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq;
import static hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Neq;
import static hu.bme.mit.theta.core.type.arraytype.ArrayExprs.*;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.*;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;
import static hu.bme.mit.theta.core.type.rattype.RatExprs.Rat;
import static hu.bme.mit.theta.core.utils.ExprUtils.simplify;
import static hu.bme.mit.theta.core.utils.TypeUtils.cast;
import static hu.bme.mit.theta.core.utils.TypeUtils.castBv;
import static hu.bme.mit.theta.core.utils.TypeUtils.castFp;
import static hu.bme.mit.theta.xsts.dsl.gen.XstsDslParser.*;
import static java.util.stream.Collectors.toList;

import com.google.common.collect.ImmutableList;
import hu.bme.mit.theta.common.Tuple2;
import hu.bme.mit.theta.common.dsl.DynamicScope;
import hu.bme.mit.theta.common.dsl.Env;
import hu.bme.mit.theta.common.dsl.Symbol;
import hu.bme.mit.theta.common.dsl.SymbolTable;
import hu.bme.mit.theta.core.decl.Decl;
import hu.bme.mit.theta.core.dsl.ParseException;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.Type;
import hu.bme.mit.theta.core.type.abstracttype.*;
import hu.bme.mit.theta.core.type.arraytype.ArrayType;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.type.booltype.FalseExpr;
import hu.bme.mit.theta.core.type.booltype.TrueExpr;
import hu.bme.mit.theta.core.type.bvtype.BvExprs;
import hu.bme.mit.theta.core.type.bvtype.BvType;
import hu.bme.mit.theta.core.type.enumtype.EnumLitExpr;
import hu.bme.mit.theta.core.type.enumtype.EnumType;
import hu.bme.mit.theta.core.type.fptype.FpExprs;
import hu.bme.mit.theta.core.type.fptype.FpRoundingMode;
import hu.bme.mit.theta.core.type.fptype.FpType;
import hu.bme.mit.theta.core.type.inttype.IntLitExpr;
import hu.bme.mit.theta.core.type.inttype.IntType;
import hu.bme.mit.theta.core.type.rattype.RatType;
import hu.bme.mit.theta.core.utils.BvUtils;
import hu.bme.mit.theta.core.utils.FpUtils;
import hu.bme.mit.theta.xsts.dsl.gen.XstsDslBaseVisitor;
import java.math.BigDecimal;
import java.math.BigInteger;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collection;
import java.util.List;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;
import java.util.stream.IntStream;
import java.util.stream.Stream;
import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.Token;
import org.antlr.v4.runtime.tree.ParseTree;

final class XstsExpression {

    private final DynamicScope scope;
    private final SymbolTable typeTable;
    private final ExprContext context;

    public XstsExpression(
            final DynamicScope scope, final SymbolTable typeTable, final ExprContext context) {
        this.scope = checkNotNull(scope);
        this.typeTable = checkNotNull(typeTable);
        this.context = checkNotNull(context);
    }

    public Expr<?> instantiate(final Env env) {
        return instantiate(env, null);
    }

    /**
     * Literals whose type depends on their context (decimals, {@code nan}, {@code inf}, and
     * integers in a floating-point or rational context) take their type from the other operand of
     * their operator, or else from {@code expectedType}, which may be null.
     */
    public Expr<?> instantiate(final Env env, final Type expectedType) {
        final ExprCreatorVisitor visitor = new ExprCreatorVisitor(scope, typeTable, env);
        final Expr<?> expr = visitor.visitTyped(context, expectedType);
        if (expr == null) {
            throw new AssertionError();
        } else {
            return expr;
        }
    }

    private static final class ExprCreatorVisitor extends XstsDslBaseVisitor<Expr<?>> {

        private static final Set<String> ROUNDING_BUILTINS =
                Set.of("fpadd", "fpsub", "fpmul", "fpdiv", "fpsqrt", "fproundtoint", "fptofp");

        private DynamicScope currentScope;
        private final SymbolTable typeTable;
        private final Env env;
        private Type expectedType = null;

        private ExprCreatorVisitor(
                final DynamicScope scope, final SymbolTable typeTable, final Env env) {
            currentScope = checkNotNull(scope);
            this.typeTable = checkNotNull(typeTable);
            this.env = checkNotNull(env);
        }

        private Expr<?> visitTyped(final ParseTree ctx, final Type expected) {
            final Type saved = expectedType;
            expectedType = expected;
            try {
                return ctx.accept(this);
            } finally {
                expectedType = saved;
            }
        }

        /** Whether the type of the subtree is decided by its context (see instantiate). */
        private static boolean isContextTyped(final ParseTree tree) {
            if (tree instanceof DecLitExprContext
                    || tree instanceof IntLitExprContext
                    || tree instanceof NanExprContext
                    || tree instanceof InfExprContext) {
                return true;
            } else if (tree instanceof ParenExprContext paren) {
                return isContextTyped(paren.op);
            } else if (tree instanceof UnaryExprContext unary && unary.op != null) {
                return isContextTyped(unary.op);
            } else if (tree instanceof AdditiveExprContext additive) {
                return additive.ops.stream().allMatch(ExprCreatorVisitor::isContextTyped);
            } else if (tree instanceof MultiplicativeExprContext multiplicative) {
                return multiplicative.ops.stream().allMatch(ExprCreatorVisitor::isContextTyped);
            } else if (tree instanceof IteExprContext ite && ite.cond != null) {
                return isContextTyped(ite.then) && isContextTyped(ite.elze);
            } else if (tree instanceof ParserRuleContext rule && rule.getChildCount() == 1) {
                return isContextTyped(rule.getChild(0));
            } else {
                return false;
            }
        }

        /**
         * Visits operands that must have the same type: context-typed ones are visited last, with
         * the type of the first other operand, or with {@code hint} if there is none.
         */
        private List<Expr<?>> visitUnified(final List<? extends ParseTree> ctxs, final Type hint) {
            final Expr<?>[] results = new Expr<?>[ctxs.size()];
            Type commonType = null;
            for (int i = 0; i < ctxs.size(); i++) {
                if (!isContextTyped(ctxs.get(i))) {
                    results[i] = visitTyped(ctxs.get(i), hint);
                    if (commonType == null) {
                        commonType = results[i].getType();
                    }
                }
            }
            final Type literalType = commonType != null ? commonType : hint;
            for (int i = 0; i < ctxs.size(); i++) {
                if (results[i] == null) {
                    results[i] = visitTyped(ctxs.get(i), literalType);
                }
            }
            return Arrays.asList(results);
        }

        @Override
        public Expr<?> visitIteExpr(final IteExprContext ctx) {
            if (ctx.cond != null) {
                final Expr<BoolType> cond = cast(visitTyped(ctx.cond, Bool()), Bool());
                final List<Expr<?>> branches =
                        visitUnified(List.of(ctx.then, ctx.elze), expectedType);
                return Ite(cond, branches.get(0), branches.get(1));
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitIffExpr(final IffExprContext ctx) {
            if (ctx.rightOp != null) {
                final Expr<BoolType> leftOp = cast(visitTyped(ctx.leftOp, Bool()), Bool());
                final Expr<BoolType> rightOp = cast(visitTyped(ctx.rightOp, Bool()), Bool());
                return Iff(leftOp, rightOp);
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitImplyExpr(final ImplyExprContext ctx) {
            if (ctx.rightOp != null) {
                final Expr<BoolType> leftOp = cast(visitTyped(ctx.leftOp, Bool()), Bool());
                final Expr<BoolType> rightOp = cast(visitTyped(ctx.rightOp, Bool()), Bool());
                return Imply(leftOp, rightOp);
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitOrExpr(final OrExprContext ctx) {
            if (ctx.ops.size() > 1) {
                final Stream<Expr<BoolType>> opStream =
                        ctx.ops.stream().map(op -> cast(visitTyped(op, Bool()), Bool()));
                final Collection<Expr<BoolType>> ops = opStream.collect(toList());
                return Or(ops);
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitXorExpr(final XorExprContext ctx) {
            if (ctx.rightOp != null) {
                final Expr<BoolType> leftOp = cast(visitTyped(ctx.leftOp, Bool()), Bool());
                final Expr<BoolType> rightOp = cast(visitTyped(ctx.rightOp, Bool()), Bool());
                return Xor(leftOp, rightOp);
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitAndExpr(final AndExprContext ctx) {
            if (ctx.ops.size() > 1) {
                final Stream<Expr<BoolType>> opStream =
                        ctx.ops.stream().map(op -> cast(visitTyped(op, Bool()), Bool()));
                final Collection<Expr<BoolType>> ops = opStream.collect(toList());
                return And(ops);
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitNotExpr(final NotExprContext ctx) {
            if (ctx.op != null) {
                final Expr<BoolType> op = cast(visitTyped(ctx.op, Bool()), Bool());
                return Not(op);
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitEqualityExpr(final EqualityExprContext ctx) {
            if (ctx.rightOp != null) {
                boolean inverse = isContextTyped(ctx.leftOp) && !isContextTyped(ctx.rightOp);
                Expr<?> firstOp;
                if (inverse) {
                    firstOp = visitTyped(ctx.rightOp, null);
                } else {
                    try {
                        firstOp = visitTyped(ctx.leftOp, null);
                    } catch (ParseException e) {
                        // It's possible that the left side is an enum literal
                        // So we have to parse enum type from the right side first
                        firstOp = visitTyped(ctx.rightOp, null);
                        inverse = true;
                    }
                }
                if (firstOp.getType() instanceof EnumType enumType) {
                    env.push();
                    enumType.getValues()
                            .forEach(
                                    literal ->
                                            CustomTypeDeclarationUtil.declareTypeWithShortName(
                                                    currentScope, enumType, literal, env));
                }
                final Expr<?> secondOp =
                        visitTyped(inverse ? ctx.leftOp : ctx.rightOp, firstOp.getType());
                if (firstOp.getType() instanceof EnumType) env.pop();
                final Expr<?> leftOp = inverse ? secondOp : firstOp;
                final Expr<?> rightOp = inverse ? firstOp : secondOp;
                return switch (ctx.oper.getType()) {
                    case EQ -> Eq(leftOp, rightOp);
                    case NEQ -> Neq(leftOp, rightOp);
                    default -> throw new ParseException(ctx, "Unknown operator");
                };

            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitRelationExpr(final RelationExprContext ctx) {
            if (ctx.rightOp != null) {
                final List<Expr<?>> ops = visitUnified(List.of(ctx.leftOp, ctx.rightOp), null);
                final Expr<?> leftOp = ops.get(0);
                final Expr<?> rightOp = ops.get(1);
                if (leftOp.getType() instanceof BvType || rightOp.getType() instanceof BvType) {
                    throw new ParseException(
                            ctx,
                            "Bitvector comparison needs an explicit signedness: use bvult, bvule,"
                                    + " bvugt, bvuge, bvslt, bvsle, bvsgt or bvsge");
                }

                switch (ctx.oper.getType()) {
                    case LT:
                        return Lt(leftOp, rightOp);
                    case LEQ:
                        return Leq(leftOp, rightOp);
                    case GT:
                        return Gt(leftOp, rightOp);
                    case GEQ:
                        return Geq(leftOp, rightOp);
                    default:
                        throw new ParseException(ctx, "Unknown operator");
                }

            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitAdditiveExpr(final AdditiveExprContext ctx) {
            if (ctx.ops.size() > 1) {
                final List<Expr<?>> ops = visitUnified(ctx.ops, expectedType);

                final Expr<?> opsHead = ops.get(0);
                final List<? extends Expr<?>> opsTail = ops.subList(1, ops.size());

                return createAdditiveExpr(opsHead, opsTail, ctx.opers, ctx);
            } else {
                return visitChildren(ctx);
            }
        }

        private Expr<?> createAdditiveExpr(
                final Expr<?> opsHead,
                final List<? extends Expr<?>> opsTail,
                final List<? extends Token> opers,
                final AdditiveExprContext ctx) {
            checkArgument(opsTail.size() == opers.size());

            if (opsTail.isEmpty()) {
                return opsHead;
            } else {
                final Expr<?> newOpsHead = opsTail.get(0);
                final List<? extends Expr<?>> newOpsTail = opsTail.subList(1, opsTail.size());

                final Token operHead = opers.get(0);
                final List<? extends Token> opersTail = opers.subList(1, opers.size());

                final Expr<?> subExpr = createAdditiveSubExpr(opsHead, newOpsHead, operHead, ctx);

                return createAdditiveExpr(subExpr, newOpsTail, opersTail, ctx);
            }
        }

        private Expr<?> createAdditiveSubExpr(
                final Expr<?> leftOp,
                final Expr<?> rightOp,
                final Token oper,
                final AdditiveExprContext ctx) {
            switch (oper.getType()) {
                case PLUS:
                    return createAddExpr(leftOp, rightOp);

                case MINUS:
                    return createSubExpr(leftOp, rightOp);

                default:
                    throw new ParseException(ctx, "Unknown operator '" + oper.getText() + "'");
            }
        }

        private AddExpr<?> createAddExpr(final Expr<?> leftOp, final Expr<?> rightOp) {
            if (leftOp instanceof AddExpr) {
                final AddExpr<?> addLeftOp = (AddExpr<?>) leftOp;
                final List<Expr<?>> ops =
                        ImmutableList.<Expr<?>>builder()
                                .addAll(addLeftOp.getOps())
                                .add(rightOp)
                                .build();
                return Add(ops);
            } else {
                return Add(leftOp, rightOp);
            }
        }

        private SubExpr<?> createSubExpr(final Expr<?> leftOp, final Expr<?> rightOp) {
            return Sub(leftOp, rightOp);
        }

        @Override
        public Expr<?> visitMultiplicativeExpr(final MultiplicativeExprContext ctx) {
            if (ctx.ops.size() > 1) {
                final List<Expr<?>> ops = visitUnified(ctx.ops, expectedType);

                final Expr<?> opsHead = ops.get(0);
                final List<? extends Expr<?>> opsTail = ops.subList(1, ops.size());

                return createMutliplicativeExpr(opsHead, opsTail, ctx.opers, ctx);
            } else {
                return visitChildren(ctx);
            }
        }

        private Expr<?> createMutliplicativeExpr(
                final Expr<?> opsHead,
                final List<? extends Expr<?>> opsTail,
                final List<? extends Token> opers,
                final MultiplicativeExprContext ctx) {
            checkArgument(opsTail.size() == opers.size());

            if (opsTail.isEmpty()) {
                return opsHead;
            } else {
                final Expr<?> newOpsHead = opsTail.get(0);
                final List<? extends Expr<?>> newOpsTail = opsTail.subList(1, opsTail.size());

                final Token operHead = opers.get(0);
                final List<? extends Token> opersTail = opers.subList(1, opers.size());

                final Expr<?> subExpr =
                        createMultiplicativeSubExpr(opsHead, newOpsHead, operHead, ctx);

                return createMutliplicativeExpr(subExpr, newOpsTail, opersTail, ctx);
            }
        }

        private Expr<?> createMultiplicativeSubExpr(
                final Expr<?> leftOp,
                final Expr<?> rightOp,
                final Token oper,
                final MultiplicativeExprContext ctx) {
            final boolean bv =
                    leftOp.getType() instanceof BvType || rightOp.getType() instanceof BvType;
            final boolean integers =
                    leftOp.getType() instanceof IntType && rightOp.getType() instanceof IntType;
            switch (oper.getType()) {
                case MUL:
                    return createMulExpr(leftOp, rightOp);

                case DIV:
                    if (bv) {
                        throw new ParseException(
                                ctx, "Bitvector division needs a signedness: use bvudiv or bvsdiv");
                    }
                    return createDivExpr(leftOp, rightOp);

                case MOD:
                    if (!integers) {
                        throw new ParseException(
                                ctx,
                                "'%' is only defined on integers: use bvsmod, bvurem, bvsrem or"
                                        + " fprem");
                    }
                    return createModExpr(leftOp, rightOp);

                case REM:
                    if (!integers) {
                        throw new ParseException(
                                ctx,
                                "'rem' is only defined on integers: use bvurem, bvsrem or fprem");
                    }
                    return createRemExpr(leftOp, rightOp);

                default:
                    throw new ParseException(ctx, "Unknown operator '" + oper.getText() + "'");
            }
        }

        private MulExpr<?> createMulExpr(final Expr<?> leftOp, final Expr<?> rightOp) {
            if (leftOp instanceof MulExpr) {
                final MulExpr<?> addLeftOp = (MulExpr<?>) leftOp;
                final List<Expr<?>> ops =
                        ImmutableList.<Expr<?>>builder()
                                .addAll(addLeftOp.getOps())
                                .add(rightOp)
                                .build();
                return Mul(ops);
            } else {
                return Mul(leftOp, rightOp);
            }
        }

        private DivExpr<?> createDivExpr(final Expr<?> leftOp, final Expr<?> rightOp) {
            return Div(leftOp, rightOp);
        }

        private ModExpr<?> createModExpr(final Expr<?> uncastLeftOp, final Expr<?> uncastRightOp) {
            return Mod(uncastLeftOp, uncastRightOp);
        }

        private RemExpr<?> createRemExpr(final Expr<?> uncastLeftOp, final Expr<?> uncastRightOp) {
            return Rem(uncastLeftOp, uncastRightOp);
        }

        @Override
        public Expr<?> visitUnaryExpr(final UnaryExprContext ctx) {
            if (ctx.op != null) {
                final Expr<?> op = visitTyped(ctx.op, expectedType);
                switch (ctx.oper.getType()) {
                    case PLUS:
                        return Pos(op);

                    case MINUS:
                        return Neg(op);

                    default:
                        throw new ParseException(ctx, "Unknown operator");
                }
            } else {
                return visitChildren(ctx);
            }
        }

        @Override
        public Expr<?> visitAccessorExpr(final AccessorExprContext ctx) {
            if (!ctx.accesses.isEmpty()) {
                final Expr<?> op = visitTyped(ctx.op, null);
                return createAccessExpr(op, ctx.accesses);
            } else {
                return visitChildren(ctx);
            }
        }

        private Expr<?> createAccessExpr(final Expr<?> op, final List<AccessContext> accesses) {
            if (accesses.isEmpty()) {
                return op;
            } else {
                final AccessContext access = head(accesses);
                final Expr<?> subExpr = createAccessSubExpr(op, access);
                return createAccessExpr(subExpr, tail(accesses));
            }
        }

        private Expr<?> createAccessSubExpr(final Expr<?> op, final AccessContext access) {
            if (access.readIndex != null) {
                return createArrayReadExpr(op, access.readIndex);
            } else if (access.writeIndex != null) {
                return createArrayWriteExpr(op, access.writeIndex);
            } else {
                throw new ParseException(access, "Unknown expression");
            }
        }

        private <T1 extends Type, T2 extends Type> Expr<?> createArrayReadExpr(
                final Expr<?> op, final ArrayReadAccessContext ctx) {
            checkArgument(op.getType() instanceof ArrayType);
            @SuppressWarnings("unchecked")
            final Expr<ArrayType<T1, T2>> array = (Expr<ArrayType<T1, T2>>) op;
            final T1 indexType = array.getType().getIndexType();
            final Expr<T1> index = cast(visitTyped(ctx.index, indexType), indexType);
            return Read(array, index);
        }

        private <T1 extends Type, T2 extends Type> Expr<?> createArrayWriteExpr(
                final Expr<?> op, final ArrayWriteAccessContext ctx) {
            checkArgument(op.getType() instanceof ArrayType);
            @SuppressWarnings("unchecked")
            final Expr<ArrayType<T1, T2>> array = (Expr<ArrayType<T1, T2>>) op;
            final T1 indexType = array.getType().getIndexType();
            final T2 elemType = array.getType().getElemType();
            final Expr<T1> index = cast(visitTyped(ctx.index, indexType), indexType);
            final Expr<T2> elem = cast(visitTyped(ctx.elem, elemType), elemType);
            return Write(array, index, elem);
        }

        @Override
        public TrueExpr visitTrueExpr(final TrueExprContext ctx) {
            return True();
        }

        @Override
        public FalseExpr visitFalseExpr(final FalseExprContext ctx) {
            return False();
        }

        @Override
        public Expr<?> visitIntLitExpr(final IntLitExprContext ctx) {
            final var value = new BigInteger(ctx.value.getText());
            if (expectedType instanceof FpType fpType) {
                return FpUtils.fromString(ctx.value.getText(), fpType);
            } else if (expectedType instanceof RatType) {
                return Rat(value, BigInteger.ONE);
            } else {
                return Int(value);
            }
        }

        @Override
        public Expr<?> visitDecLitExpr(final DecLitExprContext ctx) {
            final String text = ctx.value.getText();
            if (expectedType instanceof FpType fpType) {
                return FpUtils.fromString(text, fpType);
            } else {
                final BigDecimal value = new BigDecimal(text);
                if (value.scale() > 0) {
                    return Rat(value.unscaledValue(), BigInteger.TEN.pow(value.scale()));
                } else {
                    return Rat(
                            value.unscaledValue().multiply(BigInteger.TEN.pow(-value.scale())),
                            BigInteger.ONE);
                }
            }
        }

        @Override
        public Expr<?> visitNanExpr(final NanExprContext ctx) {
            return FpExprs.NaN(expectedFpType(ctx, "nan"));
        }

        @Override
        public Expr<?> visitInfExpr(final InfExprContext ctx) {
            return FpExprs.PositiveInfinity(expectedFpType(ctx, "inf"));
        }

        private FpType expectedFpType(final ParserRuleContext ctx, final String literal) {
            if (expectedType instanceof FpType fpType) {
                return fpType;
            }
            throw new ParseException(
                    ctx,
                    "Cannot infer the floating-point type of '"
                            + literal
                            + "' from its context; use it where an fp value is expected");
        }

        @Override
        public Expr<?> visitBvLitExpr(final BvLitExprContext ctx) {
            final String[] sizeAndContent = ctx.value.getText().split("'");
            final int size = Integer.parseInt(sizeAndContent[0]);
            if (size <= 0) {
                throw new ParseException(ctx, "Bitvector size must be positive");
            }
            final char base = sizeAndContent[1].charAt(0);
            final String digits = sizeAndContent[1].substring(1);
            BigInteger value =
                    switch (base) {
                        case 'b' -> new BigInteger(digits, 2);
                        case 'x' -> new BigInteger(digits, 16);
                        default -> new BigInteger(digits);
                    };
            final BigInteger bound = BigInteger.TWO.pow(size);
            final BigInteger lowerBound =
                    base == 'd' ? BigInteger.TWO.pow(size - 1).negate() : BigInteger.ZERO;
            if (value.compareTo(lowerBound) < 0 || value.compareTo(bound) >= 0) {
                throw new ParseException(
                        ctx, "The literal cannot be represented on " + size + " bits");
            }
            if (value.signum() < 0) {
                value = value.add(bound);
            }
            return BvUtils.bigIntegerToNeutralBvLitExpr(value, size);
        }

        @Override
        public Expr<?> visitBuiltinExpr(final BuiltinExprContext ctx) {
            final String name = ctx.func.getText();
            final FpRoundingMode roundingMode = getRoundingMode(ctx, name);
            try {
                return createBuiltinExpr(ctx, name, roundingMode);
            } catch (ParseException e) {
                throw e;
            } catch (RuntimeException e) {
                throw new ParseException(
                        ctx, "Invalid arguments for " + name + ": " + e.getMessage());
            }
        }

        private FpRoundingMode getRoundingMode(final BuiltinExprContext ctx, final String name) {
            if (ctx.roundingMode == null) {
                return FpRoundingMode.getDefaultRoundingMode();
            }
            if (!ROUNDING_BUILTINS.contains(name)) {
                throw new ParseException(ctx, name + " does not take a rounding mode");
            }
            try {
                return FpRoundingMode.valueOf(ctx.roundingMode.getText());
            } catch (IllegalArgumentException e) {
                throw new ParseException(
                        ctx,
                        "Unknown rounding mode '"
                                + ctx.roundingMode.getText()
                                + "', expected one of "
                                + Arrays.toString(FpRoundingMode.values()));
            }
        }

        private Expr<?> createBuiltinExpr(
                final BuiltinExprContext ctx, final String name, final FpRoundingMode rm) {
            switch (name) {
                case "bvnot":
                    return BvExprs.Not(castBv(bvArgs(ctx, 1).get(0)));
                case "bvand":
                case "bvor":
                case "bvxor":
                case "bvshl":
                case "bvashr":
                case "bvlshr":
                case "bvrol":
                case "bvror":
                case "bvudiv":
                case "bvsdiv":
                case "bvsmod":
                case "bvurem":
                case "bvsrem":
                case "bvult":
                case "bvule":
                case "bvugt":
                case "bvuge":
                case "bvslt":
                case "bvsle":
                case "bvsgt":
                case "bvsge":
                case "bvconcat":
                    {
                        final List<Expr<?>> args = bvArgs(ctx, 2);
                        return createBvBinaryExpr(name, castBv(args.get(0)), castBv(args.get(1)));
                    }
                case "bvextract":
                    {
                        checkArity(ctx, 3);
                        final Expr<BvType> bitvec = castBv(visitTyped(exprArg(ctx, 0), null));
                        final IntLitExpr from = intLitArg(ctx, 1);
                        final IntLitExpr until = intLitArg(ctx, 2);
                        if (until.getValue()
                                        .compareTo(BigInteger.valueOf(bitvec.getType().getSize()))
                                > 0) {
                            throw new ParseException(
                                    ctx, "Extract upper bound is larger than the bitvector size");
                        }
                        return BvExprs.Extract(bitvec, from, until);
                    }
                case "bvzext":
                case "bvsext":
                    {
                        checkArity(ctx, 2);
                        final Expr<BvType> bitvec = castBv(visitTyped(exprArg(ctx, 0), null));
                        final BvTypeContext typeCtx = ctx.args.get(1).bvType();
                        if (typeCtx == null) {
                            throw new ParseException(
                                    ctx, name + " expects a bitvector type as its second argument");
                        }
                        final BvType extendType = (BvType) instantiateType(typeCtx);
                        return name.equals("bvzext")
                                ? BvExprs.ZExt(bitvec, extendType)
                                : BvExprs.SExt(bitvec, extendType);
                    }
                case "fpisnan":
                    return FpExprs.IsNan(castFp(fpArgs(ctx, 1, null).get(0)));
                case "fpabs":
                    return FpExprs.Abs(castFp(fpArgs(ctx, 1, expectedType).get(0)));
                case "fpsqrt":
                    return FpExprs.Sqrt(rm, castFp(fpArgs(ctx, 1, expectedType).get(0)));
                case "fproundtoint":
                    return FpExprs.RoundToIntegral(rm, castFp(fpArgs(ctx, 1, expectedType).get(0)));
                case "fpadd":
                case "fpsub":
                case "fpmul":
                case "fpdiv":
                case "fprem":
                case "fpmin":
                case "fpmax":
                    {
                        final List<Expr<?>> args = fpArgs(ctx, 2, expectedType);
                        return createFpBinaryExpr(
                                name, rm, castFp(args.get(0)), castFp(args.get(1)));
                    }
                case "fptofp":
                    {
                        checkArity(ctx, 2);
                        final Expr<FpType> op = castFp(visitTyped(exprArg(ctx, 0), null));
                        final FpTypeContext typeCtx = ctx.args.get(1).fpType();
                        if (typeCtx == null) {
                            throw new ParseException(
                                    ctx,
                                    "fptofp expects a floating-point type as its second argument");
                        }
                        final FpType targetType = (FpType) instantiateType(typeCtx);
                        return FpExprs.ToFp(
                                rm, op, targetType.getExponent(), targetType.getSignificand());
                    }
                default:
                    throw new ParseException(ctx, "Unknown builtin function '" + name + "'");
            }
        }

        private Expr<?> createBvBinaryExpr(
                final String name, final Expr<BvType> leftOp, final Expr<BvType> rightOp) {
            return switch (name) {
                case "bvand" -> BvExprs.And(List.of(leftOp, rightOp));
                case "bvor" -> BvExprs.Or(List.of(leftOp, rightOp));
                case "bvxor" -> BvExprs.Xor(List.of(leftOp, rightOp));
                case "bvshl" -> BvExprs.ShiftLeft(leftOp, rightOp);
                case "bvashr" -> BvExprs.ArithShiftRight(leftOp, rightOp);
                case "bvlshr" -> BvExprs.LogicShiftRight(leftOp, rightOp);
                case "bvrol" -> BvExprs.RotateLeft(leftOp, rightOp);
                case "bvror" -> BvExprs.RotateRight(leftOp, rightOp);
                case "bvudiv" -> BvExprs.UDiv(leftOp, rightOp);
                case "bvsdiv" -> BvExprs.SDiv(leftOp, rightOp);
                case "bvsmod" -> BvExprs.SMod(leftOp, rightOp);
                case "bvurem" -> BvExprs.URem(leftOp, rightOp);
                case "bvsrem" -> BvExprs.SRem(leftOp, rightOp);
                case "bvult" -> BvExprs.ULt(leftOp, rightOp);
                case "bvule" -> BvExprs.ULeq(leftOp, rightOp);
                case "bvugt" -> BvExprs.UGt(leftOp, rightOp);
                case "bvuge" -> BvExprs.UGeq(leftOp, rightOp);
                case "bvslt" -> BvExprs.SLt(leftOp, rightOp);
                case "bvsle" -> BvExprs.SLeq(leftOp, rightOp);
                case "bvsgt" -> BvExprs.SGt(leftOp, rightOp);
                case "bvsge" -> BvExprs.SGeq(leftOp, rightOp);
                case "bvconcat" -> BvExprs.Concat(List.of(leftOp, rightOp));
                default -> throw new AssertionError(name);
            };
        }

        private Expr<?> createFpBinaryExpr(
                final String name,
                final FpRoundingMode rm,
                final Expr<FpType> leftOp,
                final Expr<FpType> rightOp) {
            return switch (name) {
                case "fpadd" -> FpExprs.Add(rm, List.of(leftOp, rightOp));
                case "fpsub" -> FpExprs.Sub(rm, leftOp, rightOp);
                case "fpmul" -> FpExprs.Mul(rm, List.of(leftOp, rightOp));
                case "fpdiv" -> FpExprs.Div(rm, leftOp, rightOp);
                case "fprem" -> FpExprs.Rem(leftOp, rightOp);
                case "fpmin" -> FpExprs.Min(leftOp, rightOp);
                case "fpmax" -> FpExprs.Max(leftOp, rightOp);
                default -> throw new AssertionError(name);
            };
        }

        private void checkArity(final BuiltinExprContext ctx, final int arity) {
            if (ctx.args.size() != arity) {
                throw new ParseException(
                        ctx,
                        ctx.func.getText()
                                + " expects "
                                + arity
                                + " arguments, got "
                                + ctx.args.size());
            }
        }

        private ExprContext exprArg(final BuiltinExprContext ctx, final int i) {
            final ExprContext expr = ctx.args.get(i).expr();
            if (expr == null) {
                throw new ParseException(
                        ctx, ctx.func.getText() + " expects an expression as argument " + (i + 1));
            }
            return expr;
        }

        private List<ExprContext> exprArgs(final BuiltinExprContext ctx, final int arity) {
            checkArity(ctx, arity);
            final List<ExprContext> args = new ArrayList<>();
            for (int i = 0; i < arity; i++) {
                args.add(exprArg(ctx, i));
            }
            return args;
        }

        private List<Expr<?>> bvArgs(final BuiltinExprContext ctx, final int arity) {
            return exprArgs(ctx, arity).stream()
                    .<Expr<?>>map(arg -> visitTyped(arg, null))
                    .toList();
        }

        private List<Expr<?>> fpArgs(
                final BuiltinExprContext ctx, final int arity, final Type hint) {
            return visitUnified(exprArgs(ctx, arity), hint);
        }

        private IntLitExpr intLitArg(final BuiltinExprContext ctx, final int i) {
            if (visitTyped(exprArg(ctx, i), null) instanceof IntLitExpr intLit) {
                return intLit;
            }
            throw new ParseException(
                    ctx, ctx.func.getText() + " expects an integer literal as argument " + (i + 1));
        }

        private Type instantiateType(final ParserRuleContext typeCtx) {
            return typeCtx.accept(new XstsType.TypeCreatorVisitor(typeTable, env));
        }

        @Override
        public Expr<?> visitArrLitExpr(final ArrLitExprContext ctx) {
            return createArrayLitExpr(ctx);
        }

        @SuppressWarnings("unchecked")
        private <T1 extends Type, T2 extends Type> Expr<?> createArrayLitExpr(
                final ArrLitExprContext ctx) {
            checkArgument(ctx.indexExpr.size() > 0 || ctx.indexType != null);
            checkArgument(ctx.valueExpr.size() > 0 || ctx.indexType != null);
            checkNotNull(ctx.elseExpr);

            final ArrayType<?, ?> expectedArrayType =
                    expectedType instanceof ArrayType<?, ?> arrayType ? arrayType : null;
            final Type explicitIndexType =
                    ctx.indexType != null
                            ? new XstsType(typeTable, ctx.indexType).instantiate(env)
                            : null;
            final Type indexHint =
                    explicitIndexType != null
                            ? explicitIndexType
                            : expectedArrayType != null ? expectedArrayType.getIndexType() : null;
            final Type valueHint =
                    expectedArrayType != null ? expectedArrayType.getElemType() : null;

            final List<Expr<?>> indices = visitUnified(ctx.indexExpr, indexHint);
            final List<ParseTree> valueCtxs = new ArrayList<>(ctx.valueExpr);
            valueCtxs.add(ctx.elseExpr);
            final List<Expr<?>> values = visitUnified(valueCtxs, valueHint);

            final T1 indexType =
                    explicitIndexType != null
                            ? (T1) explicitIndexType
                            : (T1) indices.get(0).getType();
            final T2 valueType = (T2) values.get(values.size() - 1).getType();

            final List<Tuple2<Expr<T1>, Expr<T2>>> elems =
                    IntStream.range(0, ctx.indexExpr.size())
                            .mapToObj(
                                    i ->
                                            Tuple2.of(
                                                    cast(indices.get(i), indexType),
                                                    cast(values.get(i), valueType)))
                            .collect(Collectors.toUnmodifiableList());

            final Expr<T2> elseExpr = cast(values.get(values.size() - 1), valueType);
            return simplify(ArrayInit(elems, elseExpr, ArrayType.of(indexType, valueType)));
        }

        @Override
        public Expr<?> visitIdExpr(final IdExprContext ctx) {
            Optional<? extends Symbol> optSymbol = currentScope.resolve(ctx.id.getText());
            if (optSymbol.isEmpty()) {
                throw new ParseException(
                        ctx, "Identifier '" + ctx.id.getText() + "' cannot be resolved");
            }
            final Symbol symbol = optSymbol.get();
            final Object val = env.eval(symbol);
            if (val instanceof EnumLitExpr enumLiteral) {
                return enumLiteral;
            } else if (val instanceof Decl<?> decl) {
                return decl.getRef();
            }
            throw new ParseException(
                    ctx,
                    "Identifier '" + ctx.id.getText() + "' does not refer to a valid expression");
        }

        @Override
        public Expr<?> visitParenExpr(final ParenExprContext ctx) {
            return visitTyped(ctx.op, expectedType);
        }
    }
}
