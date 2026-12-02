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
package hu.bme.mit.theta.analysis.algorithm.mdd.node.expression;

import static hu.bme.mit.theta.analysis.algorithm.bounded.ReprEq.reprEq;
import static hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.*;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.*;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.Not;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;

import com.google.common.base.Preconditions;
import com.koloboke.collect.map.hash.HashIntObjMap;
import com.koloboke.collect.map.hash.HashIntObjMaps;
import com.koloboke.collect.set.hash.HashIntSet;
import com.koloboke.collect.set.hash.HashIntSets;
import hu.bme.mit.delta.collections.*;
import hu.bme.mit.delta.java.mdd.MddGraph;
import hu.bme.mit.delta.java.mdd.MddHandle;
import hu.bme.mit.delta.java.mdd.MddNode;
import hu.bme.mit.delta.java.mdd.MddVariable;
import hu.bme.mit.theta.analysis.algorithm.mdd.mddtoexpr.MddToExprUtilKt;
import hu.bme.mit.theta.analysis.algorithm.mdd.node.identity.IdentityRepresentation;
import hu.bme.mit.theta.common.GrowingIntArray;
import hu.bme.mit.theta.common.exception.NotSolvableException;
import hu.bme.mit.theta.core.decl.Decl;
import hu.bme.mit.theta.core.decl.IndexedConstDecl;
import hu.bme.mit.theta.core.model.MutableValuation;
import hu.bme.mit.theta.core.model.Valuation;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.LitExpr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.type.booltype.FalseExpr;
import hu.bme.mit.theta.core.type.booltype.TrueExpr;
import hu.bme.mit.theta.core.type.inttype.IntType;
import hu.bme.mit.theta.core.utils.ExprUtils;
import hu.bme.mit.theta.solver.Solver;
import hu.bme.mit.theta.solver.SolverPool;
import hu.bme.mit.theta.solver.SolverStatus;
import hu.bme.mit.theta.solver.utils.WithPushPop;
import java.io.Closeable;
import java.util.*;
import java.util.Optional;

public class MddExpressionRepresentation implements RecursiveIntObjMapView<MddNode> {

    private final Expr<BoolType> expr;
    private final Decl<?> decl;
    private final MddVariable mddVariable;

    private Traverser lazyTraverser;
    private final ExplicitRepresentation explicitRepresentation;

    private final SolverPool solverPool;
    private final boolean transExpr;
    public static final MddGraph.Key<MddToExprStrategy> LOOK_AHEAD =
            new MddGraph.Key<>("lookAheadStrategy");

    public static final MddGraph.Key<MddApproximation> APPROXIMATION =
            new MddGraph.Key<>("approximation");

    public enum MddToExprStrategy {
        NONE {
            @Override
            public Expr<BoolType> toExpr(MddHandle handle) {
                return True();
            }
        },
        NODE_LEVEL {
            @Override
            public Expr<BoolType> toExpr(MddHandle handle) {
                return MddToExprUtilKt.toExprNodeLevel(handle);
            }
        },
        VARIABLE_LEVEL {
            @Override
            public Expr<BoolType> toExpr(MddHandle handle) {
                return MddToExprUtilKt.toApproximationExprVariableLevel(handle);
            }
        },
        VECTOR_LEVEL {
            @Override
            public Expr<BoolType> toExpr(MddHandle handle) {
                return MddToExprUtilKt.toExprVectorLevel(handle);
            }
        };

        public abstract Expr<BoolType> toExpr(MddHandle handle);
    }

    private MddExpressionRepresentation(
            final Expr<BoolType> expr,
            final Decl<?> decl,
            final MddVariable mddVariable,
            final SolverPool solverPool,
            final boolean transExpr) {
        this.expr = expr;
        this.decl = decl;
        this.mddVariable = mddVariable;
        this.solverPool = solverPool;
        this.explicitRepresentation = new ExplicitRepresentation();
        this.transExpr = transExpr;
    }

    private MddValues values() {
        return MddValues.of(mddVariable.getMddGraph());
    }

    // null unless the keys stand for symbolic values
    private SymbolicValues symbolic() {
        return values() instanceof SymbolicValues symbolic ? symbolic : null;
    }

    /** Read-only view of the explored structure. */
    public Explored explored() {
        // the child of the token is an edge too where it was looked up rather than enumerated
        if (tokenChild == null) return explicitRepresentation;
        return new Explored() {
            @Override
            public IntObjMapView<MddNode> knownEdges() {
                return explicitRepresentation
                        .knownEdges()
                        .union(
                                IntObjMapView.singleton(symbolic().token(), tokenChild),
                                (edge, token) -> edge);
            }

            @Override
            public boolean isComplete() {
                return explicitRepresentation.isComplete();
            }
        };
    }

    public static MddExpressionRepresentation of(
            final Expr<BoolType> expr,
            final Decl<?> decl,
            final MddVariable mddVariable,
            final SolverPool solverPool,
            final boolean transExpr) {
        return new MddExpressionRepresentation(expr, decl, mddVariable, solverPool, transExpr);
    }

    public static MddExpressionRepresentation of(
            final Expr<BoolType> expr,
            final Decl<?> decl,
            final MddVariable mddVariable,
            final SolverPool solverPool,
            final boolean transExpr,
            final Valuation satModel) {
        final var repr =
                new MddExpressionRepresentation(expr, decl, mddVariable, solverPool, transExpr);
        // where the token may stand for a value, a model's literal is no edge yet
        if (satModel != null && repr.symbolic() == null) {
            repr.getLazyTraverser().cacheModel(satModel);
        }
        return repr;
    }

    public static MddExpressionRepresentation ofDefault(
            final Expr<BoolType> expr,
            final Decl<?> decl,
            final MddVariable mddVariable,
            final SolverPool solverPool,
            final MddNode defaultValue,
            final boolean transExpr) {
        final MddExpressionRepresentation representation =
                new MddExpressionRepresentation(expr, decl, mddVariable, solverPool, transExpr);
        representation.explicitRepresentation.cacheDefault(defaultValue);
        representation.explicitRepresentation.setComplete();
        return representation;
    }

    public static MddExpressionRepresentation ofDetermined(
            final Expr<BoolType> expr,
            final Decl<?> decl,
            final MddVariable mddVariable,
            final SolverPool solverPool,
            final int key,
            final MddNode childNode,
            final boolean transExpr) {
        final MddExpressionRepresentation representation =
                new MddExpressionRepresentation(expr, decl, mddVariable, solverPool, transExpr);
        if (!mddVariable.isNullOrZero(childNode)) {
            representation.explicitRepresentation.cacheNode(key, childNode);
        }
        representation.explicitRepresentation.setComplete();
        return representation;
    }

    public Expr<BoolType> getExpr() {
        return expr;
    }

    public Decl<?> getDecl() {
        return decl;
    }

    public MddVariable getMddVariable() {
        return mddVariable;
    }

    private Traverser getLazyTraverser() {
        if (lazyTraverser == null) lazyTraverser = Traverser.create(this, solverPool);
        return lazyTraverser;
    }

    /** Caches the edges along {@code model}, a model of {@link #getExpr()}. */
    public void cacheModel(Valuation model) {
        final MddNode existingDefault = explicitRepresentation.getCacheView().defaultValue();
        final MddExpressionRepresentation child;
        if (existingDefault != null) {
            child = childRepresentation(existingDefault);
        } else {
            final Optional<? extends LitExpr<?>> lit = model.eval(decl);
            if (lit.isPresent() && LitExprConverter.isWide(lit.get())) return;
            if (lit.isPresent()
                    && symbolic() != null
                    && explicitRepresentation.isComplete()
                    && !explicitRepresentation
                            .getCacheView()
                            .containsKey(values().toInt(lit.get()))) {
                // the value is covered by the token, which the model does not follow
                return;
            }
            child =
                    lit.isPresent()
                            ? cacheChild(values().toInt(lit.get()), true)
                            : cacheChild(0, false);
        }
        // below, each level decides whether a literal or the token is the edge
        if (child != null && symbolic() == null) child.cacheModel(model);
    }

    private MddNode terminalFor(Expr<BoolType> residual) {
        return MddExpressionTemplate.terminalFor(mddVariable.getMddGraph(), residual, True());
    }

    private MddExpressionRepresentation cacheChild(int key, boolean cacheEdge) {
        MddNode childNode = cacheEdge ? explicitRepresentation.getCacheView().get(key) : null;
        if (childNode == null) {
            final Expr<BoolType> substituted =
                    cacheEdge
                            ? MddExpressionTemplate.simplify(
                                    expr,
                                    decl,
                                    values().toExpr(key, decl),
                                    mddVariable.getMddGraph())
                            : expr;
            if (mddVariable.getLower().isPresent()) {
                childNode =
                        mddVariable
                                .getLower()
                                .get()
                                .checkInNode(
                                        MddExpressionTemplate.ofKnownSat(
                                                substituted, o -> (Decl) o, solverPool, transExpr));
            } else {
                childNode = terminalFor(substituted);
            }
            if (cacheEdge
                    && !explicitRepresentation.isComplete()
                    && explicitRepresentation.getCacheView().defaultValue() == null
                    && !mddVariable.isNullOrZero(childNode)) {
                cacheExploredEdge(key, childNode);
                completeIfBoolFullyCached();
            }
        }
        return childRepresentation(childNode);
    }

    /** The expression node a child resolves to, unwrapping identity levels; null at a terminal. */
    private static MddExpressionRepresentation childRepresentation(MddNode childNode) {
        if (childNode.isTerminal()) return null;
        var repr = childNode.getRepresentation();
        while (repr instanceof IdentityRepresentation) {
            final MddNode cont = ((IdentityRepresentation) repr).getContinuation();
            if (cont.isTerminal()) return null;
            repr = cont.getRepresentation();
        }
        return (MddExpressionRepresentation) repr;
    }

    private void cacheExploredEdge(final int key, final MddNode childNode) {
        final MddApproximation approximation = approximation();
        if (explicitRepresentation.getSize() < approximation.getEdgeLimit()) {
            explicitRepresentation.cacheNode(key, childNode);
            return;
        }
        switch (approximation.getStrategy()) {
            case NONE -> throw new NotSolvableException();
            case UNDER -> {
                explicitRepresentation.setComplete();
                approximation.reportUnderApproximated();
            }
        }
    }

    private MddApproximation approximation() {
        final var configured = mddVariable.getMddGraph().getAttribute(APPROXIMATION);
        return configured == null ? MddApproximation.exact() : configured;
    }

    /** A bool decl has exactly the keys 0 and 1, so deciding both makes the node complete. */
    public void completeIfBoolFullyCached() {
        if (decl.getType() instanceof BoolType
                && !explicitRepresentation.isComplete()
                && explicitRepresentation.getCacheView().defaultValue() == null
                && (explicitRepresentation.getCacheView().containsKey(0)
                        || explicitRepresentation.isNegativelyCached(0))
                && (explicitRepresentation.getCacheView().containsKey(1)
                        || explicitRepresentation.isNegativelyCached(1))) {
            explicitRepresentation.setComplete();
        }
    }

    @Override
    public boolean isEmpty() {
        return explicitRepresentation.isComplete() && size() == 0;
    }

    @Override
    public boolean isProcedural() {
        return !explicitRepresentation.isComplete();
    }

    @Override
    public boolean containsKey(int key) {
        if (values().isToken(key)) return get(key) != null;
        return getLazyTraverser().queryEdge(key);
    }

    public boolean isTransExpr() {
        return this.transExpr;
    }

    // the child of the token where it is looked up instead of enumerated
    private MddNode tokenChild;
    private boolean tokenChecked;

    private boolean isNextState() {
        return transExpr
                && decl instanceof IndexedConstDecl<?> constDecl
                && constDecl.getIndex() > 0;
    }

    @Override
    public MddNode get(int key) {
        final var cached = explicitRepresentation.getCacheView().get(key);
        final boolean token = cached == null && values().isToken(key);
        if (token && tokenChecked) return tokenChild;
        // a next-state value with few possibilities is enumerated, never the token
        if (token && isNextState() && symbolic().hasFewValues(expr, decl)) {
            tokenChecked = true;
            return null;
        }
        if (!token && (cached != null || this.explicitRepresentation.isComplete())) {
            return cached;
        }
        if (explicitRepresentation.isNegativelyCached(key)) return null;

        final Expr<?> value = values().toExpr(key, decl);
        if (value instanceof LitExpr<?> litExpr && litExpr.isInvalid()) {
            explicitRepresentation.cacheNegative(key);
            completeIfBoolFullyCached();
            return null;
        }

        Expr<BoolType> simplifiedExpr;
        try {
            simplifiedExpr =
                    MddExpressionTemplate.simplify(expr, decl, value, mddVariable.getMddGraph());
        } catch (ArithmeticException e) {
            // This is needed for division by zero cases
            simplifiedExpr = False();
        }

        final MddNode childNode;
        if (mddVariable.getLower().isPresent()) {
            final MddExpressionTemplate template =
                    MddExpressionTemplate.of(simplifiedExpr, o -> (Decl) o, solverPool, transExpr);
            childNode = mddVariable.getLower().get().checkInNode(template);
        } else {
            final Expr<BoolType> canonizedExpr = ExprUtils.canonize(simplifiedExpr);
            MddGraph<Expr> mddGraph = (MddGraph<Expr>) mddVariable.getMddGraph();

            if (canonizedExpr instanceof FalseExpr) {
                childNode = null;
            } else if (canonizedExpr instanceof TrueExpr) {
                childNode = mddGraph.getNodeFor(True());
            } else {
                var solver = solverPool.requestSolver();
                try (var wpp = new WithPushPop(solver)) {
                    solver.add(canonizedExpr);
                    if (solver.check().isSat()) {
                        childNode = terminalFor(canonizedExpr);
                    } else {
                        childNode = null;
                    }
                }
            }
        }
        if (token) {
            tokenChecked = true;
            tokenChild = childNode;
            return childNode;
        }
        if (!mddVariable.isNullOrZero(childNode)) {
            cacheExploredEdge(key, childNode);
        } else {
            // remember the absence, so the key is not queried again
            explicitRepresentation.cacheNegative(key);
        }
        completeIfBoolFullyCached();
        return childNode;
    }

    @Override
    public MddNode defaultValue() {
        return explicitRepresentation.getCacheView().defaultValue();
    }

    @Override
    public RecursiveIntObjCursor<? extends MddNode> cursor() {
        return new Cursor(null, Traverser.create(this, solverPool));
    }

    @Override
    public RecursiveIntObjCursor<? extends MddNode> cursor(RecursiveIntObjMapView<?> constraint) {
        Preconditions.checkArgument(constraint instanceof MddHandle);
        final MddHandle mddHandle = (MddHandle) constraint;

        var strategy = mddVariable.getMddGraph().getAttribute(LOOK_AHEAD);
        if (strategy == null) {
            strategy = MddToExprStrategy.VARIABLE_LEVEL;
        }
        final var constraintExpr = strategy.toExpr(mddHandle);

        return new Cursor(null, Traverser.create(this, constraintExpr, mddHandle, solverPool));
    }

    @Override
    public int size() {
        if (explicitRepresentation.isComplete())
            return explicitRepresentation.getCacheView().size();
        return -1;
    }

    @Override
    public String toString() {
        return expr.toString() + ", " + decl.toString();
    }

    @Override
    public boolean equals(Object that) {
        if (this == that) return true;
        if (that instanceof MddExpressionRepresentation) {
            return Objects.equals(mddVariable, ((MddExpressionRepresentation) that).mddVariable)
                    && Objects.equals(decl, ((MddExpressionRepresentation) that).decl)
                    && (Objects.equals(expr, ((MddExpressionRepresentation) that).expr)
                            || semanticEquals(that));
        }
        if (that instanceof MddNode) {
            return this.equals(((MddNode) that).getRepresentation());
        }
        return false;
    }

    private boolean semanticEquals(Object that) {

        if (that instanceof MddExpressionRepresentation thatRepresentation) {
            if (this.explicitRepresentation.complete
                    && thatRepresentation.explicitRepresentation.complete) {
                return IntObjMapView.equals(
                        this.explicitRepresentation.getCacheView(),
                        thatRepresentation.explicitRepresentation.getCacheView());
            }
        } else if (that instanceof IntObjMapView<?> thatView) {
            if (this.explicitRepresentation.complete) {
                return IntObjMapView.equals(thatView, this.explicitRepresentation.getCacheView());
            }
        }
        return false;
    }

    @Override
    public int hashCode() {
        return Objects.hash(expr, decl, mddVariable);
    }

    /** What exploration has established about a node so far: its cached edges and completeness. */
    public interface Explored {
        IntObjMapView<MddNode> knownEdges();

        boolean isComplete();
    }

    static class ExplicitRepresentation implements Explored {
        private final HashIntObjMap<MddNode> cache;
        private final GrowingIntArray edgeOrdering;
        private final HashIntSet negativeCache;
        private MddNode defaultValue;
        private boolean complete;

        public ExplicitRepresentation() {
            this.cache = HashIntObjMaps.newUpdatableMap();
            this.edgeOrdering = new GrowingIntArray(100, 100);
            this.negativeCache = HashIntSets.newUpdatableSet();
            this.defaultValue = null;
            this.complete = false;
        }

        void cacheNode(int key, MddNode node) {
            Preconditions.checkState(!complete);
            Preconditions.checkState(defaultValue == null);
            this.cache.put(key, node);
            this.edgeOrdering.add(key);
        }

        void cacheNegative(int key) {
            negativeCache.add(key);
        }

        public boolean isNegativelyCached(int key) {
            return negativeCache.contains(key);
        }

        void cacheDefault(MddNode defaultValue) {
            Preconditions.checkState(!complete);
            this.defaultValue = defaultValue;
        }

        void setComplete() {
            this.complete = true;
        }

        public IntObjMapView<MddNode> getCacheView() {
            return IntObjMapView.of(cache, defaultValue);
        }

        @Override
        public boolean isComplete() {
            return complete;
        }

        @Override
        public IntObjMapView<MddNode> knownEdges() {
            return getCacheView();
        }

        public int getEdge(int index) {
            return edgeOrdering.get(index);
        }

        public int getSize() {
            return edgeOrdering.getSize();
        }
    }

    private static class Traverser implements Closeable {

        private MddExpressionRepresentation currentRepresentation;
        private final Expr<BoolType> constraint;
        private final MddHandle lookAhead;
        private boolean constraintApplied;

        private final SolverPool solverPool;
        private Solver solver;

        private final Stack<MddExpressionRepresentation> stack;

        // Tracks whether the solver has a persistent push level with the
        // base expression + accumulated negations for the current level
        private boolean enumerationActive = false;

        private Traverser(
                MddExpressionRepresentation rootRepresentation,
                Expr<BoolType> constraint,
                MddHandle lookAhead,
                SolverPool solverPool) {
            this.solverPool = solverPool;
            this.stack = new Stack<>();
            this.constraint = constraint;
            this.lookAhead = lookAhead;
            this.currentRepresentation = rootRepresentation;
            this.constraintApplied = false;
        }

        public static Traverser create(
                MddExpressionRepresentation rootRepresentation,
                Expr<BoolType> constraint,
                MddHandle lookAhead,
                SolverPool solverPool) {
            return new Traverser(rootRepresentation, constraint, lookAhead, solverPool);
        }

        public static Traverser create(
                MddExpressionRepresentation rootRepresentation, SolverPool solverPool) {
            return new Traverser(rootRepresentation, True(), null, solverPool);
        }

        private void stopEnumeration() {
            if (enumerationActive && solver != null) {
                solver.pop();
                enumerationActive = false;
            }
            releaseSolver();
        }

        // hold the solver only while an enumeration keeps state in it
        private void releaseSolver() {
            if (solver != null && !enumerationActive) {
                solverPool.returnSolver(solver);
                solver = null;
            }
        }

        public MddExpressionRepresentation moveUp() {
            Preconditions.checkState(stack.size() > 0);
            setCurrentRepresentation(stack.pop());
            return currentRepresentation;
        }

        public boolean queryEdge(int assignment) {
            if (currentRepresentation.values().isToken(assignment)) {
                return currentRepresentation.get(assignment) != null;
            }
            if (currentRepresentation
                    .explicitRepresentation
                    .getCacheView()
                    .keySet()
                    .contains(assignment)) {
                return true;
            }
            if (currentRepresentation.explicitRepresentation.getCacheView().defaultValue() != null)
                return true;
            if (currentRepresentation.explicitRepresentation.isNegativelyCached(assignment))
                return false;
            if (!currentRepresentation.explicitRepresentation.isComplete()) {
                if (solver == null) solver = solverPool.requestSolver();

                final SolverStatus status;
                final Valuation model;
                final Expr<?> value =
                        currentRepresentation
                                .values()
                                .toExpr(assignment, currentRepresentation.decl);
                try (WithPushPop wpp = new WithPushPop(solver)) {
                    if (!enumerationActive) {
                        solver.add(currentRepresentation.expr);
                    }
                    solver.add(reprEq(currentRepresentation.decl.getRef(), value));
                    solver.check();
                    status = solver.getStatus();
                    model = status.isSat() ? solver.getModel() : null;
                }
                Preconditions.checkNotNull(status);
                releaseSolver();
                if (status.isSat()) {
                    cacheModel(model);
                    return true;
                } else {
                    currentRepresentation.explicitRepresentation.cacheNegative(assignment);
                    currentRepresentation.completeIfBoolFullyCached();
                }
            }
            return false;
        }

        public MddNode peekDown(int assignment) {
            queryEdge(assignment);
            return currentRepresentation.explicitRepresentation.getCacheView().get(assignment);
        }

        public QueryResult queryEdge() {
            if (!currentRepresentation.explicitRepresentation.isComplete()) {

                if (solver == null) solver = solverPool.requestSolver();

                final boolean symbolicTarget =
                        currentRepresentation.symbolic() != null
                                && currentRepresentation.isNextState();

                if (!enumerationActive) {
                    solver.push();
                    solver.add(currentRepresentation.expr);
                    for (var cur =
                                    currentRepresentation
                                            .explicitRepresentation
                                            .getCacheView()
                                            .cursor();
                            cur.moveNext(); ) {
                        // the token covers every value
                        solver.add(
                                Not(
                                        reprEq(
                                                currentRepresentation.decl.getRef(),
                                                currentRepresentation
                                                        .values()
                                                        .toExpr(
                                                                cur.key(),
                                                                currentRepresentation.decl))));
                    }
                    if (symbolicTarget
                            || currentRepresentation.explicitRepresentation.getCacheView().size()
                                    >= 5) {
                        solver.add(constraint);
                        constraintApplied = true;
                    }
                    enumerationActive = true;
                }

                // Lazily add constraint once the 5th edge has been cached
                if (!constraintApplied
                        && currentRepresentation.explicitRepresentation.getCacheView().size()
                                >= 5) {
                    solver.add(constraint);
                    constraintApplied = true;
                }

                solver.check();
                final SolverStatus status = solver.getStatus();
                final Valuation model = status.isSat() ? solver.getModel() : null;

                if (status.isSat()) {
                    final Decl<?> decl = currentRepresentation.decl;
                    final Optional<? extends LitExpr<?>> optionalLitExpr = model.eval(decl);

                    // a value left free, or one the path does not force, takes the token
                    final boolean token =
                            symbolicTarget
                                    && SymbolicValues.canBeToken(decl.getType())
                                    && (optionalLitExpr.isEmpty()
                                            || currentRepresentation
                                                    .symbolic()
                                                    .takesToken(
                                                            currentRepresentation.expr,
                                                            decl,
                                                            optionalLitExpr.get(),
                                                            model,
                                                            lookAhead));
                    if (token) {
                        final int key = currentRepresentation.symbolic().token();
                        final MddExpressionRepresentation r = currentRepresentation;
                        if (!r.explicitRepresentation.getCacheView().containsKey(key)) {
                            final Expr<BoolType> childExpr =
                                    MddExpressionTemplate.simplify(
                                            r.expr,
                                            r.decl,
                                            r.decl.getRef(),
                                            r.mddVariable.getMddGraph());
                            final MddNode childNode =
                                    r.mddVariable.getLower().isPresent()
                                            ? r.mddVariable
                                                    .getLower()
                                                    .get()
                                                    .checkInNode(
                                                            MddExpressionTemplate.ofKnownSat(
                                                                    childExpr,
                                                                    o -> (Decl) o,
                                                                    r.solverPool,
                                                                    r.transExpr))
                                            : r.terminalFor(childExpr);
                            if (!r.explicitRepresentation.isComplete()
                                    && r.explicitRepresentation.getCacheView().defaultValue()
                                            == null
                                    && !r.mddVariable.isNullOrZero(childNode)) {
                                r.cacheExploredEdge(key, childNode);
                            }
                        }
                        if (!currentRepresentation
                                .explicitRepresentation
                                .getCacheView()
                                .containsKey(key)) {
                            stopEnumeration();
                            return QueryResult.failed();
                        }
                        solver.add(False());
                        return QueryResult.singleEdge(key);
                    }

                    final LitExpr<?> literal;
                    final Valuation modelToCache;
                    final Valuation narrowModel =
                            optionalLitExpr.isPresent()
                                            && LitExprConverter.isWide(optionalLitExpr.get())
                                    ? narrowModel(decl)
                                    : null;
                    if (narrowModel != null) {
                        literal = narrowModel.eval(decl).orElseThrow();
                        modelToCache = narrowModel;
                    } else if (optionalLitExpr.isPresent()) {
                        literal = optionalLitExpr.get();
                        modelToCache = model;
                    } else {
                        final int newValue;
                        if (currentRepresentation.mddVariable.isBounded()) {
                            final IntSetView domain =
                                    IntSetView.range(
                                            0, currentRepresentation.mddVariable.getDomainSize());
                            final IntSetView remaining =
                                    domain.minus(
                                            currentRepresentation
                                                    .explicitRepresentation
                                                    .getCacheView()
                                                    .keySet());
                            if (remaining.isEmpty()) {
                                stopEnumeration();
                                currentRepresentation.explicitRepresentation.setComplete();
                                return QueryResult.failed();
                            } else {
                                final var cur = remaining.cursor();
                                Preconditions.checkState(cur.moveNext());
                                newValue = cur.elem();
                            }
                        } else {
                            final IntSetView cachedKeys =
                                    currentRepresentation
                                            .explicitRepresentation
                                            .getCacheView()
                                            .keySet();
                            final int highest =
                                    cachedKeys.isEmpty()
                                            ? -1
                                            : cachedKeys.statistics().highestValue();
                            if (highest < Integer.MAX_VALUE) {
                                newValue = highest + 1;
                            } else {
                                int candidate = 0;
                                while (cachedKeys.contains(candidate)) candidate++;
                                newValue = candidate;
                            }
                        }
                        final SymbolicValues symbolic = currentRepresentation.symbolic();
                        literal =
                                symbolic != null
                                        ? symbolic.unusedValue(
                                                currentRepresentation
                                                                .explicitRepresentation
                                                                .getCacheView()
                                                                .keySet()
                                                        ::contains,
                                                decl.getType(),
                                                newValue)
                                        : LitExprConverter.toLitExpr(newValue, decl.getType());
                        final var extendedModel = MutableValuation.copyOf(model);
                        extendedModel.put(decl, literal);
                        modelToCache = extendedModel;
                    }
                    cacheModel(modelToCache);
                    final int key = currentRepresentation.values().toInt(literal);
                    if (currentRepresentation.explicitRepresentation.isComplete()
                            && !currentRepresentation
                                    .explicitRepresentation
                                    .getCacheView()
                                    .containsKey(key)) {
                        // the edge limit closed the level instead of taking this edge
                        stopEnumeration();
                        return QueryResult.failed();
                    }
                    // Incrementally add negation for the newly found edge
                    solver.add(Not(reprEq(currentRepresentation.decl.getRef(), literal)));
                    return QueryResult.singleEdge(key);
                } else {
                    stopEnumeration();
                    if (constraintApplied && !Objects.equals(constraint, True())) {
                        return QueryResult.constrainedFailed();
                    } else {
                        currentRepresentation.explicitRepresentation.setComplete();
                    }
                }
            }
            return QueryResult.failed();
        }

        private Valuation narrowModel(Decl<?> decl) {
            if (!(decl.getType() instanceof IntType)) return null;
            try (WithPushPop wpp = new WithPushPop(solver)) {
                solver.add(Geq(decl.getRef(), Int(Integer.MIN_VALUE)));
                solver.add(Leq(decl.getRef(), Int(Integer.MAX_VALUE)));
                return solver.check().isSat() ? solver.getModel() : null;
            }
        }

        // TODO osszevonni queryChilddal
        public MddNode moveDown(int assignment) {
            if (queryEdge(assignment)) {
                final MddNode childNode =
                        currentRepresentation.explicitRepresentation.getCacheView().get(assignment);
                Preconditions.checkArgument(
                        childNode.getRepresentation() instanceof MddExpressionRepresentation);
                stack.push(currentRepresentation);
                stopEnumeration();
                setCurrentRepresentation(
                        (MddExpressionRepresentation) childNode.getRepresentation());
                return childNode;
            } else return null;
        }

        void cacheModel(Valuation valuation) {
            currentRepresentation.cacheModel(valuation);
        }

        private void setCurrentRepresentation(MddExpressionRepresentation representation) {
            this.currentRepresentation = representation;
        }

        @Override
        public void close() {
            stopEnumeration();
            releaseSolver();
        }

        private static class QueryResult {
            private final QueryResult.Status status;

            private final int key;

            private QueryResult(int key, QueryResult.Status status) {
                this.status = status;
                this.key = key;
            }

            public static QueryResult singleEdge(int key) {
                return new QueryResult(key, QueryResult.Status.SINGLE_EDGE);
            }

            public static QueryResult constrainedFailed() {
                return new QueryResult(-1, Status.CONSTRAINED_FAILED);
            }

            public static QueryResult failed() {
                return new QueryResult(-1, QueryResult.Status.FAILED);
            }

            public static QueryResult defaultEdge() {
                return new QueryResult(-1, QueryResult.Status.DEFAULT_EDGE);
            }

            public int getKey() {
                return key;
            }

            public QueryResult.Status getStatus() {
                return status;
            }

            /**
             * The status of the result. FAILED: no further edges are possible SINGLE_EDGE: a single
             * edge was found DEFAULT_EDGE: the node is a level-skip and has a default value
             */
            public enum Status {
                FAILED,
                SINGLE_EDGE,
                DEFAULT_EDGE,
                CONSTRAINED_FAILED
            }
        }
    }

    private static class Cursor implements RecursiveIntObjCursor<MddNode> {

        // Fields for node enumeration
        private final Traverser traverser;

        // Fields for the recursive cursor structure
        private final Cursor parent;
        private boolean blocked = false;
        private boolean closed = false;

        // Common cursor fields
        private int index;
        private int key;
        private MddNode value;
        private boolean initialized = false;

        // Fields for constrained cursors
        private boolean constrainedFailed = false;

        public Cursor(final Cursor parent, final Traverser traverser) {
            this.parent = parent;
            this.traverser = traverser;
            this.index = -1;
            this.key = -1;
            this.value = null;
        }

        private static class Terminal implements RecursiveIntObjCursor<MddNode> {

            private final Cursor parent;

            private Terminal(final Cursor parent) {
                this.parent = parent;
            }

            @Override
            public boolean moveTo(int i) {
                return false;
            }

            @Override
            public void close() {
                parent.unblock();
            }

            // TODO: exception
            @Override
            public int key() {
                return 0;
            }

            // TODO: exception
            @Override
            public MddNode value() {
                return null;
            }

            @Override
            public boolean moveNext() {
                return false;
            }
        }

        @Override
        public boolean moveTo(int key) {
            Preconditions.checkState(
                    !blocked, "Cursor can't be moved until its children are disposed of");
            Preconditions.checkState(!closed, "Cursor can't be moved if it was closed");

            var currentRepresentation = traverser.currentRepresentation;
            if (currentRepresentation.explicitRepresentation.getCacheView().containsKey(key)
                    || !currentRepresentation.explicitRepresentation.isComplete()
                            && traverser.queryEdge(key)) {
                this.key = key;
                this.value = currentRepresentation.get(key);
                this.initialized = true;
                return true;
            }
            return false;
        }

        @Override
        public RecursiveIntObjCursor<MddNode> valueCursor() {
            Preconditions.checkState(!blocked, "Can't provide value cursor for blocked cursor");
            Preconditions.checkState(!closed, "Can't provide value cursor for closed cursor");

            this.blocked = true;
            final MddNode childNode = this.traverser.peekDown(key);
            if (childNode.isTerminal()) {
                return new Terminal(this);
            } else {
                this.traverser.moveDown(key);
                return new Cursor(this, traverser);
            }
        }

        @Override
        public int key() {
            Preconditions.checkState(initialized, "Cursor is not initialized");
            return key;
        }

        @Override
        public MddNode value() {
            Preconditions.checkState(initialized, "Cursor is not initialized");
            return value;
        }

        @Override
        public boolean moveNext() {
            Preconditions.checkState(
                    !blocked, "Cursor can't be moved until its children are not closed");
            Preconditions.checkState(!closed, "Cursor can't be moved if it was closed");

            var currentRepresentation = traverser.currentRepresentation;
            if (index < currentRepresentation.explicitRepresentation.getSize() - 1) {
                index++;
                key = currentRepresentation.explicitRepresentation.getEdge(index);
                value = currentRepresentation.explicitRepresentation.getCacheView().get(key);
                initialized = true;
                return true;
            } else if (!currentRepresentation.explicitRepresentation.isComplete()
                    && !constrainedFailed) {
                final MddExpressionRepresentation.Traverser.QueryResult queryResult =
                        traverser.queryEdge();
                if (queryResult.getStatus()
                        == MddExpressionRepresentation.Traverser.QueryResult.Status.SINGLE_EDGE) {
                    index++;
                    key = queryResult.getKey();
                    value = currentRepresentation.explicitRepresentation.getCacheView().get(key);
                    initialized = true;
                    return true;
                } else if (queryResult.getStatus()
                        == Traverser.QueryResult.Status.CONSTRAINED_FAILED) {
                    this.constrainedFailed = true;
                }
            }
            traverser.close();
            return false;
        }

        @Override
        public void close() {
            this.closed = true;
            if (parent != null) {
                traverser.moveUp();
                parent.unblock();
            } else {
                traverser.close();
            }
        }

        private void unblock() {
            this.blocked = false;
        }
    }
}
