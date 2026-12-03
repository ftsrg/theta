/*
 *  Copyright 2017 Budapest University of Technology and Economics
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
package hu.bme.mit.theta.xta;

import com.google.common.collect.ImmutableList;
import hu.bme.mit.theta.common.Utils;
import hu.bme.mit.theta.common.container.Containers;
import hu.bme.mit.theta.core.decl.VarDecl;
import hu.bme.mit.theta.core.model.BasicSubstitution;
import hu.bme.mit.theta.core.model.Substitution;
import hu.bme.mit.theta.core.stmt.AssignStmt;
import hu.bme.mit.theta.core.stmt.Stmt;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.Type;
import hu.bme.mit.theta.core.type.booltype.BoolLitExpr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.type.booltype.FalseExpr;
import hu.bme.mit.theta.core.type.booltype.TrueExpr;
import hu.bme.mit.theta.core.type.rattype.RatType;
import hu.bme.mit.theta.core.utils.ExprUtils;
import hu.bme.mit.theta.core.utils.StmtUtils;
import hu.bme.mit.theta.xta.utils.MixedDataTimeNotSupportedException;

import java.util.*;

import static com.google.common.base.Preconditions.checkArgument;
import static com.google.common.base.Preconditions.checkNotNull;

public final class XtaProcess {
    private final String name;
    private final XtaSystem system;
    private final Collection<Loc> locs;
    private final Collection<Edge> edges;
    private Loc initLoc;

    private final Collection<Loc> unmodLocs;
    private final Collection<Edge> unmodEdges;

    ////

    private XtaProcess(final XtaSystem system, final String name) {
        this.system = checkNotNull(system);
        this.name = checkNotNull(name);
        locs = Containers.createSet();
        edges = new ArrayList<>();

        unmodLocs = Collections.unmodifiableCollection(locs);
        unmodEdges = Collections.unmodifiableCollection(edges);
    }

    static XtaProcess create(final XtaSystem system, final String name) {
        return new XtaProcess(system, name);
    }

    ////

    public String getName() {
        return name;
    }

    public XtaSystem getSystem() {
        return system;
    }

    public Collection<Loc> getLocs() {
        return unmodLocs;
    }

    public Collection<Edge> getEdges() {
        return unmodEdges;
    }

    public Loc getInitLoc() {
        checkNotNull(initLoc);
        return initLoc;
    }

    ////

    public void setInitLoc(final Loc loc) {
        checkNotNull(loc);
        checkArgument(locs.contains(loc));
        this.initLoc = loc;
    }

    public Loc createLoc(final String name, final LocKind kind, final Collection<Expr<BoolType>> invars) {
        final Loc loc = new Loc(name, kind, invars);
        locs.add(loc);
        return loc;
    }

    public Edge createEdge(final Loc source, final Loc target, final Collection<Selection> selections,
                           final Collection<Expr<BoolType>> guards, final Optional<Sync> sync,
                           final List<Stmt> updates) {
        checkArgument(locs.contains(source));
        checkArgument(locs.contains(target));
        if(!name.equals("ErrorProc") && !target.getKind().equals(LocKind.ERROR)) {
            int count = 0;
            for (VarDecl<?> var : system.getDataVars()) {
                if (!target.equals(source) || count == 2) {
                    if (var.getName().equals(target.getVarName())) {
                        updates.add(AssignStmt.create(var, BoolLitExpr.of(true)));
                        count++;
                    }
                    if (var.getName().equals(source.getVarName())) {
                        updates.add(AssignStmt.create(var, BoolLitExpr.of(false)));
                        count++;
                    }
                } else break;
            }
        }
        final Edge edge = new Edge(source, target, selections, guards, sync, updates);
        source.outEdges.add(edge);
        target.inEdges.add(edge);
        edges.add(edge);

        return edge;
    }

    /**
     * Replaces every edge with selections by one edge per combination of selected values, with the
     * values substituted into its guards, sync arguments and updates (the UPPAAL semantics of
     * select). The unfolded edges have no selections, so every action is deterministic in the
     * data. Instances whose guard simplifies to false are dropped. Edge order is kept.
     */
    public void unfoldSelections() {
        final List<Edge> unfolded = new ArrayList<>();
        for (final Edge edge : edges) {
            if (edge.selections.isEmpty()) {
                unfolded.add(edge);
                continue;
            }
            List<Map<VarDecl<?>, Expr<?>>> assignments = List.of(Map.of());
            for (final Selection selection : edge.selections) {
                final List<Map<VarDecl<?>, Expr<?>>> next = new ArrayList<>();
                for (final Map<VarDecl<?>, Expr<?>> assignment : assignments) {
                    selection.getVarDecl().getType().values().forEach(value -> {
                        final Map<VarDecl<?>, Expr<?>> extended = new LinkedHashMap<>(assignment);
                        extended.put(selection.getVarDecl(), value);
                        next.add(extended);
                    });
                }
                assignments = next;
            }
            for (final Map<VarDecl<?>, Expr<?>> assignment : assignments) {
                final BasicSubstitution.Builder builder = BasicSubstitution.builder();
                assignment.forEach(builder::put);
                instantiate(edge, assignment.keySet(), builder.build()).ifPresent(unfolded::add);
            }
        }
        for (final Loc loc : locs) {
            loc.inEdges.clear();
            loc.outEdges.clear();
        }
        edges.clear();
        for (final Edge edge : unfolded) {
            edge.source.outEdges.add(edge);
            edge.target.inEdges.add(edge);
            edges.add(edge);
        }
    }

    private Optional<Edge> instantiate(final Edge edge, final Collection<VarDecl<?>> selectionVars,
                                       final Substitution sub) {
        // Guards and updates that do not mention a selection are reused as they are (clock updates
        // in particular cannot be re-parsed from ClockOp.toStmt()); the others are rebuilt.
        final Collection<VarDecl<?>> dataVars = system.getDataVars();
        final Collection<VarDecl<RatType>> clockVars = system.getClockVars();
        final List<Guard> guards = new ArrayList<>();
        for (final Guard guard : edge.guards) {
            if (!mentions(ExprUtils.getVars(guard.toExpr()), selectionVars)) {
                guards.add(guard);
                continue;
            }
            final Expr<BoolType> expr = substitute(guard.toExpr(), selectionVars, sub);
            if (expr instanceof FalseExpr) {
                return Optional.empty();
            } else if (!(expr instanceof TrueExpr)) {
                guards.addAll(createGuards(List.of(expr), dataVars, clockVars));
            }
        }
        final Optional<Sync> sync = edge.sync.map(s -> {
            final List<Expr<?>> args = new ArrayList<>();
            s.getArgs().forEach(a -> args.add(substitute(a, selectionVars, sub)));
            return s.getKind() == Sync.Kind.EMIT ? Sync.emit(s.getLabel(), args) : Sync.recv(s.getLabel(), args);
        });
        final List<Update> updates = new ArrayList<>();
        for (final Update update : edge.updates) {
            final Stmt stmt = update.toStmt();
            if (!mentions(StmtUtils.getVars(stmt), selectionVars)) {
                updates.add(update);
            } else if (stmt instanceof AssignStmt<?> assign) {
                final Stmt newStmt = AssignStmt.create(assign.getVarDecl(),
                        substitute(assign.getExpr(), selectionVars, sub));
                updates.addAll(createUpdates(List.of(newStmt), dataVars, clockVars));
            } else {
                throw new IllegalArgumentException("Unsupported update with a selection variable: " + stmt);
            }
        }
        // Not via createEdge: it would add the location variable updates a second time (they are
        // already part of edge.updates).
        return Optional.of(new Edge(edge.source, edge.target, guards, sync, updates));
    }

    private static boolean mentions(final Collection<VarDecl<?>> vars, final Collection<VarDecl<?>> selectionVars) {
        return vars.stream().anyMatch(selectionVars::contains);
    }

    private static <T extends Type> Expr<T> substitute(final Expr<T> expr, final Collection<VarDecl<?>> selectionVars,
                                                       final Substitution sub) {
        if (!mentions(ExprUtils.getVars(expr), selectionVars)) {
            return expr;
        }
        return ExprUtils.simplify(sub.apply(expr));
    }

    ////

    private Collection<Guard> createGuards(final Collection<Expr<BoolType>> exprs, Collection<VarDecl<?>> dataVars,
                                           Collection<VarDecl<RatType>> clockVars) {
        checkNotNull(exprs);

        final ImmutableList.Builder<Guard> builder = ImmutableList.builder();
        for (final Expr<BoolType> expr : exprs) {
            final Collection<VarDecl<?>> vars = ExprUtils.getVars(expr);

            boolean dataExpr = false;
            boolean clockExpr = false;
            for (final VarDecl<?> varDecl : vars) {
                if (dataVars.contains(varDecl)) {
                    dataExpr = true;
                } else if (clockVars.contains(varDecl)) {
                    clockExpr = true;
                } else {
                    throw new IllegalArgumentException("Undeclared variable: " + varDecl.getName());
                }
            }

            final Guard guard;
            if (dataExpr && !clockExpr) {
                guard = Guard.dataGuard(expr);
            } else if (!dataExpr && clockExpr) {
                guard = Guard.clockGuard(expr);
            } else {
                throw new MixedDataTimeNotSupportedException(expr.toString());
            }
            builder.add(guard);
        }
        return builder.build();
    }

    private List<Update> createUpdates(final List<Stmt> stmts, Collection<VarDecl<?>> dataVars,
                                       Collection<VarDecl<RatType>> clockVars) {
        checkNotNull(stmts);

        final ImmutableList.Builder<Update> builder = ImmutableList.builder();
        for (final Stmt stmt : stmts) {
            final Collection<VarDecl<?>> varsDecls = StmtUtils.getVars(stmt);
            boolean dataStmt = false;
            boolean clockStmt = false;
            for (final VarDecl<?> varDecl : varsDecls) {
                if (dataVars.contains(varDecl)) {
                    dataStmt = true;
                } else if (clockVars.contains(varDecl)) {
                    clockStmt = true;
                } else {
                    throw new IllegalArgumentException("Undeclared variable: " + varDecl.getName());
                }
            }

            final Update update;
            if (dataStmt && !clockStmt) {
                update = Update.dataUpdate(stmt);
            } else if (!dataStmt && clockStmt) {
                update = Update.clockUpdate(stmt);
            } else {
                throw new MixedDataTimeNotSupportedException(stmt.toString());
            }
            builder.add(update);
        }
        return builder.build();
    }

    ////

    public enum LocKind {
        NORMAL, URGENT, COMMITTED, ERROR
    }

    public final class Loc {
        private final Collection<Edge> inEdges;
        private final Collection<Edge> outEdges;
        private final String name;
        private final LocKind kind;
        private final Collection<Guard> invars;

        private final String varName;
        private final Collection<Edge> unmodInEdges;
        private final Collection<Edge> unmodOutEdges;

        private Loc(final String name, final LocKind kind, final Collection<Expr<BoolType>> invars) {
            inEdges = new ArrayList<>();
            outEdges = new ArrayList<>();
            this.name = checkNotNull(name);
            this.kind = checkNotNull(kind);
            this.invars = createGuards(invars, system.getDataVars(), system.getClockVars());

            varName = "__" +  name;
            unmodInEdges = Collections.unmodifiableCollection(inEdges);
            unmodOutEdges = Collections.unmodifiableCollection(outEdges);
        }

        public Collection<Edge> getInEdges() {
            return unmodInEdges;
        }

        public Collection<Edge> getOutEdges() {
            return unmodOutEdges;
        }

        public String getName() {
            return name;
        }

        public String getVarName() {
            return varName;
        }

        public LocKind getKind() {
            return kind;
        }

        public Collection<Guard> getInvars() {
            return invars;
        }

        @Override
        public String toString() {
            return Utils.lispStringBuilder("loc").add(name).toString();
        }
    }

    ////

    public final class Edge {
        private final Loc source;
        private final Loc target;
        private final Collection<Selection> selections;
        private final Collection<Guard> guards;
        private final Optional<Sync> sync;
        private final List<Update> updates;

        private Edge(final Loc source, final Loc target, final Collection<Selection> selections,
                     final Collection<Expr<BoolType>> guards, final Optional<Sync> sync, final List<Stmt> updates) {
            this.source = checkNotNull(source);
            this.target = checkNotNull(target);
            this.selections = checkNotNull(selections);
            final Collection<VarDecl<?>> dataVars = new ArrayList<>(system.getDataVars());
            dataVars.addAll(selections.stream().map(Selection::getVarDecl).toList());
            this.guards = createGuards(guards, dataVars, system.getClockVars());
            this.sync = checkNotNull(sync);
            this.updates = createUpdates(updates, dataVars, system.getClockVars());
        }

        // For unfoldSelections: guards and updates are already classified.
        private Edge(final Loc source, final Loc target, final List<Guard> guards, final Optional<Sync> sync,
                     final List<Update> updates) {
            this.source = checkNotNull(source);
            this.target = checkNotNull(target);
            this.selections = List.of();
            this.guards = ImmutableList.copyOf(guards);
            this.sync = checkNotNull(sync);
            this.updates = ImmutableList.copyOf(updates);
        }

        public Loc getSource() {
            return source;
        }

        public Loc getTarget() {
            return target;
        }

        public Collection<Selection> getSelections() {
            return selections;
        }

        public Collection<Guard> getGuards() {
            return guards;
        }

        public Optional<Sync> getSync() {
            return sync;
        }

        public List<Update> getUpdates() {
            return updates;
        }
    }

}
