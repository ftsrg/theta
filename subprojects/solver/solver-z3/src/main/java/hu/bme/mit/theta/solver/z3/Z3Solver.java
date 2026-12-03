/*
 *  Copyright 2022 Budapest University of Technology and Economics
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
package hu.bme.mit.theta.solver.z3;

import com.google.common.collect.ImmutableList;
import com.microsoft.z3.FuncDecl;
import com.microsoft.z3.Status;
import hu.bme.mit.theta.common.container.Containers;
import hu.bme.mit.theta.common.instr.Instr;
import hu.bme.mit.theta.core.decl.ConstDecl;
import hu.bme.mit.theta.core.decl.Decl;
import hu.bme.mit.theta.core.model.Valuation;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.LitExpr;
import hu.bme.mit.theta.core.type.Type;
import hu.bme.mit.theta.core.type.arraytype.ArrayType;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.core.type.bvtype.BvLitExpr;
import hu.bme.mit.theta.core.type.bvtype.BvType;
import hu.bme.mit.theta.core.type.functype.FuncType;
import hu.bme.mit.theta.solver.Solver;
import hu.bme.mit.theta.solver.SolverStatus;
import hu.bme.mit.theta.solver.Stack;
import hu.bme.mit.theta.solver.UCSolver;
import hu.bme.mit.theta.solver.UnknownSolverStatusException;
import hu.bme.mit.theta.solver.impl.StackImpl;

import java.util.ArrayDeque;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.IdentityHashMap;
import java.util.Set;
import java.util.Collection;
import java.util.Collections;
import java.util.LinkedList;
import java.util.Map;
import java.util.Optional;

import static com.google.common.base.Preconditions.checkNotNull;
import static com.google.common.base.Preconditions.checkState;

final class Z3Solver implements UCSolver, Solver {

	private final Z3SymbolTable symbolTable;
	private final Z3TransformationManager transformationManager;
	private final Z3TermTransformer termTransformer;

	private final com.microsoft.z3.Context z3Context;
	private final com.microsoft.z3.Solver z3Solver;

	private final Stack<Expr<BoolType>> assertions;
	private final Map<String, Expr<BoolType>> assumptions;

	private static final String ASSUMPTION_LABEL = "_LABEL_%d";
	private int labelNum = 0;

	private Valuation model;
	private Collection<Expr<BoolType>> unsatCore;
	private SolverStatus status;

	// Instrumentation: expression DAG size of each assertion, kept in sync with the push/pop frames of the solver,
	// so the size of the asserted formula is known at every check() without traversing it again.
	private long[] sizeStack = new long[16];
	private int sizeTop = 0;
	private long sizeSum = 0;
	private int[] frameStack = new int[8];
	private int frameTop = 0;

	public Z3Solver(final Z3SymbolTable symbolTable, final Z3TransformationManager transformationManager,
					final Z3TermTransformer termTransformer, final com.microsoft.z3.Context z3Context,
					final com.microsoft.z3.Solver z3Solver) {
		this.symbolTable = symbolTable;
		this.transformationManager = transformationManager;
		this.termTransformer = termTransformer;
		this.z3Context = z3Context;
		this.z3Solver = z3Solver;

		assertions = new StackImpl<>();
		assumptions = Containers.createMap();
		Instr.inc("z3.solvers");
	}

	////

	@Override
	public void add(final Expr<BoolType> assertion) {
		checkNotNull(assertion);
		try (var p = Instr.phase("z3.add")) {
			final com.microsoft.z3.BoolExpr term = (com.microsoft.z3.BoolExpr) transformationManager.toTerm(assertion);
			add(assertion, term);
		}
	}

	void add(final Expr<BoolType> assertion, final com.microsoft.z3.BoolExpr term) {
		assertions.add(assertion);
		z3Solver.add(term);
		recordSize(assertion);
		clearState();
	}

	@Override
	public void track(final Expr<BoolType> assertion) {
		checkNotNull(assertion);

		try (var p = Instr.phase("z3.add")) {
			assertions.add(assertion);
			final com.microsoft.z3.BoolExpr term = (com.microsoft.z3.BoolExpr) transformationManager.toTerm(assertion);
			final String label = String.format(ASSUMPTION_LABEL, labelNum++);
			final com.microsoft.z3.BoolExpr labelTerm = z3Context.mkBoolConst(label);

			assumptions.put(label, assertion);

			z3Solver.assertAndTrack(term, labelTerm);
			recordSize(assertion);
		}

		clearState();
	}

	@Override
	public SolverStatus check() {
		final Instr.Phase phase = Instr.phase("z3.check");
		final Status z3Status;
		try {
			z3Status = z3Solver.check();
		} finally {
			phase.close();
		}
		Instr.CheckResult result = switch (z3Status) {
			case SATISFIABLE -> Instr.CheckResult.SAT;
			case UNSATISFIABLE -> Instr.CheckResult.UNSAT;
			default -> Instr.CheckResult.UNKNOWN;
		};
		long text = -1;
		if (Instr.smtTextEnabled()) {
			try (var p = Instr.phase("instr.smtText")) {
				text = z3Solver.toString().length();
			}
		}
		Instr.recordCheck(phase, result, sizeTop, sizeSum, text);
		if (Instr.shouldDumpQuery(phase.lastNs())) {
			Instr.dumpQuery(z3Solver::toString, result.name(), phase.lastNs());
		}
		status = transformStatus(z3Status);
		return status;
	}

	private void recordSize(final Expr<BoolType> assertion) {
		if (!Instr.formulaSizeEnabled()) {
			return;
		}
		final long size;
		try (var p = Instr.phase("instr.size")) {
			size = dagSize(assertion);
		}
		if (sizeTop == sizeStack.length) {
			sizeStack = Arrays.copyOf(sizeStack, sizeTop * 2);
		}
		sizeStack[sizeTop++] = size;
		sizeSum += size;
	}

	/** Number of distinct (by identity) subexpressions of an expression. */
	static long dagSize(final Expr<?> root) {
		final Set<Expr<?>> seen = java.util.Collections.newSetFromMap(new IdentityHashMap<>());
		final ArrayDeque<Expr<?>> todo = new ArrayDeque<>();
		todo.push(root);
		while (!todo.isEmpty()) {
			final Expr<?> e = todo.pop();
			if (seen.add(e)) {
				for (final Expr<?> op : e.getOps()) {
					todo.push(op);
				}
			}
		}
		return seen.size();
	}

	private SolverStatus transformStatus(final Status z3Status) {
		switch (z3Status) {
			case SATISFIABLE:
				return SolverStatus.SAT;
			case UNSATISFIABLE:
				return SolverStatus.UNSAT;
			default:
				throw new UnknownSolverStatusException();
		}
	}

	@Override
	public void push() {
		try (var p = Instr.phase("z3.push")) {
			assertions.push();
			z3Solver.push();
		}
		if (frameTop == frameStack.length) {
			frameStack = Arrays.copyOf(frameStack, frameTop * 2);
		}
		frameStack[frameTop++] = sizeTop;
	}

	@Override
	public void pop(final int n) {
		try (var p = Instr.phase("z3.pop")) {
			assertions.pop(n);
			z3Solver.pop(n);
		}
		for (int i = 0; i < n && frameTop > 0; i++) {
			final int target = frameStack[--frameTop];
			while (sizeTop > target) {
				sizeSum -= sizeStack[--sizeTop];
			}
		}
		clearState();
	}

	@Override
	public void reset() {
		try (var p = Instr.phase("z3.reset")) {
			z3Solver.reset();
			assertions.clear();
			assumptions.clear();
			symbolTable.clear();
			transformationManager.reset();
		}
		sizeTop = 0;
		sizeSum = 0;
		frameTop = 0;
		clearState();
	}

	@Override
	public SolverStatus getStatus() {
		checkState(status != null, "Solver status is unknown.");
		return status;
	}

	@Override
	public Valuation getModel() {
		checkState(status == SolverStatus.SAT, "Cannot get model if status is not SAT.");

		if (model == null) {
			try (var p = Instr.phase("z3.model")) {
				model = extractModel();
			}
		}

		assert model != null;
		return model;
	}

	private Valuation extractModel() {
		assert status == SolverStatus.SAT;
		assert model == null;

		final com.microsoft.z3.Model z3Model = z3Solver.getModel();
		assert z3Model != null;

		return new Z3Model(z3Model);
	}

	@Override
	public Collection<Expr<BoolType>> getUnsatCore() {
		checkState(status == SolverStatus.UNSAT, "Cannot get unsat core if status is not UNSAT");

		if (unsatCore == null) {
			try (var p = Instr.phase("z3.ucore")) {
				unsatCore = extractUnsatCore();
			}
		}

		assert unsatCore != null;
		return Collections.unmodifiableCollection(unsatCore);
	}

	private Collection<Expr<BoolType>> extractUnsatCore() {
		assert status == SolverStatus.UNSAT;
		assert unsatCore == null;

		final Collection<Expr<BoolType>> unsatCore = new LinkedList<>();

		final com.microsoft.z3.Expr[] z3UnsatCore = z3Solver.getUnsatCore();

		for (int i = 0; i < z3UnsatCore.length; i = i + 1) {
			final com.microsoft.z3.Expr term = z3UnsatCore[i];

			checkState(term.isConst(), "Term is not constant.");

			final String label = term.toString();
			final Expr<BoolType> assumption = assumptions.get(label);

			assert assumption != null;
			unsatCore.add(assumption);
		}

		return unsatCore;
	}

	@Override
	public Collection<Expr<BoolType>> getAssertions() {
		return assertions.toCollection();
	}

	private void clearState() {
		status = null;
		model = null;
		unsatCore = null;
	}

	@Override
	public void close() {
		z3Context.interrupt();
	}

	////

	private final class Z3Model extends Valuation {
		private final com.microsoft.z3.Model z3Model;
		private final Map<Decl<?>, LitExpr<?>> constToExpr;
		private volatile Collection<ConstDecl<?>> constDecls = null;

		public Z3Model(final com.microsoft.z3.Model z3Model) {
			this.z3Model = z3Model;
			constToExpr = Containers.createMap();
		}

		@Override
		public Collection<ConstDecl<?>> getDecls() {
			Collection<ConstDecl<?>> result = constDecls;
			if (result == null) {
				result = constDeclsOf(z3Model);
				constDecls = result;
			}
			return result;
		}

		@Override
		public <DeclType extends Type> Optional<LitExpr<DeclType>> eval(final Decl<DeclType> decl) {
			checkNotNull(decl);

			if (!(decl instanceof ConstDecl)) {
				return Optional.empty();
			}

			final ConstDecl<DeclType> constDecl = (ConstDecl<DeclType>) decl;

			LitExpr<?> val = constToExpr.get(constDecl);
			if (val == null) {
				try (var p = Instr.phase("z3.modelEval")) {
					val = extractLiteral(constDecl);
				}
				if (val != null) {
					constToExpr.put(constDecl, val);
				}
			}

			@SuppressWarnings("unchecked") final LitExpr<DeclType> tVal = (LitExpr<DeclType>) val;
			return Optional.ofNullable(tVal);
		}

		private <DeclType extends Type> LitExpr<?> extractLiteral(final ConstDecl<DeclType> decl) {
			final FuncDecl funcDecl = transformationManager.toSymbol(decl);
			final Type type = decl.getType();
			if (type instanceof FuncType) {
				return extractFuncLiteral(funcDecl);
			} else if (type instanceof ArrayType) {
				return extractArrayLiteral(funcDecl);
			} else if (type instanceof BvType) {
				return extractBvConstLiteral(funcDecl);
			} else {
				return extractConstLiteral(funcDecl);
			}
		}

		private LitExpr<?> extractFuncLiteral(final FuncDecl funcDecl) {
			final Expr<?> expr = termTransformer.toFuncLitExpr(funcDecl, z3Model, new ArrayList<>());
			return (LitExpr<?>) expr;
		}

		private LitExpr<?> extractArrayLiteral(final FuncDecl funcDecl) {
			final Expr<?> expr = termTransformer.toArrayLitExpr(funcDecl, z3Model, new ArrayList<>());
			return (LitExpr<?>) expr;
		}

		private LitExpr<?> extractBvConstLiteral(final FuncDecl funcDecl) {
			final com.microsoft.z3.Expr term = z3Model.getConstInterp(funcDecl);
			if (term == null) {
				return null;
			} else {
				return (BvLitExpr) termTransformer.toExpr(term);
			}
		}

		private LitExpr<?> extractConstLiteral(final FuncDecl funcDecl) {
			final com.microsoft.z3.Expr term = z3Model.getConstInterp(funcDecl);
			if (term == null) {
				return null;
			} else {
				return (LitExpr<?>) termTransformer.toExpr(term);
			}
		}

		@Override
		public Map<Decl<?>, LitExpr<?>> toMap() {
			getDecls().forEach(this::eval);
			return Collections.unmodifiableMap(constToExpr);
		}

		////

		private Collection<ConstDecl<?>> constDeclsOf(final com.microsoft.z3.Model z3Model) {
			final ImmutableList.Builder<ConstDecl<?>> builder = ImmutableList.builder();
			for (final FuncDecl symbol : z3Model.getDecls()) {
				if (symbolTable.definesSymbol(symbol)) {
					final ConstDecl<?> constDecl = symbolTable.getConst(symbol);
					builder.add(constDecl);
				}
				/* else {
					if (!assumptions.containsKey(symbol.getName().toString())) {
						// Quantifier?
					}
				} */
			}
			return builder.build();
		}
	}

}
