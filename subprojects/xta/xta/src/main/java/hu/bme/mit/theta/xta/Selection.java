/*
 *  Copyright 2024 Budapest University of Technology and Economics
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

import hu.bme.mit.theta.core.decl.VarDecl;
import hu.bme.mit.theta.core.stmt.Stmt;
import hu.bme.mit.theta.core.type.inttype.IntType;

import java.util.List;

import static com.google.common.base.Preconditions.checkArgument;
import static com.google.common.base.Preconditions.checkNotNull;
import static hu.bme.mit.theta.core.stmt.Stmts.Assume;
import static hu.bme.mit.theta.core.stmt.Stmts.Havoc;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.And;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Geq;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Leq;

/**
 * An UPPAAL select binding {@code select v : int[lower, upper]} on an edge.
 * <p>
 * Backport of the selection support of the {@code lazy} branch (commit 2dd64a10e4): the binding
 * is the statement sequence {@code havoc v; assume lower <= v && v <= upper}, executed before the
 * guards of the edge. Unlike the lazy branch, this branch has no range type in theta-core, so the
 * selected variable is a plain integer and the bounds are kept explicitly.
 */
public final class Selection {

	private final VarDecl<IntType> varDecl;
	private final int lower;
	private final int upper;

	private Selection(final VarDecl<IntType> varDecl, final int lower, final int upper) {
		checkArgument(lower <= upper);
		this.varDecl = checkNotNull(varDecl);
		this.lower = lower;
		this.upper = upper;
	}

	public static Selection create(final VarDecl<IntType> varDecl, final int lower, final int upper) {
		return new Selection(varDecl, lower, upper);
	}

	public VarDecl<IntType> getVarDecl() {
		return varDecl;
	}

	public int getLower() {
		return lower;
	}

	public int getUpper() {
		return upper;
	}

	public List<Stmt> toStmts() {
		return List.of(
				Havoc(varDecl),
				Assume(And(Geq(varDecl.getRef(), Int(lower)), Leq(varDecl.getRef(), Int(upper))))
		);
	}

	@Override
	public String toString() {
		return String.format("(select %s %d %d)", varDecl.getName(), lower, upper);
	}
}
