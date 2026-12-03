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
package hu.bme.mit.theta.xta.dsl;

import static com.google.common.base.Preconditions.checkNotNull;
import static hu.bme.mit.theta.core.decl.Decls.Var;
import static hu.bme.mit.theta.core.type.inttype.IntExprs.Int;

import java.util.Collections;

import hu.bme.mit.theta.common.dsl.Env;
import hu.bme.mit.theta.common.dsl.Scope;
import hu.bme.mit.theta.common.dsl.Symbol;
import hu.bme.mit.theta.core.decl.VarDecl;
import hu.bme.mit.theta.core.type.Type;
import hu.bme.mit.theta.core.type.inttype.IntType;
import hu.bme.mit.theta.xta.Selection;
import hu.bme.mit.theta.xta.dsl.gen.XtaDslParser.IteratorDeclContext;
import hu.bme.mit.theta.xta.utils.RangeType;

final class XtaIteratorSymbol implements Symbol {

	private final String name;
	private final XtaType type;

	public XtaIteratorSymbol(final Scope scope, final IteratorDeclContext context) {
		checkNotNull(context);
		name = context.fId.getText();
		type = new XtaType(scope, context.fType, Collections.emptyList());
	}

	@Override
	public String getName() {
		return name;
	}

	/**
	 * Binds this iterator to a fresh integer variable in {@code env}, so that guards and updates of
	 * the transition referring to it resolve to that variable, and returns the corresponding
	 * selection. Must be called before the guards and updates of the transition are instantiated.
	 */
	@SuppressWarnings("unchecked")
	public Selection instantiate(final Env env) {
		final Type iteratorType = type.instantiate(env);
		if (!(iteratorType instanceof RangeType)) {
			throw new UnsupportedOperationException(
					"Type of select iterator " + name + " is unsupported: " + iteratorType);
		}
		final RangeType range = (RangeType) iteratorType;
		final VarDecl<IntType> varDecl = (VarDecl<IntType>) env.compute(this, s -> Var(name, Int()));
		return Selection.create(varDecl, range.getLower(), range.getUpper());
	}

}
