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
package hu.bme.mit.theta.analysis.instr;

import hu.bme.mit.theta.analysis.Action;
import hu.bme.mit.theta.analysis.Analysis;
import hu.bme.mit.theta.analysis.InitFunc;
import hu.bme.mit.theta.analysis.PartialOrd;
import hu.bme.mit.theta.analysis.Prec;
import hu.bme.mit.theta.analysis.State;
import hu.bme.mit.theta.analysis.TransFunc;
import hu.bme.mit.theta.common.instr.Instr;

import java.util.Collection;

import static com.google.common.base.Preconditions.checkNotNull;

/**
 * Decorator that measures the init function, transfer function and partial order of an analysis as instrumentation
 * phases named {@code <name>.init}, {@code <name>.post} and {@code <name>.leq} (see {@link Instr}).
 */
public final class InstrAnalysis<S extends State, A extends Action, P extends Prec> implements Analysis<S, A, P> {

	private final PartialOrd<S> partialOrd;
	private final InitFunc<S, P> initFunc;
	private final TransFunc<S, A, P> transFunc;

	private InstrAnalysis(final String name, final Analysis<S, ? super A, ? super P> analysis) {
		checkNotNull(name);
		checkNotNull(analysis);
		final String initName = name + ".init";
		final String postName = name + ".post";
		final String leqName = name + ".leq";
		final PartialOrd<S> ord = analysis.getPartialOrd();
		final InitFunc<S, ? super P> init = analysis.getInitFunc();
		final TransFunc<S, ? super A, ? super P> trans = analysis.getTransFunc();
		this.partialOrd = (s1, s2) -> {
			try (var ph = Instr.phase(leqName)) {
				return ord.isLeq(s1, s2);
			}
		};
		this.initFunc = prec -> {
			try (var ph = Instr.phase(initName)) {
				return init.getInitStates(prec);
			}
		};
		this.transFunc = new TransFunc<>() {
			@Override
			public Collection<? extends S> getSuccStates(final S state, final A action, final P prec) {
				try (var ph = Instr.phase(postName)) {
					return trans.getSuccStates(state, action, prec);
				}
			}
		};
	}

	public static <S extends State, A extends Action, P extends Prec> InstrAnalysis<S, A, P> create(
		final String name, final Analysis<S, ? super A, ? super P> analysis) {
		return new InstrAnalysis<>(name, analysis);
	}

	@Override
	public PartialOrd<S> getPartialOrd() {
		return partialOrd;
	}

	@Override
	public InitFunc<S, P> getInitFunc() {
		return initFunc;
	}

	@Override
	public TransFunc<S, A, P> getTransFunc() {
		return transFunc;
	}
}
