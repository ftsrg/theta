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
package hu.bme.mit.theta.analysis.algorithm.cegar;

import com.google.common.base.Stopwatch;
import hu.bme.mit.theta.analysis.Action;
import hu.bme.mit.theta.analysis.Prec;
import hu.bme.mit.theta.analysis.State;
import hu.bme.mit.theta.analysis.algorithm.ARG;
import hu.bme.mit.theta.analysis.algorithm.SafetyChecker;
import hu.bme.mit.theta.analysis.algorithm.SafetyResult;
import hu.bme.mit.theta.analysis.algorithm.runtimecheck.ArgCexCheckHandler;
import hu.bme.mit.theta.common.Utils;
import hu.bme.mit.theta.common.instr.Instr;

import hu.bme.mit.theta.common.logging.Logger;
import hu.bme.mit.theta.common.logging.Logger.Level;
import hu.bme.mit.theta.common.logging.NullLogger;

import java.util.LinkedHashMap;
import java.util.Map;
import java.util.concurrent.TimeUnit;


import static com.google.common.base.Preconditions.checkNotNull;

/**
 * Counterexample-Guided Abstraction Refinement (CEGAR) loop implementation,
 * that uses an Abstractor to explore the abstract state space and a Refiner to
 * check counterexamples and refine them if needed. It also provides certain
 * statistics about its execution.
 */
public final class CegarChecker<S extends State, A extends Action, P extends Prec> implements SafetyChecker<S, A, P> {

	private final Abstractor<S, A, P> abstractor;
	private final Refiner<S, A, P> refiner;
	private final Logger logger;

	private CegarChecker(final Abstractor<S, A, P> abstractor, final Refiner<S, A, P> refiner, final Logger logger) {
		this.abstractor = checkNotNull(abstractor);
		this.refiner = checkNotNull(refiner);
		this.logger = checkNotNull(logger);
	}

	public static <S extends State, A extends Action, P extends Prec> CegarChecker<S, A, P> create(
			final Abstractor<S, A, P> abstractor, final Refiner<S, A, P> refiner) {
		return new CegarChecker<>(abstractor, refiner, NullLogger.getInstance());
	}

	public static <S extends State, A extends Action, P extends Prec> CegarChecker<S, A, P> create(
			final Abstractor<S, A, P> abstractor, final Refiner<S, A, P> refiner, final Logger logger) {
		return new CegarChecker<>(abstractor, refiner, logger);
	}

	@Override
	public SafetyResult<S, A> check(final P initPrec) {
		logger.write(Level.INFO, "Configuration: %s%n", this);
		final Stopwatch stopwatch = Stopwatch.createStarted();
		long abstractorTime = 0;
		long refinerTime = 0;
		RefinerResult<S, A, P> refinerResult = null;
		AbstractorResult abstractorResult = null;
		final ARG<S, A> arg = abstractor.createArg();
		P prec = initPrec;
		int iteration = 0;
		do {
			++iteration;
			Instr.set("cegar.iteration", iteration);
			final long iterAbstractorStartNs = System.nanoTime();
			long iterRefinerNs = 0;

			logger.write(Level.MAINSTEP, "Iteration %d%n", iteration);
			logger.write(Level.MAINSTEP, "| Checking abstraction...%n");
			final long abstractorStartTime = stopwatch.elapsed(TimeUnit.MILLISECONDS);
			try (var ph = Instr.phase("abstractor")) {
				abstractorResult = abstractor.check(arg, prec);
			}
			abstractorTime += stopwatch.elapsed(TimeUnit.MILLISECONDS) - abstractorStartTime;
			final long iterAbstractorNs = System.nanoTime() - iterAbstractorStartNs;
			final long iterArgSize = Instr.enabled() ? arg.size() : -1;

			logger.write(Level.MAINSTEP, "| Checking abstraction done, result: %s%n", abstractorResult);

			if (abstractorResult.isUnsafe()) {
				try (var ph = Instr.phase("argCexCheck")) {
					ArgCexCheckHandler.instance.checkAndStop(arg, prec);
				}

				P lastPrec = prec;
				logger.write(Level.MAINSTEP, "| Refining abstraction...%n");
				final long refinerStartTime = stopwatch.elapsed(TimeUnit.MILLISECONDS);
				final long iterRefinerStartNs = System.nanoTime();
				try (var ph = Instr.phase("refiner")) {
					refinerResult = refiner.refine(arg, prec);
				}
				iterRefinerNs = System.nanoTime() - iterRefinerStartNs;
				refinerTime += stopwatch.elapsed(TimeUnit.MILLISECONDS) - refinerStartTime;

				logger.write(Level.MAINSTEP, "Refining abstraction done, result: %s%n", refinerResult);

				if (refinerResult.isSpurious()) {
					prec = refinerResult.asSpurious().getRefinedPrec();
				}

				if (lastPrec.equals(prec)) {
					logger.write(Level.MAINSTEP, "! Precision did NOT change in this iteration" + System.lineSeparator());
				} else {
					logger.write(Level.MAINSTEP, "! Precision DID change in this iteration" + System.lineSeparator());
				}

			}

			if (Instr.enabled()) {
				final Map<String, Object> iter = new LinkedHashMap<>();
				iter.put("iter", iteration);
				iter.put("abstractor_ms", Instr.msNum(iterAbstractorNs));
				iter.put("abstractor_result", abstractorResult.isSafe() ? "safe" : "unsafe");
				iter.put("arg_size", iterArgSize);
				iter.put("refiner_ms", abstractorResult.isUnsafe() ? Instr.msNum(iterRefinerNs) : null);
				iter.put("refiner_result", abstractorResult.isSafe() ? null
					: (refinerResult.isUnsafe() ? "unsafe" : "spurious"));
				iter.put("arg_size_after_prune", abstractorResult.isUnsafe() && refinerResult.isSpurious() ? arg.size() : null);
				iter.put("prec", Instr.precSize(prec));
				Instr.iteration(iter);
			}
		} while (!abstractorResult.isSafe() && !refinerResult.isUnsafe());


		stopwatch.stop();
		SafetyResult<S, A> cegarResult = null;
		final CegarStatistics stats = new CegarStatistics(stopwatch.elapsed(TimeUnit.MILLISECONDS), abstractorTime,
				refinerTime, iteration);

		assert abstractorResult.isSafe() || (refinerResult != null && refinerResult.isUnsafe());

		if (abstractorResult.isSafe()) {
			cegarResult = SafetyResult.safe(arg, stats);
		} else if (refinerResult.isUnsafe()) {
			cegarResult = SafetyResult.unsafe(refinerResult.asUnsafe().getCex(), arg, stats);
		}

		assert cegarResult != null;
		logger.write(Level.RESULT, "%s%n", cegarResult);
		logger.write(Level.INFO, "%s%n", stats);
		return cegarResult;
	}

	@Override
	public String toString() {
		return Utils.lispStringBuilder(getClass().getSimpleName()).add(abstractor).add(refiner).toString();
	}
}
