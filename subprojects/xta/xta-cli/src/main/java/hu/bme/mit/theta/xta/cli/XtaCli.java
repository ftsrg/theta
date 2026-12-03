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
package hu.bme.mit.theta.xta.cli;

import hu.bme.mit.theta.common.instr.Instr;
import java.io.*;

import com.beust.jcommander.JCommander;
import com.beust.jcommander.Parameter;
import com.beust.jcommander.ParameterException;

import hu.bme.mit.theta.analysis.algorithm.ARG;
import hu.bme.mit.theta.analysis.algorithm.SafetyChecker;
import hu.bme.mit.theta.analysis.algorithm.SafetyResult;
import hu.bme.mit.theta.analysis.algorithm.SearchStrategy;
import hu.bme.mit.theta.analysis.algorithm.cegar.Abstractor;
import hu.bme.mit.theta.analysis.algorithm.cegar.AbstractorResult;
import hu.bme.mit.theta.analysis.algorithm.cegar.CegarStatistics;
import hu.bme.mit.theta.analysis.algorithm.lazy.LazyState;
import hu.bme.mit.theta.analysis.algorithm.runtimecheck.ArgCexCheckHandler;
import hu.bme.mit.theta.analysis.expr.ExprMeetStrategy;
import hu.bme.mit.theta.analysis.expr.refinement.PruneStrategy;
import hu.bme.mit.theta.analysis.unit.UnitPrec;
import hu.bme.mit.theta.analysis.utils.ArgVisualizer;
import hu.bme.mit.theta.analysis.utils.TraceVisualizer;
import hu.bme.mit.theta.common.CliUtils;
import hu.bme.mit.theta.common.exception.NotSolvableException;
import hu.bme.mit.theta.common.logging.ConsoleLogger;
import hu.bme.mit.theta.common.logging.Logger;
import hu.bme.mit.theta.common.logging.NullLogger;
import hu.bme.mit.theta.common.table.BasicTableWriter;
import hu.bme.mit.theta.common.table.TableWriter;
import hu.bme.mit.theta.common.visualization.Graph;
import hu.bme.mit.theta.common.visualization.writer.GraphvizWriter;
import hu.bme.mit.theta.common.OsHelper;
import hu.bme.mit.theta.solver.SolverFactory;
import hu.bme.mit.theta.solver.SolverManager;
import hu.bme.mit.theta.solver.smtlib.SmtLibSolverManager;
import hu.bme.mit.theta.solver.z3.Z3SolverFactory;
import hu.bme.mit.theta.xta.XtaSystem;
import hu.bme.mit.theta.xta.analysis.XtaAction;
import hu.bme.mit.theta.xta.analysis.combinedlazycegar.CombinedLazyCegarXtaCheckerConfig;
import hu.bme.mit.theta.xta.analysis.combinedlazycegar.CombinedLazyCegarXtaCheckerConfigFactory;
import hu.bme.mit.theta.xta.analysis.lazy.*;
import hu.bme.mit.theta.xta.dsl.XtaDslManager;
import hu.bme.mit.theta.xta.utils.CTLOperatorNotSupportedException;
import hu.bme.mit.theta.xta.utils.MixedDataTimeNotSupportedException;

public final class XtaCli {

	public enum Algorithm {
		LAZY, EXPERIMENTAL_COMBINED
	}

	private static final String JAR_NAME = "theta-xta.jar";
	private final String[] args;
	private final TableWriter writer;

	/// Main parameters

	@Parameter(names = {"--model", "-m"}, description = "Path of the input model", required = true)
	String model;

	@Parameter(names = {"--algorithm"}, description = "The algorithm to use")
	Algorithm algorithm = Algorithm.LAZY;

	/// Lazy algorithm parameters

	@Parameter(names = {"--discreteconcr", "-dc"}, description = "Concrete domain for discrete variables", required = false)
	DataStrategy2.ConcrDom concrDataDom = DataStrategy2.ConcrDom.EXPL;

	@Parameter(names = {"--discreteabstr", "-da"}, description = "Abstract domain for discrete variables", required = false)
	DataStrategy2.AbstrDom abstrDataDom = DataStrategy2.AbstrDom.EXPL;

	@Parameter(names = {"--discreteitp", "-di"}, description = "Interpolation strategy for discrete variables", required = false)
	DataStrategy2.ItpStrategy dataItpStrategy = DataStrategy2.ItpStrategy.BIN_BW;

	@Parameter(names = {"--meet", "-me"}, description = "Meet strategy for expressions", required = false)
	ExprMeetStrategy exprMeetStrategy = ExprMeetStrategy.BASIC;

	/// Combined algorithm parameters

	@Parameter(names = {"--combined-dataDomain"}, description = "Abstract domain for data")
	CombinedLazyCegarXtaCheckerConfigFactory.DataDomain dataDomain = CombinedLazyCegarXtaCheckerConfigFactory.DataDomain.EXPL;

	@Parameter(names = "--combined-predsplit", description = "Predicate splitting (for predicate abstraction)")
	CombinedLazyCegarXtaCheckerConfigFactory.PredSplit predSplit = CombinedLazyCegarXtaCheckerConfigFactory.PredSplit.WHOLE;

	@Parameter(names = "--combined-maxenum", description = "Maximal number of explicitly enumerated successors (0: unlimited)")
	Integer maxEnum = 10;

	@Parameter(names = {"--combined-dataRefinement"}, description = "Data refinement strategy")
	CombinedLazyCegarXtaCheckerConfigFactory.DataRefinement dataRefinement = CombinedLazyCegarXtaCheckerConfigFactory.DataRefinement.SEQ_ITP;

	@Parameter(names = {"--combined-pruneStrategy"}, description = "Strategy for pruning the ARG after refinement")
	PruneStrategy pruneStrategy = PruneStrategy.FULL;

	@Parameter(names = "--combined-noArgCexCheck")
	boolean noArgCexCheck = false;

	/// Common algorithm parameters

	@Parameter(names = {"--clock", "-c"}, description = "Refinement strategy for clock variables", required = false)
	ClockStrategy clockStrategy = ClockStrategy.BWITP;

	@Parameter(names = {"--search", "-s"}, description = "Search strategy", required = false)
	SearchStrategy searchStrategy = SearchStrategy.BFS;

	/// Common parameters

	@Parameter(names = {"--benchmark", "-b"}, description = "Benchmark mode (only print metrics)")
	Boolean benchmarkMode = false;

	@Parameter(names = {"--visualize", "-v"}, description = "Write proof or counterexample to file in dot format")
	String dotfile = null;

	@Parameter(names = {"--header", "-h"}, description = "Print only a header (for benchmarks)", help = true)
	boolean headerOnly = false;

	@Parameter(names = "--stacktrace", description = "Print full stack trace in case of exception")
	boolean stacktrace = false;

	@Parameter(names = "--loglevel", description = "Detailedness of logging")
	Logger.Level logLevel = Logger.Level.VERBOSE;

	@Parameter(names = "--version", description = "Display version", help = true)
	boolean versionInfo = false;

	// BenchExec's tools/theta.py appends "--property <file>" when the task has a property file.
	@Parameter(names = "--property", description = "Property file (accepted for BenchExec compatibility and ignored; the property is the model's prop block)")
	String propertyFile = null;

	/// Solver

	@Parameter(names = "--solver", description = "The SMT solver to use, in the format <solver_name>:<solver_version> (see theta-smtlib-cli.jar). \"Z3\" is the bundled legacy Z3 (4.5.0) used through its Java API; e.g. \"z3:4.15.0\" is an installed Z3 used through SMT-LIB.")
	String solver = "Z3";

	@Parameter(names = "--home", description = "The path of the solver registry")
	String home = SmtLibSolverManager.HOME.toAbsolutePath().toString();

	/// Instrumentation (see hu.bme.mit.theta.common.instr.Instr)

	@Parameter(names = "--instr", arity = 1, description = "Fine-grained instrumentation: phase times, solver calls, formula sizes")
	boolean instr = true;

	@Parameter(names = "--instr-interval", description = "Seconds between periodic instrumentation snapshots (0: only at the end)")
	double instrInterval = 10;

	@Parameter(names = "--instr-formula-size", arity = 1, description = "Measure the expression DAG size of solver queries")
	boolean instrFormulaSize = true;

	@Parameter(names = "--instr-smt-text", arity = 1, description = "Measure the SMT-LIB text length of solver queries (expensive)")
	boolean instrSmtText = false;

	@Parameter(names = "--instr-dump-slow-ms", description = "Write solver queries taking at least this many ms as SMT-LIB files (negative: off)")
	long instrDumpSlowMs = -1;

	@Parameter(names = "--instr-dump-dir", description = "Directory for dumped solver queries")
	String instrDumpDir = "instr-queries";

	@Parameter(names = "--instr-dump-max", description = "Maximal number of dumped solver queries")
	int instrDumpMax = 100;


	public XtaCli(final String[] args) {
		this.args = args;
		this.writer = new BasicTableWriter(System.out, ",", "\"", "\"");
	}

	public static void main(final String[] args) {
		final XtaCli mainApp = new XtaCli(args);
		mainApp.run();
	}

	private void run() {
		try {
			JCommander.newBuilder().addObject(this).programName(JAR_NAME).build().parse(args);
		} catch (final ParameterException ex) {
			System.out.println("Invalid parameters, details:");
			System.out.println(ex.getMessage());
			ex.usage();
			return;
		}

		if (headerOnly) {
			LazyXtaStatistics.writeHeader(writer);
			return;
		}

		if (versionInfo) {
			CliUtils.printVersion(System.out);
			return;
		}

		startInstr();
		try {
			final XtaSystem system;
			try (var ph = Instr.phase("parse")) {
				system = loadModel();
			}
			final SolverFactory solverFactory = resolveSolverFactory();
			switch (algorithm) {
				case LAZY -> runLazy(system, solverFactory);
				case EXPERIMENTAL_COMBINED -> runCombined(system, solverFactory);
			}
			try {
				SolverManager.closeAll(); // terminates the solver processes of the SMT-LIB backend
			} catch (final Exception ex) {
				System.err.println("Could not close the solvers: " + ex.getMessage());
			}
			Instr.finish();
		} catch (final Throwable ex) {
			printError(ex);
			Instr.finish("error");
			System.exit(1);
		}
	}

	private void startInstr() {
		if (!instr) {
			return;
		}
		final Instr.Config cfg = new Instr.Config();
		cfg.intervalSec = instrInterval;
		cfg.formulaSize = instrFormulaSize;
		cfg.smtText = instrSmtText;
		cfg.dumpSlowMs = instrDumpSlowMs;
		cfg.dumpDir = instrDumpDir;
		cfg.dumpMax = instrDumpMax;
		Instr.start(cfg);
	}

	private SolverFactory resolveSolverFactory() throws Exception {
		if (solver.equals("Z3")) {
			// The default is used exactly as before the --solver option: no solver manager, which would keep every
			// solver instance alive until the end of the run.
			return Z3SolverFactory.getInstance();
		}
		if (OsHelper.getOs().equals(OsHelper.OperatingSystem.LINUX)) {
			SolverManager.registerSolverManager(SmtLibSolverManager.create(java.nio.file.Path.of(home), NullLogger.getInstance()));
		}
		return SolverManager.resolveSolverFactory(solver);
	}

	private void runLazy(final XtaSystem system, final SolverFactory solverFactory) {
		final LazyXtaAbstractorConfig<?, ?, ?> abstractor;
		try (var ph = Instr.phase("build")) {
			abstractor = LazyXtaAbstractorConfigFactory.create(
				system, new DataStrategy2(concrDataDom, abstrDataDom, dataItpStrategy),
				clockStrategy, searchStrategy, exprMeetStrategy, solverFactory
			);
		}
		final long startNs = System.nanoTime();
		final AbstractorResult result;
		try (var ph = Instr.phase("check")) {
			result = abstractor.check();
		}
		final long algorithmTimeMs = (System.nanoTime() - startNs) / 1_000_000;
		resultPrinter(result.isSafe(), result.isUnsafe(), system);
		printLazyMetrics(result, abstractor, algorithmTimeMs);
	}

	// Same output format as printCombinedMetrics. The lazy algorithm builds a single ARG without
	// CEGAR iterations, so there is no iteration count and no abstractor/refiner split.
	private void printLazyMetrics(final AbstractorResult result, final LazyXtaAbstractorConfig<?, ?, ?> abstractor,
								  final long algorithmTimeMs) {
		System.out.println("Algorithm time ms: " + algorithmTimeMs);
		System.out.println("ARG size: " + abstractor.getArg().size());
		if (result.isUnsafe()) {
			// The lazy abstractor stops at the first target node.
			abstractor.getArg().getCexs().findFirst()
				.ifPresent(cex -> System.out.println("Error trace length: " + cex.length()));
		}
	}

	private void runCombined(final XtaSystem system, final SolverFactory solverFactory) {
		// set up Arg-Cex check
		if (noArgCexCheck) {
			ArgCexCheckHandler.instance.setArgCexCheck(false, false);
		} else {
			if (dataRefinement.equals(CombinedLazyCegarXtaCheckerConfigFactory.DataRefinement.MULTI_SEQ)) {
				ArgCexCheckHandler.instance.setArgCexCheck(true, true);
			} else {
				ArgCexCheckHandler.instance.setArgCexCheck(true, false);
			}
		}

		final CombinedLazyCegarXtaCheckerConfig<?, ?, ?, ?, ?, ?> config;
		try (var ph = Instr.phase("build")) {
			config = CombinedLazyCegarXtaCheckerConfigFactory
				.create(system, NullLogger.getInstance(), solverFactory)
				.dataDomain(dataDomain)
				.maxEnum(maxEnum)
				.predSplit(predSplit)
				.dataRefinement(dataRefinement)
				.clockStrategy(clockStrategy)
				.searchStragegy(searchStrategy)
				.pruneStrategy(pruneStrategy)
				.build();
		}
		try {
			final SafetyResult<?, ?> result;
			try (var ph = Instr.phase("check")) {
				result = config.check();
			}
			resultPrinter(result.isSafe(), result.isUnsafe(), system);
			printCombinedMetrics(result);
		} catch (NotSolvableException ex) {
			ex.printStackTrace();
			Instr.finish("error");
			System.exit(9);
		}
	}

	/**
	 * Prints metrics of the combined algorithm as "Identifier: value" lines.
	 * BenchExec's tools/theta.py extracts a column from the last line starting with the
	 * column identifier, taking the text after the first ':' (up to a '(' if present),
	 * so identifiers must not contain ':' and values must not contain '('.
	 */
	private void printCombinedMetrics(final SafetyResult<?, ?> result) {
		result.getStats().ifPresent(stats -> {
			if (stats instanceof CegarStatistics cegarStats) {
				System.out.println("Iterations: " + cegarStats.getIterations());
				System.out.println("Algorithm time ms: " + cegarStats.getAlgorithmTimeMs());
				System.out.println("Abstractor time ms: " + cegarStats.getAbstractorTimeMs());
				System.out.println("Refiner time ms: " + cegarStats.getRefinerTimeMs());
			}
		});
		// Final ARG, i.e., the one built in the last CEGAR iteration.
		System.out.println("ARG size: " + result.getArg().size());
		if (result.isUnsafe()) {
			System.out.println("Error trace length: " + result.asUnsafe().getTrace().length());
		}
	}

	private void resultPrinter(final boolean isSafe, final boolean isUnsafe, final XtaSystem system) {
		if (isSafe) {
			switch (system.getPropertyKind()) {
				case AG -> System.out.println("(SafetyResult Safe)");
				case EF -> System.out.println("(SafetyResult Unsafe)");
				default -> throw new UnsupportedOperationException();
			}
		} else if (isUnsafe) {
			switch (system.getPropertyKind()) {
				case AG -> System.out.println("(SafetyResult Unsafe)");
				case EF -> System.out.println("(SafetyResult Safe)");
				default -> throw new UnsupportedOperationException();
			}
		} else {
			throw new UnsupportedOperationException();
		}
	}

	private SafetyResult<?, ?> check(SafetyChecker<?, ?, UnitPrec> checker) throws Exception {
		try {
			return checker.check(UnitPrec.getInstance());
		} catch (final Exception ex) {
			String message = ex.getMessage() == null ? "(no message)" : ex.getMessage();
			throw new Exception("Error while running algorithm: " + ex.getClass().getSimpleName() + " " + message, ex);
		}
	}

	private XtaSystem loadModel() throws Exception {
		try {
			try (InputStream inputStream = new FileInputStream(model)) {
				return XtaDslManager.createSystem(inputStream);
			}
		} catch (CTLOperatorNotSupportedException ex) {
			ex.printStackTrace();
			System.exit(11);
		} catch (MixedDataTimeNotSupportedException ex) {
			ex.printStackTrace();
			System.exit(12);
		} catch (Exception ex) {
			ex.printStackTrace();
			System.exit(10);
		}
		throw new AssertionError();
	}

	private void printResult(final SafetyResult<?, ?> result) {
		final LazyXtaStatistics stats = (LazyXtaStatistics) result.getStats().get();
		if (benchmarkMode) {
			stats.writeData(writer);
		} else {
			System.out.println(stats.toString());
		}
	}

	private void printError(final Throwable ex) {
		final String message = ex.getMessage() == null ? "" : ": " + ex.getMessage();
		if (benchmarkMode) {
			writer.cell("[EX] " + ex.getClass().getSimpleName() + message);
		} else {
			System.out.println(ex.getClass().getSimpleName() + " occurred, message: " + message);
			if (stacktrace) {
				final StringWriter errors = new StringWriter();
				ex.printStackTrace(new PrintWriter(errors));
				System.out.println("Trace:");
				System.out.println(errors);
			}
			else {
				System.out.println("Use --stacktrace for stack trace");
			}
		}
	}

	private void writeVisualStatus(final SafetyResult<?, ?> status, final String filename)
			throws FileNotFoundException {
		final Graph graph = status.isSafe() ? ArgVisualizer.getDefault().visualize(status.asSafe().getArg())
				: TraceVisualizer.getDefault().visualize(status.asUnsafe().getTrace());
		GraphvizWriter.getInstance().writeFile(graph, filename);
	}

}
