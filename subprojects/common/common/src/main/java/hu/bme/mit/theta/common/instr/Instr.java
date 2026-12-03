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
package hu.bme.mit.theta.common.instr;

import java.io.IOException;
import java.io.PrintStream;
import java.lang.management.GarbageCollectorMXBean;
import java.lang.management.ManagementFactory;
import java.lang.management.MemoryUsage;
import java.lang.management.ThreadMXBean;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.concurrent.ConcurrentHashMap;
import java.util.concurrent.Executors;
import java.util.concurrent.ScheduledExecutorService;
import java.util.concurrent.TimeUnit;
import java.util.function.Supplier;

/**
 * Hierarchical, low-overhead instrumentation for benchmarking.
 *
 * <p>Usage: {@code try (var p = Instr.phase("expand")) { ... }}. Phases nest: a phase entered while another one is
 * open becomes its child, so every phase is identified by its path from the root (e.g.
 * {@code check/abstractor/expand/data.post/z3.check}). For each path the number of entries and the inclusive wall
 * time are recorded. Solver calls are recorded as leaf phases named {@code z3.*}, so the time spent waiting for the
 * solver can be attributed to the algorithm phase that issued the query.
 *
 * <p>Only the thread that called {@link #start} is measured (the analysis is single-threaded); calls from other
 * threads, and all calls before {@link #start}, are no-ops. Direct recursion of a phase (e.g. recursive
 * {@code block} calls in interpolation strategies) is collapsed into the outermost entry: the entry counter is
 * incremented but no nested path is created, so time is never double-counted.
 *
 * <p>Snapshots of the cumulative counters are written to stdout periodically by a daemon thread and once more at the
 * end of the run (normal end, {@code System.exit}, or SIGTERM through a shutdown hook). Each snapshot consists of one
 * {@code @@INSTR {json}} line followed by flat {@code Instr ...: value} lines that BenchExec's {@code theta.py} can
 * extract as columns (it takes the last matching line). Because snapshots are cumulative, the last one in the log
 * describes a run even when it was killed by a time or memory limit. Snapshots taken while the analysis is running
 * read the counters without synchronization; values can be off by at most the phase that is in progress.
 */
public final class Instr {

	private Instr() {
	}

	// ------------------------------------------------------------------------------------------------------------
	// Configuration

	public static final class Config {
		/** Seconds between periodic snapshots; 0 or less disables periodic snapshots. */
		public double intervalSec = 10;
		/** Compute the expression DAG size of every assertion (cheap, on by default). */
		public boolean formulaSize = true;
		/** Compute the SMT-LIB text length of every query (expensive, off by default). */
		public boolean smtText = false;
		/** Write queries that take at least this many ms to {@link #dumpDir} as SMT-LIB; negative disables. */
		public long dumpSlowMs = -1;
		public String dumpDir = "instr-queries";
		public int dumpMax = 100;
		public PrintStream out = System.out;
	}

	private static volatile Thread owner = null;
	private static Config config = new Config();
	private static long startNs;

	private static final Phase ROOT = new Phase("", null);
	private static final Phase NOOP = new Phase("<noop>", null);
	private static Phase current = ROOT;
	private static final int MAX_DEPTH = 40;

	private static final Map<String, long[]> counters = new ConcurrentHashMap<>();

	// Global solver accumulators (also kept per phase in the tree)
	private static long checkCount, checkNs, checkSat, checkUnsat, checkUnknown;
	private static long asrtSum, asrtMax, nodesSum, nodesMax, textSum, textMax, textCount;
	private static final int HIST = 48;
	private static final long[] checkUsHist = new long[HIST];
	private static final long[] checkNodesHist = new long[HIST];

	private static ScheduledExecutorService scheduler;
	private static long seq = 0;
	private static volatile boolean finalDumped = false;
	private static volatile boolean finished = false;
	private static int dumpedQueries = 0;
	private static long querySeq = 0;

	/**
	 * Enables instrumentation for the calling thread and starts periodic snapshots.
	 */
	public static synchronized void start(final Config cfg) {
		if (owner != null) {
			return;
		}
		config = cfg;
		startNs = System.nanoTime();
		owner = Thread.currentThread();
		if (cfg.intervalSec > 0) {
			scheduler = Executors.newSingleThreadScheduledExecutor(r -> {
				final Thread t = new Thread(r, "theta-instr");
				t.setDaemon(true);
				return t;
			});
			final long periodMs = Math.max(100, (long) (cfg.intervalSec * 1000));
			scheduler.scheduleAtFixedRate(() -> dump("periodic"), periodMs, periodMs, TimeUnit.MILLISECONDS);
		}
		Runtime.getRuntime().addShutdownHook(new Thread(() -> {
			if (!finalDumped) {
				dump(finished ? "final" : "terminated");
			}
		}, "theta-instr-shutdown"));
	}

	/**
	 * Marks the end of the analysis and prints the final snapshot.
	 */
	public static void finish() {
		finish("final");
	}

	/**
	 * Marks the end of the analysis and prints the final snapshot with the given reason (e.g. "error").
	 */
	public static void finish(final String reason) {
		if (owner == null) {
			return;
		}
		finished = true;
		if (scheduler != null) {
			scheduler.shutdownNow();
		}
		dump(reason);
	}

	public static boolean enabled() {
		return owner == Thread.currentThread();
	}

	public static boolean formulaSizeEnabled() {
		return config.formulaSize && enabled();
	}

	public static boolean smtTextEnabled() {
		return config.smtText && enabled();
	}

	// ------------------------------------------------------------------------------------------------------------
	// Phases

	public static class Phase implements AutoCloseable {
		final String name;
		final Phase parent;
		final int depth;
		final Map<String, Phase> children = new ConcurrentHashMap<>(4);
		// one-entry cache of the last child entered (phase names are literals, so identity usually matches)
		String lastChildName;
		Phase lastChild;
		long count;
		long totalNs;
		long maxNs;
		long lastNs;
		long openSinceNs;
		boolean open;
		// solver queries (only for z3.check phases)
		long sat, unsat, unknown, asrtSum, asrtMax, nodesSum, nodesMax, textSum, textMax;

		Phase(final String name, final Phase parent) {
			this.name = name;
			this.parent = parent;
			this.depth = parent == null ? 0 : parent.depth + 1;
		}

		/** Wall time of the last completed entry in nanoseconds. */
		public long lastNs() {
			return lastNs;
		}

		String path() {
			if (parent == null || parent == ROOT) {
				return name;
			}
			return parent.path() + "/" + name;
		}

		@Override
		public void close() {
			exit(this);
		}
	}

	/**
	 * Enters a phase; close the returned object to leave it (use try-with-resources).
	 */
	public static Phase phase(final String name) {
		if (owner != Thread.currentThread()) {
			return NOOP;
		}
		final Phase cur = current;
		if (cur.name.equals(name) || cur.depth >= MAX_DEPTH) {
			// direct recursion: count the entry, but keep measuring the outermost one
			cur.count++;
			return NOOP;
		}
		Phase child;
		if (cur.lastChildName == name) {
			child = cur.lastChild;
		} else {
			child = cur.children.get(name);
			if (child == null) {
				child = new Phase(name, cur);
				cur.children.put(name, child);
			}
			cur.lastChildName = name;
			cur.lastChild = child;
		}
		child.count++;
		child.open = true;
		child.openSinceNs = System.nanoTime();
		current = child;
		return child;
	}

	private static void exit(final Phase phase) {
		if (phase == NOOP || owner != Thread.currentThread() || !phase.open) {
			return;
		}
		final long now = System.nanoTime();
		// Close phases that were left open by a missing close() (should not happen with try-with-resources).
		Phase p = current;
		while (p != phase && p != ROOT && p != null) {
			closeAt(p, now);
			p = p.parent;
		}
		closeAt(phase, now);
		current = phase.parent == null ? ROOT : phase.parent;
	}

	private static void closeAt(final Phase p, final long now) {
		final long dt = now - p.openSinceNs;
		p.lastNs = dt;
		p.open = false;
		p.totalNs += dt;
		if (dt > p.maxNs) {
			p.maxNs = dt;
		}
	}

	// ------------------------------------------------------------------------------------------------------------
	// Counters and gauges

	private static long[] cell(final String key) {
		final long[] c = counters.get(key);
		return c != null ? c : counters.computeIfAbsent(key, k -> new long[1]);
	}

	public static void inc(final String key) {
		if (owner == Thread.currentThread()) {
			cell(key)[0]++;
		}
	}

	public static void add(final String key, final long value) {
		if (owner == Thread.currentThread()) {
			cell(key)[0] += value;
		}
	}

	public static void set(final String key, final long value) {
		if (owner == Thread.currentThread()) {
			cell(key)[0] = value;
		}
	}

	public static void max(final String key, final long value) {
		if (owner == Thread.currentThread()) {
			final long[] c = cell(key);
			if (value > c[0]) {
				c[0] = value;
			}
		}
	}

	// ------------------------------------------------------------------------------------------------------------
	// Solver queries

	public enum CheckResult {SAT, UNSAT, UNKNOWN}

	/**
	 * Records the outcome and complexity of a solver check. {@code phase} is the (already closed) {@code z3.check}
	 * phase; {@code text} is the SMT-LIB text length or a negative value if it was not measured.
	 */
	public static void recordCheck(final Phase phase, final CheckResult result, final long assertions,
								   final long nodes, final long text) {
		if (owner != Thread.currentThread()) {
			return;
		}
		final long ns = phase == NOOP ? 0 : phase.lastNs;
		checkCount++;
		checkNs += ns;
		switch (result) {
			case SAT -> checkSat++;
			case UNSAT -> checkUnsat++;
			default -> checkUnknown++;
		}
		asrtSum += assertions;
		asrtMax = Math.max(asrtMax, assertions);
		nodesSum += nodes;
		nodesMax = Math.max(nodesMax, nodes);
		if (text >= 0) {
			textCount++;
			textSum += text;
			textMax = Math.max(textMax, text);
		}
		checkUsHist[bucket(ns / 1000)]++;
		checkNodesHist[bucket(nodes)]++;
		if (phase != NOOP) {
			switch (result) {
				case SAT -> phase.sat++;
				case UNSAT -> phase.unsat++;
				default -> phase.unknown++;
			}
			phase.asrtSum += assertions;
			phase.asrtMax = Math.max(phase.asrtMax, assertions);
			phase.nodesSum += nodes;
			phase.nodesMax = Math.max(phase.nodesMax, nodes);
			if (text >= 0) {
				phase.textSum += text;
				phase.textMax = Math.max(phase.textMax, text);
			}
		}
	}

	/** Bucket i holds values in [2^(i-1), 2^i); bucket 0 holds 0. */
	private static int bucket(final long v) {
		if (v <= 0) {
			return 0;
		}
		return Math.min(HIST - 1, 64 - Long.numberOfLeadingZeros(v));
	}

	public static boolean shouldDumpQuery(final long ns) {
		return config.dumpSlowMs >= 0 && enabled() && dumpedQueries < config.dumpMax
			&& ns >= config.dumpSlowMs * 1_000_000L;
	}

	/**
	 * Writes a solver query to the dump directory (see {@link Config#dumpSlowMs}).
	 */
	public static void dumpQuery(final Supplier<String> smtLib, final String result, final long ns) {
		if (!shouldDumpQuery(ns)) {
			return;
		}
		try (var p = phase("instr.dump")) {
			dumpedQueries++;
			final Path dir = Path.of(config.dumpDir);
			Files.createDirectories(dir);
			final String file = String.format("q%06d_%dms_%s.smt2", querySeq++, ns / 1_000_000, result);
			final String header = "; phase: " + current.parent.path() + "\n; time ms: " + ns / 1_000_000
				+ "\n; result: " + result + "\n";
			Files.writeString(dir.resolve(file), header + smtLib.get() + "\n(check-sat)\n", StandardCharsets.UTF_8);
		} catch (IOException | RuntimeException ex) {
			config.out.println("Instr: could not dump query: " + ex);
		}
	}

	// ------------------------------------------------------------------------------------------------------------
	// Output

	/**
	 * Prints a {@code @@INSTR-ITER} line describing a finished CEGAR iteration. Values must be numbers, strings or
	 * null.
	 */
	public static void iteration(final Map<String, Object> values) {
		if (owner != Thread.currentThread()) {
			return;
		}
		final Map<String, Object> all = new LinkedHashMap<>();
		all.put("t_ms", msNum(System.nanoTime() - startNs));
		all.putAll(values);
		all.put("z3_checks", checkCount);
		all.put("z3_check_ms", msNum(checkNs));
		final StringBuilder sb = new StringBuilder("@@INSTR-ITER ");
		json(sb, all);
		config.out.println(sb);
		config.out.flush();
	}

	private static final String[] FLAT_PHASES = {
		"parse", "build", "check", "abstractor", "refiner",
		"init", "close", "mightCover", "cover", "expand", "enabledActions", "post", "data.post", "clock.post",
		"siblingCheck", "inconsistent", "disable", "block", "interpolate", "argCexCheck",
		"cexSelect", "traceCheck", "traceCheck.zone", "traceCheck.data", "precRefine", "prune",
	};

	public static synchronized void dump(final String reason) {
		if (owner == null || finalDumped) {
			return;
		}
		if (!reason.equals("periodic")) {
			finalDumped = true;
		}
		try {
			final long now = System.nanoTime();
			final StringBuilder sb = new StringBuilder(16384);
			sb.append("@@INSTR {\"v\":1,\"seq\":").append(seq++)
				.append(",\"reason\":\"").append(reason).append('"')
				.append(",\"t_ms\":").append(ms(now - startNs));
			appendJvm(sb);

			// phase tree, flattened
			final List<Phase> all = new ArrayList<>();
			collect(ROOT, all);
			sb.append(",\"phases\":[");
			boolean first = true;
			for (final Phase p : all) {
				if (!first) {
					sb.append(',');
				}
				first = false;
				final long ns = inclusiveNs(p, now);
				sb.append("{\"p\":");
				str(sb, p.path());
				sb.append(",\"n\":").append(p.count)
					.append(",\"ms\":").append(ms(ns))
					.append(",\"max_ms\":").append(ms(Math.max(p.maxNs, p.open ? now - p.openSinceNs : 0)));
				if (p.open) {
					sb.append(",\"open\":1");
				}
				if (p.sat + p.unsat + p.unknown > 0) {
					sb.append(",\"sat\":").append(p.sat).append(",\"unsat\":").append(p.unsat)
						.append(",\"unknown\":").append(p.unknown)
						.append(",\"asrt_sum\":").append(p.asrtSum).append(",\"asrt_max\":").append(p.asrtMax)
						.append(",\"nodes_sum\":").append(p.nodesSum).append(",\"nodes_max\":").append(p.nodesMax);
					if (config.smtText) {
						sb.append(",\"text_sum\":").append(p.textSum).append(",\"text_max\":").append(p.textMax);
					}
				}
				sb.append('}');
			}
			sb.append(']');

			sb.append(",\"counters\":{");
			first = true;
			for (final Map.Entry<String, long[]> e : new java.util.TreeMap<>(counters).entrySet()) {
				if (!first) {
					sb.append(',');
				}
				first = false;
				str(sb, e.getKey());
				sb.append(':').append(e.getValue()[0]);
			}
			sb.append('}');

			sb.append(",\"z3\":{\"checks\":").append(checkCount)
				.append(",\"check_ms\":").append(ms(checkNs))
				.append(",\"sat\":").append(checkSat).append(",\"unsat\":").append(checkUnsat)
				.append(",\"unknown\":").append(checkUnknown)
				.append(",\"asrt_sum\":").append(asrtSum).append(",\"asrt_max\":").append(asrtMax)
				.append(",\"nodes_sum\":").append(nodesSum).append(",\"nodes_max\":").append(nodesMax)
				.append(",\"text_n\":").append(textCount)
				.append(",\"text_sum\":").append(textSum).append(",\"text_max\":").append(textMax)
				.append(",\"check_us_log2\":");
			arr(sb, checkUsHist);
			sb.append(",\"check_nodes_log2\":");
			arr(sb, checkNodesHist);
			sb.append('}');

			final Phase cur = current;
			sb.append(",\"current\":");
			str(sb, cur == null ? "" : cur.path());
			sb.append("}\n");

			appendFlat(sb, reason, now, all);
			config.out.print(sb);
			config.out.flush();
		} catch (RuntimeException | OutOfMemoryError ex) {
			// never let instrumentation break the analysis
			try {
				config.out.println("Instr: snapshot failed: " + ex);
			} catch (Throwable ignored) {
			}
		}
	}

	private static void appendFlat(final StringBuilder sb, final String reason, final long now, final List<Phase> all) {
		sb.append("Instr reason: ").append(reason).append('\n');
		sb.append("Instr wall ms: ").append(ms(now - startNs)).append('\n');
		sb.append("Instr z3 check count: ").append(checkCount).append('\n');
		sb.append("Instr z3 check ms: ").append(ms(checkNs)).append('\n');
		sb.append("Instr z3 total ms: ").append(ms(solverNs(all, now))).append('\n');
		final Map<String, long[]> byName = byName(all, now);
		sb.append("Instr z3 itp ms: ").append(ms(byName.getOrDefault("z3.itp", new long[2])[1])).append('\n');
		sb.append("Instr formula nodes max: ").append(nodesMax).append('\n');
		sb.append("Instr formula nodes avg: ").append(checkCount == 0 ? 0 : nodesSum / checkCount).append('\n');
		sb.append("Instr formula assertions max: ").append(asrtMax).append('\n');
		if (config.smtText) {
			sb.append("Instr formula text max: ").append(textMax).append('\n');
			sb.append("Instr formula text avg: ").append(textCount == 0 ? 0 : textSum / textCount).append('\n');
		}
		for (final String name : FLAT_PHASES) {
			final long[] v = byName.get(name);
			if (v != null) {
				sb.append("Instr ").append(name).append(" ms: ").append(ms(v[1])).append('\n');
			}
		}
		final long[] iter = counters.get("cegar.iteration");
		if (iter != null) {
			sb.append("Instr cegar iteration: ").append(iter[0]).append('\n');
		}
		final long[] created = counters.get("arg.nodes.created");
		if (created != null) {
			sb.append("Instr arg nodes created: ").append(created[0]).append('\n');
		}
	}

	/** Sum of the outermost z3.* phases (solver calls never nest, except instr.* helpers inside them). */
	private static long solverNs(final List<Phase> all, final long now) {
		long sum = 0;
		for (final Phase p : all) {
			if (p.name.startsWith("z3.") && (p.parent == null || !p.parent.name.startsWith("z3."))) {
				sum += inclusiveNs(p, now);
			}
		}
		return sum;
	}

	/** name -> {count, ns}, summed over all paths, skipping paths nested in a phase of the same name. */
	private static Map<String, long[]> byName(final List<Phase> all, final long now) {
		final Map<String, long[]> res = new HashMap<>();
		for (final Phase p : all) {
			boolean nested = false;
			for (Phase a = p.parent; a != null; a = a.parent) {
				if (a.name.equals(p.name)) {
					nested = true;
					break;
				}
			}
			if (nested) {
				continue;
			}
			final long[] v = res.computeIfAbsent(p.name, k -> new long[2]);
			v[0] += p.count;
			v[1] += inclusiveNs(p, now);
		}
		return res;
	}

	private static long inclusiveNs(final Phase p, final long now) {
		return p.totalNs + (p.open ? Math.max(0, now - p.openSinceNs) : 0);
	}

	private static void collect(final Phase p, final List<Phase> out) {
		for (final Phase c : p.children.values()) {
			out.add(c);
			collect(c, out);
		}
	}

	private static void appendJvm(final StringBuilder sb) {
		try {
			final java.lang.management.OperatingSystemMXBean os = ManagementFactory.getOperatingSystemMXBean();
			if (os instanceof com.sun.management.OperatingSystemMXBean sunOs) {
				sb.append(",\"proc_cpu_ms\":").append(sunOs.getProcessCpuTime() / 1_000_000);
			}
			final ThreadMXBean threads = ManagementFactory.getThreadMXBean();
			final Thread o = owner;
			if (o != null && threads.isThreadCpuTimeSupported()) {
				sb.append(",\"main_cpu_ms\":").append(threads.getThreadCpuTime(o.getId()) / 1_000_000);
			}
			long gcMs = 0;
			long gcCount = 0;
			for (final GarbageCollectorMXBean gc : ManagementFactory.getGarbageCollectorMXBeans()) {
				gcMs += Math.max(0, gc.getCollectionTime());
				gcCount += Math.max(0, gc.getCollectionCount());
			}
			sb.append(",\"gc_ms\":").append(gcMs).append(",\"gc_n\":").append(gcCount);
			final MemoryUsage heap = ManagementFactory.getMemoryMXBean().getHeapMemoryUsage();
			sb.append(",\"heap_used_mb\":").append(heap.getUsed() >> 20)
				.append(",\"heap_committed_mb\":").append(heap.getCommitted() >> 20);
		} catch (RuntimeException ignored) {
		}
	}

	/**
	 * Size of a precision: number of predicates ({@code getPreds()}) plus number of explicitly tracked variables of
	 * {@code ExplPrec}s, summed over product components ({@code getPrec1/2}, {@code getPrec}). Uses reflection
	 * because this module does not know the precision classes; returns -1 if nothing could be counted.
	 */
	public static long precSize(final Object prec) {
		try {
			final long n = precSizeRec(prec, 0);
			return n;
		} catch (ReflectiveOperationException | RuntimeException ex) {
			return -1;
		}
	}

	private static long precSizeRec(final Object prec, final int depth) throws ReflectiveOperationException {
		if (prec == null || depth > 5) {
			return -1;
		}
		final Class<?> c = prec.getClass();
		long sum = -1;
		for (final String getter : new String[]{"getPrec1", "getPrec2", "getPrec"}) {
			final java.lang.reflect.Method m = findGetter(c, getter);
			if (m != null) {
				final long sub = precSizeRec(m.invoke(prec), depth + 1);
				if (sub >= 0) {
					sum = Math.max(sum, 0) + sub;
				}
			}
		}
		final java.lang.reflect.Method preds = findGetter(c, "getPreds");
		if (preds != null && preds.invoke(prec) instanceof java.util.Collection<?> col) {
			sum = Math.max(sum, 0) + col.size();
		}
		if (c.getSimpleName().equals("ExplPrec")) {
			final java.lang.reflect.Method vars = findGetter(c, "getVars");
			if (vars != null && vars.invoke(prec) instanceof java.util.Collection<?> col) {
				sum = Math.max(sum, 0) + col.size();
			}
		}
		return sum;
	}

	private static java.lang.reflect.Method findGetter(final Class<?> c, final String name) {
		try {
			final java.lang.reflect.Method m = c.getMethod(name);
			m.setAccessible(true);
			return m;
		} catch (NoSuchMethodException | RuntimeException ex) {
			return null;
		}
	}

	/** Milliseconds as a number with microsecond resolution (for JSON values built from maps). */
	public static double msNum(final long ns) {
		return Math.round(ns / 1e3) / 1e3;
	}

	private static String ms(final long ns) {
		return String.format(java.util.Locale.ROOT, "%.3f", ns / 1e6);
	}

	private static void arr(final StringBuilder sb, final long[] a) {
		int last = a.length - 1;
		while (last > 0 && a[last] == 0) {
			last--;
		}
		sb.append('[');
		for (int i = 0; i <= last; i++) {
			if (i > 0) {
				sb.append(',');
			}
			sb.append(a[i]);
		}
		sb.append(']');
	}

	private static void str(final StringBuilder sb, final String s) {
		sb.append('"');
		for (int i = 0; i < s.length(); i++) {
			final char c = s.charAt(i);
			switch (c) {
				case '"' -> sb.append("\\\"");
				case '\\' -> sb.append("\\\\");
				case '\n' -> sb.append("\\n");
				case '\r' -> sb.append("\\r");
				case '\t' -> sb.append("\\t");
				default -> {
					if (c < 0x20) {
						sb.append(String.format("\\u%04x", (int) c));
					} else {
						sb.append(c);
					}
				}
			}
		}
		sb.append('"');
	}

	private static void json(final StringBuilder sb, final Map<String, Object> m) {
		sb.append('{');
		boolean first = true;
		for (final Map.Entry<String, Object> e : m.entrySet()) {
			if (!first) {
				sb.append(',');
			}
			first = false;
			str(sb, e.getKey());
			sb.append(':');
			final Object v = e.getValue();
			if (v == null) {
				sb.append("null");
			} else if (v instanceof Number) {
				sb.append(v);
			} else if (v instanceof Boolean) {
				sb.append(v);
			} else {
				str(sb, v.toString());
			}
		}
		sb.append('}');
	}
}
