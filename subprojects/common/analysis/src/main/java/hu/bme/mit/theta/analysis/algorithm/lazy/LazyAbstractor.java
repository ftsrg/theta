package hu.bme.mit.theta.analysis.algorithm.lazy;

import com.google.common.collect.Lists;
import hu.bme.mit.theta.analysis.*;
import hu.bme.mit.theta.analysis.algorithm.ARG;
import hu.bme.mit.theta.analysis.algorithm.ArgNode;
import hu.bme.mit.theta.analysis.algorithm.SearchStrategy;
import hu.bme.mit.theta.analysis.algorithm.cegar.Abstractor;
import hu.bme.mit.theta.analysis.algorithm.cegar.AbstractorResult;
import hu.bme.mit.theta.analysis.algorithm.runtimecheck.AbstractArg;
import hu.bme.mit.theta.analysis.algorithm.runtimecheck.ArgCexCheckHandler;
import hu.bme.mit.theta.analysis.expr.ExprState;
import hu.bme.mit.theta.analysis.reachedset.Partition;
import hu.bme.mit.theta.analysis.waitlist.Waitlist;
import hu.bme.mit.theta.core.utils.Lens;

import hu.bme.mit.theta.common.instr.Instr;

import java.util.ArrayList;
import java.util.Collection;
import java.util.function.Predicate;
import java.util.stream.Stream;

import static com.google.common.base.Preconditions.checkNotNull;

public final class LazyAbstractor<SConcr extends State, SAbstr extends State, FSConcr extends State, FSAbstr extends ExprState, A extends Action, P extends Prec>
        implements Abstractor<LazyState<FSConcr, FSAbstr>, A, P> {
    private final LTS<FSConcr, A> lts;
    private final SearchStrategy searchStrategy;
    private final LazyStrategy<SConcr, SAbstr, LazyState<FSConcr, FSAbstr>, A> lazyStrategy;
    //private final Function<LazyState<FSConcr, FSAbstr>, ?> projection;
    private final Analysis<LazyState<FSConcr, FSAbstr>, A, P> analysis;
    private final Predicate<FSConcr> isTarget;
    private final Lens<LazyState<FSConcr, FSAbstr>, SConcr> concrStateLens;

    public LazyAbstractor(final LTS<FSConcr, A> lts,
                          final SearchStrategy searchStrategy,
                          final LazyStrategy<SConcr, SAbstr, LazyState<FSConcr, FSAbstr>, A> lazyStrategy,
                          final LazyAnalysis<FSConcr, FSAbstr, A, P> analysis,
                          final Predicate<FSConcr> isTarget,
                          final Lens<LazyState<FSConcr, FSAbstr>, SConcr> concrStateLens) {
        this.lts = checkNotNull(lts);
        this.searchStrategy = checkNotNull(searchStrategy);
        this.lazyStrategy = checkNotNull(lazyStrategy);
        this.analysis = checkNotNull(analysis);
        this.isTarget = isTarget;
        this.concrStateLens = concrStateLens;
    }

    @Override
    public ARG<LazyState<FSConcr, FSAbstr>, A> createArg() {
        return ARG.create(analysis.getPartialOrd());
    }

    @Override
    public AbstractorResult check(ARG<LazyState<FSConcr, FSAbstr>, A> arg, P prec) {
        Waitlist<ArgNode<LazyState<FSConcr, FSAbstr>, A>> waiting = searchStrategy.createWaitlist();
        try (var ph = Instr.phase("init")) {
            if (arg.getNodes().findAny().isEmpty()) {
                final Collection<? extends LazyState<FSConcr, FSAbstr>>
                        initStates = analysis.getInitFunc().getInitStates(prec);
                for (final LazyState<FSConcr, FSAbstr> initState : initStates) {
                    final boolean target = isTarget.test(initState.getConcrState());
                    arg.createInitNode(initState, target);
                }
                waiting.addAll(arg.getInitNodes());
            } else {
                Stream<ArgNode<LazyState<FSConcr, FSAbstr>, A>> incompleteNodes = arg.getIncompleteNodes();
                waiting.addAll(incompleteNodes);
            }
        }
        if (ArgCexCheckHandler.instance.isEnabled()) {
            try (var ph = Instr.phase("argCexCheck")) {
                ArgCexCheckHandler.instance.setCurrentArg(new AbstractArg<>(arg, prec));
            }
        }
        return new CheckMethod(arg, waiting, prec).run();
    }

    private final class CheckMethod {
        final ARG<LazyState<FSConcr, FSAbstr>, A> arg;
        final P prec;
        final LazyStatistics.Builder stats;
        final Partition<ArgNode<LazyState<FSConcr, FSAbstr>, A>, ?> passed;
        final Waitlist<ArgNode<LazyState<FSConcr, FSAbstr>, A>> waiting;

        public CheckMethod(final ARG<LazyState<FSConcr, FSAbstr>, A> arg,
                           final Waitlist<ArgNode<LazyState<FSConcr, FSAbstr>, A>> waiting,
                           final P prec) {
            this.arg = arg;
            this.prec = prec;
            stats = LazyStatistics.builder(arg);
            passed = Partition.of(n -> lazyStrategy.getProjection().apply(n.getState()));
            this.waiting = waiting;
        }

        public AbstractorResult run() {
            stats.startAlgorithm();

            if (arg.getInitNodes().anyMatch(ArgNode::isTarget)) {
                return stop(AbstractorResult.unsafe());
            }

            while (!waiting.isEmpty()) {
                final ArgNode<LazyState<FSConcr, FSAbstr>, A> v = waiting.remove();
                assert v.isFeasible();
                Instr.max("waitlist.max", waiting.size() + 1);

                try (var ph = Instr.phase("close")) {
                    close(v, stats);
                }
                if (!v.isCovered()) {
                    final AbstractorResult result;
                    try (var ph = Instr.phase("expand")) {
                        result = expand(v, arg, stats);
                    }
                    if (result.isUnsafe()) {
                        return stop(AbstractorResult.unsafe());
                    }
                }
                if (ArgCexCheckHandler.instance.isEnabled()) {
                    try (var ph = Instr.phase("argCexCheck")) {
                        ArgCexCheckHandler.instance.setCurrentArg(new AbstractArg<>(arg, prec));
                    }
                }
            }
            return stop(AbstractorResult.safe());
        }

        private AbstractorResult stop(AbstractorResult result) {
            stats.stopAlgorithm();
            final LazyStatistics statistics = stats.build();
            return result;
        }

        private void close(final ArgNode<LazyState<FSConcr, FSAbstr>, A> coveree,
                           final LazyStatistics.Builder stats) {
            stats.startClosing();

            final Iterable<ArgNode<LazyState<FSConcr, FSAbstr>, A>>
                    candidates = Lists.reverse(passed.get(coveree));
            for (final ArgNode<LazyState<FSConcr, FSAbstr>, A> coverer : candidates) {

                stats.checkCoverage();
                Instr.inc("close.candidates");
                final boolean mightCover;
                try (var ph = Instr.phase("mightCover")) {
                    mightCover = lazyStrategy.mightCover(coveree, coverer);
                }
                if (mightCover) {

                    stats.attemptCoverage();
                    Instr.inc("cover.attempts");

                    coveree.setCoveringNode(coverer);
                    final Collection<ArgNode<LazyState<FSConcr, FSAbstr>, A>>
                            uncoveredNodes = new ArrayList<>();
                    try (var ph = Instr.phase("cover")) {
                        lazyStrategy.cover(coveree, coverer, uncoveredNodes);
                    }
                    Instr.add("uncovered", uncoveredNodes.size());
                    waiting.addAll(uncoveredNodes.stream().filter(n -> !n.equals(coveree)));

                    if (coveree.isCovered()) {
                        stats.successfulCoverage();
                        Instr.inc("cover.success");
                        stats.stopClosing();
                        return;
                    }
                }
            }

            stats.stopClosing();
        }

        private AbstractorResult expand(final ArgNode<LazyState<FSConcr, FSAbstr>, A> node,
                            final ARG<LazyState<FSConcr, FSAbstr>, A> arg,
                            final LazyStatistics.Builder stats) {
            stats.startExpanding();
            final LazyState<FSConcr, FSAbstr> state = node.getState();

            final Collection<? extends A> actions;
            try (var ph = Instr.phase("enabledActions")) {
                actions = lts.getEnabledActionsFor(state.getConcrState());
            }
            Instr.inc("nodes.expanded");
            for (final A action : actions) {
                Instr.inc("actions");
                final Collection<? extends LazyState<FSConcr, FSAbstr>> succStates;
                try (var ph = Instr.phase("post")) {
                    succStates = analysis.getTransFunc().getSuccStates(state, action, prec);
                }

                for (final LazyState<FSConcr, FSAbstr> succState : succStates) {
                    if (node.getSuccNodes().noneMatch(n -> n.getInEdge().get().getAction().equals(action)
                            && n.getState().equals(succState))) {
                        final boolean inconsistent;
                        try (var ph = Instr.phase("inconsistent")) {
                            inconsistent = lazyStrategy.inconsistentState(concrStateLens.get(succState));
                        }
                        if (inconsistent) {
                            final Collection<ArgNode<LazyState<FSConcr, FSAbstr>, A>>
                                    uncoveredNodes = new ArrayList<>();
                            Instr.inc("disable.calls");
                            try (var ph = Instr.phase("disable")) {
                                lazyStrategy.disable(node, action, succState, uncoveredNodes);
                            }
                            Instr.add("uncovered", uncoveredNodes.size());
                            waiting.addAll(uncoveredNodes);
                        } else {
                            final boolean target = isTarget.test(succState.getConcrState());
                            final ArgNode<LazyState<FSConcr, FSAbstr>, A>
                                    succNode = arg.createSuccNode(node, action, succState, target);
                            if (target) {
                                stats.stopExpanding();
                                return AbstractorResult.unsafe();
                            }
                            waiting.add(succNode);
                        }
                    }
                }
            }
            node.expanded = true;
            passed.add(node);
            stats.stopExpanding();
            return AbstractorResult.safe();
        }
    }
}
