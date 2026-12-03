package hu.bme.mit.theta.analysis.algorithm.lazy;

import hu.bme.mit.theta.common.instr.Instr;
import hu.bme.mit.theta.analysis.Action;
import hu.bme.mit.theta.core.utils.Lens;
import hu.bme.mit.theta.analysis.PartialOrd;
import hu.bme.mit.theta.analysis.State;
import hu.bme.mit.theta.analysis.algorithm.ArgNode;
import hu.bme.mit.theta.analysis.prod2.Prod2Ord;
import hu.bme.mit.theta.analysis.prod2.Prod2State;

import java.util.Collection;
import java.util.function.Function;

import static com.google.common.base.Preconditions.checkNotNull;

public final class Prod2LazyStrategy<SConcr1 extends State, SConcr2 extends State, SAbstr1 extends State, SAbstr2 extends State, S extends State, A extends Action> implements LazyStrategy<Prod2State<SConcr1, SConcr2>, Prod2State<SAbstr1, SAbstr2>, S, A> {

    private final Lens<S, Prod2State<SConcr1, SConcr2>> lens;
    private final LazyStrategy<SConcr1, SAbstr1, S, A> strategy1;
    private final LazyStrategy<SConcr2, SAbstr2, S, A> strategy2;
    private final Function<S, ?> projection;
    private final InitAbstractor<Prod2State<SConcr1, SConcr2>, Prod2State<SAbstr1, SAbstr2>> initAbstractor;
    private final PartialOrd<Prod2State<SAbstr1, SAbstr2>> partialOrd;
    // instrumentation phase names of the two components
    private final String name1;
    private final String name2;

    public Prod2LazyStrategy(final Lens<S, Prod2State<SConcr1, SConcr2>> lens,
                             final LazyStrategy<SConcr1, SAbstr1, S, A> strategy1,
                             final LazyStrategy<SConcr2, SAbstr2, S, A> strategy2,
                             final Function<S, ?> projection) {
        this(lens, strategy1, strategy2, projection, "s1", "s2");
    }

    public Prod2LazyStrategy(final Lens<S, Prod2State<SConcr1, SConcr2>> lens,
                             final LazyStrategy<SConcr1, SAbstr1, S, A> strategy1,
                             final LazyStrategy<SConcr2, SAbstr2, S, A> strategy2,
                             final Function<S, ?> projection,
                             final String name1, final String name2) {
        this.name1 = checkNotNull(name1);
        this.name2 = checkNotNull(name2);
        this.lens = checkNotNull(lens);
        this.strategy1 = checkNotNull(strategy1);
        this.strategy2 = checkNotNull(strategy2);
        this.projection = checkNotNull(projection);
        initAbstractor = s -> Prod2State.of(
                strategy1.getInitAbstractor().getInitAbstrState(s.getState1()),
                strategy2.getInitAbstractor().getInitAbstrState(s.getState2()));
        partialOrd = Prod2Ord.create(strategy1.getPartialOrd(), strategy2.getPartialOrd());
    }

    @Override
    public Function<S, ?> getProjection() {
        return projection;
    }

    @Override
    public InitAbstractor<Prod2State<SConcr1, SConcr2>, Prod2State<SAbstr1, SAbstr2>> getInitAbstractor() {
        return initAbstractor;
    }

    @Override
    public PartialOrd<Prod2State<SAbstr1, SAbstr2>> getPartialOrd() {
        return partialOrd;
    }

    @Override
    public boolean inconsistentState(Prod2State<SConcr1, SConcr2> state) {
        if (state.isBottom()) {
            return true;
        }
        try (var ph = Instr.phase(name1)) {
            if (strategy1.inconsistentState(state.getState1())) {
                return true;
            }
        }
        try (var ph = Instr.phase(name2)) {
            return strategy2.inconsistentState(state.getState2());
        }
    }

    @Override
    public boolean mightCover(ArgNode<S, A> coveree, ArgNode<S, A> coverer) {
        try (var ph = Instr.phase(name1)) {
            if (!strategy1.mightCover(coveree, coverer)) {
                return false;
            }
        }
        try (var ph = Instr.phase(name2)) {
            return strategy2.mightCover(coveree, coverer);
        }
    }

    @Override
    public void cover(ArgNode<S, A> coveree, ArgNode<S, A> coverer, Collection<ArgNode<S, A>> uncoveredNodes) {
        assert coveree.getCoveringNode().isPresent() && coveree.getCoveringNode().get().equals(coverer);
        try (var ph = Instr.phase(name1)) {
            strategy1.cover(coveree, coverer, uncoveredNodes);
        }
        if (coveree.isCovered()){
            assert (!uncoveredNodes.contains(coveree));
            try (var ph = Instr.phase(name2)) {
                strategy2.cover(coveree, coverer, uncoveredNodes);
            }
        }
    }

    @Override
    public void disable(ArgNode<S, A> node, A action, S succState, Collection<ArgNode<S, A>> uncoveredNodes) {
        Prod2State<SConcr1, SConcr2> state = lens.get(succState);
        assert inconsistentState(state);
        if (state.isBottom1() || (!state.isBottom2() && strategy1.inconsistentState(state.getState1()))) {
            try (var ph = Instr.phase(name1)) {
                strategy1.disable(node, action, succState, uncoveredNodes);
            }
        } else if (strategy2.inconsistentState(state.getState2())) {
            try (var ph = Instr.phase(name2)) {
                strategy2.disable(node, action, succState, uncoveredNodes);
            }
        } else {
            throw new AssertionError();
        }
    }
}
