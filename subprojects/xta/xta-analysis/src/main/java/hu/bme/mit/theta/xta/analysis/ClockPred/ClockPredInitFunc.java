package hu.bme.mit.theta.xta.analysis.ClockPred;

import hu.bme.mit.theta.analysis.InitFunc;
import hu.bme.mit.theta.analysis.zone.ClockPredPrec;
import hu.bme.mit.theta.analysis.zone.DBM;
import hu.bme.mit.theta.analysis.zone.ZoneState;

import java.util.Collection;
import java.util.Collections;

import static com.google.common.base.Preconditions.checkNotNull;

public class ClockPredInitFunc implements InitFunc<ZoneState, ClockPredPrec> {

    final DBM initdbm;
    private ClockPredInitFunc(DBM initdbm){
        this.initdbm = initdbm;
    }

    public static ClockPredInitFunc create(DBM initdbm){
        return new ClockPredInitFunc(initdbm);
    }
    @Override
    public Collection<ZoneState> getInitStates(ClockPredPrec prec)
    {
        checkNotNull(prec);
        // Copy: clockPredicate mutates the DBM in place, and initdbm is shared with the zone trace
        // checker (XtaConfigBuilder_ClockPred passes the same instance to both).
        final ZoneState initState = ZoneState.of(DBM.copyOf(initdbm));
        // Only abstract with clock predicates when enabled, as in ClockPredTransFunc. With an empty
        // predicate map, clockPredicate (DBM.setIfGreater) frees every bound, i.e., it turned the
        // initial zone (all clocks equal, >= 0) into the unconstrained zone.
        if (prec.getShouldApplyPredicates()) {
            initState.clockPredicate(prec);
        }
        return Collections.singleton(initState);
    }
}
