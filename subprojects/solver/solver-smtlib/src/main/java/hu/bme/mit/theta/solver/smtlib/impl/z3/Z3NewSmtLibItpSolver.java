package hu.bme.mit.theta.solver.smtlib.impl.z3;

import hu.bme.mit.theta.common.instr.Instr;
import hu.bme.mit.theta.common.Tuple2;
import hu.bme.mit.theta.core.decl.ConstDecl;
import hu.bme.mit.theta.core.type.Expr;
import hu.bme.mit.theta.core.type.booltype.BoolType;
import hu.bme.mit.theta.solver.Interpolant;
import hu.bme.mit.theta.solver.ItpMarker;
import hu.bme.mit.theta.solver.ItpMarkerTree;
import hu.bme.mit.theta.solver.ItpPattern;
import hu.bme.mit.theta.solver.SolverStatus;
import hu.bme.mit.theta.solver.smtlib.dsl.gen.SMTLIBv2Lexer;
import hu.bme.mit.theta.solver.smtlib.dsl.gen.SMTLIBv2Parser;
import hu.bme.mit.theta.solver.smtlib.solver.SmtLibItpSolver;
import hu.bme.mit.theta.solver.smtlib.solver.SmtLibSolverException;
import hu.bme.mit.theta.solver.smtlib.solver.binary.SmtLibSolverBinary;
import hu.bme.mit.theta.solver.smtlib.solver.interpolation.SmtLibInterpolant;
import hu.bme.mit.theta.solver.smtlib.solver.interpolation.SmtLibItpPattern;
import hu.bme.mit.theta.solver.smtlib.solver.model.SmtLibModel;
import hu.bme.mit.theta.solver.smtlib.solver.parser.ThrowExceptionErrorListener;
import hu.bme.mit.theta.solver.smtlib.solver.transformer.SmtLibSymbolTable;
import hu.bme.mit.theta.solver.smtlib.solver.transformer.SmtLibTermTransformer;
import hu.bme.mit.theta.solver.smtlib.solver.transformer.SmtLibTransformationManager;
import org.antlr.v4.runtime.CharStreams;
import org.antlr.v4.runtime.CommonTokenStream;
import org.antlr.v4.runtime.ParserRuleContext;
import org.antlr.v4.runtime.misc.Interval;

import java.util.ArrayList;
import java.util.Collections;
import java.util.HashMap;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.stream.Collectors;

import static com.google.common.base.Preconditions.checkArgument;
import static com.google.common.base.Preconditions.checkNotNull;
import static com.google.common.base.Preconditions.checkState;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.Bool;
import static hu.bme.mit.theta.core.type.booltype.BoolExprs.False;

/**
 * Interpolating solver for Z3 4.8.8 and newer, which have no {@code produce-interpolants} option, but offer
 * {@code (get-interpolant A B)} (computed by Spacer). Only binary and sequence patterns are supported; a sequence
 * interpolant is assembled from one binary interpolant per cut point. Based on the Z3NewSmtLibItpSolver of newer
 * Theta versions, which computes each cut point independently from all the assertions.
 */
public final class Z3NewSmtLibItpSolver extends SmtLibItpSolver<Z3SmtLibItpMarker> {
    private static final String assertionNamePattern = "_z3_assertion_%d";
    private static long assertionCount = 0;

    private final Map<Expr<BoolType>, String> assertionNames = new HashMap<>();

    public Z3NewSmtLibItpSolver(
        final SmtLibSymbolTable symbolTable, final SmtLibTransformationManager transformationManager,
        final SmtLibTermTransformer termTransformer, final SmtLibSolverBinary solverBinary
    ) {
        super(symbolTable, transformationManager, termTransformer, solverBinary);
    }

    @Override
    public ItpPattern createTreePattern(final ItpMarkerTree<? extends ItpMarker> root) {
        checkNotNull(root);
        return SmtLibItpPattern.of(root);
    }

    @Override
    public Z3SmtLibItpMarker createMarker() {
        final var marker = new Z3SmtLibItpMarker();
        markers.add(marker);
        return marker;
    }

    @Override
    protected void add(final Z3SmtLibItpMarker marker, final Expr<BoolType> assertion, final Set<ConstDecl<?>> consts, final String term) {
        consts.stream().map(symbolTable::getDeclaration).forEach(this::issueGeneralCommand);

        final var name = String.format(assertionNamePattern, assertionCount++);
        assertionNames.put(assertion, name);
        issueGeneralCommand(String.format("(assert (! %s :named %s))", term, name));
    }

    @Override
    public Interpolant getInterpolant(final ItpPattern pattern) {
        try (var p = Instr.phase("z3.itp")) {
            return getInterpolantInstr(pattern);
        }
    }

    private Interpolant getInterpolantInstr(final ItpPattern pattern) {
        checkState(getStatus() == SolverStatus.UNSAT, "Cannot get interpolant if status is not UNSAT.");
        checkArgument(pattern instanceof SmtLibItpPattern);
        @SuppressWarnings("unchecked")
        final var z3ItpPattern = (SmtLibItpPattern<Z3SmtLibItpMarker>) pattern;
        final List<Z3SmtLibItpMarker> sequence = z3ItpPattern.getSequence();

        final List<Z3SmtLibItpMarker> b = new ArrayList<>(sequence);

        // The interpolant of a cut point is computed from the interpolant of the previous cut point and the
        // assertions of one more marker (instead of all the markers before the cut). This keeps the queries small
        // and makes the sequence inductive: itp[i-1] and marker[i] imply itp[i].
        final Map<ItpMarker, Expr<BoolType>> itpMap = new HashMap<>();
        String previousItp = null;
        for (final var marker : sequence) {
            b.remove(marker);

            if (b.isEmpty()) {
                itpMap.put(marker, False());
            } else {
                final var aNames = namesOf(List.of(marker));
                if (previousItp != null) {
                    aNames.add(0, previousItp);
                }
                solverBinary.issueCommand(String.format("(get-interpolant %s %s)", conjunctionOf(aNames), conjunctionOf(namesOf(b))));
                previousItp = parseItpResponse(solverBinary.readResponse());
                itpMap.put(marker, termTransformer.toExpr(previousItp, Bool(), new SmtLibModel(Collections.emptyMap())));
            }
        }

        return new SmtLibInterpolant(itpMap);
    }

    private List<String> namesOf(final List<Z3SmtLibItpMarker> markerList) {
        return markerList.stream()
            .flatMap(m -> m.getTerms().stream().map(Tuple2::get1))
            .map(assertionNames::get)
            .distinct()
            .collect(Collectors.toCollection(ArrayList::new));
    }

    private static String conjunctionOf(final List<String> terms) {
        return terms.isEmpty() ? "true" : String.format("(and %s)", String.join(" ", terms));
    }

    private String parseItpResponse(final String response) {
        final var lexer = new SMTLIBv2Lexer(CharStreams.fromString(response));
        final var parser = new SMTLIBv2Parser(new CommonTokenStream(lexer));
        lexer.removeErrorListeners();
        lexer.addErrorListener(new ThrowExceptionErrorListener());
        parser.removeErrorListeners();
        parser.addErrorListener(new ThrowExceptionErrorListener());
        if (response.stripLeading().startsWith("(error")) {
            throw new SmtLibSolverException("Interpolation failed: " + response);
        }
        try {
            return extractString(parser.term());
        } catch (final Exception e) {
            throw new SmtLibSolverException("Could not parse solver output: " + response, e);
        }
    }

    private static String extractString(final ParserRuleContext ctx) {
        return ctx.start.getInputStream().getText(new Interval(ctx.start.getStartIndex(), ctx.stop.getStopIndex()));
    }
}
