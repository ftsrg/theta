package hu.bme.mit.theta.solver.smtlib.impl.z3;

import hu.bme.mit.theta.solver.ItpSolver;
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibSolverBinary;
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibSolverFactory;
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibSymbolTable;
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibTermTransformer;
import hu.bme.mit.theta.solver.smtlib.impl.generic.GenericSmtLibTransformationManager;

import java.nio.file.Path;

public class Z3SmtLibSolverFactory extends GenericSmtLibSolverFactory {
    /** How the installed Z3 version computes interpolants. */
    public enum Z3ItpSupport {
        /** Up to 4.5.0: {@code produce-interpolants} and tree interpolation. */
        OLD,
        /** From 4.8.8: {@code (get-interpolant A B)}, binary and sequence interpolation. */
        NEW,
        NONE
    }

    private final Z3ItpSupport itpSupport;

    private Z3SmtLibSolverFactory(Path solverPath, String[] args, Z3ItpSupport itpSupport) {
        super(solverPath, args);
        this.itpSupport = itpSupport;
    }

    public static Z3SmtLibSolverFactory create(Path solverPath, String[] args, Z3ItpSupport itpSupport) {
        return new Z3SmtLibSolverFactory(solverPath, args, itpSupport);
    }

    @Override
    public ItpSolver createItpSolver() {
        if(itpSupport == Z3ItpSupport.NONE) {
            throw new UnsupportedOperationException("Z3 interpolation is supported up to 4.5.0 and from 4.8.8");
        }
        final var symbolTable = new GenericSmtLibSymbolTable();
        final var transformationManager = new GenericSmtLibTransformationManager(symbolTable);
        final var termTransformer = new GenericSmtLibTermTransformer(symbolTable);
        final var solverBinary = new GenericSmtLibSolverBinary(solverPath, args);

        if(itpSupport == Z3ItpSupport.OLD) {
            return new Z3SmtLibItpSolver(symbolTable, transformationManager, termTransformer, solverBinary);
        }
        else {
            return new Z3NewSmtLibItpSolver(symbolTable, transformationManager, termTransformer, solverBinary);
        }
    }
}
