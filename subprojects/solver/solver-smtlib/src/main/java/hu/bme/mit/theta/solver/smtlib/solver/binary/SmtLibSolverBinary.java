package hu.bme.mit.theta.solver.smtlib.solver.binary;

public interface SmtLibSolverBinary extends AutoCloseable {
    void issueCommand(String command);

    /**
     * Issues a command whose only response is a general one ({@code success}, {@code unsupported} or an error),
     * without waiting for that response. The outstanding general responses are checked before the next
     * {@link #readResponse()} returns; an error among them is reported then.
     */
    void issueGeneralCommand(String command);
    String readResponse();
}
