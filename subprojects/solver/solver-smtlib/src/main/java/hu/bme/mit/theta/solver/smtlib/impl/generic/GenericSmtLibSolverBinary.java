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

package hu.bme.mit.theta.solver.smtlib.impl.generic;

import com.zaxxer.nuprocess.NuAbstractProcessHandler;
import com.zaxxer.nuprocess.NuProcess;
import com.zaxxer.nuprocess.NuProcessBuilder;
import hu.bme.mit.theta.solver.smtlib.solver.SmtLibSolverException;
import hu.bme.mit.theta.solver.smtlib.solver.binary.SmtLibSolverBinary;
import hu.bme.mit.theta.solver.smtlib.solver.binary.SmtLibSolverBinaryException;

import java.nio.ByteBuffer;
import java.nio.charset.StandardCharsets;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedList;
import java.util.Queue;

import static com.google.common.base.Preconditions.checkState;

public final class GenericSmtLibSolverBinary implements SmtLibSolverBinary {

	private final NuProcess solverProcess;
	private final ProcessHandler processHandler;

	public GenericSmtLibSolverBinary(final Path solverPath, final String[] args) {
		this(solverPath, args, false);
	}

	public GenericSmtLibSolverBinary(final Path solverPath, final String[] args, final boolean isCvc4) {
		final var processCmd = new ArrayList<String>();
		processCmd.add(solverPath.toAbsolutePath().toString());
		processCmd.addAll(Arrays.asList(args));

		final var solverProcessBuilder = new NuProcessBuilder(processCmd);

		processHandler = new ProcessHandler(isCvc4);
		solverProcessBuilder.setProcessListener(processHandler);

		solverProcess = solverProcessBuilder.start();
		checkState(solverProcess.isRunning());
	}

	@Override
	public void issueCommand(final String command) {
		checkState(solverProcess.isRunning());
		processHandler.write(command);
		solverProcess.wantWrite();
	}

	// Number of commands issued by issueGeneralCommand whose response has not been read yet.
	private int pendingGeneralResponses = 0;
	// Bound on the above, so that an error does not go unnoticed for long.
	private static final int MAX_PENDING_GENERAL_RESPONSES = 256;

	@Override
	public void issueGeneralCommand(final String command) {
		issueCommand(command);
		pendingGeneralResponses++;
		if (pendingGeneralResponses >= MAX_PENDING_GENERAL_RESPONSES) {
			readPendingGeneralResponses();
		}
	}

	private void readPendingGeneralResponses() {
		while (pendingGeneralResponses > 0) {
			pendingGeneralResponses--;
			final String response = readRawResponse();
			if (response.startsWith("(error")) {
				pendingGeneralResponses = 0;
				throw new SmtLibSolverException(response);
			}
		}
	}

	@Override
	public String readResponse() {
		readPendingGeneralResponses();
		return readRawResponse();
	}

	private String readRawResponse() {
		checkState(solverProcess.isRunning());
		try {
			return processHandler.read().trim();
		} catch (InterruptedException e) {
			throw new SmtLibSolverBinaryException(e);
		}
	}

	@Override
	public void close() {
		solverProcess.destroy(true);
	}

	private static final class ProcessHandler extends NuAbstractProcessHandler {
		private final Queue<String> inputQueue = new LinkedList<>();

		private final Queue<String> outputQueue = new LinkedList<>();
		private ReadProcessor readProcessor = null;
		private final boolean isCvc4;

		public ProcessHandler(final boolean isCvc4) {
			this.isCvc4 = isCvc4;
		}

		public synchronized void write(final String input) {
			inputQueue.add(input);
		}

		public synchronized String read() throws InterruptedException {
			while (outputQueue.isEmpty()) {
				wait();
			}

			return outputQueue.remove();
		}

		// Part of the input that did not fit into the buffer of the last write.
		private byte[] unwritten = null;
		private int unwrittenOffset = 0;

		@Override
		public synchronized boolean onStdinReady(final ByteBuffer buffer) {
			while (buffer.hasRemaining()) {
				if (unwritten == null) {
					if (inputQueue.isEmpty()) {
						break;
					}
					unwritten = (inputQueue.remove() + "\n").getBytes(StandardCharsets.US_ASCII);
					unwrittenOffset = 0;
				}
				final int length = Math.min(buffer.remaining(), unwritten.length - unwrittenOffset);
				buffer.put(unwritten, unwrittenOffset, length);
				unwrittenOffset += length;
				if (unwrittenOffset == unwritten.length) {
					unwritten = null;
				}
			}
			buffer.flip();
			return unwritten != null || !inputQueue.isEmpty();
		}

		@Override
		public synchronized void onStdout(final ByteBuffer buffer, final boolean closed) {
			onInput(buffer);
		}

		@Override
		public synchronized void onStderr(final ByteBuffer buffer, final boolean closed) {
			onInput(buffer);
		}

		private int isFp = 0;

		private synchronized void onInput(final ByteBuffer buffer) {
			final var buf = new byte[buffer.remaining()];
			buffer.get(buf);
			final var input = new String(buf, StandardCharsets.US_ASCII);


			for (var c : input.toCharArray()) {
				if (readProcessor == null) {
					readProcessor = new ReadProcessor();
				}

				readProcessor.step(c);
				if (isCvc4) {
					if (c == 'f') {
						isFp = 1;
					} else if (isFp == 1 && c == 'p') {
						isFp = 2;
					} else if (isFp == 2 && c == ' ') {
						isFp = 3;
					} else if (isFp == 3 && c == ')') {
						isFp = 0;
						readProcessor.step(c);
					} else if (isFp < 3) {
						isFp = 0;
					}
				}


				if (readProcessor.isReady()) {
					isFp = 0;
					outputQueue.add(readProcessor.getResult());
					notifyAll();
					readProcessor = null;
				}
			}
		}
	}

	private static final class ReadProcessor {
		private enum ReadStatus {
			INIT, LINE, PARENTHESES, STRING, COMMENT, READY
		}

		private ReadProcessor.ReadStatus status = ReadProcessor.ReadStatus.INIT;
		private int level = 0;

		private final StringBuilder sb = new StringBuilder(1024);

		public void step(final char c) {
			switch (status) {
				case INIT:
					if (c == '(') {
						level++;
						sb.append(c);
						status = ReadProcessor.ReadStatus.PARENTHESES;
					} else if (c == ';') {
						status = ReadProcessor.ReadStatus.COMMENT;
					} else if (!Character.isWhitespace(c)) {
						// Any other character starts a one-line response. Not only letters: an interpolant can be a
						// single symbol such as _x$1_2.
						sb.append(c);
						status = ReadProcessor.ReadStatus.LINE;
					}
					break;
				case LINE:
					if (c == '\n') {
						status = ReadProcessor.ReadStatus.READY;
					} else {
						sb.append(c);
					}
					break;
				case PARENTHESES:
					sb.append(c);
					if (c == '(') {
						level++;
					} else if (c == ')') {
						level--;
						if (level == 0) {
							status = ReadProcessor.ReadStatus.READY;
						}
					} else if (c == '"') {
						status = ReadProcessor.ReadStatus.STRING;
					}
					break;
				case STRING:
					sb.append(c);
					if (c == '"') {
						status = ReadProcessor.ReadStatus.PARENTHESES;
					}
					break;
				case COMMENT:
					if (c == '\n') {
						status = ReadProcessor.ReadStatus.INIT;
					}
					break;
				case READY:
				default:
					throw new AssertionError();
			}
		}

		public String getResult() {
			return sb.toString();
		}

		public boolean isReady() {
			return status == ReadProcessor.ReadStatus.READY;
		}
	}
}
