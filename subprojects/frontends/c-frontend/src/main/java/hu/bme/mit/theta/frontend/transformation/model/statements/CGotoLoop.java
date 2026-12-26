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
package hu.bme.mit.theta.frontend.transformation.model.statements;

import hu.bme.mit.theta.frontend.ParseContext;

/**
 * A loop of `goto` statements that jump to {@code label}. It is no part of the syntax tree, and its
 * position is that of the first statement after the label.
 */
public class CGotoLoop extends CLoop {

    private final String label;
    private final String lastLabel;

    public CGotoLoop(String label, String lastLabel, ParseContext parseContext) {
        super(parseContext);
        this.label = label;
        this.lastLabel = lastLabel;
    }

    public String getLabel() {
        return label;
    }

    /** The last label before the first statement, which every path to this statement passes. */
    public String getLastLabel() {
        return lastLabel;
    }

    @Override
    public CStatement getBody() {
        return null;
    }

    @Override
    public CStatement getGuard() {
        return null;
    }

    @Override
    public <P, R> R accept(CStatementVisitor<P, R> visitor, P param) {
        throw new UnsupportedOperationException("A loop of goto statements is no statement");
    }
}
