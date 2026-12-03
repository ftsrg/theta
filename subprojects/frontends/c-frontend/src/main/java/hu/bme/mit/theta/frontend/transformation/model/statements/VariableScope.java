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

import hu.bme.mit.theta.core.decl.VarDecl;
import java.util.ArrayList;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;

/**
 * The identifiers visible at a point of the source, e.g. where a witness constraint is evaluated.
 *
 * <p>The scopes only ever grow by appending to an insertion-ordered map, so a scope is captured as
 * the map and its size at that point instead of a copy: a declaration made later in the same block
 * (or a global declared further down the file) stays invisible.
 */
public final class VariableScope {
    private final List<Map<String, VarDecl<?>>> scopes;
    private final int[] sizes;

    /** Captures [scopes] (innermost first) as they are now. */
    public VariableScope(Iterable<Map<String, VarDecl<?>>> scopes) {
        this.scopes = new ArrayList<>();
        for (Map<String, VarDecl<?>> scope : scopes) {
            this.scopes.add(scope);
        }
        this.sizes = this.scopes.stream().mapToInt(Map::size).toArray();
    }

    /** The declaration each visible name refers to: the innermost one. */
    public Map<String, VarDecl<?>> getVariables() {
        final Map<String, VarDecl<?>> innermost = new LinkedHashMap<>();
        for (int i = 0; i < scopes.size(); i++) {
            int remaining = sizes[i];
            for (Map.Entry<String, VarDecl<?>> entry : scopes.get(i).entrySet()) {
                if (remaining-- == 0) break;
                innermost.putIfAbsent(entry.getKey(), entry.getValue());
            }
        }
        return Collections.unmodifiableMap(innermost);
    }
}
