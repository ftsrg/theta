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
package hu.bme.mit.theta.frontend.transformation.grammar.preprocess;

import static com.google.common.base.Preconditions.checkState;

import hu.bme.mit.theta.c.frontend.dsl.gen.CParser;
import hu.bme.mit.theta.common.Tuple2;
import hu.bme.mit.theta.frontend.transformation.grammar.IncludeHandlingCBaseVisitor;
import hu.bme.mit.theta.frontend.transformation.grammar.type.DeclarationVisitor;
import hu.bme.mit.theta.frontend.transformation.model.declaration.CDeclaration;
import hu.bme.mit.theta.frontend.transformation.model.types.simple.CSimpleType;
import java.util.ArrayList;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Objects;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;

public class GlobalDeclUsageVisitor extends IncludeHandlingCBaseVisitor<List<CDeclaration>> {
    private final DeclarationVisitor declarationVisitor;

    /** The globals declared with an initializer so far. */
    private final Map<String, GlobalDeclarationLevel> initializedGlobals = new HashMap<>();

    public GlobalDeclUsageVisitor(DeclarationVisitor declarationVisitor) {
        this.declarationVisitor = declarationVisitor;
    }

    public void clear() {
        globalUsages.clear();
        usedContexts.clear();
        initializedGlobals.clear();
        current = null;
    }

    private final Map<String, Set<String>> globalUsages = new LinkedHashMap<>();
    private final List<Tuple2<String, CParser.ExternalDeclarationContext>> usedContexts =
            new ArrayList<>();
    private String current;

    @Override
    public List<CDeclaration> visitGlobalDeclaration(CParser.GlobalDeclarationContext ctx) {
        List<CDeclaration> declarations;
        try {
            declarations =
                    declarationVisitor.getDeclarations(
                            ctx.declaration().declarationSpecifiers(),
                            ctx.declaration().initDeclaratorList(),
                            false);
        } catch (RuntimeException e) {
            // Only the names are needed here; the declaration itself may not be buildable yet
            // (e.g., a shift in an array dimension before the arithmetic is chosen).
            declarations = namesOnly(ctx.declaration());
            if (declarations == null) throw e;
        }
        Map<CDeclaration, GlobalDeclarationLevel> declarationLevel =
                withDeclarationLevel(ctx, declarations);
        for (CDeclaration declaration : declarations) {
            if (!declaration.getType().isTypedef()) {
                // The declaration with an initializer is the definition, whatever the order: a
                // later one without (`int x = 5; extern int x;`) must not take its place.
                // If the variable has at least one tentative definition (non-extern declaration),
                // then that shall define its value. Otherwise, its value is undefined.
                if (initializedGlobals.containsKey(declaration.getName())
                        && declarationLevel
                                        .get(declaration)
                                        .compareTo(initializedGlobals.get(declaration.getName()))
                                <= 0) continue;

                initializedGlobals.put(declaration.getName(), declarationLevel.get(declaration));
                // A bare prototype repeating a function that was already *defined* above must not
                // replace it: the definition carries the body, the prototype does not. Preprocessed
                // sources hit this routinely, where a header re-declares a `static inline` function
                // it has already defined. Overwriting would silently turn the function into an
                // undefined one (havoc'd return value, so false alarms) and would also drop the
                // identifiers its body uses, pruning everything only it called. Overwriting stays
                // correct for redeclared globals -- a tentative definition followed by the real
                // initializer -- which is what this branch was written for.
                if (usedContexts.stream()
                        .anyMatch(
                                c ->
                                        Objects.equals(c.get1(), declaration.getName())
                                                && c.get2()
                                                        instanceof
                                                        CParser
                                                                .ExternalFunctionDefinitionContext)) {
                    continue;
                }
                globalUsages.remove(declaration.getName());
                globalUsages.put(declaration.getName(), new LinkedHashSet<>());
                if (usedContexts.stream()
                        .anyMatch(c -> Objects.equals(c.get1(), declaration.getName()))) {
                    usedContexts.replaceAll(
                            c ->
                                    Objects.equals(c.get1(), declaration.getName())
                                            ? Tuple2.of(declaration.getName(), ctx)
                                            : c); // keep the order, but overwrite the context
                } else {
                    usedContexts.add(Tuple2.of(declaration.getName(), ctx));
                }
                current = declaration.getName();
                super.visitGlobalDeclaration(ctx);
                current = null;
            }
        }
        return null;
    }

    /** The declared names of [declaration] with its specifier type, or null if not plain. */
    private List<CDeclaration> namesOnly(CParser.DeclarationContext declaration) {
        if (declaration.initDeclaratorList() == null) return null;
        final CSimpleType type =
                declaration.declarationSpecifiers().accept(declarationVisitor.getTypeVisitor());
        if (type == null) return null;
        final List<CDeclaration> ret = new ArrayList<>();
        for (CParser.InitDeclaratorContext initDeclarator :
                declaration.initDeclaratorList().initDeclarator()) {
            final String name = declaredName(initDeclarator.declarator().directDeclarator());
            if (name == null) return null;
            final CDeclaration cDeclaration = new CDeclaration(name);
            cDeclaration.setType(type);
            ret.add(cDeclaration);
        }
        return ret;
    }

    private static String declaredName(CParser.DirectDeclaratorContext ctx) {
        if (ctx instanceof CParser.DirectDeclaratorIdContext id) {
            return id.Identifier().getText();
        } else if (ctx instanceof CParser.DirectDeclaratorBracesContext braces) {
            return declaredName(braces.declarator().directDeclarator());
        } else if (ctx instanceof CParser.DirectDeclaratorArray1Context array) {
            return declaredName(array.directDeclarator());
        } else if (ctx instanceof CParser.DirectDeclaratorArray2Context array) {
            return declaredName(array.directDeclarator());
        } else if (ctx instanceof CParser.DirectDeclaratorArray3Context array) {
            return declaredName(array.directDeclarator());
        } else if (ctx instanceof CParser.DirectDeclaratorArray4Context array) {
            return declaredName(array.directDeclarator());
        }
        return null;
    }

    private Map<CDeclaration, GlobalDeclarationLevel> withDeclarationLevel(
            CParser.GlobalDeclarationContext ctx, List<CDeclaration> declarations) {
        CParser.InitDeclaratorListContext list = ctx.declaration().initDeclaratorList();
        List<CParser.InitDeclaratorContext> initDeclarators =
                list == null ? List.of() : list.initDeclarator();
        int first = declarations.size() - initDeclarators.size();
        Map<CDeclaration, GlobalDeclarationLevel> ret = new LinkedHashMap<>();
        for (int i = 0; i < declarations.size(); i++) {
            CDeclaration declaration = declarations.get(i);
            if (i >= first && initDeclarators.get(i - first).initializer() != null) {
                ret.put(declaration, GlobalDeclarationLevel.DEFINED);
            } else if (!declaration.getType().isExtern()) {
                ret.put(declaration, GlobalDeclarationLevel.DECLARED);
            } else {
                ret.put(declaration, GlobalDeclarationLevel.EXTERN);
            }
        }
        return ret;
    }

    @Override
    public List<CDeclaration> visitExternalFunctionDefinition(
            CParser.ExternalFunctionDefinitionContext ctx) {
        CDeclaration funcDecl = ctx.functionDefinition().declarator().accept(declarationVisitor);
        globalUsages.put(funcDecl.getName(), new LinkedHashSet<>());
        usedContexts.add(Tuple2.of(funcDecl.getName(), ctx));
        current = funcDecl.getName();
        super.visitExternalFunctionDefinition(ctx);
        current = null;
        return null;
    }

    @Override
    public List<CDeclaration> visitPrimaryExpressionId(CParser.PrimaryExpressionIdContext ctx) {
        globalUsages.get(current).add(ctx.getText());
        return null;
    }

    @Override
    public List<CDeclaration> visitTranslationUnit(CParser.TranslationUnitContext ctx) {
        for (CParser.ExternalDeclarationContext externalDeclarationContext :
                ctx.externalDeclaration()) {
            try {
                externalDeclarationContext.accept(this);
            } catch (Throwable e) {
                // we don't do anything, we'll throw an error later if something's missing
                // Important: When looking for the source of frontend issues, break on this catch:
                // failures here are tolerated on purpose, so they are otherwise invisible.
            }
        }
        return null;
    }

    public List<CParser.ExternalDeclarationContext> getGlobalUsages(
            CParser.CompilationUnitContext ctx) {
        globalUsages.clear();
        usedContexts.clear();
        initializedGlobals.clear();
        ctx.translationUnit().accept(this);
        checkState(globalUsages.containsKey("main"), "Main function not found!");
        Set<String> ret = new LinkedHashSet<>();
        Set<String> remaining = new LinkedHashSet<>();
        remaining.add("main");
        while (!remaining.isEmpty()) {
            Optional<String> remOpt = remaining.stream().findAny();
            String rem = remOpt.get();
            ret.add(rem);
            Set<String> toAdd =
                    globalUsages.get(rem).stream()
                            .filter(globalUsages::containsKey)
                            .collect(Collectors.toSet());
            remaining.addAll(toAdd);
            remaining.removeAll(ret);
        }
        return usedContexts.stream()
                .filter(objects -> ret.contains(objects.get1()))
                .map(Tuple2::get2)
                .distinct()
                .collect(Collectors.toList());
    }

    private enum GlobalDeclarationLevel {
        EXTERN,
        DECLARED,
        DEFINED,
    }
}
