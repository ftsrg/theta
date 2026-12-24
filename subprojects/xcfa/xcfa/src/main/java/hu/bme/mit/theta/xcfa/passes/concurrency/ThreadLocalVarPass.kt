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
package hu.bme.mit.theta.xcfa.passes.concurrency

import hu.bme.mit.theta.core.decl.Decls.Var
import hu.bme.mit.theta.core.decl.VarDecl
import hu.bme.mit.theta.core.stmt.AssignStmt
import hu.bme.mit.theta.core.type.Expr
import hu.bme.mit.theta.core.type.Type
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.core.utils.TypeUtils.cast
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.frontend.UnsupportedFrontendElementException
import hu.bme.mit.theta.frontend.transformation.model.types.complex.CComplexType
import hu.bme.mit.theta.xcfa.model.*
import hu.bme.mit.theta.xcfa.passes.ProcedurePass
import hu.bme.mit.theta.xcfa.passes.changeVars
import hu.bme.mit.theta.xcfa.utils.collectVars
import hu.bme.mit.theta.xcfa.utils.getAllLabels
import hu.bme.mit.theta.xcfa.utils.references

/**
 * Turns a thread-local global into a local of each procedure a thread runs, starting from the
 * variable's initial value. After inlining a thread's accesses are all in that procedure, and
 * [ReferenceElimination] gives an address-taken local a new object per execution, so threads get
 * distinct addresses too.
 *
 * A procedure that is still called (e.g. recursive) takes its caller's copies in and hands them
 * back on return. Refused if it is also a thread or the entry, or if a thread-local it reaches has
 * its address taken.
 */
class ThreadLocalVarPass(private val parseContext: ParseContext) : ProcedurePass {

  /**
   * The thread-locals each procedure reaches, itself or through its callees, and the procedures
   * still called, which take them as parameters. Decided once per program, before any procedure is
   * rewritten, and kept on the program: each procedure has a pass instance of its own.
   */
  private class Plan(val reach: Map<String, List<VarDecl<*>>>, val called: Set<String>)

  override fun run(builder: XcfaProcedureBuilder): XcfaProcedureBuilder {
    val threadLocals = builder.parent.getVars().filter { it.threadLocal }
    if (threadLocals.isEmpty()) return builder
    val plan =
      builder.parent.metaData.computeIfAbsent("threadLocalPlan") {
        plan(builder.parent, threadLocals)
      } as Plan
    val needed = plan.reach[builder.name] ?: reached(builder, threadLocals)
    if (needed.isEmpty()) return builder
    val copies =
      needed.associateWith { decl ->
        val copy = Var(decl.name, decl.type)
        parseContext.metadata.create(
          copy.ref,
          "cType",
          CComplexType.getType(decl.ref, parseContext),
        )
        copy as VarDecl<*>
      }
    val called = builder.name in plan.called
    // An in parameter and an out parameter rather than one in-out parameter: that is what the
    // backends that keep calls (and inlining) handle for the return value already.
    val outs =
      if (!called) emptyMap()
      else
        copies.values.associateWith { copy ->
          Var("${copy.name}__theta_tls_out", copy.type).also {
            parseContext.metadata.create(
              it.ref,
              "cType",
              CComplexType.getType(copy.ref, parseContext),
            )
          } as VarDecl<*>
        }
    if (called) {
      outs.forEach { (copy, out) ->
        builder.addParam(copy, ParamDirection.IN)
        builder.addParam(out, ParamDirection.OUT)
      }
    } else copies.values.forEach(builder::addVar)
    val returns =
      outs.map { (copy, out) ->
        StmtLabel(AssignStmt.of(out as VarDecl<Type>, cast(copy.ref, out.type)))
      }
    val finalLoc = builder.finalLoc.orElse(null)
    val inits =
      if (called) emptyList()
      else
        threadLocals
          .filter { it.wrappedVar in copies }
          .map { global ->
            val local = copies[global.wrappedVar]!! as VarDecl<Type>
            StmtLabel(AssignStmt.of(local, cast(global.initValue as Expr<*>, local.type)))
          }
    val edges = builder.getEdges().toList()
    edges.forEach { edge ->
      builder.removeEdge(edge)
      val changed = passCopies(edge.label.changeVars(copies), plan, copies)
      val label =
        if (edge.target == finalLoc && returns.isNotEmpty())
          SequenceLabel(listOf(changed) + returns, changed.metadata)
        else changed
      builder.addEdge(
        if (edge.source == builder.initLoc && inits.isNotEmpty())
          edge.withLabel(SequenceLabel(inits + label, label.metadata))
        else edge.withLabel(label)
      )
    }
    return builder
  }

  /** The thread-locals [builder] uses itself. */
  private fun reached(
    builder: XcfaProcedureBuilder,
    threadLocals: List<XcfaGlobalVar>,
  ): List<VarDecl<*>> {
    val used = builder.getEdges().flatMap { it.label.collectVars() }.toSet()
    return threadLocals.map { it.wrappedVar }.filter { it in used }
  }

  private fun plan(parent: XcfaBuilder, threadLocals: List<XcfaGlobalVar>): Plan {
    val procedures = parent.getProcedures().associateBy { it.name }
    val labels = procedures.mapValues { (_, p) -> p.getEdges().flatMap { it.label.getAllLabels() } }
    val callees =
      labels.mapValues { (_, ls) ->
        ls.filterIsInstance<InvokeLabel>().map { it.name }.filter { it in procedures }.toSet()
      }
    val calledNames = callees.values.flatten().toSet()
    // the thread-locals each procedure reaches, itself or through its callees
    val reach =
      procedures.mapValues { (_, p) -> reached(p, threadLocals).toMutableSet() }.toMutableMap()
    var changed = true
    while (changed) {
      changed = false
      for ((name, cs) in callees) {
        for (c in cs) if (reach.getValue(name).addAll(reach.getValue(c))) changed = true
      }
    }
    val order = threadLocals.map { it.wrappedVar }
    val ordered = reach.mapValues { (_, r) -> order.filter { it in r } }
    val plan =
      calledNames.filter { ordered.getValue(it).isNotEmpty() }.associateWith(ordered::getValue)
    if (plan.isEmpty()) return Plan(ordered, emptySet())
    val started =
      labels.values.flatten().filterIsInstance<StartLabel>().map { it.name }.toSet() +
        parent.getInitProcedures().map { it.first.name }
    plan.keys
      .firstOrNull { it in started }
      ?.let {
        throw UnsupportedFrontendElementException(
          "Thread-local variable used in a procedure that is both called and run as a thread: $it"
        )
      }
    val passed = plan.values.flatten().toSet()
    labels.values
      .flatten()
      .flatMap { it.references }
      .flatMap { ExprUtils.getVars(it) }
      .firstOrNull { it in passed }
      ?.let {
        throw UnsupportedFrontendElementException(
          "Address of a thread-local variable used in a procedure that could not be inlined: " +
            it.name
        )
      }
    return Plan(ordered, plan.keys)
  }

  /** Appends the caller's copies to every call of a procedure that takes them. */
  private fun passCopies(
    label: XcfaLabel,
    plan: Plan,
    copies: Map<VarDecl<*>, VarDecl<*>>,
  ): XcfaLabel =
    when (label) {
      is SequenceLabel ->
        SequenceLabel(label.labels.map { passCopies(it, plan, copies) }, label.metadata)
      is NondetLabel ->
        NondetLabel(label.labels.map { passCopies(it, plan, copies) }.toSet(), label.metadata)
      is InvokeLabel ->
        plan.reach[label.name]
          ?.takeIf { label.name in plan.called }
          ?.let { taken ->
            InvokeLabel(
              label.name,
              label.paramDirs +
                taken.flatMap {
                  val copy = copies.getValue(it).ref
                  listOf(copy to ParamDirection.IN, copy to ParamDirection.OUT)
                },
              label.metadata,
              label.tempLookup,
              label.isLibraryFunction,
            )
          } ?: label
      else -> label
    }
}
