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
package hu.bme.mit.theta.xcfa.cli.checkers

import hu.bme.mit.theta.analysis.Trace
import hu.bme.mit.theta.analysis.algorithm.SafetyChecker
import hu.bme.mit.theta.analysis.algorithm.SafetyResult
import hu.bme.mit.theta.analysis.expl.ExplPrec
import hu.bme.mit.theta.analysis.expl.ExplState
import hu.bme.mit.theta.analysis.pred.PredPrec
import hu.bme.mit.theta.analysis.ptr.PtrPrec
import hu.bme.mit.theta.analysis.ptr.PtrState
import hu.bme.mit.theta.analysis.unit.UnitPrec
import hu.bme.mit.theta.common.logging.Logger
import hu.bme.mit.theta.core.type.abstracttype.AbstractExprs.Eq
import hu.bme.mit.theta.core.utils.ExprUtils
import hu.bme.mit.theta.frontend.ParseContext
import hu.bme.mit.theta.graphsolver.patterns.constraints.MCM
import hu.bme.mit.theta.xcfa.analysis.XcfaAction
import hu.bme.mit.theta.xcfa.analysis.XcfaPrec
import hu.bme.mit.theta.xcfa.analysis.XcfaState
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.CheckerFactory
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DeadlineSolverManager
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerRoster
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationConditions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.FastestCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.FinisherCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.PriorityCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.RoundRobinCheckerSelectionStrategy
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.XcfaChecker
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.collectPreds
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.getPredPrec
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.hasQuantifier
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.isDssControlFlow
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withQuantifierFreePrecondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.withSolverConstructionLock
import hu.bme.mit.theta.xcfa.analysis.proof.LocationInvariants
import hu.bme.mit.theta.xcfa.cli.params.Backend
import hu.bme.mit.theta.xcfa.cli.params.BoundedConfig
import hu.bme.mit.theta.xcfa.cli.params.CegarConfig
import hu.bme.mit.theta.xcfa.cli.params.CexMonitorOptions
import hu.bme.mit.theta.xcfa.cli.params.DssCegarDomain
import hu.bme.mit.theta.xcfa.cli.params.DssCheckerSelectionMethod
import hu.bme.mit.theta.xcfa.cli.params.DssConfig
import hu.bme.mit.theta.xcfa.cli.params.DssExecutor
import hu.bme.mit.theta.xcfa.cli.params.SpecBackendConfig
import hu.bme.mit.theta.xcfa.cli.params.SpecFrontendConfig
import hu.bme.mit.theta.xcfa.cli.params.XcfaConfig
import hu.bme.mit.theta.xcfa.cli.params.getDefaultPredCegarConfig
import hu.bme.mit.theta.xcfa.model.XCFA

/**
 * The block checkers of [dssConfig], in roster order: `--dss-checker-backends`, then the EXPL
 * checker. With a budget they run on [DeadlineSolverManager] solvers; with a fallback solver each
 * is retried once on it.
 */
internal fun blockCheckers(
  dssConfig: DssConfig,
  solver: String,
  checkerFor: (backend: Backend, domain: DssCegarDomain, blockSolver: String?) -> CheckerFactory,
): List<CheckerFactory> {
  val budgeted = dssConfig.checkerBudgetMs > 0
  fun blockSolver(name: String): String {
    if (!budgeted) return name
    DeadlineSolverManager.ensureRegistered(name)
    return DeadlineSolverManager.nameFor(name)
  }
  val primary = if (budgeted) blockSolver(solver) else dssConfig.solver
  val fallback = dssConfig.fallbackSolver?.let(::blockSolver)
  val entries =
    dssConfig.checkerBackends.map { it to dssConfig.cegarDomain } +
      listOfNotNull((Backend.CEGAR to DssCegarDomain.EXPL).takeIf { dssConfig.explChecker })
  return entries.map { (backend, domain) ->
    val main = checkerFor(backend, domain, primary)
    if (fallback == null) main else withSolverFallback(main, checkerFor(backend, domain, fallback))
  }
}

/** Points every solver of a bounded checker's config at [solver]. */
internal fun XcfaConfig<*, *>.useSolver(solver: String) {
  val bounded = backendConfig.specConfig as BoundedConfig
  bounded.bmcConfig.bmcSolver = solver
  bounded.indConfig.indSolver = solver
  bounded.itpConfig.itpSolver = solver
}

/**
 * [primary], and if it throws, [fallback] once; a budget overrun or an interruption is passed on,
 * as the budget belongs to the block analysis, not to the solver.
 *
 * The fallback gets the block without quantifiers in its precondition and its precision: they come
 * from `Z3:new` interpolants, and a fallback solver without quantifiers (MathSAT) fails on them. A
 * weaker precondition and a smaller precision keep the block's result sound
 * ([withQuantifierFreePrecondition]).
 */
internal fun withSolverFallback(primary: CheckerFactory, fallback: CheckerFactory): CheckerFactory =
  { xcfa ->
    val first = primary(xcfa)
    object : XcfaChecker {
      override fun check() = attempt({ it.check() }, { it.check() })

      override fun check(input: XcfaPrec<*>?) =
        attempt({ it.check(input) }, { it.check(withoutQuantifiedPredicates(input)) })

      private fun <R> attempt(run: (XcfaChecker) -> R, rerun: (XcfaChecker) -> R): R =
        try {
          run(first)
        } catch (e: Exception) {
          if (e.isDssControlFlow()) throw e
          val second = withSolverConstructionLock { fallback(withQuantifierFreePrecondition(xcfa)) }
          try {
            rerun(second)
          } catch (f: Exception) {
            f.addSuppressed(e)
            throw f
          }
        }
    }
  }

/** [prec] without its quantified predicates; other precisions are returned as they are. */
internal fun withoutQuantifiedPredicates(prec: XcfaPrec<*>?): XcfaPrec<*>? {
  val ptr = prec?.p as? PtrPrec<*> ?: return prec
  val pred = ptr.innerPrec as? PredPrec ?: return prec
  if (pred.preds.none(::hasQuantifier)) return prec
  val kept = PredPrec.of(pred.preds.filterNot(::hasQuantifier))
  return XcfaPrec(PtrPrec(kept, ptr.set, ptr.smth), prec.noPop)
}

/**
 * The checker roster of a DSS run: [blockCheckers] for [dssConfig], built as `--backend` would
 * build them, and handed out by `--dss-checker-selection`. With [termination], each checks that its
 * block terminates first ([checkingTermination]).
 */
internal fun dssCheckerRoster(
  dssConfig: DssConfig,
  mcm: MCM,
  parseContext: ParseContext,
  logger: Logger,
  termination: Boolean,
): DssCheckerRoster {
  val solver = dssConfig.effectiveSolver
  val blockLogger = BlockAnalysisLogger(logger)
  // The counterexample monitor's registry is global: only concurrent block checkers go without it
  val cexMonitor =
    if (dssConfig.executor == DssExecutor.CONCURRENT) CexMonitorOptions.DISABLE
    else CexMonitorOptions.CHECK
  val checkers =
    blockCheckers(dssConfig, solver) { backend, domain, blockSolver ->
        val blockConfig =
          if (backend == Backend.CEGAR)
            getDefaultPredCegarConfig(
                domain.domain,
                blockSolver ?: solver,
                cexMonitor,
                dssConfig.cegarRefinement,
              )
              .also { config ->
                (config.backendConfig.specConfig as CegarConfig).abstractorConfig.search =
                  dssConfig.cegarSearch
              }
          else
            getDefaultConfig(backend).also { config ->
              blockSolver?.let { config.useSolver(it) }
              val bounded = config.backendConfig.specConfig as BoundedConfig
              // Postconditions and witness invariants must be over program variables
              bounded.interpolateProof = dssConfig.interpolateBoundedProofs
              // The block's exit must survive the encoding: its states are the postcondition
              bounded.blockEncoding = dssConfig.blockEncoding
              bounded.blockEncodingKeepsExits = dssConfig.blockEncoding
            }
        return@blockCheckers { blockXcfa: XCFA ->
          if (backend == Backend.CEGAR) {
            val cegar =
              getCegarChecker(
                blockXcfa,
                mcm,
                parseContext,
                blockConfig,
                blockLogger,
                keepProofTree =
                  dssConfig.treePostcondition ||
                    dssConfig.violationConditions == DssViolationConditions.GRAPH_PATHS,
              )
            if (domain == DssCegarDomain.EXPL) adaptExplChecker(cegar) else cegar
          } else
            adaptBoundedChecker(
              getBoundedChecker(blockXcfa, parseContext, blockConfig, blockLogger)
            )
        }
      }
      .let { factories ->
        if (!termination) factories
        else factories.map { checkingTermination(it, solver, parseContext, mcm, blockLogger) }
      }
  val selectionStrategy: DssCheckerSelectionStrategy =
    when (dssConfig.checkerSelection) {
      DssCheckerSelectionMethod.ROUND_ROBIN -> RoundRobinCheckerSelectionStrategy()
      DssCheckerSelectionMethod.PRIORITY -> PriorityCheckerSelectionStrategy()
      DssCheckerSelectionMethod.FASTEST -> FastestCheckerSelectionStrategy()
      DssCheckerSelectionMethod.FINISHER -> FinisherCheckerSelectionStrategy()
    }
  return DssCheckerRoster(checkers, selectionStrategy, dssConfig.checkerBudgetMs)
}

/** The default [XcfaConfig] of [backend], as `--backend` [backend] would build it. */
private fun getDefaultConfig(backend: Backend): XcfaConfig<*, *> {
  val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
  config.backendConfig.backend = backend
  config.backendConfig.createSpecConfig()
  return config
}

/**
 * Runs an EXPL CEGAR checker on DSS's predicate precisions: it tracks their variables, and reports
 * its final precision as one `v = v` atom per tracked variable.
 */
fun adaptExplChecker(inner: XcfaChecker): XcfaChecker =
  object : XcfaChecker {
    // The no-argument check lets the checker use its own initial precision; check(null) does not
    override fun check() = reportTrackedVars(inner.check())

    override fun check(input: XcfaPrec<*>?) =
      reportTrackedVars(
        inner.check(
          input?.let {
            XcfaPrec(PtrPrec(ExplPrec.of(ExprUtils.getVars(it.collectPreds())), emptySet()))
          }
        )
      )
  }

private fun reportTrackedVars(
  result: SafetyResult<LocationInvariants, Trace<XcfaState<PtrState<*>>, XcfaAction>>
): SafetyResult<LocationInvariants, Trace<XcfaState<PtrState<*>>, XcfaAction>> {
  val tracked =
    ((result.prec.orElse(null) as? XcfaPrec<*>)?.p as? PtrPrec<*>)?.innerPrec as? ExplPrec
      ?: return result
  val prec = getPredPrec(tracked.vars.map { Eq(it.ref, it.ref) }.toSet())
  val stats = result.stats.orElse(null)
  return when {
    result.isSafe -> SafetyResult.safe(result.proof, stats, prec)
    result.isUnsafe -> SafetyResult.unsafe(result.asUnsafe().cex, result.proof, stats, prec)
    else -> result
  }
}

/** Discards the initial precision; the unchecked cast is safe, as the trace is only read. */
@Suppress("UNCHECKED_CAST")
private fun adaptBoundedChecker(
  inner:
    SafetyChecker<LocationInvariants, Trace<XcfaState<PtrState<ExplState>>, XcfaAction>, UnitPrec>
): XcfaChecker = SafetyChecker { _ ->
  inner.check() as SafetyResult<LocationInvariants, Trace<XcfaState<PtrState<*>>, XcfaAction>>
}

/** Demotes block analysis output, so their `SafetyResult` lines aren't taken as the verdict. */
private class BlockAnalysisLogger(private val delegate: Logger) : Logger {
  override fun write(level: Logger.Level, pattern: String, vararg objects: Any?): Logger {
    val demoted =
      when {
        level == Logger.Level.DISABLE -> level
        level <= Logger.Level.SUBSTEP -> Logger.Level.DETAIL
        else -> Logger.Level.VERBOSE
      }
    delegate.write(demoted, pattern, *objects)
    return this
  }
}
