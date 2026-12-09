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
package hu.bme.mit.theta.xcfa.cli.params

import com.beust.jcommander.Parameter
import hu.bme.mit.theta.analysis.expr.refinement.*
import hu.bme.mit.theta.analysis.pred.*
import hu.bme.mit.theta.analysis.ptr.*
import hu.bme.mit.theta.xcfa.analysis.*
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DEFAULT_SEMANTIC_UNROLLINGS
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerCombination
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssGeneralizerKind
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssOriginPostcondition
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssPreconditionHandling
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssQuantifiedPredicates
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssTreeAbstraction
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationConditions
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationMessages
import hu.bme.mit.theta.xcfa.analysis.dss.analysis.DssViolationStorage
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.CutSizeMeasure
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.DEFAULT_CUT_BLOCK_COUNT
import hu.bme.mit.theta.xcfa.analysis.dss.decomposition.DEFAULT_TARGET_BLOCK_COUNT
import hu.bme.mit.theta.xcfa.analysis.por.*
import kotlinx.serialization.Serializable

/** How DSS cuts the input procedure into blocks (see `xcfa-analysis's dss/README.md`). */
enum class DssDecomposition {
  /** CPAchecker's `LINEAR_DECOMPOSITION`: a block boundary at every branch/join point/dead end. */
  LINEAR,
  /** CPAchecker's `MERGE_DECOMPOSITION`: `LINEAR`, then merging down toward two blocks. */
  MERGE,
  /** `MERGE`, then every self-loop block is absorbed into a neighbour. */
  MERGE_ABSORB_SELF_LOOPS,
  /** `MERGE`, then every cycle of the block graph is collapsed into one block. */
  MERGE_ACYCLIC,
  /** `MERGE_ABSORB_SELF_LOOPS`, absorbing a loop with several neighbours too, as port blocks. */
  MERGE_ABSORB_SELF_LOOPS_PORTS,
  /** `MERGE_ACYCLIC`, collapsing a cycle into a block per entry and exit instead, where it can. */
  MERGE_ACYCLIC_PORTS,
  /** A cut into two blocks with the fewest edges between them; cycles between blocks allowed. */
  MIN_CUT,
  /** `MIN_CUT`, then every self-loop block is absorbed into a neighbour. */
  MIN_CUT_ABSORB_SELF_LOOPS,
  /** `MIN_CUT` among cuts with an acyclic block graph only. */
  MIN_CUT_ACYCLIC,
  /** The whole procedure as a single block. */
  NONE,
}

/** Which way DSS runs (see `xcfa-analysis's dss/README.md`). */
enum class DssDirection {
  /** From the entry: postconditions forward, violation conditions backward. */
  FORWARD,
  /** DSS on the reversed program, from the error locations towards the entry. */
  BACKWARD,
  /** Both at once, combined where their conditions and summaries meet. */
  BIDIRECTIONAL,
}

enum class DssExecutor {
  /** One thread per block; uses `Z3:new`, as legacy Z3 is not thread-safe. */
  CONCURRENT,
  /** Deterministic, single-threaded round-robin. */
  SEQUENTIAL,
  /** Every block in a worker process of its own, so any solver can run in parallel. */
  PROCESS,
}

/** What `--dss-cut-on-timeout` starts over after it cuts a block. */
enum class DssCutRestart {
  /** Only the cut block: it is replaced by its pieces and the other blocks keep their state. */
  BLOCK,
  /** The whole run, on the cut block graph. */
  ALL,
}

/** How a checker of [DssConfig.checkerBackends] is picked for a block analysis. */
enum class DssCheckerSelectionMethod {
  /** Cycles the checker list. */
  ROUND_ROBIN,
  /** Always the first checker. */
  PRIORITY,
  /** A block's first analysis runs every checker, later ones start with the fastest. */
  FASTEST,
  /**
   * The last checker is a finisher: only the blocks whose postconditions no block builds on use it,
   * first (forward the last blocks, backward the first ones); the others go by priority.
   */
  FINISHER,
}

/** The abstract domain of the `CEGAR` entries of [DssConfig.checkerBackends]. */
enum class DssCegarDomain(val domain: Domain) {
  PRED_CART(Domain.PRED_CART),
  /** Boolean predicate abstraction: the abstract states may keep disjunctions. */
  PRED_BOOL(Domain.PRED_BOOL),
  /** Tracks the variables of the predicates DSS passes as precision. */
  EXPL(Domain.EXPL),
}

@Serializable
data class DssConfig(
  @Parameter(
    names = ["--dss-decomposition"],
    description = "How to decompose the input procedure into DSS blocks",
  )
  var decomposition: DssDecomposition = DssDecomposition.MERGE,
  @Parameter(
    names = ["--dss-cut-block-count"],
    hidden = true,
    description =
      "MIN_CUT*: the blocks to cut the procedure into (fewer if no such cut exists); with 3, a " +
        "loop can be cut at its head and inside its body",
  )
  var cutBlockCount: Int = DEFAULT_CUT_BLOCK_COUNT,
  @Parameter(
    names = ["--dss-cut-min-share"],
    hidden = true,
    description =
      "MIN_CUT*: the cheapest cut whose smallest block has at least this part (0..0.5) of the " +
        "summed block sizes; the cheapest cut if none has (0: only the cut edges count)",
  )
  var cutMinShare: Double = 0.0,
  @Parameter(
    names = ["--dss-cut-size"],
    hidden = true,
    description =
      "MIN_CUT*: what a block's size is for the balance of a cut: its LOCATIONS, or the LABELS " +
        "on its edges",
  )
  var cutSize: CutSizeMeasure = CutSizeMeasure.LOCATIONS,
  @Parameter(
    names = ["--dss-cut-min-block-size"],
    hidden = true,
    description =
      "MIN_CUT*: a cut with a block smaller than this (by --dss-cut-size) leaves the procedure a " +
        "single block (0: any cut is kept)",
  )
  var cutMinBlockSize: Int = 0,
  @Parameter(
    names = ["--dss-merge-block-count"],
    hidden = true,
    description = "MERGE*: the block count the merging aims for (CPAchecker: 2)",
  )
  var mergeBlockCount: Int = DEFAULT_TARGET_BLOCK_COUNT,
  @Parameter(
    names = ["--dss-internal-error-edges"],
    hidden = true,
    description =
      "LINEAR, MERGE* and MIN_CUT*: edges into the part of the procedure that can only reach an " +
        "error stay " +
        "inside the blocks, instead of ending them, so failing checks add no block boundaries",
    arity = 1,
  )
  var internalErrorEdges: Boolean = false,
  @Parameter(
    names = ["--dss-cut-ports"],
    hidden = true,
    description =
      "MIN_CUT_ACYCLIC: cut along the spine and split every branch region larger than a block " +
        "into one block per arm, recursively (--dss-cut-block-count sets the block size: about " +
        "the procedure's size divided by it); keeps error edges inside the blocks",
    arity = 1,
  )
  var cutPorts: Boolean = false,
  @Parameter(
    names = ["--dss-block-encoding"],
    hidden = true,
    description =
      "Bounded block checkers (BMC, KIND, IMC) take one step per loop-free stretch of a block " +
        "instead of per edge, as --block-encoding does; the block's exit is kept for its " +
        "postcondition",
    arity = 1,
  )
  var blockEncoding: Boolean = false,
  @Parameter(
    names = ["--dss-block-graph-file"],
    hidden = true,
    description =
      "Writes the block graph (each block's ends, successors and edges, by location name) to " +
        "this file as JSON, before the analysis starts",
  )
  var blockGraphFile: String? = null,
  @Parameter(
    names = ["--dss-direction"],
    hidden = true,
    description =
      "FORWARD, BACKWARD (DSS on the reversed program), or BIDIRECTIONAL (both, meeting where " +
        "their conditions intersect)",
  )
  var direction: DssDirection = DssDirection.FORWARD,
  @Parameter(
    names = ["--dss-share-invariants"],
    hidden = true,
    description =
      "--dss-direction BIDIRECTIONAL: conjoin each direction's converged summaries to the other " +
        "direction's preconditions",
    arity = 1,
  )
  var shareInvariants: Boolean = true,
  @Parameter(
    names = ["--dss-checker-backends"],
    description =
      "Comma-separated list of block checker backends (CEGAR, BMC, KIND, IMC, KINDIMC, " +
        "BOUNDED); a failing checker is retried with the next one",
  )
  var checkerBackends: List<Backend> = listOf(Backend.CEGAR),
  @Parameter(
    names = ["--dss-checker-selection"],
    description = "Which of --dss-checker-backends a block analysis starts with",
  )
  var checkerSelection: DssCheckerSelectionMethod = DssCheckerSelectionMethod.PRIORITY,
  @Parameter(
    names = ["--dss-cegar-domain"],
    hidden = true,
    description =
      "Abstract domain of the CEGAR block checkers: PRED_CART, PRED_BOOL, or EXPL tracking the " +
        "variables of the predicates DSS passes as precision",
  )
  var cegarDomain: DssCegarDomain = DssCegarDomain.PRED_CART,
  @Parameter(
    names = ["--dss-cegar-refinement"],
    hidden = true,
    description =
      "Refinement of the CEGAR block checkers, as --refinement (e.g. NWT_WP for the EXPL " +
        "domain; MULTI_SEQ explores fully, so with --dss-violation-conditions GRAPH_PATHS a run " +
        "finds all of a block's error paths)",
  )
  var cegarRefinement: Refinement = Refinement.SEQ_ITP,
  @Parameter(
    names = ["--dss-cegar-search"],
    hidden = true,
    description = "Search strategy of the CEGAR block checkers' abstraction, as --search",
  )
  var cegarSearch: Search = Search.ERR,
  @Parameter(
    names = ["--dss-interpolate-bounded-proofs"],
    hidden = true,
    description =
      "Turn the proofs of the BMC/KIND/IMC block checkers into invariants over the program " +
        "variables by interpolation (otherwise path formulas over fresh variables)",
    arity = 1,
  )
  var interpolateBoundedProofs: Boolean = true,
  @Parameter(names = ["--dss-executor"], description = "How the block analyses are run")
  var executor: DssExecutor = DssExecutor.SEQUENTIAL,
  @Parameter(
    names = ["--dss-max-parallel-blocks"],
    hidden = true,
    description =
      "--dss-executor CONCURRENT: at most this many block analyses run at the same time (0: no " +
        "limit); every block keeps its own thread",
  )
  var maxParallelBlocks: Int = 0,
  @Parameter(
    names = ["--dss-global-predicate-pool"],
    description = "Seed every block's initial precision with every assume condition of the program",
    // Takes a value, so runs that pass `--dss-global-predicate-pool false` keep working
    arity = 1,
  )
  var globalPredicatePool: Boolean = false,
  @Parameter(
    names = ["--dss-reset-precision"],
    description =
      "Start every block analysis with the initial precision instead of the received one",
  )
  var resetPrecisionForEveryRun: Boolean = false,
  @Parameter(
    names = ["--dss-reuse-block-precision"],
    description =
      "Also start every CEGAR block analysis with the predicates of the block's earlier analyses",
  )
  var reuseBlockPrecision: Boolean = false,
  @Parameter(
    names = ["--dss-start-state-atoms"],
    hidden = true,
    description =
      "Add the atoms of a block run's start state (its precondition and restrictions) to the " +
        "run's precision. CPAchecker adds none: with false, --dss-reset-precision and no " +
        "--dss-global-predicate-pool, every run starts from the empty precision as there",
    arity = 1,
  )
  var startStateAtoms: Boolean = true,
  @Parameter(
    names = ["--dss-tree-postcondition"],
    hidden = true,
    description =
      "Compute a CEGAR block's postcondition from the paths of its reachability tree, abstracted " +
        "onto the block's predicates once at the exit, instead of from the abstract exit states",
  )
  var treePostcondition: Boolean = false,
  @Parameter(
    names = ["--dss-tree-exit-paths"],
    hidden = true,
    description =
      "With --dss-tree-postcondition, every exit node of the tree keeps its own exact path, also " +
        "when it covers or is covered by another exit node, so paths meeting at the block's exit " +
        "are not abstracted there",
  )
  var treeExitPaths: Boolean = false,
  @Parameter(
    names = ["--dss-tree-abstraction"],
    hidden = true,
    description =
      "With --dss-tree-postcondition, how an exit path is abstracted onto the block's predicates: " +
        "CARTESIAN (each predicate or its negation) or BOOLEAN (a disjunction of predicate cubes)",
  )
  var treeAbstraction: DssTreeAbstraction = DssTreeAbstraction.CARTESIAN,
  @Parameter(
    names = ["--dss-violation-conditions"],
    hidden = true,
    description =
      "How a block builds the violation conditions it sends: ALL_PATHS (one exact condition over " +
        "all of its paths; blocks with a cycle use PATHS) or PATHS (one per error path found, " +
        "accumulated, as CPAchecker's paper version) or GRAPH_PATHS (PATHS with one condition " +
        "per feasible target of a CEGAR block checker's reachability graph; an acyclic block whose " +
        "graph covers a path to a target sends its exact conditions instead)",
  )
  var violationConditions: DssViolationConditions = DssViolationConditions.ALL_PATHS,
  @Parameter(
    names = ["--dss-known-path-search"],
    hidden = true,
    description =
      "With per-path violation conditions, rerun a block whose run found only known error paths " +
        "with those paths excluded, to find another one. CPAchecker has no such search; without " +
        "it, a block whose runs keep finding refuted paths sends nothing new, so its other error " +
        "paths can be missed (a SAFE verdict may be unsound)",
    arity = 1,
  )
  var knownPathSearch: Boolean = true,
  @Parameter(
    names = ["--dss-violation-messages"],
    hidden = true,
    description =
      "How blocks with per-path violation conditions send them: DISJUNCTION (one message with " +
        "every path found so far, which replaces the sender's earlier one) or PER_PATH (one " +
        "message per new path, which the predecessor adds to the earlier ones and analyzes " +
        "alone, as CPAchecker does)",
  )
  var violationMessages: DssViolationMessages = DssViolationMessages.DISJUNCTION,
  @Parameter(
    names = ["--dss-violation-storage"],
    hidden = true,
    description =
      "Which received violation conditions a block keeps: SENDER (per sender; a new " +
        "precondition is analyzed under all of them at once) or ORIGIN (as CPAchecker: by the " +
        "edges of each condition's path, skipping one whose path includes a kept one's; a new " +
        "precondition reruns the block under each). ORIGIN needs " +
        "--dss-violation-messages PER_PATH and --dss-violation-conditions PATHS or GRAPH_PATHS",
  )
  var violationStorage: DssViolationStorage = DssViolationStorage.SENDER,
  @Parameter(
    names = ["--dss-origin-postcondition"],
    hidden = true,
    description =
      "With --dss-violation-storage ORIGIN, the run a new precondition's postcondition comes " +
        "from: KEPT_CONDITIONS (under all kept violation conditions) or NO_CONDITIONS (without " +
        "them, as CPAchecker; needs --dss-reset-precision, without which loops do not converge)",
  )
  var originPostcondition: DssOriginPostcondition = DssOriginPostcondition.KEPT_CONDITIONS,
  @Parameter(
    names = ["--dss-precondition-handling"],
    hidden = true,
    description =
      "When a block reruns on a new precondition: THETA (the union of its states changed; runs " +
        "from every stored one, and from top while a predecessor is silent) or CPACHECKER (it " +
        "does not imply the sender's stored one; loop predecessors are forgotten when the rest " +
        "change; runs from the stored ones once every predecessor has sent and every loop " +
        "predecessor is stable, from top before). CPACHECKER needs " +
        "--dss-violation-storage ORIGIN",
  )
  var preconditionHandling: DssPreconditionHandling = DssPreconditionHandling.THETA,
  @Parameter(
    names = ["--dss-new-origin-from-top"],
    hidden = true,
    description =
      "With --dss-violation-storage ORIGIN, a violation condition with a new origin, in a block " +
        "with predecessors in its loop, is analyzed from top for the violation conditions it " +
        "sends, as CPAchecker's seenPrefixes",
  )
  var newOriginFromTop: Boolean = false,
  @Parameter(
    names = ["--dss-generalizers"],
    hidden = true,
    description =
      "Comma-separated generalizers of the received violation conditions (GSPACER, SEMANTIC); " +
        "before each block analysis, their generalization is tried as a probe, never sent or " +
        "reported. None by default",
  )
  var generalizers: List<DssGeneralizerKind> = emptyList(),
  @Parameter(
    names = ["--dss-generalize-violations"],
    hidden = true,
    description = "The same as adding GSPACER to --dss-generalizers",
  )
  var generalizeViolations: Boolean = false,
  @Parameter(
    names = ["--dss-generalizer-combination"],
    hidden = true,
    description =
      "How several --dss-generalizers (and --dss-conjecture-generalizers) give one " +
        "generalization: FIRST with a candidate, the UNION of all, or a CHAIN where each weakens " +
        "the previous result",
  )
  var generalizerCombination: DssGeneralizerCombination = DssGeneralizerCombination.FIRST,
  @Parameter(
    names = ["--dss-generalization-gas"],
    hidden = true,
    description =
      "Failed probes per sender (GSPACER: per sender and condition shape) before it is no " +
        "longer generalized",
  )
  var generalizationGas: Int = 2,
  @Parameter(
    names = ["--dss-semantic-unrollings"],
    hidden = true,
    description =
      "SEMANTIC probes in a block with an internal cycle: a candidate is checked along the paths " +
        "through at most this many of its back edges (0: no SEMANTIC probes there)",
  )
  var semanticUnrollings: Int = DEFAULT_SEMANTIC_UNROLLINGS,
  @Parameter(
    names = ["--dss-conjecture-invariants"],
    hidden = true,
    description =
      "Conjecture invariants from violation conditions that keep drifting at a block boundary; " +
        "the blocks check them, and a broken one is retracted (FORWARD or BACKWARD, not PROCESS)",
  )
  var conjectureInvariants: Boolean = false,
  @Parameter(
    names = ["--dss-conjecture-gas"],
    hidden = true,
    description =
      "--dss-conjecture-invariants: retracted conjectures per location before it gets no more",
  )
  var conjectureGas: Int = 2,
  @Parameter(
    names = ["--dss-block-local-pool"],
    hidden = true,
    description =
      "Seed a block's initial precision only with the --dss-global-predicate-pool conditions " +
        "over at least one variable of the block",
  )
  var blockLocalPool: Boolean = false,
  @Parameter(
    names = ["--dss-checker-budget"],
    description =
      "Milliseconds a block checker runs before the next one takes its turn; the budget grows " +
        "4-fold after every round of the block checkers (0: a checker runs until it ends). " +
        "Needs --dss-checker-selection PRIORITY",
  )
  var checkerBudgetMs: Long = 0,
  @Parameter(
    names = ["--dss-cut-on-timeout"],
    hidden = true,
    description =
      "With --dss-checker-budget: a block that every checker runs out of its budget on is cut " +
        "into smaller blocks, and DSS starts over",
  )
  var cutOnTimeout: Boolean = false,
  @Parameter(
    names = ["--dss-cut-strategy"],
    hidden = true,
    description =
      "--dss-cut-on-timeout: the --dss-decomposition that cuts a block, applied to the block " +
        "alone (default: --dss-decomposition itself, MIN_CUT_ABSORB_SELF_LOOPS for NONE, which " +
        "cuts nothing)",
  )
  var cutStrategy: DssDecomposition? = null,
  @Parameter(
    names = ["--dss-cut-restart"],
    hidden = true,
    description =
      "--dss-cut-on-timeout: BLOCK replaces only the cut block by its pieces (FORWARD or " +
        "BACKWARD, SEQUENTIAL, without conjectures or a FINISHER; else ALL), ALL starts the run over",
  )
  var cutRestart: DssCutRestart = DssCutRestart.BLOCK,
  @Parameter(
    names = ["--dss-solver"],
    description =
      "Solver of the block checkers and of DSS's own queries (default: Z3, or Z3:new for " +
        "--dss-executor CONCURRENT)",
  )
  var solver: String? = null,
  @Parameter(
    names = ["--dss-fallback-solver"],
    description = "A block checker that fails with --dss-solver is retried once with this solver",
  )
  var fallbackSolver: String? = null,
  @Parameter(
    names = ["--dss-quantified-predicates"],
    description =
      "Quantifiers in a block checker's proof (from Z3:new interpolants): KEEP them, retry DSS's " +
        "own failing queries on --dss-fallback-solver (FALLBACK), weaken them away (DROP), or " +
        "eliminate them with Z3 and weaken away the rest (ELIMINATE)",
  )
  var quantifiedPredicates: DssQuantifiedPredicates = DssQuantifiedPredicates.KEEP,
  @Parameter(
    names = ["--dss-quantified-exclusions"],
    hidden = true,
    description =
      "A known error path whose condition cannot be freed of auxiliary variables is excluded by " +
        "an existentially quantified formula instead of by its instances (needs a solver that " +
        "takes quantifiers, e.g. Z3)",
  )
  var quantifiedExclusions: Boolean = false,
  @Parameter(
    names = ["--dss-nonlinear-solver"],
    description =
      "Solver used in place of --dss-solver for a program with nonlinear integer arithmetic and " +
        "neither floats nor bitwise operations; --dss-solver is then the fallback solver",
  )
  var nonlinearSolver: String? = null,
  @Parameter(
    names = ["--dss-expl-checker"],
    description = "Add an EXPL CEGAR block checker after --dss-checker-backends",
  )
  var explChecker: Boolean = false,
  @Parameter(
    names = ["--dss-conjecture-generalizers"],
    hidden = true,
    description =
      "--dss-conjecture-invariants: comma-separated generalizers that propose the conjectures " +
        "(GSPACER, SEMANTIC), combined by --dss-generalizer-combination",
  )
  var conjectureGeneralizers: List<DssGeneralizerKind> = listOf(DssGeneralizerKind.GSPACER),
  @Parameter(names = ["--dss-worker-port"], hidden = true) var workerPort: Int = 0,
  @Parameter(names = ["--dss-worker-index"], hidden = true) var workerIndex: Int = 0,
  @Parameter(names = ["--dss-worker-blocks"], hidden = true)
  var workerBlocks: List<String> = emptyList(),
  /** The blocks cut so far, in order, so that a worker's block graph is the main process's. */
  @Parameter(names = ["--dss-worker-cuts"], hidden = true)
  var workerCuts: List<String> = emptyList(),
) : SpecBackendConfig

/** The cex monitor's registry is global, so concurrent checkers must go without it. */
fun getDefaultPredCegarConfig(
  domain: Domain = Domain.PRED_CART,
  solver: String? = null,
  cexMonitor: CexMonitorOptions = CexMonitorOptions.DISABLE,
  refinement: Refinement = Refinement.SEQ_ITP,
): XcfaConfig<SpecFrontendConfig, SpecBackendConfig> {
  val config = XcfaConfig<SpecFrontendConfig, SpecBackendConfig>()
  config.backendConfig.createSpecConfig()
  val cegarConfig = config.backendConfig.specConfig as CegarConfig
  cegarConfig.abstractorConfig.domain = domain
  cegarConfig.refinerConfig.refinement = refinement
  // The counterexample monitor is not implemented for MULTI_SEQ
  cegarConfig.cexMonitor =
    if (refinement == Refinement.MULTI_SEQ) CexMonitorOptions.DISABLE else cexMonitor
  if (solver != null) {
    cegarConfig.abstractorConfig.abstractionSolver = solver
    cegarConfig.refinerConfig.refinementSolver = solver
  }
  return config
}
