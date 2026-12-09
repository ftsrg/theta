# Distributed Summary Synthesis (DSS)

A port of CPAchecker's distributed summary synthesis (package
`org.sosy_lab.cpachecker.core.algorithm.distributed_summaries`, ported against commit
`2749ad7234`) to Theta's XCFA. Paper: D. Beyer, M. Kettl, T. Lemberger, *Decomposing Software
Verification using Distributed Summary Synthesis*, FSE 2024. Where CPAchecker and the paper
disagree, Theta follows CPAchecker.

## Algorithm

The procedure is cut into **blocks** (one entry, one exit location); every block is analyzed by its
own actor, which talks to the others only through messages:

* a **postcondition** over-approximates the states at a block's exit and is sent to the successors,
  which use it as their precondition;
* a **violation condition** is the weakest precondition, at a block's entry, of reaching an error
  location (or a successor's violation condition) inside the block; it is sent to the predecessors,
  which try to refute it under their own preconditions.

A violation condition reported by the **root** block means UNSAFE; quiescence of the network
means SAFE. Each block is extracted into a standalone XCFA and checked by an ordinary Theta checker
(predicate CEGAR by default).

## Running

```
theta-xcfa-cli --input program.c --backend DSS [--dss-... options]
```

Only single-procedure programs and error-location reachability are supported.

| Option | Default | Meaning |
|---|---|---|
| `--dss-decomposition` | `MERGE` | `LINEAR`, `MERGE` (CPAchecker's default), `NONE` (single block), and the Theta-only `MERGE_ABSORB_SELF_LOOPS`, `MERGE_ACYCLIC`, `MERGE_ABSORB_SELF_LOOPS_PORTS`, `MERGE_ACYCLIC_PORTS`, `MIN_CUT`, `MIN_CUT_ABSORB_SELF_LOOPS`, `MIN_CUT_ACYCLIC` |
| `--dss-checker-backends` | `CEGAR` | Block checkers, as `--backend` values: `CEGAR` (predicate Cartesian), `BMC`, `KIND`, `IMC`, `KINDIMC`, `BOUNDED`; a failing checker is retried with the next one |
| `--dss-checker-selection` | `PRIORITY` | `PRIORITY` (first entry, the others as fallbacks), `ROUND_ROBIN`, `FASTEST` (per block, after trying all once), `FINISHER` (the last entry runs first on the blocks without successors) |
| `--dss-expl-checker` | off | Add an `EXPL` `CEGAR` checker after `--dss-checker-backends` |
| `--dss-checker-budget` | `0` | Milliseconds each checker gets in turn, 4-fold after every round (`0`: no budget); needs `PRIORITY` |
| `--dss-executor` | `SEQUENTIAL` | `SEQUENTIAL`, `CONCURRENT` (one thread per block, uses `Z3:new`), `PROCESS` (one worker process per block) |
| `--dss-solver` | `Z3` | Solver of the block checkers and of DSS's own queries (`Z3:new` for `CONCURRENT`) |
| `--dss-fallback-solver` | none | A block checker that throws is retried once with this solver |
| `--dss-nonlinear-solver` | none | Replaces `--dss-solver` for nonlinear integer programs without floats or bitwise operations; `--dss-solver` then becomes the fallback |
| `--dss-quantified-predicates` | `KEEP` | Quantifiers in a checker's proof (`Z3:new` interpolants): `KEEP`, `FALLBACK` (retry DSS's failing queries on the fallback solver), `DROP` (weaken them away), `ELIMINATE` (Z3 quantifier elimination, then `DROP`) |
| `--dss-global-predicate-pool` | `false` | Seed every block's precision with all assume conditions of the program |
| `--dss-reset-precision` | off | Start every analysis with the initial precision (CPAchecker's `resetPrecisionForEveryRun`) |
| `--dss-reuse-block-precision` | off | Add the predicates of a block's earlier CEGAR runs to its next runs |

A checker over its budget is stopped by a watchdog that interrupts its solver call (`DssBudget.kt`)
and retried in the next round, so a block never counts as safe unless some checker finished it.

The executor defaults to `SEQUENTIAL` because the default legacy Z3 binding crashes natively when
used by several threads. `Z3:new` is thread-safe, but its interpolation fails on some C arithmetic.
`PROCESS` runs any solver in parallel, at the price of one JVM per worker.

### Experimental (hidden) options

These are for benchmarking and may change: `--dss-direction BACKWARD|BIDIRECTIONAL` (DSS on the
reversed program, `ProgramReversal.kt`, or both directions meeting in `DssMeetingActor`),
`--dss-generalizers` (probes with generalized violation conditions, `Generalizers.kt`),
`--dss-conjecture-invariants` (`DssConjectureActor`), `--dss-cut-on-timeout` (cut a block that
every checker times out on, `BlockCut.kt`), `--dss-tree-postcondition` (a CEGAR block's
postcondition from the paths of its ARG, abstracted onto the block's predicates once at the exit,
like CPAchecker's block abstraction; `TreePostcondition.kt`; with `--dss-tree-exit-paths`, paths
meeting at the exit keep their own exact paths; `--dss-tree-abstraction BOOLEAN` abstracts them
onto predicate cubes instead of single predicates), `--dss-cegar-domain` (`PRED_CART`, `PRED_BOOL`,
`EXPL`), `--dss-violation-conditions PATHS` (per-path violation conditions for every block,
accumulated, as CPAchecker's paper version builds them; by default only blocks with a cycle use
them; `GRAPH_PATHS` takes one per feasible target node of a CEGAR block's last ARG, not only the
counterexample's, as CPAchecker reports a path to every target state; a path through a covered node
continues in its covering node's subtree, and an acyclic block with such a path sends its exact
conditions over all paths instead, as CPAchecker's path formulas merge them), `--dss-cegar-refinement
MULTI_SEQ` (CEGAR blocks explore fully, so that ARG has every target), `--dss-known-path-search
false` (no rerun with the known paths excluded when a run finds only those, as in CPAchecker; a
block's other error paths can then be missed), `--dss-violation-messages PER_PATH` (one message
per new path, which the predecessor adds to the sender's earlier ones and analyzes alone, as
CPAchecker does; a new precondition is still analyzed under all of them at once),
`--dss-violation-storage ORIGIN` (with PER_PATH: received conditions kept by the edges of their
path, as CPAchecker's `DCPAAlgorithm.errors`, and a new precondition reruns the block once under
each; the postcondition comes from a run under all of them, or, with `--dss-origin-postcondition
NO_CONDITIONS` and `--dss-reset-precision`, from a run without them, as in CPAchecker),
`--dss-precondition-handling CPACHECKER` (with ORIGIN: CPAchecker's rules for when a block
reruns, from which states, and when it may send, `DssPreconditionHandling`),
`--dss-new-origin-from-top` (with ORIGIN: a condition with a new origin, in a block with loop
predecessors, gets its violation conditions from a run from top, as CPAchecker's `seenPrefixes`),
`--dss-start-state-atoms false` (no atoms of the start state in a run's
precision; with `--dss-reset-precision` and no global pool, every run starts from the empty
precision, as in CPAchecker), and their tuning flags.

## Packages

* `dss.decomposition` — `Block`, `BlockGraph`, the decompositions and the block cut.
* `dss.analysis` — block extraction (`extractBlockXcfa`), violation conditions
  (`computeViolationCondition`, `DssAuxVars`), postconditions, solver-backed operators,
  precisions, the checker roster, the program reversal (and the backward block ids,
  `forwardBlockIdOf`), violation generalization (`LinearCubes.kt` normal form).
* `dss.actor` — the actor network: `DssBlockActor` + `PredicateBlockBehavior` (CPAchecker's
  `DssBlockAnalysis`, with its parts: condition stores, path tracker, conjecture participant,
  witness recorder), observer, quiescence monitor, executors (`DssWireFormat.kt` for `PROCESS`),
  witnesses.
* `xcfa-cli` — `--backend DSS`: `ConfigToDssChecker.kt` (the run), `DssConfigs.kt` (option
  validation, block options, decompositions), `DssBlockGraphs.kt` (graphs and cuts),
  `DssBlockCheckers.kt` (the checker roster), `DssConfig`.

Checkers are injected as `(XCFA) -> XcfaChecker`, so these packages do not depend on `xcfa-cli`.

## Differences from CPAchecker

* **Standalone block programs instead of `BlockCPA`.** Theta's checkers abstract at every location,
  so a postcondition can be coarser than CPAchecker's with the same predicates. A loop head that is
  both entry and exit of a block gets separate entry and exit clones; no ghost edges are needed.
* **One counterexample instead of an ARG.** Violation conditions are computed from the block's own
  paths, covering all of its targets at once. The postcondition of an unsafe run comes from a second
  run without targets; with `--dss-precondition-handling CPACHECKER` there is none, as CPAchecker
  sends no postcondition from an analysis that reaches a target.
* **Blocks with an internal cycle** (Theta-only decompositions) get per-path violation conditions:
  the weakest precondition along each counterexample, accumulated as a disjunction (one message per
  path with `--dss-violation-messages PER_PATH`).
* **Postconditions abstract at every location** by default; `--dss-tree-postcondition` abstracts
  only at the exit, from the exact paths of the ARG since the nearest covering node.
* **Precision** is the set of atoms of the reached states plus the start precision, not
  location-specific; the start state's own atoms are added too, unless `--dss-start-state-atoms
  false`.
* **Valid postconditions are normalized to `true`**, and non-top start states are analyzed first.
* **A sender's repeated postcondition is detected by its union**, not state by state: Theta's
  predicate states are not canonical, so the same entry states can arrive split differently.
* **A violation condition reached from top is always reported**, also when it was sent before: the
  predecessor replaces its stored condition with each new one, so suppressing it would lose it.
* **Witnesses**: correctness witnesses from the block invariants, violation witnesses stitched along
  the violation conditions. CPAchecker's DSS reports none. An UNSAFE whose path cannot be stitched
  is reported as unknown.

## Soundness and termination

Violation conditions are exact (no abstraction), so UNSAFE is sound; bounded checkers may miss a
target but never invent one. SAFE relies on the stored preconditions covering the reachable entry
states. As in CPAchecker's `AlwaysReplacePreconditionHandler`, a postcondition replaces everything
stored from its sender, every analysis starts from all stored preconditions, and a predecessor that
has not sent anything yet counts as top; a block stops only when a sender repeats its states.

Termination is not guaranteed, in CPAchecker either: a loop block can keep refuting ever longer
violation conditions while refinement finds new predicates.

## Properties

Blocks search for error locations, so a property is checked once a pass rewrites it to error-location
reachability. Assertions are rewritten by the frontend, before the decomposition. Memory safety and
overflow are rewritten on the finished blocks (`decomposition/BlockInstrumentation.kt`): with
`--backend DSS` the frontend leaves their checks out (`XcfaProperty.instrumentPerBlock`), and DSS
runs those passes, and the memory-model passes after them, on each block of the block graph. The
checks then do not shape the decomposition, and the error locations they add lie inside the blocks,
whose own violation conditions start there. The whole-program part of memory safety (the ghost variables, the
redirection of `reach_error`) still runs in the frontend, so the ghosts are shared by every block.
A portfolio's DSS step gets the portfolio's program, which has the checks already.

Termination is a liveness check (`LIVENESS_CEGAR`) of each block from its start states, before its
reachability check. It needs a block graph without cycles, every loop inside one block (e.g.
`MERGE_ACYCLIC` or `NONE`): then the program terminates if every block does. A block that may not
terminate, or that the liveness check cannot decide, gives an unknown verdict, as no condition is
sent back for it.

## Known limitations

* Error-location reachability and termination only: other properties are supported when a pass
  rewrites them to it (assertions, overflow, memory safety), the rest are rejected. Termination is
  never UNSAFE.
* Memory safety, overflow and termination need `--dss-direction FORWARD`; per-block checks refuse
  port-block decompositions, and termination refuses `--dss-cut-on-timeout`.
* Single procedure only; labels without a weakest-precondition rule (calls, memory operations,
  fences) make the block analysis fail.
* A solver query DSS itself cannot decide gives an unknown verdict.
* Witness invariants appear only at C statements that start an XCFA edge, and keep only integer and
  Boolean conjuncts over the variables in scope there.
