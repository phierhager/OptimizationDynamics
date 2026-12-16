# Cycle 10 validation — sharp causal PEP and exact uniform policies

16 December 2026. Research worktree:
/workspace/OptimizationDynamics-frontier, branch codex/resource-frontier,
parent checkpoint 0de3216. This is progress on the active research goal,
not completion of M1–M7.

## Mathematical and formal scope

- ScalarFeedback defines actual weighted two-round path loss whose second
  loss depends only on the first action. It reuses the existing scalar
  learner/path/CDF objects.
- PerturbationReuse proves the finite-law 5/4 pair learner-loss lower bound,
  the strengthening 1+w_i for any atom, and 1+1/M for M nonempty labels.
  Matching witnesses for supports one through four bound all eight causal
  endpoint strategies and handle atoms on all queried thresholds.
- The exact four-band local value and the stronger support-dependent
  full-block consequence have written proofs in perturbation_refresh.md.
  Arbitrary conditional laws, history aggregation, the matching global
  regret frontier and the full adaptive upper bound are not Lean checked.
  Local learner-loss sharpness does not assert global regret sharpness.
  An exact two-round counterexample separates the learner-loss and actual
  external-regret PEP optima; all eight strategies/comparators are checked
  in Python, and that regret identity is not a Lean theorem.
- Uniform smoothing's cumulative Gini/CRPS conjugate, general-grid
  spatial-energy bound and exact midpoint-CDF composition have complete
  written proofs in uniform_sampling.md. These use established
  regularization, rearrangement, FTRL and interval-sampling principles;
  they are not new Lean or arithmetic-tensor theorems.

The final own-branch command
PATH=/workspace/.tools/lean-4.34.1-linux/bin:$PATH bash scripts/check_all.sh --lean-only
passes all requested gates:

| check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | 4,245 build jobs pass |
| SPDX, umbrella/import layers, default import and minimal imports | pass |
| Batteries and provenance linters | pass |
| axiom audit | 5,253 declarations, 327 modules; only propext, Classical.choice, Quot.sound |
| generated umbrella | 326 library module imports; default remains 28 |
| provenance/classification and literature names | 352/133 records and 301 tagged headline results consistent |
| pinned statements | all 146 current |

Leanchecker replay of ScalarFeedback, PerturbationReuse and the regression
root passes after the support refinement. This rechecks their imported
declaration closure with Lean's kernel; it is not an independent proof
assistant or a replay of the external OpenAI/ACU archives.

## Executable and artifact checks

- All **86** ordered-prox Python tests pass. New tests exhaustively
  enumerate small finite quantile words and their first pure prefixes,
  independently integrate full small laws, cover every two-round endpoint
  strategy, and reject forged actions, counters and late pure prefixes.
  uint64 inputs, exact ties and the large-integer score fallback are covered.
- Ruff E/F/I/B/UP and formatting pass for all new/modified Python files.
- The standard-library command
  python3 research/ordered_prox/verify_uniform.py research/ordered_prox/results/uniform_frontiers.json
  reconstructs both policy expectations and all resource contracts, checks
  every action/prefix and all complete-job proof hashes/phase totals.
  All **20 inputs, 124 traces, 17,920 decisions and 372 cold jobs** pass.
- The original sixteen input blobs, rates and action seeds exactly match
  the pinned cycle-7 source artifact. All seven saved implementation
  SHA-256 digests match the measured files.

Saved uniform artifact SHA-256:
3d05ce69521a83301236781a56fd23a6d88d9ec87c07c51e012f0b8552847cc2.
Source-case SHA-256:
d46265c8cba4268aa57daa40d500f4df40cac21a5bce4b06128962d92a74683f.

The final measurement run had no concurrent local proof builds or audits.
It retains three rotated warm, actor-plus-trace-audit and fresh-process
runs per method/input, native current-executable VmHWM, requested/generated
bits and full proof-serialization costs. No confidence intervals, CPU
isolation, energy measurement or external published-sampler benchmark.

Uniform has certified lower expected regret on 13/16 original cases;
the three losses and all four worse binary comparisons are retained.
Against the stronger one-time logistic baseline, both expected regret
and complete-job time improve on 12/16 original cases. The median cold
ratio is 2.42; warm actor ratio 1.83, but verified-pipeline ratio 0.74.
The different policy-audit burden explains much of the cold gain. Within
uniform, prefix sampling saves bits but loses all sixteen warm actor
comparisons to eager integer sampling. Full tables and scope are in
uniform_sampling.md and RESULTS.md.

## Sources and compatibility

Pinned scoringrules documentation identifies the established cumulative
quadratic/CRPS and energy forms. Its bibliography supplies Gneiting–Raftery
metadata; the original paper has not been read. The bibliography and source
manifest record this distinction. Ulam/Scholze access and prior-art review
of adaptive FPL, limited randomness and published samplers remain open.

The peer branch was fetched read-only at
cc8939fe692b00e979a9ff2dd51f959035974103. Searches found no conflicting
ScalarFeedback/PerturbationReuse module or declaration. The other branch's
mathematical files and ref remain untouched. New modules are independent;
only the generated All umbrella changes among existing formal files in
this cycle.

The disposable /tmp/optimization-cycle10-compat preview combines research
mathematical source 9f2fe12 with that pinned peer revision in an uncommitted
merge. Only docs/CITATIONS.md, docs/LITERATURE_NAMES.md and
docs/RESULTS_MATRIX.md conflicted; their contents were regenerated from
the combined module export. All mathematical sources merge without
conflicts. The checked combined index tree is
601133847dcb19dd56a2c4886891db00ff9a2a07.

| combined check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | all 4,576 jobs pass |
| SPDX, default/umbrella/layering, linters and minimal imports | pass; default 28, All 515 imports |
| axiom audit including the pinned FixedPointTheorems dependency | 8,600 declarations, 522 modules; only the same three standard axioms |
| regenerated provenance/classification and literature names | 935/234 records and 782 tagged headline results consistent |
| pinned statements | all 698 current |
| new-root Leanchecker replay under combined dependencies | all three roots pass |

The dependency remains pinned at
d9c3aba7340f21a13df59c61d92bfe9622e40da2. The research branch retains
its independent import graph and generated indexes; the combined changes
remain in the disposable preview. Subsequent research edits only add the
regret counterexample test and documentation, with all 86 Python tests
passing. No peer ref changes, push or publication were performed.
