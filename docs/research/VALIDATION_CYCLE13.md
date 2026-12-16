# Cycle 13 validation — operational parity lower bound and information budget

16 December 2026. Worktree /workspace/OptimizationDynamics-frontier,
branch codex/resource-frontier, parent checkpoint dacf74d. The research goal
remains active. This checkpoint does not complete M1–M7.

## Mathematical contribution and formal scope

The lower half of the cycle 12 parity sandwich is now proved from actual
executions in Lean. For every real private scalar z, positive constant
rate eta and horizon T, the four public periodic policies have mean actual
external regret at least T/2-C_p, with C_0=5/6 and C_1=2/3. Each policy
executes its own observation history and subtracts its own global comparator.

Dynamics/OnlineLearning/PeriodicScalar.lean supplies the controller, exact
trajectory normal forms, the terminal-comparator identity and the affine
tie reflection K -> 1-K. Its predictor and public update have no private
scalar argument. A two-round setup after a wrong first prediction and a
relative phase implement the original absolute clock; phase_alignment
proves the modular equivalence. Terminal wrong-switch overshoots are kept.

LowerBound/OnlineLearning/PeriodicPerturbation.lean proves the complete
integer inequality, then uses the established Mathlib ceiling bounds to
set K=ceil(z/eta), preserving every integer-threshold decision and tie.
regret_lower_bound is pointwise in z. finite_law_regret_lower_bound
averages the same actual paths over an arbitrary finite simplex law.
No desired regret or trajectory formula is assumed as a theorem premise.

The geometric-law upper bound, measure-level minimax integration and
parity limits still have written proofs. External priority is unresolved.
The theorem concerns a fixed scalar, constant rate, endpoint losses and
public action feedback. Its terminal-comparator benefit cannot be summed
over refresh blocks. No general arithmetic, tensor or shtuka reduction is
asserted, and the complete Python program is not formally verified.

## Independent execution and information evidence

ExportPeriodic.lean evaluates the formal controller and emits its integer
loss traces. The separate standard-library verify_periodic_trace.py uses
the original absolute clock and knowledge reconstructed from all public
lower/upper observations. It validates each chosen loss before consulting
the current private comparison, then reconstructs actual learner loss,
mistakes, final score and both endpoint totals.

The saved periodic_lean_traces.json covers 20 horizons (1–16,24,32,64,128),
768 private cells, all four policies, **3,072 executions and 188,608 decisions**.
All original global comparators and weighted lower bounds pass. The artifact
is 746,231 bytes with SHA-256
88a9a69a47201bd8cd14da9ab59cc4b8eaf12167af5880a34c83469d83c68a19.
Regeneration after the final controller edits is byte-identical. The exporter
source SHA-256 is
f0b044df226e2e6aba77c457e968faecd0ceced4b8c7183f42dd190bea0f7ea2.
This is exact execution evidence, with no new performance measurements.
The Lean evaluator materializes a trace; the streaming state bound excludes
that list.

The written information-budget application in periodic_pep.md uses the
classical Shannon chain rule. For T>=1 under the infinite geometric law,
the private seed has entropy three bits, and conditional entropy after
public observations is 2 Pr(no action change). Observable information is
E N=3-2 Pr(no change), where N counts undetermined comparisons. Fair labels
then recover the earlier mistake budget E U+Pr(no change)=3/2. Eighty
periodic-policy/horizon profiles pass exact dyadic-history checks. This
is not a new entropy theorem or a Lean entropy formalization.

F-39 retains an exact T=1 counterexample: the capped two-point law and the
infinite law have the same fair observable label but leave zero versus two
bits of private posterior entropy. Finite comparison equivalence preserves
observable histories, not latent entropy. The current driver observes all
T actions, so the information bound is not a measured communication saving.

All **114** ordered-prox Python tests pass. Six new regressions check public
causality, setup, reflection, overshoot, identified actions, forged counters,
coverage and the entropy distinction. Ruff E/F/I/B/UP and formatting pass
on the two new Python files. CI now independently audits the saved Lean
traces before numerical dependencies are installed.

## Formal quality gates

The full command
PATH=/workspace/.tools/lean-4.34.1-linux/bin:$PATH bash scripts/check_all.sh --lean-only
passes, after documenting the execution fields and removing a redundant
ceiling-instance import identified by the minimal-import checker.

| own-branch check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | all 4,252 jobs pass |
| headers and import layers | 359 headers pass; default 28, All 330 imports |
| Batteries/provenance linters and minimal imports | pass |
| axiom audit | 5,698 declarations in 331 modules, only the three permitted axioms |
| provenance/classification and literature names | 352/133 records and 301 tagged headline results consistent |
| pinned statements | all 146 current |
| Leanchecker replay | controller, lower-bound and regression roots pass |

Lean is 4.34.1; mathlib is pinned at
d13f23b723b8a846827a245b89c10fc7d3f11612. Only the standard axioms
propext, Classical.choice and Quot.sound are permitted. Kernel replay
does not validate the external OpenAI or ACU formal archives.

## Sources, measured-code integrity and integration

The selected Mathlib ceiling interfaces and proofs are recorded in the
bibliography and source manifest, with exact source locators. Established
order, ceiling, entropy and geometric-distribution tools retain that status.
The Ulam/Scholze primary reading gaps, external formal-archive replay and
primary adaptive-FPL/limited-randomness priority review remain open.

All six measured cycle 12 implementation hashes and the three cycle 11
hashes still match their saved resource artifacts. No timed source or
resource measurement is changed. The previous width-qualified computation
and memory improvements retain their original scope and limitations.

The peer was fetched read-only at
6144c2c3684f071e3b012d4b2fa2b448ace25129, adding actual sampled Markov
concentration and strong-law results. No new periodic module or declaration
overlaps the peer. Across the complete branches' formal paths, the overlap
remains generated All and the taxonomy vocabulary from cycle 9. This cycle
changes only generated All among pre-existing formal files.

A detached disposable integration preview will check the pinned combination.
The peer branch and main remain untouched; no push or publication is made.
