# Cycle 14 validation — geometric closed values and symbolic certificates

16 December 2026. Worktree /workspace/OptimizationDynamics-frontier,
branch codex/resource-frontier, parent checkpoint a78868b. The broad research
goal remains active; this checkpoint does not complete M1–M7.

## Mathematical advance

Let G_T be worst-case expected regret for the particular bilateral-geometric
cell law in the fixed-scalar endpoint game. A complete written Bellman proof
in geometric_pep.md gives G_1=1/2, G_2=3/4 and, for T=3q+3+j,

    G_T = T/2-C_(T mod 2)+d_j 2^-q,
    (C_0,C_1)=(5/6,2/3), (d_0,d_1,d_2)=(13/24,7/12,5/12).

The remainder halves exactly every three rounds. This is the exact value
for the chosen law, an upper bound on the minimax value. It is not a new
formula for the exact minimax value. External priority remains unresolved.

The normalized frontier value obeys b_0=b_1=1,b_2=1/2 and
b_(n+3)=(b_n-1[n even])/2. Its envelope covers arbitrary public trees,
including deliberately wrong known comparisons and the final overshoot.
The attaining public controller charges the known action; at a new outward
query it charges the opposite initial side if at least three rounds remain,
and the initial side in the final one or two rounds. General attainment has
a written proof, with exact finite execution checks.

The reduced denominator of G_T is exactly 2^e, with e=q+3 for j=0 and
q+2 otherwise. The written parity proof gives Theta(T) denominator bits
for an expanded rational. A symbolic center/coefficient/exponent encoding
uses O(log T) bits. This is a separation between these encodings, not a
lower bound for every exact representation or numerical algorithm.

## Lean guarantees and architecture

GeometricScalar.lean defines finite public prediction trees with the action
observation after the prediction. It reuses Periodic.Execution and the
existing actual path regret. The finite capped geometric expectation is
expanded into dyadic weights and normalized. Plan.run_periodic proves that
the existing periodic executions embed exactly in this tree model.

GeometricBellman.lean proves the complete envelope for every tree and cap
at least its remaining horizon, then the closed three-round recurrence.
Convergence/OnlineLearning/GeometricPerturbation.lean contains two classified
regret guarantees, including expected_regret_le_closed. Supporting algebra
and model definitions remain independently importable. The original
metadata means new to this library; its note retains unresolved priority.

The upper theorem is for actual unit-rate integer-site executions under
the explicit finite geometric law. Positive-rate rescaling, general
private-law integration, minimax operators/limits and the general attaining
controller still have written proofs. No private-law-dependent fixed-loss
expectation identity is used. Each execution subtracts its own comparator.

The common endpoint-comparator identity is extracted into SharedPerturbation
and reused by PeriodicScalar and the new trees. Existing public theorem
signatures and the periodic execution algorithm are preserved. No sampling
or history probability infrastructure from the peer is duplicated.

The full Lean quality command passes:

| own-branch check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | all 4,256 jobs pass |
| headers and imports | 363 headers pass; default 28, All 333 imports |
| Batteries/provenance linters and minimal imports | pass |
| axiom audit | 5,949 declarations in 334 modules, only propext, Classical.choice and Quot.sound |
| provenance/classification and literature names | 354/135 records and 302 tagged headline results consistent |
| pinned statements | all 146 current |

Regressions cover an executed attaining T=3 tree, every public T=32 tree,
the earlier real-scalar lower theorem, finite weights, the periodic embedding
and a billion-round specialization with a symbolic dyadic power. The toolchain
is Lean 4.34.1 with mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.
Kernel replay is also included in the separately observed theory-setup ledger.

## Independent certificates and executions

geometric_pep.json contains 67 symbolic certificates, horizons 3–64,
128,512,10000,10^9,10^100. The standard-library checker validates theorem
specialization, law parameters, centers, representation fields and exact
dyadic-width contracts without constructing huge powers. It reuses the
fixed verified theorems; it does not run the kernel per certificate.

geometric_response.json contains 1,536 executions, 94,304 decisions and
768 cells over 20 horizons (1–16,24,32,64,128). Both initial predictions
are covered. An independent public-bounds checker validates the actual loss
choices before consulting the private comparison, every global comparator,
and all 40 geometric expected-value equalities using a maximum recurrence.
The streaming controller has O(log T) public integer bits; emitted proof
traces have additional storage and are not that state bound.

All 133 ordered-prox Python tests pass. New tests compare the closed upper
against every saved geometric DP value, the reduced denominator through
T=256, huge symbolic inputs, affine reflection, terminal choices, public
causality, forged widths/model/source references, output bytes and clocks.
Ruff E/F/I/B/UP and formatting pass on all seven new Python files.

## Resource measurement protocol

All 18 matched jobs pass the independent mathematical/resource audit. The
comparison uses identical intervals at T=16,24,32 and respective width limits
2^-4,2^-7,2^-10. Both methods have three rotated fresh-process runs.
The graph baseline uses the unchanged periodic actor and generic checker.
The analytic method reuses the fixed theorem library and a smaller
specialization checker. Both timed paths charge a small explicit-bound
adapter for interval identity; the compact certificate remains symbolic.

Cached build validation and three actual kernel replays are observed
separately. Clean proof compilation and dependency installation are not
measured. Filesystem caches are not flushed. The replay memory sampler records
the live checker image's
VmHWM, with 20ms polling; query workers sample their current-executable
VmHWM after proof serialization. Shared-host, cache and repetition limits
remain; neither energy nor application optimization performance is measured.

| T | common interval | analytic median seconds | graph median seconds | analytic/graph proof bytes |
| --- | --- | ---: | ---: | ---: |
| 16 | [43/6,461/64] | 0.063001 | 0.790570 | 997 / 10939 |
| 24 | [67/6,11439/1024] | 0.068040 | 0.847548 | 1001 / 20459 |
| 32 | [91/6,31063/2048] | 0.058781 | 1.191831 | 1002 / 32687 |

At T=32 the fresh query pipeline is 20.28 times faster **after fixed-theory
verification is reused**. Median sampled worker VmHWM is 13,795,328 versus
70,410,240 bytes, 80.4% less; proof payloads are 96.9% smaller. Captured
whole worker output is 1,623 versus 39,373 median bytes. Construction medians
are about 7.30 microseconds versus 0.10948 seconds; independent audit plus
small-bound adaptation is about 70.0 microseconds versus 0.31004 seconds.
The graph implementation also imports NumPy/SciPy; its unchanged import
cost remains included in the fresh-process comparison.

The one-time ledger changes the first-use conclusion. Cached build validation
takes 2.030816 seconds, and actual kernel replays take
28.238,27.631,30.505 seconds (raw full precision is in the artifact).
The median replay plus cached build is 30.269070 seconds. A first-use estimate
with the cached library and one such replay is about 30.327851 seconds at
T=32, versus 1.191831 for the graph job. Replay sampled VmHWM peaks are 3,412,107,264,
2,612,371,456 and 3,779,100,672 bytes. Thus cold total memory does not
improve, and peak setup memory does not amortize away.

Using only these local medians, build/replay time amortizes after about
42,39,27 repeated calls at T=16,24,32 respectively. This estimate excludes
clean compilation/installation and has no confidence guarantee. No complete
resource dominance, general PEP/SOTA or application speedup is claimed.

Two preliminary measurement attempts aborted before query jobs: sampling
the launcher PID missed its checker child, and task/*/children is unavailable
in this runtime. The corrected recorder follows exposed PPid relations.
A live parent/child regression tests that path. These failures are not
mathematical rejections or performance evidence.

All historical measured Python sources remain unchanged. The new proof
record binds the eight relevant local Lean sources, toolchain and archived
dependency manifest. Compatibility accepts additional unrelated packages
while requiring all recorded package URLs/revisions to match.

## Artifact identities

| artifact | bytes | SHA-256 |
| --- | ---: | --- |
| geometric_pep.json | 72587 | aa44a3aa36f3d4dfd8b47880dd62bc1879674a71d14757c4a64f9f9bf6d1f44a |
| geometric_response.json | 359508 | 44420c8f274efc90ddfce8e60f6b8ae3cae507b2b0e1c9a4864b3f7945261fed |
| geometric_pep_resources.json | 417763 | 8856908882d3845169e49cb49794a1e45f49c0d86491b984177776613575abf3 |

## Reading and integration scope

Selected Mathlib finite-sum division proofs were read and reused, and their
precise source is added to the bibliography/manifest. Ulam/Scholze primary
reading, external OpenAI/ACU kernel replay and primary adaptive-FPL priority
review remain open. No arithmetic tensor or shtuka reduction is asserted.

The peer is fetched read-only at e61b1940d4d73d6afabf8628d91c37f6e51eb4ca,
adding variance-adaptive martingale and Markov confidence results. No new
geometric module or declaration overlaps it. Across the branches' formal
paths the overlap remains generated All and the taxonomy vocabulary from
cycle 9. The common algebra extraction modifies research-owned modules
with no peer counterpart; reviewed names and generated indexes add the
two new classified guarantees.

The detached, uncommitted preview /tmp/optimization-cycle14-compat combines
research mathematics commit 8cec1501a303e4c9cf314c92dc20f693e5c7cecd with
that peer. Its checked index tree is
79b5bdea944fbc1ae75f9cb900c25350c248e633.

Only docs/CITATIONS.md, docs/LITERATURE_NAMES.md and docs/RESULTS_MATRIX.md
conflicted. They were regenerated after building the combined All export.
All, taxonomy and reviewed literature names merged automatically. Compatibility
required no mathematical signature changes. Combined generated indexes stay
in the preview, which has its own copied build cache.

| combined check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | all 4,660 jobs pass |
| headers and imports | 681 headers pass; default 28, All 553 imports |
| Batteries/provenance linters and minimal imports | pass |
| axiom audit | 9,578 declarations in 560 modules, only the three permitted axioms |
| provenance/classification and literature names | 1009/252 records and 821 tagged headline results consistent |
| pinned statements | all 834 current |
| independent kernel replay | periodic lower, geometric upper and geometric regression roots pass |
| saved resource audit | all 18 jobs and source bindings pass with the additional peer dependency |

The combined audit includes FixedPointTheorems pinned at
d9c3aba7340f21a13df59c61d92bfe9622e40da2. Historical timings remain measurements
of the research branch, not new performance measurements of the combined
preview. The peer ref remains at its fetched commit; main remains
af0bc3856c05606cb076cdc7c18a76c3d499ef2d. No merge into either development
branch, push or publication is performed.
