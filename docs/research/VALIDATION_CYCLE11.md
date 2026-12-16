# Cycle 11 validation — comparison learning and finite-horizon minimax PEP

16 December 2026. Research worktree:
/workspace/OptimizationDynamics-frontier, branch codex/resource-frontier,
parent checkpoint 0cf0475. The broader goal remains active.

## Mathematical and formal scope

The new LowerBound/OnlineLearning/ScalarTracking.lean proves:

- Two adjacent integer-threshold observations of different actions identify
  the private scalar's comparison cell, including atoms at its upper endpoint.
- A causal state machine predicts the previous action until that first
  change, then predicts from the identified cell. Its public predict/update
  operations do not query the private scalar or its CDF.
- The actual path has learner loss at least T-2 and external regret at
  least T/2-2, for every real scalar and positive constant rate.
- Averaging only an independent fair initial adversary bit gives learner
  loss at least T-3/2 and actual external regret at least T/2-3/2.
  The two causal executions use their own comparators.
- Exact six-round regressions attain the constants for this controller.
- A uniform mixture of four actual causal pair strategies costs exactly
  5/4 pointwise in every private scalar, without a CDF or noise-law query.

These are complete actual-path Lean proofs, not conditional regret
interfaces. The classical FTL upper counting, announced-block conditional
composition and finite-game LP reduction are complete written proofs in
causal_pep.md; they are not new Lean theorems. External priority is open.
The tracker uses O(T) operations on O(log T)-bit public integers and
O(log T) mutable bits; this is an abstract resource statement, not an
energy or Python object-memory measurement.

Choosing pairing or tracking by announced block length gives the paper
profile lower bound sum max(floor(L_j/2)/4,L_j/2-3/2), using one global
comparator. Its three coarse facets are (T-m)/8, (T-2m)/4 and (T-3m)/2.
Only the single-pair equality and single-block tracking executions are
Lean checked. The coefficient 1/2 was already implied by the prior
capacity argument; the new scalar gain is the O(1)/O(m) remainder and an
efficient law-blind attack, not a first discovery of linear regret.

expert_tracking.md gives a complete paper extension to n explicit experts
with any fixed real private offset vector. Starting from the previous
observed winner, descend learned comparisons. Each mistake after the first
identifies a new unordered pair's permanent integer cut, including ties.
Thus mistakes are at most binom(n,2)+first-error and
E R >= T-floor(T/n)-binom(n,2)-1+1/n. Classical FTL upper counting gives
W_(T,n) <= T-floor(T/n). The general lexicographic induction is not Lean
formalized; the arbitrary-real proof is not replaced by finite sampling.

## Own-branch checks

The full command
PATH=/workspace/.tools/lean-4.34.1-linux/bin:$PATH bash scripts/check_all.sh --lean-only
passes:

| check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | all 4,247 jobs pass |
| SPDX, umbrella/import layers, default import, minimal imports | pass; default 28, All 327 imports |
| Batteries and provenance linters | pass |
| axiom audit | 5,352 declarations in 328 modules, only propext, Classical.choice and Quot.sound |
| provenance/classification and literature names | 352/133 records and 301 tagged headline results consistent |
| pinned statements | all 146 current |
| Leanchecker replay | new tracking module and regression root pass |

Kernel replay checks the imported declaration closure using Lean's kernel.
It is not a second proof assistant or a replay of external OpenAI/ACU code.

All **100** ordered-prox Python tests pass. New tests exhaust the eight
two-round and 128 three-round causal adversaries, distinguish adaptive
from oblivious worst cases, verify the classical two-atom upper value,
and reject false primal values, resource counts, comparators and an
exact-flow error as small as 1/10^12.

The expert tests include exact ties and fractional private vectors,
private offsets of magnitude 10^100, a forbidden first prediction using
the current action, and a forged realized-comparator summary.

Ruff E/F/I/B/UP and formatting pass for all nine new Python files.
The standard-library verifiers import neither numerical actors nor SciPy.

## Saved exact evidence

causal_pep.json contains **51 exact primal/dual certificates for 26
horizons**, 1–25 and 32. Both forms certify 1–25; the default direct-weight
32-round reconstruction is rejected and the cumulative form certifies it.
The independent checker validates 1,364 pure noise-cell payoffs and
134,861 public states across those certificates. Repeated coordinate
systems are certificates of the same games, not additional independent
problem instances.

The LP state is time, signed loss and the posterior interval of comparison
cells. The producer uses integer interval endpoints; the independent
checker uses bit masks. It checks every dual reach constraint, scores the
resulting causal adversary separately for each private cell, and reconstructs
the primal best response with the actual terminal comparator. No numerical
solver or epsilon is trusted by this checker.

tracking_adversaries.json contains **20 horizons, 768 cells and 1,536
initial-bit executions**, covering 94,304 decisions. One representative per
cell covers every real scalar for the finite endpoint game. A different
checker reconstructs knowledge from all lower/upper observations rather
than the producer's first-switch flag. All mistake, learner-loss and
branchwise regret bounds pass; the even-horizon constant is attained
from horizon six onward on these cases.

expert_tracking.json contains **1,075 rational private vectors, 3,225
executions and 225,600 decisions**. It exhausts the five-value grid at
n=2,3,4 with every initial prediction, then tests 100 seeded vectors each
at n=5,8,12. The independent graph-reachability verifier checks truthful
comparisons, the counterfactual unit decrement, unique-pair progress,
actual actions and each execution's own global comparator. Saved packets
contain the adversarial one-hot loss indices, not learner action messages.
These are exact execution checks, not a benchmark or general formal proof.

## Complete-process resource comparison

causal_pep_resources.json retains **48 jobs: 42 certified and six rejected**.
Each of four horizons uses two bases and two solver feasibility tolerances,
with three rotated fresh-process repetitions. Complete time includes
interpreter/imports, staging, matrix assembly and solve, exact reconstruction,
independent audit, proof serialization and parent capture. Native-library
memory is included in current-executable VmHWM. All three measured source
hashes match the current files. No local proof build or audit ran concurrently
with the final timing jobs.

RSS is sampled after proof serialization on accepted jobs and at exact
reconstruction rejection on failed jobs. Later worker output/capture is
included in wall time; the memory reading covers the process up to its
stated sampling point.

At T=32, default direct weights fail all three reconstructions, while
cumulative/default and direct/tight both certify 15531/1024. Tight cumulative
coordinates fail all three, so tighter tolerance does not ensure acceptance.
The accepted cumulative form has 107,180 inequality entries versus 253,014,
and median peak RSS 132,612,096 versus 165,748,736 bytes. Its complete-job
median is 15.403 versus 9.609 seconds: approximately 20.0% less memory and
60.3% more time against the stronger successful baseline. At T=24 tightening
the direct baseline also erases the default cumulative form's time gain.
All repetitions and rejected attempts are retained. The comparison is a
local Pareto tradeoff, without confidence intervals, CPU isolation or energy
measurements, not a uniform speed improvement.

The largest rational denominator sizes in those two T=32 certificates
are 22 and 21 bits. These are certificate sizes, not learner quantile
precision or numerical feasibility tolerances. The independent checker
audits all mathematical cases, proof hashes/bytes, reported dimensions,
phase accounting and repeated-run summaries. It does not rerun or certify
historical wall clocks.

| artifact | bytes | SHA-256 |
| --- | ---: | --- |
| causal_pep.json | 2858055 | 629c95009e63d94c661b38464d6789bbdf717583549dfe3c8ee09d7b8aad3154 |
| causal_pep_resources.json | 1890614 | 30ca1650c6f75384734330d0dc894bf0321c9db61cf32d37673a2eb4ee7c5090 |
| tracking_adversaries.json | 517344 | 2c5910c1860a62710a64392193df51e359cf86fb02d358b22ebfa3a390753713 |
| expert_tracking.json | 2560240 | d671e6136be7a4ae84ffda2e0a3f44a84255dc758f990d7d87c94fa87ed60339 |

## Pinned integration

The latest peer commit fetched read-only is
0b3882dbf7722b67bc591c6acedb762887f55bb8. A disposable detached merge
preview in /tmp/optimization-cycle11-compat combines it with research
mathematics commit b9c305db1eeda17175bbb2bf4db9e1a82b113256.
The checked combined index tree is
830ff1d73da857c01292f1efde9d6357f5db76bc. This is a local uncommitted
merge preview, not a merge into either development branch.

Only docs/CITATIONS.md, docs/LITERATURE_NAMES.md and docs/RESULTS_MATRIX.md
conflicted. They were regenerated from the **built combined All export**,
preserving both sets of records. All and the taxonomy vocabulary merged
automatically. Across the two branches' formal paths, those are the only
shared changed files; the new tracking module has no peer counterpart.
Existing mathematical signatures were not edited to obtain compatibility.
The preview uses a separate copied build cache, not a shared build-output
symlink.

| combined check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | all 4,593 jobs pass |
| headers and import layers | all 627 headers pass; default 28, All 519 imports |
| Batteries/provenance linters and minimal imports | pass |
| axiom audit | 8,733 declarations in 526 modules, only the three permitted standard axioms |
| provenance/classification and literature names | 949/234 records and 792 tagged headline results consistent |
| pinned statements | all 715 current |
| Leanchecker replay | new tracking module and regression root both pass |

The combined audit includes the peer's FixedPointTheorems dependency pinned
at d9c3aba7340f21a13df59c61d92bfe9622e40da2. Both previews and the research
worktree use mathlib d13f23b723b8a846827a245b89c10fc7d3f11612 with Lean
4.34.1. The peer ref remains exactly at its fetched commit; main remains
af0bc3856c05606cb076cdc7c18a76c3d499ef2d. Combined generated indexes stay
in the preview rather than replacing the own-branch indexes.

## Sources and claim limits

The pinned OpenSpiel sequence-form header is read as an established
implementation interface; its full code/proof is not audited or benchmarked.
Koller–Megiddo–von Stengel metadata is checked in the pinned Gambit
bibliography. Their primary article remains unread. The Hutter–Poland HTML
lead is generated TF-IDF sentence extraction and related-paper content,
not a full primary-paper edition. The primary-source gap is retained.

The universal constant-gap lower bound, specialized finite-game reduction
and resource composition remain candidate discoveries pending priority
review. The even/odd asymptotic gap values are conjectures. An extrapolated
geometric-tail closed form is refuted at horizon 24 by an exact certificate.
No new unrestricted oracle, arithmetic-tensor, shtuka, SOTA, industrial
or energy theorem is asserted.
