# Cycle 12 validation — parity limits and explicit interval certificates

16 December 2026. Worktree /workspace/OptimizationDynamics-frontier,
branch codex/resource-frontier, parent checkpoint 6f38976. The broad goal
remains active; this is a research checkpoint, not completion of M1–M7.

## The mathematical advance and its proof status

The complete written proof in periodic_pep.md establishes, for every T>=1,

    T/2-C_p <= V_T <= T/2-C_p+2^-h,
    C_0=5/6, C_1=2/3, p=T mod 2, h=max(0,floor((T-2)/3)).

This resolves CPEP-C1 at paper level. It gives the actual even/odd gap
limits and a uniform exponential remainder; the prior capacity bound
already gave coefficient 1/2. External priority is unresolved, and the
stronger all-horizon theorem is not fully Lean formalized.

The lower proof uses four public periodic policies. A fair first prediction
and a mode with probabilities 2/3 and 1/3 determine its four-round phase.
The first action change identifies the integer cell. Exact trajectory
normal forms and a finite residue table cover every horizon, cell and
terminal overshoot. Each execution subtracts its own comparator.

The upper proof uses one fixed bilateral-geometric law. Every newly
queried comparison is fair until the first switch. A finite-round identity
E U+P(unidentified)=3/2 counts mistakes on unknown comparisons. The terminal
residual after charging known mistakes is at most the event that the
private geometric depth is at least h, whose probability is 2^-h.
This proves the upper theorem for arbitrary causal policies, including
those deliberately making known mistakes or stopping exploration.

A rejected earlier mixture had the same probe-index marginals but the
wrong dependence across probes. At T=16,K=-5 its six regrets are 6,7,10
and 4,6,9, averaging 7<43/6. The failure is retained as F-37. The proved
balanced periodic policies have different finite-horizon behavior.

The new regret guarantee uses one actual terminal global comparator.
It cannot be summed over refresh blocks and does not replace the earlier
blockwise learner-loss guarantees. It concerns a fixed scalar, constant
positive rate, public action feedback and endpoint losses. No general
arithmetic-tensor, shtuka or unrestricted oracle lower bound is asserted.

## New formal component and own-branch checks

Dynamics/OnlineLearning/ExpertComparisons.lean imports Mathlib's existing
lexicographic product order. It proves that the expert unit window gives
a winning counterfactual decrement, and that this adjacent pair of integer
observations determines the pair comparison for **all** future integer
cost vectors. Fin 2 regressions check both index tie conventions and an
actual unit-window application.

This is the local learning step of the general expert theorem. The full
graph-descent/window invariant and binom(n,2) pathwise mistake count still
have written proofs. The new file does not create another sampling model
or formalize the stronger scalar parity theorem by assumption.

The full command
PATH=/workspace/.tools/lean-4.34.1-linux/bin:$PATH bash scripts/check_all.sh --lean-only
passes after narrowing tactic imports to the dependencies requested by
the import checker:

| check | outcome |
| --- | --- |
| warnings-as-errors build, examples and regression tests | all 4,249 jobs pass |
| headers and import layers | pass; default 28, All 328 imports |
| Batteries/provenance linters and minimal imports | pass |
| axiom audit | 5,364 declarations in 329 modules, only propext, Classical.choice and Quot.sound |
| provenance/classification and literature names | 352/133 records and 301 tagged headline results consistent |
| pinned statements | all 146 current |
| Leanchecker replay | expert-comparison module and regression root both pass |

All **108** ordered-prox Python tests pass. New tests compare actual
reflected trajectories with the closed forms, check all boundary regions
with very large integer quotients, compare new intervals with saved exact
minimax values, and reject forged flow, timing and accuracy-contract claims.
The capped geometric entropy identity is checked exactly. Ruff E/F/I/B/UP
and formatting pass on all four new Python files.

Kernel replay checks the imported declaration closure with Lean's kernel.
It does not replay the external OpenAI or ACU archives. Lean is 4.34.1,
with mathlib d13f23b723b8a846827a245b89c10fc7d3f11612.

## Independent finite certificates

periodic_pep.json contains **22 interval certificates**: horizons 1–16,
20,24,28,32,48,64. The unchanged generic standard-library verifier checks
704 pure-cell payoffs and 246,070 public states. The proposals contain
7,828 positive-flow nodes in total. These are intervals for the same
finite games as cycle 11, not new independent application workloads.

The producer constructs four deterministic causal observation trees and
merges their reach into generic dual flow. It never uses the proposed
learner law when choosing the adversary's prediction. A geometric cell
law supplies the primal bound. Integer scaling by 2^T evaluates its
Bellman problem without rational arithmetic at each DP step. The generic
checker instead uses posterior bit masks and rational arithmetic, checking
flow conservation and every private-cell payoff separately.

The constructor performs **no LP solve**. It still constructs the generic
public-state graph and an exact DP. The reported generic LP dimensions
are checked for interoperability; no such LP matrix is allocated by this
algorithm. Source generation, proof output and independent verification
remain charged resources.

For example, the new interval at T=32 is [91/6,31063/2048], of width
5/6144, containing the earlier exact minimax value 15531/1024. At T=64
the interval is [187/6,130722477/4194304]. These are not claims of new
exact minimax values at those horizons.

The finite comparison law has 2T atoms. Its classical exact sampler uses
3-2^(2-T) expected source bits, worst-case T bits and O(log T) stored
integer bits. The horizon-independent infinite law uses three expected
bits with unbounded maximum stopping depth. These proved source bounds
are not runtime measurements or minimum-entropy results for all optimal
learners.

The mathematical artifact is 1,466,111 bytes, SHA-256
b933877b115bb3bda8ff74cc7daf41a33d4de8278904be0decf61c095e4a4db0.

## Complete-job comparison

The saved comparison requests a valid minimax interval of width at most
1/16, 1/128 and 1/1024 at T=16,24,32 respectively. It compares the explicit
constructor with tight-tolerance direct weights and default-tolerance
cumulative coordinates, the two successful strong configurations from
cycle 11. The LPs generally provide the stronger exact value. This accuracy
difference is part of the comparison contract.

Every job includes interpreter/imports, staging, construction or LP solve,
exact proposal checks, the generic independent audit, serialization and
parent capture. Current-executable VmHWM is sampled after proof
serialization, or at rejection. Both algorithms pay for the common
NumPy/SciPy imports; the explicit algorithm does not call their solver.
The comparison uses three rotated fresh processes per configuration and
horizon on a shared virtual host. No local proof build or audit runs
concurrently with the final timing jobs. Historical wall clocks and RSS
are observations; the independent checker verifies their accounting,
proof hashes, accuracy contracts and repeated-run summaries.

All **27 jobs certify**, with no rejected reconstruction in these selected
configurations. The independent standard-library resource checker passes
all three comparison rows and verifies that the accepted intervals
intersect at the exact LP values. The earlier failed configurations remain
in the cycle 11 record; they are not silently reclassified as successes.

| T | requested width | explicit median seconds | direct/tight seconds | cumulative/default seconds |
| --- | ---: | ---: | ---: | ---: |
| 16 | 1/16 | 0.785794 | 1.120288 | 1.149139 |
| 24 | 1/128 | 0.960712 | 2.474005 | 3.433828 |
| 32 | 1/1024 | 1.270189 | 9.329124 | 14.390723 |

The respective explicit widths are 7/192,13/3072,5/6144; LP widths are
zero. At T=32, explicit construction is 7.34 times faster than the faster
LP while meeting the requested contract. Median sampled native VmHWM is
70,242,304 bytes versus 165,986,304 for that LP and 132,472,832 for the
smaller-memory LP. The measured reductions are 57.7% and 47.0% respectively.

At that horizon, serialized proof payloads are 32,687 versus 58,562 and
57,451 bytes. Maximum rational denominator sizes are **33 versus 21 and
22 bits**, and the law has 64 versus 22 positive cell masses. These are
certificate resources. The positive-width output and larger denominators
prevent a full-resource dominance claim. Energy, application optimization
performance and general SOTA comparisons are not measured here.

All six measured source hashes match current files; the three cycle 11
measured sources also remain unchanged. The new resource artifact is
1,607,243 bytes, SHA-256
e551dbd17a8fb71f57bf430f7883f56f118262496c211512c36475152ffecde8.

## Pinned integration and sources

The final disposable integration preview is recorded after the local
mathematics commit. It preserves the independent branch/worktree and
does not modify the peer branch or main.

Selected primary Mathlib lexicographic-order and geometric-measure source
interfaces are recorded in the bibliography and manifest. They are
established ingredients. The fresh primary Hutter–Poland JMLR PDF request
still returns HTTP 403, and bounded GitHub searches yield metadata or
secondary content. Primary adaptive-FPL and limited-randomness priority
review remains open, as do the Ulam/Scholze reading gaps and external
formal-archive replay. These are not treated as justification for a new
arithmetic reduction or a world-first claim.
