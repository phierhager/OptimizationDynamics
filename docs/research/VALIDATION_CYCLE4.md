# Cycle 4 validation — 16 December 2026

This continues `30e78fa` on isolated branch `codex/resource-frontier`.
This cycle adds executable research and written proofs, with no Lean source,
library API, compiler pin, or generated-import changes. The full Lean build
and independent kernel replay from cycle 3 therefore remain the latest Lean
checks; they are not reported as proving the new online theorem.

## New checks

- All 33 ordered-prox tests pass, including the previous 22 and eleven new
  learning tests: rational logarithm enclosures, table symmetry/discrepancy,
  60 exact hull-versus-exhaustive comparisons, a complete expected-loss check,
  prefix causality, matched baseline wire costs, 32 adversarial small loss
  sequences, overflow/tampering rejection, and the one-ulp sampling counterexample.
  The two additional lower-bound tests check 180 constructed weighted-law
  instances and replay four adversarial logistic-table sequences through the
  actual integer actor with their required exact loss scale.
- All eight saved finite-law adversaries pass a second independent exact
  two-action verifier, using the original score comparisons and complete
  rational loss sequences. The general `T/[4(M+2)]` theorem has a complete
  written tail/central-atom proof; it is not yet a Lean theorem and its external
  priority is not established.
- All 15 saved learning trajectories pass the standalone standard-library
  verifier. It uses convex hulls instead of the actor's int64 scan and checks
  every finite perturbation state, not just the recorded random draw. Expected
  regret is exact for each oblivious input. The table's rational sigmoid
  witnesses certify its full CDF discrepancy.
- The saved input includes full compressed integer loss bytes and hashes.
  Training candidate scores, selected factors, a distinct training-input hash,
  training time, held-out outcomes, complete scalar action transcript, and
  all baseline outcomes are retained. Full fixed-input feedback size is
  recorded separately from the decision-channel transcript.
- Research Python passes Ruff `E,F,I,B,UP` and formatting. Source JSON,
  documentation links, whitespace and Git compatibility are checked before
  committing. CI independently replays the saved learning cases before
  installing NumPy/SciPy, then runs the full research test suite.

## What the evidence supports

The new regret and fixed-law lower-bound arguments have written proofs in
`ordered_learning.md` and `finite_perturbation_lower_bound.md`. They are not yet Lean formalized. The source programs,
series routines and machine arithmetic are not formally verified; the checker
provides independent exact instance evidence and checks the all-draw overflow
bound. The general theory assumes independent uniform random draws and
nonanticipating losses. A seeded PRNG transcript is reproducible, while the
reported expected regret comes from enumerating the finite policy, not from
assuming one realized path estimates its expectation.

The experiment uses five synthetic loss families, three action-grid sizes,
one held-out input seed and a separate training seed, horizon 256 and six
random bits per round. It does not establish statistical robustness across
seeds, real-world performance, energy savings, or state-of-the-art superiority.
Float64 baselines are sampled by their actual finite routines and are not
given the scalar actor's exact arithmetic certificate.

Online timings are three-run medians after table reuse. The table's generation
and independent verification are also charged in cold timings; training-inclusive
first-job time is recorded as well. Peak traced allocations are one-run Python
measurements, excluding the preallocated common feedback input. They are not
resident-set measurements of all native library allocations.

The scalar learner can improve warm runtime and some regrets, but hierarchy
often has lower regret. FTL wins on benign cases and has regret 128 on reversed
alternation. Every learner sends 4,448 decision-channel bits; there is no
communication improvement for this contract. Cold construction and training
can make scalar learning materially slower than Hedge. These failures to
improve are part of the results, not filtered-out cases.

## Compatibility and continuing work

Peer head `6bf23f2eec93709c2a2819d1e09fcb9e0f842933` was fetched read-only.
No peer branch or mathematical module is modified. Only the previously
generated `OptimizationDynamics/All.lean` overlaps changed paths. A textual
merge-tree check is made on the saved research commit; no joint semantic build
is claimed.

Primary-source access and the external novelty audit remain unresolved. The
bibliography adds established FPL, expert aggregation and discrepancy sources
as an explicit primary-reading queue. The original research goal remains
active; these application results do not complete M1–M7.
