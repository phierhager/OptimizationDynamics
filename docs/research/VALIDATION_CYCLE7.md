# Cycle 7 validation — 16 December 2026

This continues `d35d413` on `codex/resource-frontier` in the same isolated
worktree. No Lean source, import, package pin or public mathematical
signature changes. Cycle 5's full Lean build/kernel replay remains the
latest formal validation; it does not prove the new arithmetic or sampler.

## Completed checks

- All 55 ordered-prox/codec/learning tests pass. New checks cover dyadic CDF
  containment against an independent exact reference, the analytic width
  bound, canonical coordinates/orders, every small full word at multiple
  cutoffs, complete-tree expected-bit bounds, the clustered dense case,
  exact-reference denominator growth, identical eager trajectories,
  deliberate noncanonical leaves, forged endpoints and an exact near-tie
  fallback. A higher-order log enclosure verifies the true-log replacement
  counterexample and its reversed bounded two-action decision.
  Bundle tests reject forged timing medians and geometry certificates.
- Ruff formatting and `E,F,I,B,UP` checks pass. No dependency was added.
- The saved benchmark has 16 cases, 64 traces and 7,168 decisions, at
  horizons 64/256, with two input/action seeds per family/dimension/horizon
  combination. Three timing repetitions rotate mode order; all raw runs
  remain. Timings include certificate creation and instrumentation.
- A separate standard-library-only `verify_hybrid.py` invocation checks
  every pure prefix for all possible completions, every canonical leaf,
  exact/reference CDF containment, seed/reservoir and action-packet counts,
  equal eager action packets, and common policy-expectation intervals.
  It reconstructs rational crossing-span certificates and expected cutoff
  resource bounds, including the dense clustered improvement.
- The stronger standalone `verify_lazy.py` also checks the previous 33
  traces. It now validates canonical executed leaves in addition to CDF
  accuracy. Previous benchmark timings are not relabeled as fresh runs.
- CI runs the hybrid audit before NumPy/SciPy installation. Mathematical
  proof notes, JSON and local links, and whitespace are checked before
  committing the checkpoint.

## Scientific boundary

The width, integer-size, denominator-valuation, boundary-cover and cutoff
proofs are written proofs. Only the reused sigmoid Lipschitz ingredient
is already Lean checked. The Python recurrence and stopping program have
not been formalized. Every executed leaf is canonical, but checking those
instances is not a kernel proof for all unexecuted words.

The eager dyadic implementation is 1.97–4.31× faster in these local cases,
with identical action bytes, expected policy quality and random-bit count.
Traced allocation is higher on every case. Full lazy and cutoff-four each
beat the optimized eager implementation on only five cases. Cutoff four
wins against full lazy on seven and loses on nine. No universal speed,
SOTA sampling, global Pareto, hardware energy or industrial claim follows.

The new rational crossing-span upper bound reduces the small-amplitude
256-site expected-bit certificate from 11.49405 to 3.500775. Observed means
and mathematical expectations are distinct. Geometry auditing is offline
and separately timed, not free online advice. Complete feedback and proof
transport are additional to the 1,376/4,448-bit action packets.

The MPFR manual's selected rounding sections and `mpfr_can_round` interface
were read at a pinned source revision, with the original paper's metadata.
These establish prior-art attribution, not an external proof replay or
benchmark. The correctly rounded true-log counterexample is a change of
target quantity; it identifies no MPFR defect. External priority review and
primary shtuka/Scholze access remain open and do not supply assumptions.

## Compatibility

Peer head `6439171a1fd3310b3ce8a80992b71f844e6591d0` was fetched read-only.
Its constructed-flow recurrence work does not overlap these files. Across
the research branch only generated `OptimizationDynamics/All.lean` overlaps
peer changes; this cycle does not edit it. A saved-commit merge-tree check
is performed before reporting. No joint semantic build, push, merge or
publication is claimed. The broader goal remains active.
