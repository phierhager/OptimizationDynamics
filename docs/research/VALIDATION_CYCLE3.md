# Cycle 3 validation — 16 December 2026

This continues `5b3353a` on the isolated `codex/resource-frontier` branch.
Lean/mathlib pins and default exports remain unchanged.

## Completed checks

- `bash scripts/check_all.sh --lean-only` passed: full 4,233-job library,
  example and regression build, warnings as errors, environment/provenance
  linters, minimal imports, coverage, citations, bibliography, and 146 statement
  pins. The axiom audit checked 5,125 declarations in 319 modules using only
  standard axioms. The default import still has its original 28-module closure;
  the generated `All` covers 318 modules.
- `lake env leanchecker OptimizationDynamics.Complexity.Precision.RationalOrderedProx`
  passed independent kernel replay of the finite-output analytic bound and
  dependencies.
- All 22 ordered-prox tests passed: the previous ten and twelve new finite
  output tests. New checks include exact Taylor/tail enclosures, boundary
  probabilities, enormous scores, actual rational simplex output, KL contraction
  under pooling, exhaustive small budgets, 80 random canonical-plan comparisons,
  checksum/geometry failures, mathematical tampering, and a swapped optimal
  bit plan that would change parsing.
- All 16 new saved certificates (mixed/uniform on eight inputs) passed the
  standalone verifier. Earlier structural-verifier refactoring is covered by
  the original ten tests. New CI also verifies the saved finite-output cases
  before installing numerical dependencies.
- Research Python passed Ruff `E,F,I,B,UP` and formatting. Source JSON,
  documentation links, and `git diff --check` are checked before committing.

The saved benchmark was rerun after the Lean build finished, with no concurrent
benchmark/build launched by this agent. Its timings remain local three-call
medians rather than controlled hardware measurements. Dense 1,024-site results:

| Resource | Mixed | Uniform |
| --- | ---: | ---: |
| Complete packet | 14,536 bits | 17,000 bits |
| Decoder median | 0.0297 s | 0.0157 s |
| Peak traced Python decoder allocation, one run | 662,348 bytes | 697,852 bytes |
| Logical rational output components | 47,327 bits | 50,164 bits |

The same mixed packet takes about 0.155 s to decode with the retained per-bit
heap planner. The water-filling planner produces the same canonical allocation
and exact output, about 5.2 times faster in this case. Uniform decoding remains
faster. Saved data retain all eight cases and both modes, not just this row.

## Proof boundary and protocol boundary

Lean proves the classical KL/chi-square inequality, rational square-odds
identity, conservative scalar `16*4^-b` bound, and weighted composition under
an explicit divergence-contraction hypothesis. Regression examples include an
endpoint and a nontrivial exact rational output probability.

The spectral identification, probability-PAVA contraction, Taylor remainder
argument, faster allocation proof, and one-cut covering argument have written
proofs, but are not fully Lean formalized. The independent Python verifier
checks instance premises exactly; the Python parser, encoder and decoder
are not formally verified. It shares the parser and original structural KKT
checker, while importing neither planner, encoder, PAVA, nor transcendental
evaluation.

The protocol assumes shared exact ordered sites. It transmits the complete
specified output packet, including header/digests, partition, all index and
endpoint bits, padding, and checksum. It regenerates the precision plan, whose
compute is measured. Source scores, shared-site setup, research certificates,
and application transport framing are outside this output protocol. Exact
rational output removes final sigmoid rounding; a later float conversion would
introduce another error. Hardware energy and application-level improvements
remain unmeasured.

## Compatibility, sources and novelty

The parallel branch was fetched read-only at
`6bf23f2eec93709c2a2819d1e09fcb9e0f842933`. Only generated
`OptimizationDynamics/All.lean` overlaps changed paths. The research commit
receives a Git merge-tree compatibility check; a joint semantic build is not
claimed. No mathematical file on the peer branch was edited, pushed or merged.

Fresh primary-PDF requests for Ulam and Scholze returned HTTP 403. The existing
source gaps and novelty audit remain open. No external formal archive was
kernel-replayed. Classical companding, isotonic pooling, water filling, entropy
inequalities and covering arguments are credited; no world-priority or general
state-of-the-art optimization claim is made. The research goal remains active.
