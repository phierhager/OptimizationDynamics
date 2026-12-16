# Optimization frontier research roadmap

Updated 16 December 2026. Working branch: `codex/resource-frontier`, based on
`af0bc3856c05606cb076cdc7c18a76c3d499ef2d`. This is the first bounded research
cycle of an ongoing goal, not completion of M1–M7.

## Current evidence

- **M1, partial:** read the pinned OpenAI tensor papers' main interfaces and
  selected proofs/appendices. Record hypotheses and formalization scope in
  [tensor geometry](tensor_geometry.md) and [the source manifest](sources.json).
  The Ulam primary PDF and Scholze's text remain unread; secondary discussion
  does not substitute for either. No replay of the external Lean archives.
- **M2, partial:** a fixed linear optimization dynamics induces a geometric
  box-error precision problem. Its directional constraints give exact integer
  Lagrange certificates. The tensor-to-optimization reduction is still open.
- **M3, scoped:** derive an exact family in which scalarizing an orthogonal
  transient doubles the required bit count. The proof is complete; novelty
  relative to the literature is unestablished. It is not a lower bound against
  all optimization algorithms.
- **M3, additional obstruction:** linear directional certificates have an
  integer gap even on two orthogonal channels; a squared-error certificate
  closes it. This specific separation is proved in Lean; priority is pending.
- **M4–M6, scoped:** implement an offline allocator, Lean proofs, independent
  rational verification, and ten small exact frontiers, including three
  quadratic-dynamics budget models. All ten budgets match certificate bounds.
- **M7, open:** no unified compute/communication/precision/memory/energy frontier
  and no hardware speed or energy improvement has been established.

## Next falsifiable investigations

| Priority | Investigation | Success or rejection criterion |
| --- | --- | --- |
| 1 | Audit prior art on geometry-aware precision allocation, interval uncertainty, and inexact optimization | Identify which statements are genuinely new; reclassify known ones and cite exact locators |
| 2 | Scale the allocator using structured upper certificates or SDP relaxations | Report certified gaps and discovery/verification overhead against tuned scalar, uniform, and existing mixed-precision methods |
| 3 | Audit available information, real rounding, and storage costs | Require computable transient bounds; charge generator/schedule construction and initial information; implement a quantizer and measure bytes, work, time, and energy |
| 4 | Complete the Ulam/ACU/Scholze primary-source reconstruction | Pin bytes and declarations, separate existence from axiomatic consequences, and specify any transport into the library |
| 5 | Reduce a concrete optimization task to a placed tensor transformation | Prove local-map, branching, approximation, denominator, and modulus hypotheses; abandon the lower-bound transfer if they fail |
| 6 | Use scored exterior powers or filtered-rank heights in resource-constrained selection | Compare against Edmonds/Bach baselines; require a new guarantee or reproducible advantage, not a renaming of matroid optimization |

## File ownership and compatibility

The parallel `codex/p0-p1-p2-formalization` branch was inspected read-only at
`e8e2223` and rechecked at `abd2dc11636559488ecc781fd1d6e530a89cb8e9`.
Only `OptimizationDynamics/All.lean` overlaps its changed paths. Its
established-result modules are not edited. New formal material
belongs to `Complexity/Precision` and `LowerBound/Precision`; executable research
belongs to `research/precision`; records belong to `docs/research`. No existing
definitions or public signatures change. The only necessary common import
change is generated coverage in `OptimizationDynamics/All.lean`.

The modules stay opt-in through their individual imports. They are preliminary
research interfaces, not newly reviewed headline entries in the main literature
index. On integration, rerun the import generator after combining branches;
do not replace the other branch's generated umbrella. No push, merge, or
publication of unpublished research is part of this cycle.

See [results](RESULTS.md), [bibliography](BIBLIOGRAPHY.md), and
[precision theory and experiments](precision.md). The
[validation checkpoint](VALIDATION.md) records completed checks and their scope.
