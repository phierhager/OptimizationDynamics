# Working research bibliography

This supplements `docs/references.bib` without changing the parallel branch's
shared citation index. **Read** means the specific interfaces/sections listed
in the source manifest were inspected. **Pending** means no claim of a full
source audit. This is a research queue, not evidence that every listed paper
has been studied.

| Key | Reference | Status and use |
| --- | --- | --- |
| OAI-ATG | OpenAI, [Arithmetic tensor geometry](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), December 2026 archive edition | Read selected sections; Theorem 1.1, Section 2, Appendices A–B; arithmetic error models and structured tensor certificates |
| OAI-EG | OpenAI, [Euclidean geometry in the asymptotic spectrum of tensors](https://github.com/openai/math/blob/d8a83e95f2784780115951f4e26343f0de305676/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), 24 November 2026 | Read selected sections; compatible prices, mean width, and the sum-rule obstruction |
| ULAM | Ulam.ai, [Shtukas over Spec Z: Definition, Calculus and Use](https://www.ulam.ai/archive/shtukas-over-spec-z.pdf), 15 December 2026 | Primary text pending; identified through a pinned secondary source; access blocked |
| ACU | Alpöge–Anonymous–Claude, [released formal-source mirror, project 13](https://github.com/Deicyde/alpoge-dec14/tree/e4d4ff2f8631c051f6ddfc27bb8e47996bd4ff92/Arithmetic/project-13/src/P) | Source location from secondary literature; declarations and axioms not audited or replayed |
| SCHOLZE | Peter Scholze, [Gestalten](https://people.mpim-bonn.mpg.de/scholze/Gestalten.pdf) | Pending; base flow, geometry, and distinction from an absolute-shtuka construction |
| HEIGHTS | [Heights, subgradients and the exact joint entropy allowance](https://github.com/JoseBrox/Absolute-shtukas-reverse-engineering/blob/b7a8103a0985a4290571d5ad05059b3da0ba1f63/research/intrinsic-comparison/ulam-heights.md), CP-S17-H, 15 December 2026 | Read secondary argument; credited to its original Support author and Main/D audit; not a primary existence theorem |
| STRASSEN | V. Strassen, *The asymptotic spectrum of tensors*, J. reine angew. Math. 384 (1988), 102–152, [DOI](https://doi.org/10.1515/crll.1988.384.102) | Foundational reference cited by both OpenAI papers; full re-reading pending |
| BACH | F. Bach, [Learning with Submodular Functions: A Convex Optimization Perspective](https://arxiv.org/abs/1111.6453), 2013 | Prior-art baseline for rank/height optimization; Proposition 3.2 identified by the secondary note |
| EDMONDS | J. Edmonds, *Matroids and the greedy algorithm*, Mathematical Programming 1 (1971), 127–136 | Established selection baseline, located in ATG references; full source pending |
| BV | S. Boyd and L. Vandenberghe, [Convex Optimization](https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf), Cambridge, 2004 | Established support-function and Lagrange-duality tools; source audit pending |
| DW | G. B. Dantzig and P. Wolfe, *Decomposition principle for linear programs*, Operations Research 8 (1960), 101–111, [DOI](https://doi.org/10.1287/opre.8.1.101) | Prior-art queue for separable certificate discovery; no originality assigned to decomposition |
| HIGHAM | N. J. Higham, *Accuracy and Stability of Numerical Algorithms*, second edition, SIAM, 2002 | Numerical-model baseline; translating absolute oracle bits into rounding guarantees remains open |
| CH | E. Carson and N. J. Higham, *Accelerating the Solution of Linear Systems by Iterative Refinement in Three Precisions*, SIAM J. Scientific Computing 40 (2018), A817–A847, [DOI](https://doi.org/10.1137/17M1140819) | Pending comparison for real mixed-precision implementations |
| SLB | M. Schmidt, N. Le Roux and F. Bach, [Convergence Rates of Inexact Proximal-Gradient Methods for Convex Optimization](https://arxiv.org/abs/1109.2415), 2011 | Pending comparison for inexact-optimization error scheduling |
| DT | Y. Drori and M. Teboulle, [Performance of first-order methods for smooth convex minimization: a novel approach](https://arxiv.org/abs/1206.3209), 2014 | Classical PEP baseline; no novelty claimed for a certificate-based approach alone |
| THG | A. B. Taylor, J. M. Hendrickx and F. Glineur, [Smooth Strongly Convex Interpolation and Exact Worst-Case Performance of First-Order Methods](https://arxiv.org/abs/1502.05666), 2017 | Existing interpolation architecture; resource constraints would supplement these tests |
| QSGD | D. Alistarh, D. Grubic, J. Li, R. Tomioka and M. Vojnovic, [QSGD: Communication-Efficient SGD via Gradient Quantization and Encoding](https://arxiv.org/abs/1610.02132), 2017 | Pending distributed quantization baseline; stochastic encoding differs from the deterministic box model |
| KARP | R. M. Karp, *Reducibility Among Combinatorial Problems*, 1972, [DOI](https://doi.org/10.1007/978-1-4684-2001-2_9) | Established MAX-CUT hardness used in the explicit incidence-matrix reduction |

Before making a priority claim for P-02/P-03, audit the interval-analysis,
robust optimization, quantization/transform-coding, and inexact-solver
literatures. Before any release, move applicable verified citations into the
main bibliography with exact theorem locators and retain authorship and
provenance distinctions.
