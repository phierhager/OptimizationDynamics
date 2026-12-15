# Minimax and compact-convex VI existence

These modules use the repository's pinned Lean/mathlib v4.34.1. Every existence theorem
constructs its witness from topological and order hypotheses. No finite-dimensionality,
candidate equilibrium, or monotonicity of the field is assumed unless stated below.

| Targeted module under `OptimizationDynamics` | Results and hypotheses |
| --- | --- |
| `ForMathlib.Analysis.Convex.KKM` | Finite KKM intersection in an arbitrary real topological vector space; infinite intersection when one closed fiber is compact; relative-closed fibers on a nonempty compact convex domain. Indexed points may repeat. No Hausdorff assumption is needed. |
| `ForMathlib.Analysis.Convex.KyFan` | A real bifunction lower semicontinuous in its first argument and quasiconcave in its second on a nonempty compact convex domain has a row bounded above by any common real diagonal bound `r`. Only convexity of the strict upper sections at `r` is actually needed. |
| `ForMathlib.Analysis.Convex.Minimax` | Sion equality with only the minimizing domain compact, under lower-semicontinuous/quasiconvex and upper-semicontinuous/quasiconcave sections. Both ambient spaces are arbitrary real topological vector spaces with continuous group operations. |
| `VI.TopologicalExistence` | Linear-pairing VI existence on a nonempty compact convex domain of any real topological vector space. For each feasible `y`, `x ↦ F x (x - y)` is lower semicontinuous on the domain. The field takes values in the algebraic dual, so no topology on the dual is imposed. |
| `VI.Existence` | The continuous-dual version for an arbitrary real normed space, using continuity of the field in the dual norm. Completeness and finite-dimensionality are unnecessary. |

Ky Fan and Sion have different hypotheses. Ky Fan requires no quasiconvexity in the first
argument and no semicontinuity in the second. Its compact domain is shared by both arguments
and its conclusion uses a diagonal bound. Sion allows two different domains and gives equality
of minimax values. The one-compact-domain version permits an empty or unbounded maximizing
domain. The real-cost interface evaluates the extrema in `EReal`, retaining infinite
intermediate values. With both domains nonempty and compact, a further interface returns an
attained real saddle point.

The topological VI statement also applies when the ambient topology is weak. Its compactness
and displacement-semicontinuity hypotheses must hold in that chosen topology; norm continuity
alone does not assert weak continuity. The normed wrapper specializes it to the usual
`VI.IsVISolution` predicate without changing existing theorem names.

[Regression examples](../OptimizationDynamicsTest/Minimax.lean) include an infinite KKM
family indexed by an unbounded interval, an infinite relative-closed family, a Ky Fan
bifunction with a non-quasiconvex lower section, Sion on an unbounded maximizing domain,
and a VI on the countably infinite product cube with its product topology. An arbitrary
normed-space segment example derives a prescribed dual coordinate from the constructed VI.

The KKM distance and simplex pullback proofs are ported from the Apache-2.0 module of
[math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis/blob/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis/KKM.lean),
using the existing simplex geometry and audited Brouwer proof. Sion reuses the pinned mathlib
proof. Source revisions, licenses, and the scope of the compatibility audit are recorded in
[the upstream audit](UPSTREAM_COMPATIBILITY.md).
