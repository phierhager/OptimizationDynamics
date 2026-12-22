# Minimax and variational-inequality existence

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
| `VI.WeakExistence` | A pairwise pseudomonotone continuous-dual field on a nonempty weakly compact convex domain has a Minty solution without continuity of the field. Hemicontinuity gives a Stampacchia solution. Reflexive spaces specialize this to bounded closed convex domains. Monotone-field interfaces are also provided. |
| `VI.CoerciveExistence` | On closed convex, possibly unbounded domains: continuous fields in proper normed spaces, and pairwise pseudomonotone hemicontinuous fields in arbitrary reflexive normed spaces. A strict outward radial pairing on one positive-radius sphere suffices. Asymptotic pairing coercivity constructs the radius. |
| `VI.StrongMonotone` | Unique solutions under positive strong monotonicity and hemicontinuity, constructed globally Lipschitz load solution maps, and dual/normal-cone residual bounds. See the [nonlinear inverse guide](NONLINEAR_INVERSES.md). |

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

For pairwise pseudomonotone fields, weak compactness does not require the nonlinear displacement pairing to
be weakly lower semicontinuous. Instead the proof intersects the Minty halfspaces
`{x | 0 ≤ F y (y - x)}`. Each comparison value `F y` is fixed and hence weakly continuous;
pairwise pseudomonotonicity supplies the KKM covering property. Hemicontinuity is used only afterward in
Minty's lemma. The discontinuous jump-field regression has a Minty solution and no Stampacchia
solution, showing why that last hypothesis matters. Pairwise pseudomonotonicity uses the
repository's existing implication `0 ≤ F x (y - x) → 0 ≤ F y (y - x)`. It holds in any dimension.
The broader operator theory using Brézis's weak-sequential definition remains unformalized here.

The coercive proof first solves the VI on the intersection with a closed ball. The feasible
anchor excludes a boundary solution when the radial pairing is strictly outward. A VI on a
neighborhood of a point in a convex domain is global: its fixed linear functional has a local,
hence global, minimum. Norm-compact truncations cover continuous fields in proper spaces;
weakly compact truncations cover pairwise pseudomonotone hemicontinuous fields in reflexive spaces.
`IsPairingCoerciveOn F s a` states that `F x (x - a) / dist x a` tends to `+∞` along feasible
points at growing distance from `a`, using the usual quantified target/radius formulation.
This condition supplies a positive-radius truncation, including when the domain is unbounded.

The reflexivity and compactness arguments reuse the repository's existing
[weak-space calculus](../../OptimizationDynamics/Foundations/Analysis/Normed/Module/WeakSpace.lean)
and the pinned mathlib Banach–Alaoglu proof. Complete inner product spaces are reflexive by
the existing Riesz representation instance. The existing
[Šmulian module](../../OptimizationDynamics/Foundations/Analysis/Normed/Module/EberleinSmulian.lean)
also gives weak subsequences in reflexive spaces; the general converse of Šmulian's theorem
remains outside that module's scope.

[Regression examples](../../OptimizationDynamicsTest/Core/Minimax.lean) include an infinite KKM
family indexed by an unbounded interval, an infinite relative-closed family, a Ky Fan
bifunction with a non-quasiconvex lower section, Sion on an unbounded maximizing domain,
and a VI on the countably infinite product cube with its product topology. An arbitrary
normed-space segment example derives a prescribed dual coordinate from the constructed VI.
The [weak/coercive regressions](../../OptimizationDynamicsTest/VI/CoerciveVI.lean) add a discontinuous
monotone field, two continuous nonmonotone cubic fields on all of ℝ, a constant field with no
unconstrained VI solution, and a translated identity on any real Hilbert space. The last
example constructs the solution using asymptotic pairing coercivity, without finite-dimensionality.
One of the nonmonotone cubic fields also satisfies pairwise pseudomonotonicity and exercises
the corresponding reflexive-space coercivity theorem.

The KKM distance and simplex pullback proofs are ported from the Apache-2.0 module of
[math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis/blob/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis/KKM.lean),
using the existing simplex geometry and audited Brouwer proof. Sion reuses the pinned mathlib
proof. Source revisions, licenses, and the scope of the compatibility audit are recorded in
[the upstream audit](../UPSTREAM_COMPATIBILITY.md).
