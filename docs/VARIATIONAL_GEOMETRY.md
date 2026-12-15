# Regular subgradients and variational normals

[VariationalGeometry](../OptimizationDynamics/ForMathlib/Analysis/Calculus/VariationalGeometry.lean)
works in `OptimizationDynamics.VariationalAnalysis`. Regular normals and regular subgradients
use neighborhood inequalities in arbitrary real seminormed spaces. Norm-limiting normal
closedness, convex exactness, and the epigraph characterization use real normed spaces.
No finite-dimensionality or completeness is imposed on these general results.

## Regular and norm-limiting normals

`frechetNormalCone S x` contains the continuous dual functionals `ξ` with `x ∈ S` and

```text
ξ (y - x) ≤ ε * ‖y - x‖
```

eventually for `y → x` within `S`, for every `ε > 0`. It is empty outside `S`. Its values
are closed and convex, closed under addition and nonnegative scalar multiplication.
Every regular normal pairs nonpositively with the existing mathlib Bouligand contingent
cone `tangentConeAt ℝ≥0 S x`; the tangent cone is not redefined.

`limitingNormalCone S x` consists of norm limits of regular normals along norm-convergent
feasible sequences approaching `x`. It is norm closed and closed under nonnegative scaling,
but need not be convex. Nonemptiness implies `x ∈ closure S`; for closed `S`, this gives
feasibility. On nonclosed sets, a limiting normal can exist at an exterior boundary point
even though the regular normal there is empty.

This is explicitly a **norm-limiting** construction. Weak-star limiting normals in general
Banach spaces are not identified with it. Open sets have only the zero normal at feasible
points. At each feasible point of any convex set, regular and norm-limiting normals agree;
closedness of that convex set is not needed.

[VariationalNormals](../OptimizationDynamics/VI/VariationalNormals.lean) identifies both
cones with the existing `OptimizationDynamics.normalCone S x` at feasible convex points.
The existing cone is a global polar defined even outside `S`, so the bridge retains
feasibility explicitly. The existing Hilbert normal-cone operator and its projection
resolvent therefore remain the canonical convex interfaces.

## Extended-real regular subgradients

`frechetSubdiff f x`, for `f : E → EReal`, is empty when `f x` is either infinity. At a
finite base value, it consists of functionals satisfying

```text
(f x).toReal + ξ (y - x) - ε * ‖y - x‖ ≤ f y
```

eventually near `x`, for every `ε > 0`. The inequality retains the extended-real value on
the right. An infinite base value is never replaced by the real default of `toReal`.

The regular subdifferential is closed and convex. At a finite-valued local minimum it
contains zero. A smooth constrained local minimum has the negative derivative in the
regular normal cone, even for nonconvex or nonclosed feasible sets. For functions never
taking negative infinity, adding regular subgradients gives a regular subgradient of the
sum. Adding a differentiable real function shifts the regular subdifferential exactly
by its actual derivative at the base point.

For `f x = r` real, membership is equivalent to regular-normal membership of
`(u,t) ↦ ξ u - t` in the real epigraph at `(x,r)`. If this epigraph is convex, the regular
subgradient inequality is equivalent to the global continuous-dual supporting inequality,
with base finiteness retained.

[FrechetConvex](../OptimizationDynamics/Prox/FrechetConvex.lean) connects this directly to
the existing Hilbert `subdifferentialOn f s` graph for a real convex objective on an arbitrary
convex effective domain. It uses the objective's real values on `s` and `+∞` elsewhere.
Membership outside `s` is empty on both sides. The bridge requires no continuity, closedness,
completeness, or nonempty-domain assumption.

[Clarke](../OptimizationDynamics/ForMathlib/Analysis/Calculus/Clarke.lean) proves that every
regular subgradient of a real function belongs to its existing Clarke generalized gradient,
without requiring local Lipschitz continuity. The inclusion can be strict. Further limiting
subdifferential calculus, weak-star limiting geometry, Clarke normal cones, and general
tangent-cone calculus remain to be integrated.

## Counterexamples and validation

The library proves exact normal formulas for the union of two coordinate axes in the
Euclidean plane. At the origin its regular normal is `{0}`, while its norm-limiting normal
consists of functionals annihilating one coordinate axis or the other. Explicit coordinate
functionals belong, but their midpoint does not. Thus this closed set is not normally
regular there, and its limiting normal is not convex.

[Tests](../OptimizationDynamicsTest/VariationalGeometry.lean) also check a nonclosed half-line's
exterior limiting normal, the constrained Fermat sign, and an indicator's one-sided boundary
gradient and empty exterior value. The concave cusp has an empty regular subdifferential and
a nonempty Clarke gradient; a smooth quadratic perturbation preserves that empty regular
value. Positive and negative infinite base values remain infeasible.

The normal-geometry source at exact formal-papers revision
`6fbdced1be1cb1154052f19f5ca64052e32dc819` was read in full (910 lines) before selecting its
Apache-2.0 proofs. The local modules preserve source, revision, license, and modification
notes and compile on pinned Lean/mathlib v4.34.1. The newer project, its separate evaluation
pairing, and its convex-subdifferential definition are not imported. The bridges use the
library's existing convex objects.
