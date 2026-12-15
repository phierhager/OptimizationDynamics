# Intrinsic subdifferential KL inequalities

The local KL property uses the existing norm-limiting subdifferential of an extended-real
functional. Compact uniformization constructs one inequality from pointwise local
inequalities. A trajectory bridge then proves finite length and convergence to an actual
critical point from sufficient decrease and relative error for actual subgradients.

| Module | Interface and proved result |
| --- | --- |
| [Desingularizing](../OptimizationDynamics/ForMathlib/Analysis/Calculus/Desingularizing.lean) | One concave desingularizer predicate, its tangent and derivative inequalities, and power profiles with exponent in `[0, 1)`. |
| [SubdiffKL](../OptimizationDynamics/ForMathlib/Analysis/Calculus/SubdiffKL.lean) | Local norm-limiting KL, compact uniformization, and continuous-linear-equivalence invariance with norm scaling. |
| [SubdiffKLNorm](../OptimizationDynamics/ForMathlib/Analysis/Calculus/SubdiffKLNorm.lean) | Actual subgradients of the norm and its local KL property on every real normed space. |
| [AsymptoticCompactness](../OptimizationDynamics/ForMathlib/Topology/AsymptoticCompactness.lean) | A Cauchy sequence approaching a nonempty compact set converges to an actual point of that set, without ambient completeness. |
| [Descent.SubdiffKL](../OptimizationDynamics/Convergence/Descent/SubdiffKL.lean) | Finite length and critical convergence from local KL, compact attraction, sufficient decrease, and actual relative-error subgradients. |

`IsDesingularizingOn η ψ` requires a positive horizon, `ψ 0 = 0`, continuity and concavity
on `[0, η)`, and differentiability with strictly positive derivative on `(0, η)`. The
power profile is `c / (1 - θ) * r ^ (1 - θ)` for positive `r`, extended by zero otherwise.
Positive `c` and `0 ≤ θ < 1` construct a desingularizer; `θ = 1` is excluded.

`SatisfiesSubdiffKLOn φ U c η ψ` bounds every actual norm-limiting subgradient at points
of `U` with **finite** energy in `(c, c + η)`:

```text
1 ≤ deriv ψ ((φ x).toReal - c) * ‖ξ‖,   ξ ∈ limitingSubdiff φ x.
```

Both infinity guards are explicit. `toReal` is never used to identify an infinite value
with a finite energy. This universal inequality does not assert the existence of a
subgradient at an arbitrary point. The norm example constructs those witnesses separately
using the existing Hahn–Banach theorem, including in infinite dimension.

`exists_uniform_subdiffKL_of_isCompact` takes a **nonempty** compact set `C`, a constant
finite value `φ = c` on `C`, and the local property at every point of `C`. It constructs
`ε > 0`, `η > 0`, and a single desingularizer on the tube
`{x | Metric.infDist x C < ε}`. The proof uses a finite cover, minima of positive radii
and horizons, and a finite sum of desingularizers. The nonempty hypothesis matters because
mathlib defines `infDist x ∅ = 0`.

For a trajectory, `subdiffKL_finite_length_of_local_compact` additionally takes attraction
`infDist (x n) C → 0`, finite real energies tending to `c`, positive constants `a, b`,
actual `ξ n ∈ limitingSubdiff φ (x n)`, and

```text
a * dist (x n) (x (n+1))² ≤ (φ (x n)).toReal - (φ (x (n+1))).toReal,
‖ξ (n+1)‖ ≤ b * dist (x n) (x (n+1)).
```

It derives nonnegative energy gaps and the uniform tail inequality required by the
[existing finite-length theorem](../OptimizationDynamics/Convergence/Descent/KurdykaLojasiewicz.lean).
The result gives summable step distances and a Cauchy sequence. Zero gaps use the existing
finite-termination case and require no derivative at zero.

`subdiffKL_critical_convergence_of_local_compact` constructs a limit `z ∈ C` and proves
`0 ∈ limitingSubdiff φ z`. Compactness supplies a convergent subsequence of nearest
points; the Cauchy property yields convergence of the whole trajectory. Relative error
forces the dual sequence to zero. The constant level on `C` identifies the limiting
energy before the existing energy-closed graph theorem is applied. No completeness of
the ambient normed space, finite dimensionality, lower semicontinuity, or supplied limit
or criticality witness is assumed.

[Regressions](../OptimizationDynamicsTest/SubdiffKL.lean) reject infinite base energies,
zero horizons, and the excluded exponent endpoint. They construct norm subgradients in
`lp ℝ 1`, uniformize around two separated constant-level points, and run the complete
convergence bridge on a quadratic geometric descent with positive energy at every step.
The [finite-jump regression](../OptimizationDynamicsTest/LimitingSubdiff.lean) continues
to show why point and dual convergence alone cannot replace energy convergence.

The independent desingularizer slice and the intrinsic KL slice were selected from fully
read Apache-2.0 PaperLib sources at exact revision
`6fbdced1be1cb1154052f19f5ca64052e32dc819`; see
[the compatibility audit](UPSTREAM_COMPATIBILITY.md). These modules reuse one shared
subdifferential and desingularizer interface on unchanged Lean/mathlib v4.34.1. The
metric-slope/Ekeland dependency graph, automatic semialgebraic KL theorems, exponent
convergence rates, and proximal/alternating algorithm specializations remain separate work.
