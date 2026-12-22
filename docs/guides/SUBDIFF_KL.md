# Intrinsic subdifferential KL inequalities

The local KL property uses the existing norm-limiting subdifferential of an extended-real
functional. Compact uniformization constructs one inequality from pointwise local
inequalities. A trajectory bridge then proves finite length and convergence to an actual
critical point from sufficient decrease and relative error for actual subgradients.

| Module | Interface and proved result |
| --- | --- |
| [Desingularizing](../../OptimizationDynamics/Foundations/Analysis/Calculus/Desingularizing.lean) | One concave desingularizer predicate, its tangent and derivative inequalities, and power profiles with exponent in `[0, 1)`. |
| [SubdiffKL](../../OptimizationDynamics/Foundations/Analysis/Calculus/SubdiffKL.lean) | Local norm-limiting KL, compact uniformization, and continuous-linear-equivalence invariance with norm scaling. |
| [SubdiffKLNorm](../../OptimizationDynamics/Foundations/Analysis/Calculus/SubdiffKLNorm.lean) | Actual subgradients of the norm and its local KL property on every real normed space. |
| [AsymptoticCompactness](../../OptimizationDynamics/Foundations/Topology/AsymptoticCompactness.lean) | A Cauchy sequence approaching a nonempty compact set converges to an actual point of that set, without ambient completeness. |
| [Descent.SubdiffKL](../../OptimizationDynamics/Convergence/Descent/SubdiffKL.lean) | Finite length and critical convergence from local KL, compact attraction, sufficient decrease, and actual relative-error subgradients. |
| [ImplicitPowerDescent](../../OptimizationDynamics/Sequences/ImplicitPowerDescent.lean) | Finite, geometric, and polynomial envelopes from a power of the new value bounded by the preceding decrease. |
| [Descent.KLRate](../../OptimizationDynamics/Convergence/Descent/KLRate.lean) | Objective and iterate rate trichotomies, with constructed critical limits from pointwise local power KL on the attracting compact level set. |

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
[existing finite-length theorem](../../OptimizationDynamics/Convergence/Descent/KurdykaLojasiewicz.lean).
The result gives summable step distances and a Cauchy sequence. Zero gaps use the existing
finite-termination case and require no derivative at zero.

`subdiffKL_critical_convergence_of_local_compact` constructs a limit `z ∈ C` and proves
`0 ∈ limitingSubdiff φ z`. Compactness supplies a convergent subsequence of nearest
points; the Cauchy property yields convergence of the whole trajectory. Relative error
forces the dual sequence to zero. The constant level on `C` identifies the limiting
energy before the existing energy-closed graph theorem is applied. No completeness of
the ambient normed space, finite dimensionality, lower semicontinuity, or supplied limit
or criticality witness is assumed.

[Regressions](../../OptimizationDynamicsTest/Convex/SubdiffKL.lean) reject infinite base energies,
zero horizons, and the excluded exponent endpoint. They construct norm subgradients in
`lp ℝ 1`, uniformize around two separated constant-level points, and run the complete
convergence bridge on a quadratic geometric descent with positive energy at every step.
The [finite-jump regression](../../OptimizationDynamicsTest/Convex/LimitingSubdiff.lean) continues
to show why point and dual convergence alone cannot replace energy convergence.

## Exponent-dependent rates

For a power desingularizer with `A > 0` and `θ ∈ [0, 1)`, the same standard
new-iterate relative-error convention gives the **implicit** objective recurrence

```text
E(n+1)^(2θ) ≤ ((A*b)²/a) * (E(n) - E(n+1)),   when E(n+1) > 0.
```

The [scalar lemmas](../../OptimizationDynamics/Sequences/ImplicitPowerDescent.lean) construct
the rate constants and the start of the tail. The polynomial proof uses a positive
inverse-power increment: one case handles a decrease by at least a factor of two; the
other uses the mean value theorem between comparable consecutive values. It does not
replace the new-value recurrence by a stronger current-value condition.

| Exponent | Objective gap | Distance to the limit |
| --- | --- | --- |
| `θ = 0` | Eventually zero | Finite termination at the critical point |
| `0 < θ ≤ 1/2` | Geometric envelope | Geometric envelope |
| `1/2 < θ < 1` | `O(n^(-1/(2θ-1)))` | `O(n^(-(1-θ)/(2θ-1)))` |

The objective theorem requires no convergence of the iterates. The metric iterate theorem
uses a supplied limit for its quantitative bound. It derives
`dist (x n) z ≤ 2 * dist (x n) (x (n+1)) + (b/a) * ψ(E(n+1))` along the tail from the
existing two-step KL estimate. The previous finite-length theorem retains its statement
and now shares that step estimate.

`subdiffKL_critical_rate_trichotomy_of_local_compact` constructs the critical point before
proving rates. Each point of the attracting compact constant finite level set supplies a
local power KL property with the same exponent; its neighborhood, horizon, and coefficient
may vary. Generic compact uniformization first gives convergence. The local power property
at the constructed limit then gives the rate. Neither a limit, a uniform power inequality,
nor a rate envelope is supplied as an existence witness. Ambient completeness and finite
dimensionality remain unnecessary. Envelopes are explicit bounds on `x(N+n)` in powers
of `q^n` or `(n+1)`.

The [rate regressions](../../OptimizationDynamicsTest/Core/KLRate.lean) use actual norm and quartic
objectives, actual norm-limiting subgradients, sufficient decrease, and the preceding-step
relative-error bound. The quartic path is positive at every step and has the predicted
inverse-square-root distance envelope. A separate proof rejects every geometric envelope
of the exact shape returned by the library. The quadratic regression in
[SubdiffKL](../../OptimizationDynamicsTest/Convex/SubdiffKL.lean) constructs the critical limit and
a geometric envelope at exponent one half.

The independent desingularizer slice and the intrinsic KL slice were selected from fully
read Apache-2.0 PaperLib sources at exact revision
`6fbdced1be1cb1154052f19f5ca64052e32dc819`; see
[the compatibility audit](../UPSTREAM_COMPATIBILITY.md). These modules reuse one shared
subdifferential and desingularizer interface on unchanged Lean/mathlib v4.34.1. The
metric-slope/Ekeland dependency graph and automatic semialgebraic KL theorems remain
separate work. Convergence specializations use the actual proximal algorithms described below.
[Constructed nonconvex proximal backtracking](NONCONVEX_PROX.md) supplies actual infinite
trajectories, uniform decrease, and composite limiting subgradients with standard relative
error. Its convergence specialization now constructs a finite-length path and critical
limit from a finite start, compact initial composite sublevel, and local KL at critical
points. Proximal comparison and lower semicontinuity prove the required subsequence
energy continuity; it is not an additional continuity hypothesis on the nonsmooth term.

The [compact-descent bridge](../../OptimizationDynamics/Convergence/Descent/CompactKL.lean)
constructs the common finite cluster level from compact containment, monotone energies,
and finite matching energies along convergent subsequences. Vanishing steps and the actual
subgradient graph give criticality at every cluster point before local KL is used. It
reuses `trajectoryLimitSet` and the intrinsic convergence theorem on arbitrary real normed
spaces. The generic bridge retains its subsequence condition; the proximal specialization
derives it from actual minimization. [Two-block proximal alternating minimization](PROXIMAL_ALTERNATING.md)
also constructs both block minima, actual composite residuals, and a critical finite-length
path. Its two block comparisons derive matching cluster energies without continuity of
the nonsmooth terms. The independent
inverse-power argument and rate witnesses were additionally selected from the fully read
discrete KL source at the same exact revision; its foreign optimization and rate predicates
are omitted, and the standard new-iterate convention is retained.
