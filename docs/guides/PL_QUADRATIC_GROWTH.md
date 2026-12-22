# Constructed PL minima and distance bounds

```lean
import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
```

The [proofs](../../OptimizationDynamics/Convergence/GradientDescent/QuadraticGrowth.lean)
use the existing `IsPolyakLojasiewicz μ f g fmin`, the actual derivative
`HasFDerivAt f (innerSL ℝ (g x)) x`, a global `L`-Lipschitz gradient, `L > 0`,
`μ > 0`, and the objective floor `fmin ≤ f x`. Positivity and the floor are explicit:
the shared PL predicate contains only the gradient inequality.

On a complete real inner-product space, `gradientDescent_tendsto_minimum_of_pl`
constructs a limit `xStar` of the actual orbit `(gradientStep η g)^[n] x₀` with
`f xStar = fmin`. The step is positive with `ηL ≤ 1` and `ημ ≤ 1`. The orbit has
summable successive distances and obeys

```text
(1-ηL/2) sqrt(μ/2) ‖x₀-xStar‖ ≤ sqrt(f(x₀)-fmin).
```

No minimizer, cluster point, convexity, finite dimension, compact sublevel, or
trajectory convergence is supplied. The proof derives a gradient self-bound and
telescoping square-root gaps from the shared actual-step descent estimate. The
existing PL objective rate identifies the constructed limit's value.

Choosing increasingly small positive steps and passing to the metric distance
gives the sharp bound

```text
μ/2 * infDist(x, {z | f(z)=fmin})² ≤ f(x)-fmin.
```

This theorem constructs nonemptiness of the minimum set too. It does not claim
that a closest point in a general nonconvex Hilbert-space minimum set is attained.
For convex objectives, the existing metric projection constructs a closest minimum.
For finite-dimensional objectives, mathlib's closed-set nearest-point theorem does
so without convexity. Both give the same sharp bound at the constructed point.

Conversely, a differentiable convex objective with a global floor, a nonempty minimum
set, and the displayed metric quadratic growth satisfies PL with modulus `μ/4`.
This converse requires neither completeness nor finite dimension, gradient
Lipschitzness, or an attained closest minimum. Supporting hyperplanes and
`Metric.le_infDist` prove the required distance estimate directly.

The [regressions](../../OptimizationDynamicsTest/Core/PLQuadraticGrowth.lean) include
`W(r)=r²+3 sin²(r)`, proved nonconvex, with an actual globally Lipschitz derivative
and positive PL modulus. Its actual descent orbit from `1` converges to `0`, has
finite length, and stays positive at every finite iteration. For
`F(x,y)=x²/2`, the minimum set is the entire vertical axis and descent from `(1,7)`
converges to `(0,7)`. The converse is also exercised on an arbitrary real
inner-product space without completeness. A quartic at its true floor is checked
to have no positive global PL modulus.

Selected proofs are adapted from the pinned Apache-2.0 source documented in the
[compatibility audit](../UPSTREAM_COMPATIBILITY.md). No parallel smoothness, PL,
quadratic-growth, or projection predicate is introduced. These results are reused by
the [actual accelerated coordinate restart analysis](RANDOMIZED_COORDINATE.md); they do not themselves
complete the full randomized-coordinate entry or the P0–P2 program.
