# Constructed Filippov solutions

A discontinuous autonomous field `f : E → E` has actual global forward Filippov
solutions on a finite-dimensional real normed space when
`‖f(x)‖ ≤ C (1 + ‖x‖)` holds almost everywhere for a measure positive on nonempty
open sets. The conclusion uses the same coefficient `C`. Lebesgue measure is a
standard instance. The field need not be continuous or measurable for this
essential-convexification construction.

[Essential convexification](../../OptimizationDynamics/Foundations/Analysis/ODE/Filippov/Basic.lean)
defines `ODE.filippovSet μ f x` as the intersection, over all positive radii and
all `μ`-null sets `N`, of the closed convex hull of `f '' (ball x δ \ N)`.
This removes null exceptional values before taking the local hull. Its graph and
values are closed, its values are convex, null modifications leave it unchanged at
every point, and a continuity point has the singleton value `{f(x)}` whenever
open sets have positive measure. These calculus results allow arbitrary metric
sources and real normed targets, without finite dimension or field measurability.

[Nonemptiness and compactness](../../OptimizationDynamics/Foundations/Analysis/ODE/Filippov/Compact.lean)
follow from an original almost-everywhere bound on one neighborhood. Positivity
of open sets ensures that deleting a null set leaves a nonempty neighborhood.
The native compact directed-intersection theorem then constructs a point in all
the closed convex hulls. Only the target must be finite dimensional. A closed-ball
upper bound itself needs no finite-dimensional hypothesis.

[Global existence](../../OptimizationDynamics/Foundations/Analysis/ODE/Filippov/Existence.lean)
derives classical Marchaud regularity from the original a.e. linear-growth bound.
The existing closed-graph compact-tube criterion gives native upper hemicontinuity;
the proved [inclusion engine](DIFFERENTIAL_INCLUSIONS.md) then constructs the path.
No solution, solution family, essential-hull regularity certificate, or invariant
region is assumed. For any initial time `s` and state `x₀`,
`ODE.exists_global_filippov_solution` constructs a path `γ` with:

- `γ(s) = x₀`;
- native absolute continuity and a Lipschitz bound on every forward compact interval;
- an actual derivative in `filippovSet μ f (γ(t))` for almost every forward time;
- `‖γ(t)‖ + 1 ≤ (‖x₀‖ + 1) exp(C (t-s))` for `t ≥ s`.

`ODE.IsFilippovSolutionFrom` uses native curve regularity and explicit a.e.
derivatives. `ODE.filippovSolution` selects a curve only after public proved
existence; `ODE.filippovSolution_spec` records all its properties. Null modifications
of the field preserve the entire solution predicate, including paths that remain
on a null discontinuity surface for a positive time interval.

The [regressions](../../OptimizationDynamicsTest/OptimalControl/Filippov.lean) identify the selected
path of a constant field modified at zero to violate the pointwise growth bound.
An inward scalar jump has the interval `[-1,1]` at its discontinuity, and the actual
selected path from zero stays zero. That same path fails the original field's ODE
almost everywhere in time: a spatial null set can contain the whole trajectory.
For the zero measure every Filippov set is empty, guarding the positive-open-measure
hypothesis.

The [audit](../UPSTREAM_COMPATIBILITY.md) credits the selected essential-convexification
calculus and distinguishes it from the new regularity and existence construction.
Raw nonautonomous fields, local maximal continuation, and general infinite-dimensional
Filippov existence remain outside this result. Toolchain and dependency pins are unchanged.
