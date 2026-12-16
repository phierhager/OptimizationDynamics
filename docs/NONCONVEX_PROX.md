# Nonconvex proximal points and backtracking

```lean
import OptimizationDynamics.Prox.Nonconvex
import OptimizationDynamics.Convergence.ProximalGradient.Backtracking
```

The [proximal foundation](../OptimizationDynamics/Prox/Nonconvex.lean) reuses
`Prox.proximalPoints`: minimizers of `g.toReal + ‖· - center‖²/(2γ)` on
`{z | g z ≠ ⊤}`. The extended-real objective is retained until each conversion is
justified by finite-value guards. Convexity, uniqueness, and a closed effective domain
are unnecessary.

## Existence and optimality

For a positive parameter, a proper lower-semicontinuous objective bounded below by a
real constant has an actual proximal minimizer at every center in a **proper normed
group**. Closed balls supply compactness; this existence theorem does not cover an
arbitrary infinite-dimensional Hilbert space. A finite comparison point and the quadratic
lower bound reduce the problem to an attained compact minimum. The constructed minimum
is proved finite before using `toReal`.

Optimality needs only a real inner product space. An actual proximal point `y` centered
at `x - γ • v` gives the regular subgradient represented by
`γ⁻¹ • (x - y) - v`. With an actual derivative `F y` of the smooth term at the new
point, the composite regular, hence norm-limiting, subgradient is represented by
`γ⁻¹ • (x - y) + (F y - F x)`. If
`‖F y - F x‖ ≤ L * ‖y - x‖`, its dual norm is at most
`(γ⁻¹ + L) * ‖y - x‖`. No composite subgradient witness is supplied.

A quadratic upper model for the smooth term gives sufficient decrease with coefficient
`(γ⁻¹ - L)/2`. The initial value of `g` may be infinite; the accepted value is finite.
Nonconvex proximal optimality is a one-way implication. A limiting stationary point need
not minimize the proximal objective.

## Actual accepted steps and trajectories

The [update predicate](../OptimizationDynamics/Dynamics/Splitting/Backtracking.lean)
records an actual proximal point at `γ = ρ^j * initial` and the extended-real Armijo
inequality with coefficient `δ/(2γ)`. For `δ, ρ ∈ (0,1)` and `initial > 0`, the
[existence proof](../OptimizationDynamics/Convergence/ProximalGradient/Backtracking.lean)
constructs a proximal minimizer for every trial index. Every sufficiently small parameter
satisfies Armijo, so `Nat.find` selects the first accepted index of those trials.
Neither trial points nor an accepted-point witness are assumed.

With a nonnegative global quadratic-model constant `L`, put

```text
κ = initial⁻¹ + L/(ρ*(1-δ)) > 0.
```

The accepted parameter satisfies `κ⁻¹ ≤ γ ≤ initial`. This formula includes `L = 0`,
when the initial trial is accepted. For an actual globally `L`-Lipschitz gradient, every
accepted step constructs a composite norm-limiting subgradient and satisfies

```text
a = δ/(2*initial) > 0,          b = κ + L > 0,
E(y) + a*‖y-x‖² ≤ E(x),       ‖ξ‖ ≤ b*‖y-x‖,       ξ ∈ ∂E(y).
```

Iterating the constructed point map produces an infinite trajectory from every initial
point, with accepted indices and actual subgradients at all new iterates. The start may
lie outside the effective domain; every subsequent iterate has finite energy. Choice is
used to construct minimizers, so this is a mathematical existence result rather than an
executable numerical implementation.

The trajectory theorem establishes the uniform descent and relative-error data used by
the [intrinsic KL theory](SUBDIFF_KL.md). Convergence additionally requires its KL,
compact-attraction, and energy-limit hypotheses. Two-block proximal alternating
minimization remains a separate construction.

## Regressions and provenance

The [regressions](../OptimizationDynamicsTest/NonconvexProx.lean) compute both minimizers
`±1/2` for the proximal objective of `r⁴-r²`, and show that its stationary point at zero
is not a proximal minimizer. The constructed trajectory leaves that point without any
supplied selector. A reciprocal-square extended-real barrier tests a nonclosed effective
domain, infinite initial energy, and a finite minimizer. A quadratic smooth objective
forces at least two backtracking reductions. Zero parameters and a negative quartic
demonstrate empty fibers when the positivity or real-lower-bound hypotheses are dropped.

Selected arguments were adapted from the fully read Apache-2.0 PaperLib proximal-alternating
source at revision `6fbdced1be1cb1154052f19f5ca64052e32dc819`; see the
[compatibility audit](UPSTREAM_COMPATIBILITY.md). The foreign Moreau resolvent is replaced
by the existing proximal object, and shared regular and limiting subdifferentials are reused.
