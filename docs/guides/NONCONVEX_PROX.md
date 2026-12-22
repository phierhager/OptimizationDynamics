# Nonconvex proximal points and backtracking

```lean
import OptimizationDynamics.Prox.Nonconvex
import OptimizationDynamics.Convergence.ProximalGradient.Backtracking
import OptimizationDynamics.Convergence.ProximalGradient.BacktrackingKL
```

The [proximal foundation](../../OptimizationDynamics/Prox/Nonconvex.lean) reuses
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

The [update predicate](../../OptimizationDynamics/Dynamics/Splitting/Backtracking.lean)
records an actual proximal point at `γ = ρ^j * initial` and the extended-real Armijo
inequality with coefficient `δ/(2γ)`. For `δ, ρ ∈ (0,1)` and `initial > 0`, the
[existence proof](../../OptimizationDynamics/Convergence/ProximalGradient/Backtracking.lean)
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

## Constructed critical convergence

The [KL specialization](../../OptimizationDynamics/Convergence/ProximalGradient/BacktrackingKL.lean)
constructs an actual accepted path of finite length and its critical limit when the initial
point is finite, its initial **composite sublevel set is compact**, and the composite has
the local intrinsic KL property at critical points. The other proximal and smoothness
hypotheses above are retained. No trajectory, subgradient, energy limit, common cluster
level, or subsequence energy-continuity assumption is supplied.

The proof confines the constructed path to that compact sublevel. Lower semicontinuity
supplies a finite minimum there, and sufficient decrease makes the steps vanish. For a
subsequence approaching a cluster point, its preceding iterates approach the same point.
Proximal minimality compares the nonsmooth value with that finite cluster point; the
uniform inverse-stepsize bound makes the comparison errors vanish. Lower semicontinuity
gives the reverse limiting inequality. Thus energies converge to the finite cluster value
even when the nonsmooth term is discontinuous. The first iterate supplies an actual
subgradient; shifting the generic KL input avoids assuming one at the initial point.

The [compact-descent bridge](../../OptimizationDynamics/Convergence/Descent/CompactKL.lean)
uses the existing `trajectoryLimitSet`. For arbitrary real normed spaces it constructs
the common finite cluster level and every cluster point's criticality from eventual
compact containment, descent, actual subgradients, and finite matching energies along
convergent subsequences. It then reuses the intrinsic KL theorem to construct the whole
sequence's limit without ambient completeness. The proximal specialization **proves**
that subsequence condition. The limit-set module also proves distance attraction along
any filter from eventual compact containment, using its existing open-neighborhood result.
[Two-block proximal alternating minimization](PROXIMAL_ALTERNATING.md) constructs both full-slice
minima, actual composite residuals, and finite-length critical convergence under its stated
compact-sublevel and local KL assumptions.

## Regressions and provenance

The [regressions](../../OptimizationDynamicsTest/Convex/NonconvexProx.lean) compute both minimizers
`±1/2` for the proximal objective of `r⁴-r²`, and show that its stationary point at zero
is not a proximal minimizer. The constructed trajectory leaves that point without any
supplied selector. A reciprocal-square extended-real barrier tests a nonclosed effective
domain, infinite initial energy, and a finite minimizer. A quadratic smooth objective
forces at least two backtracking reductions. Zero parameters and a negative quartic
demonstrate empty fibers when the positivity or real-lower-bound hypotheses are dropped.
The [convergence regressions](../../OptimizationDynamicsTest/Convex/BacktrackingKL.lean) construct a
norm descent from a noncritical initial point to zero, and handle an infinite-off-domain
penalty on the disconnected set `{0,1}` and prove its discontinuity. The quadratic compact-descent regression supplies
neither a constant cluster level nor an energy limit; metric attraction is also checked
along a neighborhood filter.

Selected arguments were adapted from the fully read Apache-2.0 PaperLib proximal-alternating
source at revision `6fbdced1be1cb1154052f19f5ca64052e32dc819`; see the
[compatibility audit](../UPSTREAM_COMPATIBILITY.md). The foreign Moreau resolvent is replaced
by the existing proximal object, and shared regular and limiting subdifferentials are reused.
