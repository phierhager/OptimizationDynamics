# Constructed discounted mean-field mirror descent

The [model](../../OptimizationDynamics/Dynamics/MeanField/FiniteMirror.lean)
constructs quartic mirror descent on the original discounted occupancy polytope.
The [learning results](../../OptimizationDynamics/Convergence/MeanField/FiniteMirror.lean)
prove potential-error and full-history representative-agent bounds for its actual
iterates and reconstructed policies.

## Original game and geometry

The data are the existing finite discounted mean-field game, an initial probability
vector `μ`, a feasible initial state-action occupancy `x₀`, and a step size `η`.
Transitions are the original population-independent stochastic rows. The finite
action sets are nonempty for the policy and full-history conclusions.

Write `C` for the original nonnegative discounted flow polytope and `population x`
for state marginalization. Its population mass is `1/(1-discount)`. The original
game potential and its derived frozen-cost derivative are

```text
f(x) = original base occupancy cost(x) + Φ(population x),
F(x) = original representative-agent cost functional frozen at population x.
```

The assumed native Fréchet derivative of `Φ` equals the original coupling cost
functional at the feasible populations. The existing potential differentiation
then derives `f′(x) = F(x)`.

Mirror geometry uses a separate prescribed scalar function on the existing
maximum-norm state-action space:

```text
R(x) = ∑ₛ,ₐ (xₛₐ²/2 + xₛₐ⁴/4),
R′(x)h = ∑ₛ,ₐ (xₛₐ + xₛₐ³) hₛₐ,
D_R(y,x) = R(y) − R(x) − R′(x)(y−x).
```

Its native derivative, continuity and exact coordinate remainder are proved.
The remainder is nonnegative and satisfies `D_R(y,x) ≥ ‖y−x‖²/2` in the original
maximum norm. No inner-product instance is imposed on that space. The quartic
geometry includes zero coordinates and needs no positive-coordinate initialization.

Native compact attainment constructs each prox on `C`. The actual trajectory is

```text
xₙ₊₁ ∈ argmin { η F(xₙ)y + D_R(y,xₙ) : y ∈ C }.
```

The chosen minimizer and its first-order condition are derived from the original
quartic function and discounted flow constraints. No prox map, optimizer, path,
relative-smoothness model, gap or convergence certificate is an input. Every actual
iterate stays feasible. The existing occupancy reconstruction constructs a native
stationary policy `πₙ` with occupancy exactly `xₙ`, preserving the same original
discounted population and its mass. The solver index labels candidate policies;
their actual discounted full-history returns use the game's controlled time.

## Proved guarantees

Assume `f` is convex on `C`, the original frozen derivative `F` is `L`-Lipschitz
there, `η > 0`, and `ηL ≤ 1`. The shared native derivative descent lemma and the
proved quartic remainder derive relative smoothness. The existing mirror theorem
gives, for every original feasible comparator `z` and every `n ≥ 1`,

```text
f(xₙ) − f(z) ≤ D_R(z,x₀)/(η n).
```

Original compact attainment also constructs a potential-minimizing actual
mean-field equilibrium occupancy `x*` and a realizing equilibrium policy. For every
`n ≥ 1`, the actual policy `πₙ`, in its own frozen population, satisfies

```text
actual discounted return(πₙ) ≤ actual discounted return(σ) + εₙ,
εₙ = (D_R(x*,x₀)/η + L diam(C)²/2) / sqrt(n)
```

against every original full-history randomized representative-agent deviation `σ`.
The proof derives this gap from a feasible segment, the attained potential minimum,
and the actual potential-error bound. Actual mirror potential values converge to
the constructed equilibrium value. Policy convergence and uniqueness are separate
questions.

## Independent original-data calculations

The [native regression game](../../OptimizationDynamicsTest/Transport/MeanFieldMirror.lean)
has two states, discount `1/2`, and initial state `false`. At that state, an action
can stay or move to the absorbing state `true`. Original congestion costs are
`m(false)` and `13`; base costs are zero. Its original scalar population potential
is `m(false)²/2 + 13 m(true)`.

The initial occupancy, written as rows for the two states, is
`((0,1),(1/2,1/2))`. At the checked admissible step `1165/6144`, the actual first
quartic prox is `((1/2,3/4),(3/8,3/8))`. The original population changes from
`(1,1)` to `(5/4,3/4)`, and the reconstructed policy leaves the initial state with
probability `3/5`. Feasible-point first-order algebra and proved prox uniqueness
identify this actual constructed step.

The independently computed equilibrium occupancy is `((2,0),(0,0))`, with potential
value `2`. The native initial divergence to it is `243/32`; the original frozen
field has Lipschitz bound `4` and `diam(C) ≤ 2`. The actual iterates satisfy

```text
f(xₙ) − 2 ≤ 46656/(1165 n),
full-history representative-agent deviation gap ≤ 55976/(1165 sqrt(n)).
```

The first actual potential is `337/32`. A full-history-admissible stationary
deviation improves the first policy's actual discounted return by `141/16`.
This positive gap checks that a finite solver iterate is an approximation.
Zero step size retains the original nonoptimal occupancy at every actual iterate;
its potential error is `23/2`. That same positive error at time zero checks the
positive-step and positive-iteration hypotheses of the rate.

## Scope and provenance

This gives partial coverage of mean-field mirror descent for finite discounted
potential games, their original occupancy geometry, and actual full-history
representative-agent guarantees. Nonpotential, nonsmooth or stochastic learning,
population-dependent transitions, intrinsic measure/Wasserstein mirror geometry,
continuous-state or PDE games, physical-time population evolution, policy convergence
and dynamic finite-player Nash approximation remain.

The proof specializes classical Bregman mirror descent and potential-game
arguments using the existing native prox, calculus, occupancy and full-history
foundations. No mathematical originality, priority, first formalization, external
novelty survey or independent human review is claimed.
