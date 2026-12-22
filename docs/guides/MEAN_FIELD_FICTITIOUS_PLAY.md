# Actual weighted discounted mean-field fictitious play

[The dynamics](../../OptimizationDynamics/Dynamics/MeanField/FiniteFictitiousPlay.lean)
construct frozen-population occupancy best responses, their stationary policies,
and actual weighted fictitious-play iterates. [The convergence module](../../OptimizationDynamics/Convergence/MeanField/FiniteFictitiousPlay.lean)
proves potential error rates, full-history representative-agent deviation bounds,
and convergence of actual potential values to a constructed equilibrium value.

## Original discounted game and actual responses

The model is the existing finite-state, finite-action `FiniteMeanFieldGame`.
Transitions are independent of population, and the running cost adds the original
state coupling to the base MDP cost. The initial state law is a probability.
Occupancies and their population marginals have mass `1/(1-discount)`.

`fictitiousPlayResponse` constructs a minimum of the original frozen-cost linear
functional on the original compact discounted occupancy polytope. Nonemptiness
comes from an actual MDP occupancy. Its feasibility and optimality are proved,
without an assumed oracle or best-response witness. Reconstructing its stationary
policy gives exactly that occupancy. The original frozen Bellman optimum then
proves that this policy defeats every randomized full-history deviation while
the given population is fixed.

`fictitiousPlay` reuses the already constructed native Frank–Wolfe path, with
`η_n = 2/(n+2)`, and satisfies the actual recurrence

`x_(n+1) = (1-η_n) x_n + η_n response(population x_n)`.

Marginalization gives the same weighted average of populations. Every iterate
from a feasible initial occupancy stays feasible and retains discounted mass.
`fictitiousPlayPolicy` reconstructs a stationary policy from each averaged
occupancy; its occupancy is proved exactly equal to the iterate. The averaging
acts on occupancies and populations, with policy reconstruction afterward.

## Original potential hypotheses and rates

The original scalar population energy Φ has derivative equal to the game's
`couplingFunctional` at every feasible population. The actual occupancy potential
is the existing

`potentialObjective Φ x = base.occupancyCost x + Φ(population x)`.

Its Fréchet derivative was already computed as the original frozen-cost
`objectiveFunctional(population x)`. Assume this actual occupancy potential is
convex on the original feasible polytope C, and the actual derivative field is
Lipschitz on C with constant L. Convexity of Φ on a domain containing the feasible
populations is sufficient via the earlier potential-game theorem.

The existing native Frank–Wolfe construction and rates then prove:

- For n ≥ 1 and every original feasible comparator z, the actual potential error
  is at most `2 L diam(C)^2/(n+2)`.
- For K ≥ 1, some actual iterate k in `[K,2K]` has a realized stationary policy
  whose original discounted return is at most that of **every full-history
  representative-agent deviation**, plus `9 L diam(C)^2/(2(K+1))`, with population
  fixed at that policy's own actual discounted population.
- Compactness constructs an actual potential-minimizing mean-field equilibrium,
  and the actual fictitious-play potential values converge to its value.

The full-history bound is derived from the native occupancy VI gap and a frozen
Bellman comparator. It is not assumed as a policy optimality certificate. The
constructed sequence, response minima and equilibrium minimum are all outputs
of proofs from original game and potential data. Objective convergence alone
does not establish convergence of every occupancy or policy.

The game-level return proof is factored through a reusable frozen-objective gap
comparison in [FiniteHistory](../../OptimizationDynamics/Game/MeanField/FiniteHistory.lean).
The earlier exact equilibrium guarantee retains its statement and reuses the
zero-gap case. The dynamics depend on the existing compact linear-minimum engine;
convergence results live separately in `Convergence`, following the import layers.

## Independent congestion-game regression

[MeanFieldFictitiousPlay](../../OptimizationDynamicsTest/Game/MeanFieldFictitiousPlay.lean)
uses two states with actions choosing the next state, discount 1/2, initial law
concentrated at the first state, zero base cost, and coupling costs `m(false)` and
`3/2`. The potential is `m(false)^2/2 + 3*m(true)/2`.

An explicitly feasible start has population `(1,1)`. Actual response optimality,
occupancy flow constraints and mass bounds force the first response population
to be `(2,0)` and the next response to be `(1,1)`. The actual weighted second
iterate therefore has population `(4/3,2/3)`. These calculations avoid unfolding
the optimizer chosen by compactness.

The test derives the frozen derivative field as an affine continuous linear map,
so its actual operator norm supplies a proved Lipschitz constant. The given
potential's derivative and convexity are proved. The general learning theorem
therefore supplies full-history deviation bounds for this original game.

A separately verified equilibrium has potential 15/8. The actual second iterate
has potential gap 1/72. Its reconstructed policy still permits an explicitly
constructed stationary deviation that improves the actual frozen-population
return by exactly 1/9. This checks that the finite-iteration result is an
approximation guarantee. The actual potential values converge to the independently
computed equilibrium value 15/8.

## Scope and provenance

The three standard headlines use reviewed `@[folklore]` titles and convergence
classification `(potential, fictitiousPlay)`. Their statements and sixteen
supporting construction, realization and gap contracts are pinned. The proof
reuses the existing actual Frank–Wolfe engine and its cited rates, the scalar
mean-field derivative, compact occupancy geometry, and Bellman/full-history
theory. No P0/P1 optimization engine is duplicated. No new axiom or `sorry` is
introduced.

Entry 20.16 becomes Partial. Classical equal-weight schedules, nonpotential and
nonsmooth learning, population-dependent transitions, stochastic approximate
responses, continuous-state/PDE learning and common noise require further work.
Finite-agent models, propagation of chaos and approximate Nash bounds for finite
populations remain separate from this representative-agent theorem in the
[P2 plan](P2_FORMALIZATION.md).
