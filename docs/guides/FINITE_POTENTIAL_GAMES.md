# Finite potential mean-field games and occupancy planning

[FinitePotential](../../OptimizationDynamics/Game/MeanField/FinitePotential.lean)
connects actual scalar population energies to the existing finite discounted
mean-field equilibrium. [FiniteControl](../../OptimizationDynamics/Game/MeanField/FiniteControl.lean)
constructs social minima and differentiates the planner's marginal-cost game.
These developments reuse `FiniteMeanFieldGame`, its frozen MDP and equilibrium,
the compact convex discounted occupancy polytope, policy reconstruction, and
full-history representative-agent optimality.

## Model and potential

For an occupancy `x`, write `m = population x`. Its total mass is
`1/(1-discount)` for a probability initial law. It is not a probability vector.
The actual potential is

`potentialObjective Φ x = base.occupancyCost x + Φ (population x)`.

`couplingFunctional m` is the continuous-dual functional
`h ↦ ∑ s, coupling m s * h s`. If this is the Fréchet derivative of the given
scalar `Φ` at the current population, the derivative of `potentialObjective`
is exactly the existing frozen-cost `objectiveFunctional m`.

Every feasible global potential minimum is therefore a mean-field equilibrium.
This direction needs no convexity of the potential. Conversely, when the actual
occupancy potential is convex, every equilibrium is a global minimum. Convexity
of `Φ` on any convex domain containing the feasible population marginals is
sufficient; no global population-domain convexity assumption is imposed.
A convex population potential also proves the non-strict finite Lasry–Lions
pairing inequality on its domain. No uniqueness follows from that inequality alone.

`exists_potential_equilibrium_policy` constructs a minimum using compactness of
the actual occupancy polytope, then reconstructs a stationary randomized policy.
It needs differentiability of `Φ` with the stated derivative at feasible
populations, not a supplied minimizer, convex potential, or continuous coupling.
The constructed policy also has the existing actual discounted-return guarantee
against every randomized full-history deviation while its population is frozen,
for the prescribed initial law.

## Planner objective and externalities

The planner's actual scalar objective is

`socialObjective x = objective (population x) x`.

Its population term is `socialPopulationCost m = ∑ s, m s * coupling m s`.
For an actual coupling derivative `D m`, the product rule gives

`d socialPopulationCost(m)[h] = ∑ s, (coupling m s * h s + m s * (D m h) s)`.

The corrected game has population cost at state `s`

`coupling m s + ∑ t, m t * (D m (Pi.single s 1)) t`.

The correction is derived from the given coupling, not assumed as an optimality
certificate. This game's potential is the original social objective. Convex
social objectives make planner minima exactly the corrected game's equilibria.
For a coupling differentiable at feasible populations, compactness constructs
an actual social-minimizing stationary policy and a corrected-game equilibrium,
without convexity. This does not identify a social optimum with an equilibrium
of the uncorrected game.

## Independent checks

[MeanFieldPotential](../../OptimizationDynamicsTest/Game/MeanFieldPotential.lean) uses two
states, actions choosing the next state, discount `1/2`, and initial law `(1,0)`.
Couplings are `m(false)` and `3/2`.

- An explicit equilibrium has population `(3/2,1/2)` and potential value `15/8`.
  The constructed minimizing policy attains that value and defeats full-history
  representative-agent deviations.
- Its social cost is `3`; a feasible planner occupancy with population `(1,1)`
  attains the global social minimum `5/2`. The constructed planner policy attains
  the same independently proved value.
- The corrected game's congestion cost is `2*m(false)`, and its planner equilibrium
  is not an equilibrium for the original individual costs.
- A convex potential with a flat coordinate fails global strict Lasry–Lions
  monotonicity. A negative quadratic potential has an equilibrium which is not a
  potential minimum, while the nonconvex existence construction still applies.

## Scope and provenance

All nine headline results are standard potential-game, convex-analysis and
marginal-cost facts, recorded as `@[folklore]`, with reviewed names and pinned
statements. No new mathematical axiom, inverse, optimizer, trajectory, or
assumed equilibrium is introduced.

The state/action spaces are finite, transitions do not depend on population,
and coupling costs depend on the aggregate discounted occupancy. This is not
the time-dependent finite-state HJB–Fokker–Planck problem, a continuous-state
mean-field control problem, or a finite-player approximation. General measure
energies, population-dependent dynamics, Lions derivatives, master equations,
and broader learning and approximation objectives remain in the
[P2 dependency plan](P2_FORMALIZATION.md). [Weighted discounted fictitious play](MEAN_FIELD_FICTITIOUS_PLAY.md)
now constructs actual response averages and policy realizations, with potential
rates and full-history deviation bounds under explicit convex smooth-potential
hypotheses. Its scope and remaining learning gaps are recorded separately.

The separate [law-dependent game development](LAW_DEPENDENT_MFG.md) constructs
finite discounted equilibria when costs and stochastic transition rows depend
continuously on the normalized discounted population. Its normalized population
has mass one, while this guide's original potential/planner population keeps
mass `1/(1-discount)`. Extending these potential and externality identities to
population-dependent transitions requires additional differentiation of the
flow constraints and is not supplied by that existence theorem.
