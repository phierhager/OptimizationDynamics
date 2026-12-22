# Finite mean-field games with law-dependent transitions

[LawDependent](../../OptimizationDynamics/Game/MeanField/LawDependent.lean) constructs
a self-consistent optimal discounted occupancy and a realizing stationary
randomized policy from the original finite MDP family. Both costs and transition
probabilities may depend on the population and the admissible action. The policy
minimizes actual expected discounted return against every randomized full-history
representative-agent deviation at that same frozen population.

## Original data and population convention

The state type and each state's action type are finite, and every action type
is nonempty. The initial vector `μ` is a probability. The original data are a
family `G : (S → ℝ) → FiniteMDP S A`, with a common discount `0 ≤ γ < 1`.
Every original cost coordinate and transition coordinate is continuous in the
population. Every transition row is stochastic, as required by `FiniteMDP`.

These hypotheses are on the entire ambient space of real population vectors:
the theorem requires a continuous stochastic extension there, not only data
on the probability simplex. The constructed population is proved to belong to
the simplex. Costs may be signed; there is no potential, monotonicity, uniqueness,
strict positivity of transition rows, or initial-law full-support hypothesis.

For an actual state-action occupancy `x`, the population is

`q(s) = normalizedPopulation γ x s = (1-γ) Σ_a x(s,a)`.

Original discounted flow gives total occupancy mass `1/(1-γ)`, so `q` has mass
one. This is the normalized discounted occupation law for the prescribed initial
law. It need not equal any particular time marginal or be invariant under the
original transition kernel. The older `FiniteMeanFieldGame.population` retains
its original unnormalized convention and all existing contracts.

`IsEquilibrium G γ μ x` means that `x` satisfies the actual discounted flow for
`G (normalizedPopulation γ x)` and minimizes that same frozen MDP's original
linear occupancy cost among its feasible occupancies. A representative agent's
deviation freezes `q`; a planner changing its own population is a different
optimization problem.

## Constructed existence and deviation guarantee

For each population, the actual finite Bellman operator is a contraction. Finite
action minima and original coordinate continuity make its value at a fixed
continuation vector continuous. The native contraction residual estimate then
derives continuity of the actual constructed optimal value. No value-continuity,
response, solution, or optimizer certificate is supplied.

The original nonnegative flow constraints and equality of occupancy cost to
the initial expectation of that actual optimal value give a closed optimal
occupancy graph. Each fiber is nonempty by the existing constructed optimal
policy, convex by original linear constraints, and contained in a common compact
occupancy box by the original mass identity. The existing audited Kakutani
theorem supplies an actual fixed point of this original response graph.

Original occupancy reconstruction constructs a stationary randomized policy
realizing that same occupancy. Native full-history MDP optimality gives its
actual return guarantee. The public headlines are `exists_equilibrium`,
`exists_equilibrium_policy`, and `IsEquilibrium.historyReturn_le`. They are
labelled folklore: the fixed-point, occupation-measure, and dynamic-programming
arguments are standard. This is an independent proof assembled from existing
checked foundations, with no new axiom or admission.

## Independent regressions

[The two-state regression](../../OptimizationDynamicsTest/Transport/LawDependentMeanField.lean)
uses discount `1/2`, initial state `false`, true-state cost `q(true)`, false-state
cost `1/4`, and next-true probability `(clamp(q(true),0,1)+a)/2` for Boolean action
`a`. It proves continuity and stochasticity from these original formulas and
applies the general existence theorem. Transition probabilities genuinely change
with the population at a fixed state and action.

An explicit randomized policy with action-true probability `3/4` and a distinct
deterministic state-switching policy both realize the equilibrium population
`(3/4,1/4)` and cost `1/2`. Their actual time-one true-state probabilities are
respectively `1/2` and `5/8`, both different from the discounted population's
`1/4`. Thus even this example has no unique equilibrium policy, and the aggregate
population convention cannot be replaced by a one-time marginal.

Constant action-false and action-true policies have self-consistent populations
`(1,0)` and `(2/3,1/3)`. Their actual frozen returns are `1/2` and `5/9`, while
the opposite constant deviations achieve `3/8` and `37/72`. Consistency alone
therefore fails optimality. A separate stochastic model with zero costs and a
discontinuous population switch has no equilibrium occupancy at all, checking
the need for a transition regularity hypothesis in the existence argument.

## Coverage and remaining dependencies

This strengthens Partial entries 20.03 and 20.05–20.08. All P2 labels remain
2 Checked, 37 Partial, 25 Open. General measurable state/action spaces, data
defined only on a simplex without an extension, time-indexed population paths,
continuous-time SDEs, HJB–Fokker–Planck and master equations, common noise,
finite-player approximate Nash guarantees, and propagation of chaos remain.
Potential/planner identities and learning rates with these law-dependent
transitions are also separate. No such conclusion follows just from this
representative-agent discounted equilibrium.
