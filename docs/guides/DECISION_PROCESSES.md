# Decision processes, control, and stochastic games

These additions use cost minimization and the repository's existing probability simplex.
They are opt-in and use the pinned Lean and mathlib v4.34.1. Equilibrium existence also uses
the [audited fixed-point dependency](../UPSTREAM_COMPATIBILITY.md).

## Imports and mathematical scope

| Import after `OptimizationDynamics.` | What is proved |
| --- | --- |
| `Probability.FiniteControlledProcess` | State-dependent finite actions, randomized stationary policies, transition mixtures, and preservation of probability |
| `Probability.ControlledProcess` | Measurable state-action kernels, randomized policies on state histories, Ionescu–Tulcea state-trajectory laws, and the conditional next-state identity |
| `Probability.FiniteKernel` | Simplex vectors as mathlib PMFs, finite transitions as measurable Markov kernels, and equality of finite expectations with integrals |
| `Probability.FiniteKernelInvariant` | Exact compatibility of finite mixture, PMF bind and measure bind; equivalence of finite-vector and mathlib measure invariance |
| `Probability.FiniteHistory` | Constructed normalized and consistent full state-action history laws, with joint marginal forward balance |
| `Probability.StateActionProcess` | Measurable full-history policies and infinite sampled state-action trajectory laws, with initial and conditional next-state identities |
| `Probability.FiniteMarkovKernel` | Total-variation nonexpansiveness, common-minorization contraction, and discounted signed-flow uniqueness |
| `Probability.FiniteInvariant` | Invariant-law existence for every nonempty finite chain, and uniqueness under positive common minorization |
| `Probability.FinitePoisson` | Absolutely summable Green series and a constructed unique centered Poisson solution under positive common minorization |
| `Convergence.MarkovChain.Mixing` | Geometric total-variation mixing under Doeblin minorization |
| `Convergence.MarkovChain.Ergodic` | Expected empirical-average bias at most `2 * norm(poisson bias) / horizon` and convergence |
| `DecisionProcess.Finite.Basic` | Discounted Bellman policy and optimality contractions; constructed fixed points and uniqueness |
| `DecisionProcess.Finite.ActionValue` | Q-Bellman contraction, a constructed optimal Q-function, recovery of the optimal state value, and approximate-greedy policy-loss bounds |
| `DecisionProcess.Finite.PolicyGradient` | Constructed invertible Bellman resolvent, return differentiability for smooth policy parameterizations, occupancy-weighted Q-gradient, and baseline invariance |
| `DecisionProcess.Finite.PolicyGradientDomination` | Attained linearized policy-improvement gap, value-error certificates under occupancy coverage, and global optimality of covered first-order stationary policies |
| `DecisionProcess.Finite.Optimality` | Deterministic optimal stationary policies, policy improvement, and Bellman residual bounds |
| `DecisionProcess.Finite.Occupancy` | Convergent discounted visitation series, flow constraints, total mass, performance differences, and an attained occupancy LP optimum |
| `DecisionProcess.Finite.OccupancyGeometry` | Closed, convex, compact occupancy constraints and coordinate bounds from discounted total mass |
| `DecisionProcess.Finite.OccupancyPolicy` | Realization of every feasible discounted occupancy by a stationary randomized policy; attained primal and dual LPs |
| `DecisionProcess.Finite.MarginalFlow` | Discounted stationary realization of every admissible time-dependent marginal flow and randomized Markov schedule |
| `DecisionProcess.Finite.HistoryOptimality` | Stationary occupancy and cost equivalence for all randomized full-history policies, and an attained Bellman optimum against them |
| `DecisionProcess.Finite.HistoryVerification` | Conditional Bellman inequalities imply upper and lower full-history return bounds, including uniform Bellman-error slack divided by `1-discount` |
| `Convergence.DecisionProcess.ValueIteration` | Policy-evaluation convergence; geometric value-iteration error and a posteriori bounds |
| `Convergence.DecisionProcess.QIteration` | Exact Q-value iteration, geometric supremum-norm errors, and a posteriori residual bounds |
| `Convergence.DecisionProcess.PolicyIteration` | Geometric value convergence and finite attainment of the optimal value by exact policy iteration, including randomized initial policies |
| `Game.Stochastic.Basic` | General-sum finite Markov games, induced best-response MDPs, stationary best-response existence, and Markov perfection as coupled Bellman equations |
| `Game.Stochastic.StateDependent` | State-dependent finite action sets, individual discounts, shared controlled transitions, and exact best-response MDPs |
| `Game.Stochastic.StateDependentExistence` | Fink stationary equilibrium existence and a common solution of the coupled Bellman equations |
| `Game.Stochastic.Existence` | Exact embedding and equilibrium existence for the existing common-discount model |
| `Game.Stochastic.PolicyGradient` | Exact state-occupancy agreement under unilateral deviations, individual policy-gradient and return-derivative formulas, and covered first-order characterization of Markov perfection |
| `Game.Stochastic.ZeroSum` | Mixed Shapley contraction, a constructed value, and attained stationary randomized minimax strategies |
| `Game.Stochastic.History` | Stationary Shapley strategies guarantee the value against all full-history behavioral opponents for every initial distribution |
| `Game.Stochastic.Approximate` | Extracted strategies have a full-history saddle gap at most twice the Shapley residual divided by `1-discount` |
| `Convergence.Game.Shapley` | Shapley iteration convergence and residual error bounds |
| `Convergence.Game.ShapleyPolicies` | Geometric full-history saddle-gap bounds and actual-payoff convergence for strategies extracted from Shapley iterates |
| `OptimalControl.FiniteHorizon` | Nonautonomous discrete-time backward induction and an attained globally optimal feedback policy |
| `Game.MeanField.FiniteOccupancy` | Finite discounted population coupling, optimal responses to frozen populations, and strict Lasry–Lions population uniqueness |
| `Game.MeanField.FiniteExistence` | Continuous-coupling consistency existence, stationary policy realization, and a unique equilibrium population under strict monotonicity |
| `Game.MeanField.FiniteHistory` | Actual expected discounted policy return and optimality against every full-history representative-agent deviation with the population frozen |

The finite discounted MDP optimality comparison includes all randomized policies that observe
every past state and sampled action. Their finite-dimensional probability laws are constructed
from the initial law, policy, and transition, with normalization and consistency proved. The
expected discounted cost is a summable series of these finite-dimensional expectations. A
stationary randomized policy reproduces its entire discounted occupancy for each initial law;
the deterministic stationary Bellman policy attains the optimum for all initial laws at once.

The general-sum Markov-game perfection comparison currently quantifies over stationary randomized
deviations at every initial state. The zero-sum minimax guarantees include all full-history
behavioral opponents: each player sees the full sampled state and joint-action past, and action
draws are independent conditional on that history. The same stationary Shapley strategies
guarantee the value for every initial distribution. The measurable infinite-trajectory API offers
both state-only laws and laws recording every sampled state-action pair. Its full-history
policies choose an initial action conditional on the initial state, then each later action
conditional on the entire sampled past and the newly sampled state. Initial marginals and
the conditional next-pair and next-state laws are proved. Equality of these measurable laws
with the finite recursive history laws, and policies for partial observations, remain open.

The finite-horizon control theorem permits an infinite state space, finite nonempty
state-dependent action types, and time-dependent dynamics and costs. Its policies receive
environment time and remaining horizon. It is a discrete-time result; continuous-time
existence, Pontryagin, and HJB theorems require further developments.

The mean-field results concern a finite discounted occupancy model with population-independent
transitions and additive state coupling. Continuous coupling gives a consistent equilibrium:
the feasible occupancy set is a proved nonempty compact convex polytope, and its continuous
linear-objective field has a variational-inequality solution. Occupancy reconstruction realizes
this equilibrium by a stationary randomized policy, including at zero-mass rows. Optimality
in this statement is for the prescribed initial distribution. The frozen occupancy objective
agrees with actual expected discounted return; a constructed policy minimizes that return
among all representative-agent policies seeing the complete sampled state-action history.
Strict Lasry–Lions monotonicity
gives a unique equilibrium population. Population mass is `1/(1-discount)`, not one. Policy
uniqueness, population-dependent transition extensions, and PDE statements require further work.

## Conventions and constructions

For `M : FiniteMDP S A`, the action type `A s` encodes admissibility at state `s`.
`M.discount : NNReal` comes with `discount < 1`. Zero discount is allowed.

The one-step action value and the Bellman operator are

\[
Q_v(s,a)=c(s,a)+\gamma\sum_t P(t\mid s,a)v(t),\qquad
Tv(s)=\min_{a\in A(s)}Q_v(s,a).
\]

`policyValue` and `optimalValue` are constructed by the Banach fixed-point theorem on `S → ℝ`
with the supremum norm. The action minima are attained because each admissible action type
is finite and nonempty. Existence is not a field of an MDP or an assumed certificate.

The Q-Bellman operator acts on the dependent action-value table `(s : S) → A s → ℝ` and
minimizes its continuation values state by state. Its constructed unique fixed point satisfies
`optimalQ = actionValue optimalValue`; its statewise minimum is `optimalValue`. A policy greedy
for a table with supremum error `ε` from `optimalQ` has state-value loss at most
`2 * ε / (1-discount)`. Exact Q-value iteration has geometric convergence and residual error
certificates. Sampled Q-learning is a separate stochastic approximation problem.

For randomized finite policies, the discounted transition has norm at most one, so strict
discounting constructs an invertible Bellman resolvent. Differentiation of this inverse gives
the return derivative for every smooth parameterization of normalized randomized policies.
In ambient policy-coordinate direction `h`, the derivative is
`sum_s stateOccupancy(π,μ,s) * sum_a h(s,a) * actionValue(policyValue(π),s,a)`.
Zero action probabilities are permitted. Because the discounted occupancy is unnormalized,
the formula has no further `1/(1-discount)` factor. Any state-dependent baseline may be
subtracted from Q-values when the direction's action weights sum to zero at each state.
This establishes a finite policy-gradient theorem; sampling estimators, natural gradients,
and stochastic policy-optimization convergence require additional results.

The greedy improvement direction attains the largest linearized decrease over all stationary
randomized policy directions. Its gradient gap equals the occupancy-weighted Bellman residual.
If every discounted state occupancy is at least `m > 0`, then the supremum-norm optimal-value
error is at most `gap / ((1-discount)*m)`. A zero gap, equivalently constrained first-order
stationarity on the policy simplex, therefore certifies global optimality under that coverage
condition. A positive lower bound on initial state probabilities suffices. These are optimality
certificates; convergence of a policy-gradient algorithm is a separate theorem.

In a finite Markov game, the induced best-response MDP has exactly the state transition and
discounted occupancy of the joint process after a unilateral stationary deviation. Each player's
own-policy gradient therefore uses the common joint-policy state occupancy and joint Q-values
averaged over its opponents. Smooth unilateral policy families differentiate the player's actual
expected cost. Under positive state coverage, stationary Markov perfection is equivalent to
constrained first-order stationarity for every player's policy gradient. Fink's theorem
separately constructs a stationary profile; convergence of simultaneous learning requires
additional results.

Fink's theorem constructs a simultaneous equilibrium through Kakutani on the product of
all state-player simplices. `FiniteStateMarkovGame` permits actions depending on state and
player, and a separate discount in `[0,1)` for every player. The Bellman resolvent proves
continuity of actual policy values. Nonempty finite action minima then give a closed-graph,
convex-valued one-step best-response correspondence. A fixed point satisfies all Bellman
inequalities and no stationary policy deviation improves any initial state. The original
`FiniteMarkovGame` embeds with exactly equal policy values. No initial-state coverage or
irreducibility condition is used. General-sum full-history guarantees require a further
history-law comparison; the current general-sum predicate quantifies over stationary deviations.

State occupancies and state-action occupancies are **unnormalized**:

\[
d^\pi_\mu(s)=\sum_{n\ge0}\gamma^n\Pr_\mu^\pi(s_n=s),\qquad
x^\pi_\mu(s,a)=d^\pi_\mu(s)\pi(a\mid s).
\]

Their series are proved summable, and their total mass is `1/(1-discount)` when the initial
distribution has mass one. Flow conservation gives

\[
\sum_a x(s,a)=\mu(s)+\gamma\sum_{t,a}x(t,a)P(s\mid t,a).
\]

The LP theorem constructs a feasible optimal occupancy from the optimal policy and proves
every feasible occupancy has cost at least the initial expectation of `optimalValue`. Every
feasible occupancy is realized by normalizing its positive-mass state rows; zero-mass rows use
the uniform policy. Discounted-flow uniqueness proves that this reconstruction recovers exactly
the input occupancy, including zero rows. The dual Bellman inequalities attain the same value.
The performance-difference identity uses this same unnormalized convention, so its right
side has no extra factor `1/(1-discount)`.

For a finite stochastic matrix, invariant probability existence follows by a compactness argument
on Cesàro averages, without assuming irreducibility, aperiodicity, or convergence of individual
laws. A common component `K(s,t) ≥ δ ν(t)`, where `ν` is a probability vector and `0 < δ ≤ 1`,
gives uniqueness and geometric mixing. `l1Distance` is the sum of absolute coordinate differences,
so it equals **twice** the usual total-variation distance on probability vectors.
The finite mixture converts exactly to both PMF bind and measure bind. Consequently a finite
invariant vector converts to an invariant probability measure for the associated mathlib kernel,
and the two invariance predicates agree.

Under this minorization the Poisson bias is the absolutely convergent centered Green series
`b(s) = sum_n (K^n f(s) - expectation(π,f))`. It solves `b - K b = f - expectation(π,f)`
and has zero invariant expectation. These conditions characterize it uniquely. Telescoping the
Poisson equation bounds the bias of expected empirical averages; no pathwise ergodic theorem
or concentration inequality is asserted by that bound.

For zero-sum games the row player minimizes and the column player maximizes. Each Shapley
update solves an attained **mixed** matrix saddle problem using the existing finite minimax
theorem. The fixed point yields stationary strategies that guarantee opposite inequalities
against all full-history behavioral opponents, for every initial state or initial distribution.
The proof averages the conditional matrix saddle inequalities over the constructed finite
history laws, then uses the discounted Bellman potential identity.

For any continuation approximation `v`, let `r = norm(shapleyOperator v - v)`. Solving its
continuation matrix games constructs a stationary row strategy `p_v` and column strategy `q_v`.
Against any full-history opponents `p'`, `q'`, their cross-saddle gap obeys
`J(p_v,q') - J(p',q_v) ≤ 2*r/(1-discount)`. The extracted pair's actual expected cost is
within `r/(1-discount)` of the initial expectation of `v`. Along Shapley iteration these
certificates shrink geometrically, and the pair's actual payoff converges to the game value.
Convergence of selected mixed actions at tied matrix games is not assumed.

## Checked examples and further work

[DecisionProcesses.lean](../../OptimizationDynamicsTest/DecisionProcess/DecisionProcesses.lean) checks a two-state
MDP with action-dependent transitions, the cost of a strictly worse policy, the occupancy LP
optimum and mass, the finite-to-measurable integral bridge, the zero-discount boundary,
matching pennies with no pure saddle, and a delayed terminal reward in finite-horizon control.
Discounted repeated matching pennies with an added stage cost checks value `2` at discount
`1/2` and both guarantees against arbitrary full-history opponents.
It also checks the joint marginal of a policy that remembers its first random action even when
its present state no longer reveals it.
[FiniteProbability.lean](../../OptimizationDynamicsTest/Core/FiniteProbability.lean) checks a periodic
chain's invariant law, a sharp mixing factor, and an explicit centered Poisson solution.
[MarkovEquilibrium.lean](../../OptimizationDynamicsTest/Game/MarkovEquilibrium.lean) checks state-dependent
actions, zero and unequal positive discounts, and explicit values for a constructed equilibrium.
[MeanField.lean](../../OptimizationDynamicsTest/Transport/MeanField.lean) checks a two-state controlled
population with identity coupling: at discount one half, the constructed equilibrium has the
unique population `(1, 1)`, of total mass two, and every full-history representative-agent
deviation has expected discounted cost at least two in that frozen population.
Headline statements are also pinned in `OptimizationDynamicsTest/pinned.txt`, and the ordinary
axiom audit covers every imported library declaration.

[The research ledger](../RESEARCH_PROGRAM.md) retains 635 mathematical research topics and links
the implemented and restricted parts to their actual definitions and theorems. In particular,
these additions do not claim stochastic Q-learning convergence, continuous-time control,
stochastic calculus, differential games, or PDE-constrained optimization.

[The upstream audit](../UPSTREAM_COMPATIBILITY.md) records external toolchain pins and the adopted
fixed-point proofs' exact commits, licenses, build compatibility, and axiom checks. Other
projects' toolchain pins alone do not establish mathematical or build compatibility.
