# Foundational Unification: Cost–Reward, Probability, and Information Interfaces (`27.05`–`27.07`)

Formalization upgrades for roadmap entries **`27.05`**, **`27.06`**, and **`27.07`**, adding
20 `@[main_result]` declarations across three new modules under `OptimizationDynamics/Unification/`
without modifying any existing library module or shared index file.

## `27.05` — Cost and Reward Sign-Convention Unification

Module: [`CostRewardBridge.lean`](../../OptimizationDynamics/Unification/CostRewardBridge.lean)
(references: `[puterman1994]`, `[maitra1996]`, `[shapley1953]`, `[bardi1997]`).

- `mdp_negate_involution`: strict involution `mdpNegate (mdpNegate M) = M` on `GeneralMDP`.
- `mdp_discounted_return_negate`: exact negation of full-history Ionescu–Tulcea discounted return.
- `mdp_bellman_min_eq_neg_max`: exact min-cost ↔ max-reward Bellman optimality duality.
- `mdp_optimal_policy_cost_iff_reward`: minimizing discounted cost iff maximizing negated reward
  over all admissible `StateActionPolicy` policies.
- `game_nash_cost_iff_utility`: `Game.ofUtility` Nash equivalence on arbitrary player/strategy
  types.
- `zero_sum_shapley_flip_eq_neg`: `(zeroSumFlip G).shapleyOperator (-v) = -(G.shapleyOperator v)`
  for arbitrary measurable state spaces and compact metric action spaces.
- `zero_sum_value_flip_eq_neg`: `(zeroSumFlip G).value = -G.value`.
- `optimal_control_bolza_negate` and `optimal_control_min_iff_max_reward`: exact cost-minimization
  ↔ reward-maximization duality for `OptimalControl.bolzaCost` and `reducedBolzaCost`.

## `27.06` — Finite and Measurable Probability Interface Unification

Module:
[`ProbabilityInterfaces.lean`](../../OptimizationDynamics/Unification/ProbabilityInterfaces.lean)
(references: `[puterman1994]`, `[bertsekas1978]`).

- `integral_simplex_to_prob_measure`: Bochner integration against `simplexToProbabilityMeasure hp`
  equals `expectation p f`.
- `simplex_to_prob_measure_injective`: injectivity under `MeasurableSingletonClass`.
- `simplex_to_prob_measure_continuous`: continuity from the finite simplex into the
  weak-convergence topology on `ProbabilityMeasure S`.
- `simplex_to_prob_measure_map_integral`: exact pushforward integral compatibility.
- `finite_policy_transition_integral_eq`: exact compatibility between finite stochastic policy
  rows and `ControlledMarkovProcess.policyTransition`.
- `borel_prob_measure_to_markov_kernel`: Borel-measurable maps `S → ProbabilityMeasure A` induce
  genuine Markov kernels `Kernel S A` on separable metric Borel spaces via the Giry-to-Borel
  σ-algebra inclusion.

## `27.07` — General Information-Structure Trajectory and Policy Unification

Module:
[`InformationStructures.lean`](../../OptimizationDynamics/Unification/InformationStructures.lean)
(references: `[bertsekas1978]`, `[puterman1994]`).

- `InfoStructure` and `InfoAdaptedPolicy`: general measurable observation maps
  `obsMap n : StateActionHistory n → O n` and policies factoring measurably through them.
- `info_structure_embed_eval`: exact kernel evaluation identity for `InfoAdaptedPolicy.embed`.
- `full_history_info_specialization`: full-history specialization recovers every
  `StateActionPolicy` and its Ionescu–Tulcea trajectory measure identically.
- `markov_info_specialization`: constant-observation specialization recovers
  `GeneralMDP.stationaryPolicy` and its Markov semigroup marginals identically.
- `info_refinement_policy_lift`: Blackwell filtration refinement monotonicity with exact
  trajectory-measure and discounted-return equality.
- `pomdp_obs_policy_filtering_and_value_bound`: direct unification of
  `ControlledObservationProcess.ObsActionPolicy` with `beliefKernel` filtering and the fully
  observed optimal value lower bound.

## Verification

Tested in
[`Section27UnificationChecked.lean`](../../OptimizationDynamicsTest/Unification/Section27UnificationChecked.lean)
with concrete instantiations and `#print axioms` checks confirming all 20 declarations depend
only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
