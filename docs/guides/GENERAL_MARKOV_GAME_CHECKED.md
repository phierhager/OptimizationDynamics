# General Measurable Multi-Player Stochastic Games (`17.01`–`17.04`)

This document summarizes the `Partial` → `Checked` upgrades for roadmap entries `17.01`, `17.02`,
`17.03`, and `17.04`, extending `OptimizationDynamics.Game.Stochastic.Basic` from finite state and
action sets with a common discount to **arbitrary measurable state spaces `S`** (no topology on `S`),
finite player sets `ι`, **state-dependent compact metric Borel admissible action spaces `A i`**,
and **player-specific discount factors `discount i < 1`**.

Module: `OptimizationDynamics/Game/Stochastic/GeneralMarkovGame.lean`
References: `[shapley1953]`, `[maitra1996]`.

## `17.01` — General Stochastic Game Structure

- `GeneralMarkovGame ι S A`: shared Markov transition kernel `S × (∀ i, A i) → S`, state-dependent
  compact nonempty Effros-measurable admissible correspondences `admissible i : S → Set (A i)`,
  player-specific bounded jointly measurable Carathéodory costs, setwise-continuous transitions,
  and individual discount factors `discount i < 1`.
- `playerMDP`: projection to player `i`'s joint-action `GeneralMDP` with product admissible sets.
- `ofZeroSum` and `of_zero_sum_action_value_eq`: exact embedding of `GeneralZeroSumGame`.

## `17.02` — Joint Action Spaces

- `kernelPi`: independent product Markov kernel construction over `Measure.pi` via π-λ induction
  on measurable rectangles (`kernelPi_apply`, `isMarkovKernel_kernelPi`).
- `isCompact_joint_admissible` and `isEffrosMeasurable_pi`: compactness and Effros measurability
  of product admissible correspondences (countable basis boxes).
- `joint_mixed_payoff_continuous`: weak-topology joint continuity on `∀ j, ProbabilityMeasure (A j)`
  via `Game.continuous_integral_pi_probabilityMeasure`.
- `joint_admissible_value_measurable`: Borel measurability of the statewise joint-action optimal
  value on arbitrary measurable `S` via `ParametricOptimization.measurable_minimumValue`.

## `17.03` — Agent-Specific Reward/Cost Functions

- `mixedPlayerPayoff`: player-specific expected one-stage action value under `Measure.pi`.
- `mixed_player_payoff_lipschitz_in_value`: uniform `(G.discount i)`-Lipschitz regularity in
  `BoundedMeasurable S`.
- `mixed_player_payoff_bounded`: uniform bound `costBound i + discount i * ‖v‖`.
- `player_value_operator_contracting`: strict `(G.discount i)`-contraction of player `i`'s induced
  Bellman evaluation operator `playerEvalOperator κ i` on `BoundedMeasurable S`, yielding unique
  fixed point `stationaryValue κ i`.

## `17.04` — Joint Policy Profiles and Trajectory Measures

- `StationaryProfile`, `HistoryProfile`, `jointHistoryPolicy`, `trajectoryMeasure`, `playerReturn`:
  independent player-indexed stationary Markov and full-history randomized behavioral profiles
  coupled via `kernelPi` into the actual Ionescu–Tulcea trajectory measure.
- `trajectory_marginal_transition_identity`: exact next-state marginal transition law and
  disintegration of the next joint marginal through `kernelPi (π.continuation n)`.
- `stationary_profile_value_eq_bellman_fixed_point`: actual Ionescu–Tulcea discounted return under
  any measurable stationary profile equals `∫ s, G.stationaryValue κ i s ∂μ₀`.
- `exists_measurable_best_response_against_stationary`: freezing opponents at any measurable
  stationary profile `κ` induces `bestResponseMDP κ i : GeneralMDP S (A i)`, yielding a
  Borel-measurable deterministic optimal policy supported on `G.admissible i s` beating every
  admissible full-history behavioral deviation via
  `GeneralMDP.exists_optimal_stationary_policy_of_caratheodory`.
- `is_markov_perfect_iff_bellman_best_response_general`: full-history Markov perfection equivalence
  to the coupled induced Bellman equations.

## Regression Tests

Test module: `OptimizationDynamicsTest/Game/GeneralMarkovGameChecked.lean`.
Instantiates a 2-player continuous-state (`ℝ`), compact-metric continuous-action
(`Icc (-1 : ℝ) 1`) game with distinct discounts (`1/2`, `3/4`) and prints axioms for all eight
`@[main_result]` declarations.
