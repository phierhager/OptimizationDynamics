# Average-Reward Stochastic Games, POSGs, Cooperative Teams, Dec-POMDPs, Approximation, and Perturbation Sensitivity (`17.33`–`17.38`)

This document summarizes the Lean 4 formalization closing Roadmap IDs `17.33` through `17.38`
in Section 17 (`OptimizationDynamics/Game/Stochastic/`), built directly on top of
`GeneralMarkovGame`, `BestResponseNash`, `GeneralPoliciesAndCorrelated`,
`GeneralActionValueAndGap`, and `GeneralDynamicCEAndMPG`.

## Modules

- `OptimizationDynamics/Game/Stochastic/AverageAndApproxGames.lean` (`17.33`, `17.37`, `17.38`)
- `OptimizationDynamics/Game/Stochastic/POSGAndCooperative.lean` (`17.34`, `17.35`, `17.36`)
- `OptimizationDynamicsTest/Game/AvgPOSGCoopDecPertChecked.lean` (concrete witnesses and
  `#print axioms` checks for all 12 `@[main_result]` declarations)

## Roadmap Coverage and Main Results

### `17.33` — Average-reward stochastic games (`[maitra1996]`)
- `average_reward_stochastic_game_poisson_nash`: Bias-gain Poisson optimality pair
  (`IsPoissonNashPair`) on `G`'s actual Ionescu–Tulcea trajectory measure yields an exact
  `2‖h_i‖/n` finite-horizon Cesàro convergence rate of `(G.playerMDP i).averageCost` to gain
  `g_i` under `stationaryHistoryProfile κ`, average-reward Nash resistance against arbitrary
  admissible unilateral full-history deviations `(τ_init, τ_cont)` via single-coordinate product
  measure replacement (`map_update_prod_pi`), and one-stage Poisson optimality at every state.
- `average_reward_vanishing_discount_limit`: Vanishing-discount (Abelian) limit as `γ_k → 1⁻`
  under uniformly bounded relative values and gain convergence at a reference state, proving
  pointwise and probability-measure-integrated gain convergence plus deviation lower bounds.

### `17.34` — Partially observable stochastic games (`[maitra1996]`, `[shapley1953]`)
- `posg_value_of_information_bounds`: Hindsight-to-blind value-of-information sandwich for
  general multi-player `GeneralPOSG` instances on arbitrary measurable state and observation spaces.
- `posg_fully_observed_embedding_and_belief_game`: Canonical embedding
  `GeneralMarkovGame.toFullyObsPOSG` preserving the base game with exact deterministic state
  observations, simplex invariance of finite Bayesian belief updates (`posgBeliefUpdate`), and
  `γ`-contraction of belief-space evaluation operators.

### `17.35` — Cooperative multi-agent decision processes (`[monderer1996]`)
- `cooperative_team_global_opt_is_mpe_and_ce`: On identical-interest `GeneralMarkovGame`
  instances, the centralized team MDP value (`teamJointMDP`) lower-bounds every admissible
  stationary profile, and any attaining profile is simultaneously a Markov perfect equilibrium,
  a full-history policy-space Nash equilibrium, and a dynamic correlated equilibrium.
- `cooperative_team_price_of_anarchy_and_gap`: Coordination loss relative to the centralized
  team optimum is nonnegative, vanishes iff `μ₀`-a.e. team-optimal, and upper-bounds each player's
  policy-space Nash gap.

### `17.36` — Decentralized POMDPs (`[maitra1996]`, `[monderer1996]`)
- `decpomdp_information_hierarchy_sandwich`: Four-level value hierarchy over concrete nested
  policy classes (`blindHistoryProfiles ⊆ decentralizedHistoryProfiles ⊆
  centralizedHistoryProfiles ⊆ admissibleHistoryProfiles`) of a common-cost `GeneralPOSG`,
  lower-bounded by the centralized `teamJointMDP` value via
  `GeneralMDP.integral_le_discountedReturn_of_bellman_le`, establishing nonnegativity of the price
  of decentralization and the value of state information.
- `decpomdp_jesp_monotone_and_pbne`: Global optimum implies person-by-person Nash equilibrium
  (`IsPBNE`), exact monotonicity and strict descent of the explicit JESP coordinate best-response
  trajectory (`jespStep`, `jespIterate`), PBNE fixed-point invariance, and finite-step termination
  in `≤ Fintype.card (∀ i, P i)` steps via pigeonhole cardinality.

### `17.37` — Stochastic game approximation (`[shapley1953]`)
- `stochastic_game_approx_value_error_bound`: Explicit sup-norm value simulation bound in terms
  of uniform stage-cost error `ε_c` and transition integral error `ε_P` (using public helper
  `norm_stationaryValue_le`).
- `stochastic_game_approx_nash_transfer`: Full-history policy-space Nash gap transfer
  `gap_2 ≤ gap_1 + 2η` and approximate Nash transfer across games sharing admissible action sets.

### `17.38` — Equilibrium perturbation and sensitivity (`[shapley1953]`, `[fudenberg1991]`)
- `equilibrium_perturbation_discount_sensitivity`: Explicit Lipschitz sensitivity bound
  `|γ₁ - γ₂| * C_i / ((1 - γ₁)(1 - γ₂))` on stationary values of `GeneralMarkovGame`.
- `equilibrium_perturbation_nash_gap_upper_hemi`: Upper hemicontinuity / closedness derived
  directly from `stochastic_game_approx_value_error_bound` and
  `stochastic_game_approx_nash_transfer`: along perturbed games with uniform cost error `ε_c → 0`
  and transition integral error `ε_P → 0`, any profile that is `ε_n`-Nash (`ε_n → 0`) is an exact
  full-history and stationary policy-space Nash equilibrium of the limit game.

## References

All citations reuse verified existing entries in `docs/references.bib`:
`[maitra1996]`, `[shapley1953]`, `[fudenberg1991]`, and `[monderer1996]`.
