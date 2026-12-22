# Multi-Agent PMD, Optimistic PO, Extragradient, Regularized BR, and PDL (`18.08–18.12`)

This guide documents the five Lean modules formalizing roadmap items `18.08`, `18.09`, `18.10`,
`18.11`, and `18.12` under `OptimizationDynamics/Convergence/MARL/`:

- `OptimizationDynamics/Convergence/MARL/PolicySpaceMirrorDescent.lean` (`18.08`)
- `OptimizationDynamics/Convergence/MARL/OptimisticPolicyOpt.lean` (`18.09`)
- `OptimizationDynamics/Convergence/MARL/ExtragradientPolicyOpt.lean` (`18.10`)
- `OptimizationDynamics/Convergence/MARL/RegularizedBestResponse.lean` (`18.11`)
- `OptimizationDynamics/Convergence/MARL/MultiAgentPerformanceDiff.lean` (`18.12`)

Verification tests and `#print axioms` checks live in
`OptimizationDynamicsTest/Game/MARLMDOptEGBRPdlChecked.lean`.

## Module Overview

### 1. Multi-Agent Policy Performance Difference Lemmas (`18.12`)
`MultiAgentPerformanceDiff.lean` lifts `GeneralMDP.performance_difference_stationary` to general
`N`-player discounted stochastic games `GeneralMarkovGame ι S A` on arbitrary measurable state spaces
`S` and compact metric Borel action spaces `A i` (`[agarwal2021]`, `[shapley1953]`):

- `ma_unilateral_performance_difference`: exact unilateral performance difference identity via
  `G.bestResponseMDP κ i`.
- `ma_joint_performance_difference`: exact joint performance difference identity across simultaneous
  multi-agent policy shifts via `G.playerMDP i`.
- `ma_telescoping_player_swap_difference`: exact telescoping decomposition of joint shifts into
  sequential unilateral player updates.
- `ma_advantage_nash_gap_upper_bound`: heterogeneous per-player advantage-residual upper bounds on
  `playerNashGap` and total `nashGap`.

### 2. Policy-Space Mirror Descent (`18.08`)
`PolicySpaceMirrorDescent.lean` extends `PolicyMirrorDescent.lean` (`15.17`) to Markov games
(`[xiao2022]`, `[cen2021]`):

- `ma_pmd_kl_multiplicative_weights_step`: exact KL three-point optimality proof for concrete
  softmax/multiplicative-weights policy updates `mirrorStep`.
- `ma_pmd_unilateral_improvement`: pointwise monotonic stationary-value improvement at every state
  `s ∈ S` for unilateral Bregman PMD against fixed opponents.
- `ma_pmd_potential_game_sublinear_rate`: monotonic potential descent and `O(1/T)` average
  unilateral improvement rate in Markov potential games.
- `ma_pmd_zero_sum_saddle_regret`: symmetric two-player Bregman saddle-point regret bound for
  simultaneous independent PMD updates.

### 3. Optimistic Policy Optimization & OGDA (`18.09`)
`OptimisticPolicyOpt.lean` formalizes optimistic Bregman mirror descent and OGDA on both policy
simplices and arbitrary real inner product spaces `E` (`[rakhlin2013]`, `[syrgkanis2015]`,
`[daskalakis2020]`):

- `optimistic_pmd_rvu_regret_bound`: exact RVU regret bound for optimistic Bregman PMD retaining
  the negative stability term.
- `optimistic_pmd_zero_sum_fast_rate`: fast `O(1/T)` ergodic duality gap cancelling variation
  terms against stability terms.
- `optimistic_gradient_hilbert_rvu_bound`: exact OGDA RVU bound on arbitrary real inner product
  spaces `E` retaining both `‖x_t - z_t‖²` and `‖z_{t+1} - x_t‖²`.
- `optimistic_ogda_hilbert_fast_saddle_rate`: fast `O(1/T)` ergodic saddle-point rate on arbitrary
  real inner product spaces `E` under `4 η L ≤ 1`.

### 4. Extragradient & Mirror-Prox Policy Optimization (`18.10`)
`ExtragradientPolicyOpt.lean` formalizes Mirror-Prox and Korpelevich extragradient on policy
simplices and arbitrary real inner product spaces `E` (`[nemirovski2004]`, `[korpelevich1976]`,
`[cen2021]`):

- `mirror_prox_policy_one_step_descent`: exact Nemirovski one-step variational descent inequality
  for arbitrary `μ_D`-strongly convex `SimplexBregman A`.
- `mirror_prox_policy_saddle_rate`: exact `O(1/T)` ergodic saddle-point rate for `η L ≤ μ_D`.
- `extragradient_hilbert_saddle_rate`: exact `O(1/T)` ergodic variational-inequality gap on
  arbitrary real inner product spaces `E`.
- `extragradient_hilbert_last_iterate_contract`: exact geometric last-iterate contraction
  `‖x T - x*‖² ≤ (1 - η κ / 2)^T ‖x₀ - x*‖²` for `κ`-strongly monotone `L`-Lipschitz operators on
  arbitrary real inner product spaces `E`.

### 5. Regularized Best-Response Learning & QRE (`18.11`)
`RegularizedBestResponse.lean` formalizes logit/entropy-regularized best responses, reusing
`expected_soft_eq_lse_add_kl` and `pinsker_kl_div` (`[mckelvey1995]`, `[hofbauer2002]`,
`[cen2021]`):

- `reg_br_softmax_optimality_and_uniqueness`: exact variational identity and strong-convexity
  uniqueness gap `(τ / 2) ‖p - br‖₁²` via `pinsker_kl_div`.
- `reg_br_softmax_l1_lipschitz`: sharp `(1 / τ)` `L¹`-to-`L∞` Lipschitz constant of `softmaxBR`
  via symmetric KL and `pinsker_kl_div`.
- `reg_br_fictitious_play_linear_convergence`: global geometric convergence of damped smooth
  fictitious play to the unique QRE when `L < τ`.
- `reg_br_zero_sum_qre_approx_nash`: exact `τ log |Aᵢ|`-approximate Nash guarantee for two-player
  zero-sum QRE fixed points.
