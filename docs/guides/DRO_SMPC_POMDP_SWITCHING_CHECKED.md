# DRO, Stochastic MPC, Partial Observation, Switching & Nonstationary Online Learning (`16.26`–`16.28`, `12.19`–`12.20`)

This note summarizes the formalization upgrading **`16.26`–`16.28`** (closing Section 16) and
**`12.19`–`12.20`** (closing Section 12) from `Unassessed` to `Checked`:

## `16.26`–`16.27` (`OptimizationDynamics/OptimalControl/Stochastic/DROAndSMPC.lean`)
- `dro_kl_ball_strong_duality_and_bound` (`[dupuis1993]`): KL-ball weak duality and Gibbs-tilt
  zero-gap attainment via `entropic_risk_variational_representation`.
- `dro_wasserstein_kantorovich_dual_bound` (`[esfahani2018]`): Kantorovich–Rubinstein `L ε` bound
  and Esfahani–Kuhn Moreau–Yosida dual upper bound on arbitrary metric spaces and coupling laws.
- `dro_bellman_robust_dp_verification` (`[dupuis1993]`): finite-horizon minimax robust Bellman
  verification on arbitrary filtered probability spaces.
- `smpc_chance_constrained_recursive_feasibility` (`[kushner2003]`): receding-horizon recursive
  feasibility (reusing `DiscreteControlProblem`, `mpcState`, `IsMPCFeasible`) and exact union-bound
  multi-step chance constraint satisfaction.
- `smpc_lyapunov_mean_square_descent_and_iss` (`[kushner2003]`): Cesàro stage-cost bound and
  exponential stochastic ISS envelope on arbitrary filtered probability spaces.
- `smpc_cantelli_linear_chance_tightening` (`[kushner2003]`): distribution-free Cantelli linear
  chance-constraint tightening on arbitrary real inner product spaces.

## `16.28` (`OptimizationDynamics/OptimalControl/Stochastic/PartialObservationControl.lean`)
- `partial_obs_information_state_dpp_verification` (`[flemingrishel1975]`): observation-conditioned
  finite-horizon DPP verification on arbitrary filtered probability spaces.
- `partial_obs_value_of_information_filtration` (`[bertsekas1978]`): exact value-of-information
  monotonicity over `PartialObsControlledProcess` under nested filtrations `𝒢₁ ≤ 𝒢₂ ≤ ℱ`.
- `partial_obs_zakai_linear_expectation_duality` (`[flemingrishel1975]`): Kallianpur–Striebel
  unnormalized filtering tower identity and weighted `L²`-MMSE optimality on arbitrary complete
  real Hilbert spaces.
- `partial_obs_pomdp_bellman_bridge` (`[smallwood1973]`): unified bridge over `FinitePOMDP`
  combining PWLC α-vector backup, `γ`-contraction, and concavity.

## `12.19`–`12.20` (`OptimizationDynamics/Convergence/OnlineLearning/SwitchingAndNonstationary.lean`)
- `ogd_switching_cost_regret_le` (`[hazan2016]`): per-step movement bound `η G` and linear
  switching-cost regret for projected OGD on arbitrary real inner product spaces.
- `mini_batch_switching_cost_regret_le` (`[hazan2016]`): lazy block-batched switching reduction on
  arbitrary decision spaces `X`.
- `lazy_hedge_switching_cost_regret_le` (`[cesabianchi2006]`): Hedge regret with exact `L¹`
  distribution stability `hedge_step_l1_stability`.
- `variation_budget_nonstationary_regret_le` (`[jadbabaie2015]`): restarted dynamic regret under
  temporal variation budget on arbitrary decision spaces `X`.
- `switching_experts_fixed_share_regret_le` (`[cesabianchi2006]`): Herbster–Warmuth Fixed-Share
  tracking regret on `Fin n` against any shifting comparator sequence with `S` switches.
- `nonstationary_dynamic_regret_variation_tuned_le` (`[jadbabaie2015]`): explicit
  `C T / √B + 2 B V` variation-budget tradeoff balancing to `O(V^{1/3} T^{2/3})`.
