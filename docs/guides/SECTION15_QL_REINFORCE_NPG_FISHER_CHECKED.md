# Section 15 Checked Formalization: Q-Learning, REINFORCE, NPG, and Fisher Geometry

Covers taxonomy items **`15.11`, `15.12`, `15.14`, `15.15`, `15.16`** (`Unassessed` → `Checked`),
extending the existing tabular/general RL foundation (`QLearningSARSA.lean`,
`PolicyGradient.lean`, `GlobalPolicyOptimization.lean`, `Geometry/Simplex/Fisher.lean`).

## Modules and Main Results

### 1. `15.16` — Fisher information on policy spaces
**Module:** `OptimizationDynamics/Geometry/PolicyFisherInfo.lean`
- `OptimizationDynamics.policy_fisher_symm_psd_cs`: symmetry, positive semidefiniteness, and
  Cauchy–Schwarz inequality for `policyFisherForm` on arbitrary measurable `(S, A)` and real
  normed parameter spaces `Θ` (`[amari1998]`).
- `OptimizationDynamics.policy_fisher_reparam_invariance`: exact pullback invariance under any
  Fréchet-differentiable reparameterization `φ : Ξ → Θ` (`[amari1998]`).
- `OptimizationDynamics.policy_fisher_eq_kl_hessian`: exact second-order KL curvature identity
  `d²/dt²|_{t=0} KL(p ‖ p + t u) = simplexFisher p u u` on positive simplex policies (`[amari1998]`).
- `OptimizationDynamics.policy_fisher_cramer_rao_lower_bound`: Cramér–Rao variance lower bound
  `(ψ')² ≤ Var(T) * E[score²]` on arbitrary probability spaces `Ω` (`[amari1998]`).
- `OptimizationDynamics.policy_fisher_recovers_simplex_fisher`: bridge proving `policyFisherForm`
  with counting measure and log-score recovers `∫ s, simplexFisher (π s) u v ∂ρ` (`[amari1998]`).

### 2. `15.12` — Finite-time Q-learning bounds
**Module:** `OptimizationDynamics/Convergence/RL/FiniteTimeQLearning.lean`
- `p_norm_sq_smooth_le`: elementary `(p - 1)`-smoothness of `½ ‖x‖_p²` with respect to `‖·‖_p`
  for `p ≥ 2`, proved directly via 1D second-derivative Hölder inequality and monotonicity on
  `[0, 1]` (with exact degenerate zero-crossing case split).
- `OptimizationDynamics.RL.q_learning_pnorm_one_step_drift_le`: Hölder negative-drift inequality
  `⟪∇(½‖x - x*‖_p²), H x - x⟫ ≤ (γ |ι|^(1/p) - 1) ‖x - x*‖_p²` (`[chen2020]`).
- `OptimizationDynamics.RL.q_learning_sync_constant_step_bound`: non-asymptotic constant-step
  `ℓ_∞²` MSE bound `(1 - α ρ)^T d^(2/p) E[‖e_0‖_∞²] + α B / ρ` (`[chen2020]`, `[wainwright2019]`).
- `OptimizationDynamics.RL.q_learning_sync_diminishing_step_rate`: non-asymptotic `O(1 / T)` rate
  for diminishing step sizes `α_t = h / (t + t₀)` (`[chen2020]`).
- `OptimizationDynamics.RL.q_learning_async_finite_time_bound`: asynchronous finite-time bound
  with minimum visitation probability `p_min > 0` (`[chen2020]`).
- `OptimizationDynamics.RL.q_learning_pnorm_expectation_recursion`: probability-space one-step
  expectation recursion derived directly from `p_norm_sq_smooth_le` and
  `q_learning_pnorm_one_step_drift_le` (`[chen2020]`).

### 3. `15.11` — Markovian-noise stochastic approximation and Q-learning
**Module:** `OptimizationDynamics/Convergence/RL/MarkovianQLearning.lean`
- `OptimizationDynamics.RL.markovian_sa_poisson_decomposition`: exact algebraic Poisson-equation
  decomposition into martingale difference, telescoping coboundary, and iterate drift
  (`[srikant2019]`).
- `OptimizationDynamics.RL.markovian_sa_constant_step_bound`: constant-step finite-time bound
  explicitly separating martingale variance `σ²` and mixing penalty `τ_mix C_m` (`[chen2020]`).
- `OptimizationDynamics.RL.markovian_sa_diminishing_step_rate`: `O(τ_mix / T)` finite-time bound
  for diminishing step sizes (`[chen2020]`).
- `OptimizationDynamics.RL.markovian_q_learning_mean_sq_convergence`: tabular discounted
  Q-learning (`bellmanQOpt`, `bellman_q_optimality_contraction`) mean-squared convergence using
  `p = max 2 (4 log |S × A| / (1 - γ))` (`[srikant2019]`).
- `OptimizationDynamics.RL.markovian_sa_poisson_expectation_recursion`: probability-space one-step
  `ℓ_p` Lyapunov recursion chaining `markovian_sa_poisson_decomposition` into `p_norm_sq_smooth_le`
  and `q_learning_pnorm_one_step_drift_le` (`[srikant2019]`).

### 4. `15.14` — REINFORCE Monte-Carlo policy gradient
**Module:** `OptimizationDynamics/Convergence/RL/REINFORCE.lean`
- `OptimizationDynamics.RL.reinforce_estimator_unbiased`: exact unbiasedness of the single-sample
  Monte-Carlo score estimator on arbitrary measurable `(S, A)` and Banach `Θ`, reusing
  `policy_gradient_general_score` (`[williams1992]`, `[sutton1999]`).
- `OptimizationDynamics.RL.reinforce_baseline_invariance_and_opt`: state-dependent baseline
  invariance (reusing `policy_gradient_general_advantage_baseline`) plus exact quadratic variance
  decomposition establishing uniqueness and optimality of `b* = E[G s²] / E[s²]`
  (`[williams1992]`).
- `OptimizationDynamics.RL.reinforce_second_moment_le`: explicit uniform `H`-independent bound
  `E[‖g_H‖²] ≤ G_s² C² / (1 - γ)⁴` on arbitrary real normed spaces (`[williams1992]`).
- `OptimizationDynamics.RL.reinforce_sgd_stationary_rate`: non-asymptotic `O(1 / √T)` nonconvex
  stationarity rate on arbitrary real inner-product spaces (`[williams1992]`).

### 5. `15.15` — Natural policy gradient convergence
**Module:** `OptimizationDynamics/Convergence/RL/NaturalPolicyGradient.lean`
- `OptimizationDynamics.RL.npg_fisher_steepest_descent`: Kakade's steepest-descent optimality and
  uniqueness theorem on arbitrary real inner-product spaces (`[kakade2001]`).
- `OptimizationDynamics.RL.npg_exact_softmax_is_mirror_descent`: exact equivalence between
  Fisher-Rao natural gradient (`simplexFisher`, `eq_replicator_of_simplexFisher`) and the tangent
  velocity of `mirrorStep` at `t = 0` (`[kakade2001]`).
- `OptimizationDynamics.RL.npg_approx_error_regret_le`: approximate/compatible-FA NPG global
  suboptimality bound `O(1 / T + ε_stat / (1 - γ))` (`[agarwal2021]`).
- `OptimizationDynamics.RL.npg_entropy_global_linear_and_gap`: exact `γ^t` geometric convergence
  of entropy-regularized NPG at `η = 1 / τ` plus unregularized `O(γ^t + τ log |A| / (1 - γ))`
  value-gap bound, reusing `entropy_npg_linear_convergence` and
  `unregularized_value_gap_of_entropy_npg` (`[cen2022]`).

## Verification Test Suite

- `OptimizationDynamicsTest/RL/Section15QLReinforceNPGFisherChecked.lean`: concrete non-vacuous
  witnesses for all five items and `#print axioms` checks confirming every `@[main_result]`
  depends only on `[propext, Classical.choice, Quot.sound]`.
