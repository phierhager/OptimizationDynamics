# Policy Mirror Descent, Actor–Critic, Two-Timescale AC, Entropy-Regularized PO, and TRPO (`15.17`, `15.20–15.23`)

This guide documents the five Lean modules formalizing roadmap items `15.17`, `15.20`, `15.21`,
`15.22`, and `15.23`:

- `OptimizationDynamics/Convergence/RL/PolicyMirrorDescent.lean` (`15.17`)
- `OptimizationDynamics/Convergence/RL/ActorCritic.lean` (`15.20`)
- `OptimizationDynamics/Convergence/RL/TwoTimescaleActorCritic.lean` (`15.21`)
- `OptimizationDynamics/Convergence/RL/EntropyRegularizedPolicyOpt.lean` (`15.22`)
- `OptimizationDynamics/Convergence/RL/TRPO.lean` (`15.23`)

Verification tests and `#print axioms` checks live in
`OptimizationDynamicsTest/RL/PMDAC2TSEntTRPOChecked.lean`.

## Module Overview

### 1. General Bregman Policy Mirror Descent (`15.17`)
`PolicyMirrorDescent.lean` extends `GlobalPolicyOptimization.lean` from constant-step KL/softmax
NPG to arbitrary Bregman divergences `SimplexBregman A` on the policy simplex over arbitrary
measurable state spaces `S` and finite nonempty action spaces `A` (`[xiao2022]`):

- `pmd_monotone_policy_improvement`: pointwise monotonic improvement `V^{π'}(s) ≤ V^π(s)` at every
  state `s ∈ S` for every step size `η > 0`.
- `pmd_sublinear_rate_constant_steps`: unconditional `O(1/T)` global suboptimality convergence under
  constant step sizes without distribution mismatch amplification on `ν*`.
- `pmd_linear_rate_geometric_steps`: exact `γ^T` global linear convergence of unregularized PMD
  under geometrically increasing step sizes `η_{t+1} ≥ η_t / γ` evaluated in any `π*`-stationary
  measure `ν`, using the shifted Lyapunov potential `gap t + (γ * η t)⁻¹ ∫ D(π*, π_t) dν`.
- `pmd_inexact_geometric_rate`: exact `γ^T` decay to the accumulated critic error floor
  `2 * ε / (1 - γ)²` for inexact Bregman PMD on `GeneralMDP S A` with advantage error `ε`.

### 2. Finite-Time Actor–Critic (`15.20`)
`ActorCritic.lean` analyzes coupled Actor–Critic algorithms on arbitrary complete real Hilbert
spaces `E` and probability spaces `(Ω, mΩ, μ)` (`[wu2020]`, `[konda2003]`):

- `actor_critic_gradient_norm_bound`: finite-time expected average gradient-norm squared bound
  `T⁻¹ ∑_{t < T} E[‖∇J(θ_t)‖²] ≤ 2 (E[J(θ₀)] - J*) / (α T) + L_b² avg(E[‖e_t‖²]) + 2 L α σ²`.
- `actor_critic_tracking_error_le`: geometric and cumulative-average critic tracking error bounds
  under strongly monotone tracking recursions.
- `actor_critic_finite_time_rate`: coupled finite-time `O(T^{-1/2})` stationarity bound combining
  actor descent with critic tracking error.
- `actor_critic_global_pl_rate`: finite-time global suboptimality convergence derived directly from
  smoothness, Polyak–Łojasiewicz gradient domination, and martingale orthogonality.

### 3. Two-Timescale Actor–Critic (`15.21`)
`TwoTimescaleActorCritic.lean` specializes the Hilbert-space two-timescale stochastic approximation
theory of `TwoTimescaleSA.lean` to coupled actor updates and strongly monotone linear TD critics
`linearCriticOp A wStar θ w = A θ (w - wStar θ)` on arbitrary complete real Hilbert spaces
`(E₁, E₂)` and filtered probability spaces `(Ω, mΩ, μ, ℱ)` (`[konda2003]`, `[borkar1997]`):

- `two_timescale_ac_const_step_rate`: constant-step `(α₀, β₀)` coupled mean-square error bound.
- `two_timescale_ac_diminishing_rate`: diminishing-step `(α_n, β_n)` coupled mean-square error
  bound.
- `two_timescale_ac_almost_sure_convergence`: almost-sure convergence `θ_n → θ*` and
  `w_n → w*(θ*)` via Robbins–Siegmund.

### 4. Entropy-Regularized Policy Optimization & SAC (`15.22`)
`EntropyRegularizedPolicyOpt.lean` extends `EntropyRegularizedMDP.lean` and
`GlobalPolicyOptimization.lean` on arbitrary measurable state spaces `S` and finite nonempty action
spaces `A` (`[haarnoja2018]`, `[cen2022]`, `[geist2019]`):

- `sac_policy_evaluation_convergence`: exact `γ^k` uniform Banach convergence of `T_τ^π` to
  `V_τ^π`.
- `sac_policy_improvement_step`: exact pointwise soft policy improvement `V_τ^{π_new}(s) ≤ V_τ^π(s)`
  and exact KL drop identity for the Boltzmann projection `sacPolicyImprove`.
- `sac_soft_policy_iteration_linear_rate`: pointwise monotonicity and `γ^k` uniform linear
  convergence `0 ≤ V_τ^{π_k}(s) - V_τ*(s) ≤ γ^k ‖V_τ^{π₀} - V_τ*‖` of Soft Policy Iteration.
- `entropy_reg_temperature_sensitivity`: global temperature Lipschitz bound
  `|V*_{τ₁}(s) - V*_{τ₂}(s)| ≤ |τ₁ - τ₂| log |A| / (1 - γ)`.
- `entropy_reg_policy_kl_optimality_gap`: pointwise KL lower bound
  `τ KL(π(s) ‖ π*_τ(s)) ≤ V_τ^π(s) - V_τ*(s)`.

### 5. Trust-Region Policy Optimization (`15.23`)
`TRPO.lean` formalizes TRPO on arbitrary measurable state spaces `S` and finite nonempty action
spaces `A` (`[schulman2015]`, `[agarwal2021]`):

- `pinsker_kl_div`: self-contained elementary proof of Pinsker's inequality
  `(∑ a, |p a - q a|)² ≤ 2 KL(p ‖ q)` on finite probability simplices.
- `trpo_occupation_tv_bound`: dual bounded-measurable total-variation state-occupation perturbation
  bound `|∫ f dν_S^{π'} - ∫ f dν_S^π| ≤ (γ / (1 - γ)) α B`.
- `trpo_surrogate_error_bound`: local surrogate error bound
  `|V^{π'}(μ) - L_π(π')| ≤ (γ / (1 - γ)²) (2 δ) ε` under KL trust-region constraints.
- `trpo_monotonic_improvement`: exact cost-minimization monotonic improvement guarantee.
- `trpo_kl_penalized_subproblem_rate`: global `O(1/T)` suboptimality convergence deriving
  monotonicity from `trpo_monotonic_improvement` with integrated KL divergence.
