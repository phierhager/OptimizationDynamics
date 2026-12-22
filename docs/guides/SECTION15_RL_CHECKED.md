# Section 15.06–15.10: TD(λ), Projected Bellman, LFA, Q-Learning, and SARSA

This guide summarizes the formalization of roadmap items **15.06**–**15.10**.

## Modules

1. **`OptimizationDynamics/Convergence/RL/ProjectedBellmanLFA.lean`** (`15.06`, `15.07`, `15.08`,
   `[tsitsiklis1997]`, `[bertsekas2000]`):
   - **`15.06` (`TD(λ)` and eligibility traces):**
     - `td_lambda_contraction`: exact contraction modulus `κ(γ, λ) = γ (1 - λ) / (1 - γ λ) < 1`
       for nonexpansive linear operators `P` on arbitrary complete real inner product spaces `H`.
     - `td_lambda_unique_fixed_point`: `T` and `T_λ` share the same unique fixed point `v*`.
     - `eligibility_trace_equivalence`: exact finite-horizon telescoping identity equating
       backward-view eligibility traces `∑_t δ_t • z_t` with forward-view `λ`-weighted TD errors
       in any real vector space.
   - **`15.07` (Projected Bellman equations):**
     - `projected_bellman_contraction_and_fixed_point`: contraction and unique fixed point
       `v_λ* ∈ W` for any complete subspace `W : Submodule ℝ H`.
     - `projected_bellman_error_bound`: sharp Pythagorean bound
       `‖v_λ* - v*‖ ≤ (1 / √(1 - κ(γ, λ)²)) * ‖Π v* - v*‖`.
     - `projected_bellman_lambda_one_optimal`: `v_λ* → Π v*` in norm as `λ → 1⁻`.
   - **`15.08` (Linear function approximation):**
     - `lfa_projected_bellman_coercivity`: one-point coercivity and linear growth of
       `g(θ) = Φ*(Φ θ - T_λ(Φ θ))` on arbitrary real Hilbert spaces `E` and `H`.
     - `lfa_td_fixed_point_existence_and_approx`: existence, uniqueness, and sharp approximation
       bound for `θ_λ* ∈ E` when `σ_min ‖θ‖ ≤ ‖Φ θ‖` (`σ_min > 0`).
     - `lfa_td_on_policy_almost_sure_convergence`: almost-sure convergence `θ_n → θ_λ*` via
       `OptimizationDynamics.robbinsMonro_almost_sure_convergence`.
     - `lfa_off_policy_baird_divergence_counterexample`: closed-form 2-state off-policy linear TD
       divergence witness (`Φᵀ D_ν (γ P - I) Φ = 2 / 5 > 0`, `|θ_n| → ∞`).

2. **`OptimizationDynamics/Convergence/RL/QLearningSARSA.lean`** (`15.09`, `15.10`,
   `[watkins1992]`, `[tsitsiklis1994]`, `[jaakkola1994]`, `[singh2000]`):
   - Core engine: `async_noise_ae_tendsto_zero` (via `MeasureTheory.robbinsSiegmund`),
     `pathwise_sup_norm_contraction_with_noise`, and `async_sup_norm_sa_ae_tendsto`.
   - **`15.09` (Q-learning convergence):**
     - `bellman_q_optimality_contraction`: `γ`-contraction and unique fixed point `Q*` in `ℓ_∞`.
     - `q_learning_asynchronous_almost_sure_convergence`: almost-sure convergence of asynchronous
       tabular Q-learning with random `ℱ`-adapted step sizes `α_n(s, a) ∈ [0, 1]`.
   - **`15.10` (SARSA convergence):**
     - `sarsa_policy_bellman_contraction`: `γ`-contraction, unique `Q^π`, and `ℓ_1` policy
       sensitivity bound.
     - `sarsa_fixed_policy_almost_sure_convergence`: fixed-policy asynchronous SARSA convergence.
     - `sarsa_glie_almost_sure_convergence`: GLIE asynchronous SARSA convergence to `Q*`.
     - `glie_epsilon_greedy_gap_bound`: explicit `2 ε M` greedy-gap bound for `ε`-greedy policies.

3. **`OptimizationDynamicsTest/RL/RLChecked.lean`**:
   - Concrete witnesses on `Fin 2` plus `#print axioms` on all 16 `@[main_result]` declarations.
