/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Geometry.PolicyFisherInfo
import OptimizationDynamics.Convergence.RL.FiniteTimeQLearning
import OptimizationDynamics.Convergence.RL.MarkovianQLearning
import OptimizationDynamics.Convergence.RL.REINFORCE
import OptimizationDynamics.Convergence.RL.NaturalPolicyGradient

/-!
# Verification tests for Section 15 (`15.11, 15.12, 15.14, 15.15, 15.16`)

Concrete non-vacuous witnesses and `#print axioms` verification for all 23 `@[main_result]`
theorems covering Markovian-noise Q-learning, finite-time Q-learning bounds, REINFORCE,
natural policy gradient convergence, and Fisher information geometry on policy spaces.
-/

open MeasureTheory ProbabilityTheory Finset OptimizationDynamics OptimizationDynamics.RL
open scoped NNReal RealInnerProductSpace

namespace OptimizationDynamicsTest.Section15QLReinforceNPGFisher

/-- Witness 1 (`15.16`): exact KL-divergence Hessian equals `simplexFisher` on `p = (1/2, 1/2)`
and tangent direction `u = (1, -1)`. -/
theorem test_policy_fisher_kl_hessian_witness :
    let p : Bool → ℝ := fun _ ↦ 1 / 2
    let u : Bool → ℝ := fun b ↦ if b then 1 else -1
    let f' : ℝ → ℝ := fun t ↦ ∑ i : Bool, -(p i * u i / (p i + t * u i))
    HasDerivAt f' 4 0 := by
  have hp : (fun _ : Bool ↦ (1 / 2 : ℝ)) ∈ positiveSimplex Bool :=
    ⟨fun _ ↦ by norm_num, by simp⟩
  have hu : (fun b : Bool ↦ if b then (1 : ℝ) else -1) ∈ simplexTangent Bool := by
    change ∑ b : Bool, (if b then (1 : ℝ) else -1) = 0
    simp
  have h := (policy_fisher_eq_kl_hessian hp hu).2.2.2
  have hval : simplexFisher (fun _ : Bool ↦ (1 / 2 : ℝ))
      (fun b : Bool ↦ if b then (1 : ℝ) else -1)
      (fun b : Bool ↦ if b then (1 : ℝ) else -1) = 4 := by
    simp [simplexFisher]; norm_num
  rwa [hval] at h

/-- Witness 2 (`15.12`): `(p - 1)`-smoothness of `½ ‖·‖_p²` holds for `p = 4` on `Bool → ℝ`. -/
theorem test_p_norm_sq_smooth_witness :
    pNorm 4 ((fun b : Bool ↦ if b then (1 : ℝ) else 0) +
      (fun b : Bool ↦ if b then (0 : ℝ) else 1)) ^ 2 ≤
      pNorm 4 (fun b : Bool ↦ if b then (1 : ℝ) else 0) ^ 2 +
      2 * ∑ i : Bool, pNormGrad 4 (fun b : Bool ↦ if b then (1 : ℝ) else 0) i *
        (if i then (0 : ℝ) else 1) +
      3 * pNorm 4 (fun b : Bool ↦ if b then (0 : ℝ) else 1) ^ 2 := by
  have h := p_norm_sq_smooth_le (ι := Bool) (p := 4) (by norm_num)
    (fun b ↦ if b then 1 else 0) (fun b ↦ if b then 0 else 1)
  norm_num at h ⊢
  exact h

/-- Witness 3 (`15.11`): exact Poisson-equation noise decomposition holds on `ℝ`. -/
theorem test_markovian_poisson_witness (x x' z z' : ℝ) :
    (x - z) - x =
      (-z' - 0) + (-z - (-z')) + ((-z') - (-z')) :=
  markovian_sa_poisson_decomposition (E := ℝ) (𝒳 := ℝ)
    (fun a b ↦ a - b) id (fun _ b ↦ -b) (fun _ _ ↦ 0)
    (fun a b ↦ by dsimp only [id]; ring) x x' z z'

/-- Witness 4 (`15.14`): discounted weighted sum bound `∑_{t < 3} (t + 1) (1/2)^t ≤ 4`. -/
theorem test_reinforce_sum_witness :
    ∑ t ∈ range 3, ((t : ℝ) + 1) * (1 / 2 : ℝ) ^ t ≤ 4 := by
  have h := sum_succ_mul_pow_le (γ := 1 / 2) (by norm_num) (by norm_num) 3
  norm_num at h ⊢

/-- Witness 5 (`15.15`): Kakade steepest descent on `ℝ` with `F = id`, `g = 1`, `ε = 1`. -/
theorem test_npg_steepest_descent_witness :
    let dStar : ℝ := -(1 / Real.sqrt ⟪(1 : ℝ), (1 : ℝ)⟫) • (1 : ℝ)
    ⟪(1 : ℝ), dStar⟫ = -1 ∧ ∀ d : ℝ, ⟪d, d⟫ ≤ 1 → -1 ≤ ⟪(1 : ℝ), d⟫ := by
  have h := npg_fisher_steepest_descent (Θ := ℝ) LinearMap.id
    (fun u v ↦ by simp)
    (fun u hu ↦ by change 0 < u * u; exact mul_self_pos.mpr hu)
    1 1 rfl one_ne_zero (ε := 1) one_pos
  refine ⟨?_, fun d hd ↦ ?_⟩
  · simp only [RCLike.inner_apply, conj_trivial, mul_one,
      Real.sqrt_one, div_one, neg_smul, one_smul]
  · have h1 := h.2.2.1 d (by simpa only [LinearMap.id_apply, one_pow] using hd)
    simp at h1 ⊢
    linarith

/-- Witness 6 (`15.15`): softmax mirror-step derivative matches `replicator p (-f)` on `Bool`. -/
theorem test_npg_mirror_replicator_witness (f : Bool → ℝ) (a : Bool) :
    HasDerivAt (fun t : ℝ ↦ GeneralMDP.mirrorStep (fun _ : Bool ↦ (1 / 2 : ℝ)) f t a)
      (replicator (fun _ : Bool ↦ (1 / 2 : ℝ)) (-f) a) 0 :=
  (npg_exact_softmax_is_mirror_descent (A := Bool)
    ⟨fun _ ↦ by norm_num, by simp⟩ f).2 a

/-! ### Axiom checks for all 23 `@[main_result]` theorems -/

#print axioms OptimizationDynamics.policy_fisher_symm_psd_cs
#print axioms OptimizationDynamics.policy_fisher_reparam_invariance
#print axioms OptimizationDynamics.policy_fisher_eq_kl_hessian
#print axioms OptimizationDynamics.policy_fisher_cramer_rao_lower_bound
#print axioms OptimizationDynamics.policy_fisher_recovers_simplex_fisher
#print axioms OptimizationDynamics.RL.q_learning_pnorm_one_step_drift_le
#print axioms OptimizationDynamics.RL.q_learning_sync_constant_step_bound
#print axioms OptimizationDynamics.RL.q_learning_sync_diminishing_step_rate
#print axioms OptimizationDynamics.RL.q_learning_async_finite_time_bound
#print axioms OptimizationDynamics.RL.q_learning_pnorm_expectation_recursion
#print axioms OptimizationDynamics.RL.markovian_sa_poisson_decomposition
#print axioms OptimizationDynamics.RL.markovian_sa_constant_step_bound
#print axioms OptimizationDynamics.RL.markovian_sa_diminishing_step_rate
#print axioms OptimizationDynamics.RL.markovian_q_learning_mean_sq_convergence
#print axioms OptimizationDynamics.RL.markovian_sa_poisson_expectation_recursion
#print axioms OptimizationDynamics.RL.reinforce_estimator_unbiased
#print axioms OptimizationDynamics.RL.reinforce_baseline_invariance_and_opt
#print axioms OptimizationDynamics.RL.reinforce_second_moment_le
#print axioms OptimizationDynamics.RL.reinforce_sgd_stationary_rate
#print axioms OptimizationDynamics.RL.npg_fisher_steepest_descent
#print axioms OptimizationDynamics.RL.npg_exact_softmax_is_mirror_descent
#print axioms OptimizationDynamics.RL.npg_approx_error_regret_le
#print axioms OptimizationDynamics.RL.npg_entropy_global_linear_and_gap

end OptimizationDynamicsTest.Section15QLReinforceNPGFisher
