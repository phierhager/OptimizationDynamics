/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.ActionValue
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Exact Q-value iteration for finite discounted MDPs

Exact Q-Bellman iteration converges to the constructed optimal action-value function. Its
supremum-norm error contracts geometrically, and successive iterates give an a posteriori
certificate. This is a deterministic dynamic-programming result; sampled and asynchronous
Q-learning need separate stochastic approximation theorems.
-/

public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (M : FiniteMDP S A)

/-- Exact Q-value iteration converges to the constructed optimum [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, discounted action-value iteration"
  (relation := specializes),
  convergence (problem := discountedMDP) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "geometric with factor discount")]
theorem qValueIteration_last_iterate_convergence (Q : (s : S) → A s → ℝ) :
    Tendsto (fun n ↦ M.qOperator^[n] Q) atTop (𝓝 M.optimalQ) :=
  M.qOperator_contracting.tendsto_iterate_fixedPoint Q

/-- The supremum-norm error of exact Q-iteration contracts by `discount^n`. -/
@[folklore,
  convergence (problem := discountedMDP) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "discount^n times initial action-value error")]
theorem qValueIteration_error_le (Q : (s : S) → A s → ℝ) (n : ℕ) :
    ‖M.qOperator^[n] Q - M.optimalQ‖ ≤ (M.discount : ℝ) ^ n * ‖Q - M.optimalQ‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖M.qOperator^[n + 1] Q - M.optimalQ‖ ≤
          M.discount * ‖M.qOperator^[n] Q - M.optimalQ‖ := by
        simpa only [iterate_succ_apply', M.optimalQ_fixed, dist_eq_norm] using
          M.qOperator_contracting.dist_le_mul (M.qOperator^[n] Q) M.optimalQ
      _ ≤ M.discount * ((M.discount : ℝ) ^ n * ‖Q - M.optimalQ‖) :=
        mul_le_mul_of_nonneg_left ih M.discount.coe_nonneg
      _ = _ := by ring

/-- Consecutive computed Q-iterates give an a posteriori bound for the optimal Q-error. -/
@[folklore,
  convergence (problem := discountedMDP) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "successive-iterate residual / (1 - discount)")]
theorem qValueIteration_error_le_residual (Q : (s : S) → A s → ℝ) (n : ℕ) :
    ‖M.qOperator^[n] Q - M.optimalQ‖ ≤
      ‖M.qOperator^[n] Q - M.qOperator^[n + 1] Q‖ / (1 - M.discount) := by
  simpa only [dist_eq_norm, optimalQ] using
    M.qOperator_contracting.aposteriori_dist_iterate_fixedPoint_le Q n

/-- Greedy feedback extracted from the computed Q-table has a geometric policy-loss bound. -/
@[folklore,
  convergence (problem := discountedMDP) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "2 discount^n times initial Q-error / (1 - discount)")]
theorem qValueIteration_policy_error_le (Q : (s : S) → A s → ℝ) (n : ℕ) :
    ‖M.policyValue (FiniteControlledProcess.purePolicy (qGreedyPolicy (M.qOperator^[n] Q))) -
      M.optimalValue‖ ≤ 2 * (M.discount : ℝ) ^ n * ‖Q - M.optimalQ‖ / (1 - M.discount) := by
  apply (M.policyValue_qGreedy_error_le _).trans
  apply div_le_div_of_nonneg_right _
    (sub_nonneg.mpr (show (M.discount : ℝ) ≤ 1 from M.discount_lt_one.le))
  simpa only [mul_assoc] using
    mul_le_mul_of_nonneg_left (M.qValueIteration_error_le Q n) (by norm_num : (0 : ℝ) ≤ 2)

/-- The extracted policies' values converge to the optimum even if greedy actions are
discontinuous at ties. No convergence or uniqueness of the action choices is needed. -/
@[main_result, folklore,
  convergence (problem := discountedMDP) (algorithm := qValueIteration) (mode := lastIterate)
    (rate := "geometric policy-value convergence")]
theorem qValueIteration_greedy_policy_convergence (Q : (s : S) → A s → ℝ) :
    Tendsto (fun n ↦ M.policyValue
      (FiniteControlledProcess.purePolicy (qGreedyPolicy (M.qOperator^[n] Q))))
      atTop (𝓝 M.optimalValue) := by
  rw [tendsto_iff_dist_tendsto_zero]
  apply squeeze_zero (g := fun n : ℕ ↦
    (2 * ‖Q - M.optimalQ‖ / (1 - M.discount)) * (M.discount : ℝ) ^ n)
    (fun _ ↦ dist_nonneg)
  · intro n
    rw [dist_eq_norm]
    exact (M.qValueIteration_policy_error_le Q n).trans_eq (by ring)
  · simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount.coe_nonneg
        (show (M.discount : ℝ) < 1 from M.discount_lt_one)).const_mul
          (2 * ‖Q - M.optimalQ‖ / (1 - M.discount))

end OptimizationDynamics.FiniteMDP
