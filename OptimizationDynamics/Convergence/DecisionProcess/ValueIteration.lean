/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Discounted value iteration and policy evaluation

Iteration count is algorithm time; it is separate from the environment time in a controlled
trajectory. Every initial value vector is allowed. The rates hold in the supremum norm.
-/

public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- Policy evaluation converges to the unique discounted policy value. See [puterman1994],
Chapter 6, specialized to finite states and stationary randomized policies. -/
@[cite puterman1994 "Chapter 6, policy evaluation" (relation := specializes),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)]
theorem policyEvaluation_last_iterate_convergence (π : StationaryPolicy S A) (v : S → ℝ) :
    Tendsto (fun n ↦ (M.policyOperator π)^[n] v) atTop (𝓝 (M.policyValue π)) :=
  (M.policyOperator_contracting π).tendsto_iterate_fixedPoint v

variable [∀ s, Nonempty (A s)]

/-- Discounted value iteration converges without a supplied solution. See [puterman1994],
Chapter 6, specialized to finite state and action types. -/
@[main_result, cite puterman1994 "Chapter 6, value iteration" (relation := specializes),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := lastIterate)
    (rate := "geometric with factor discount")]
theorem valueIteration_last_iterate_convergence (v : S → ℝ) :
    Tendsto (fun n ↦ M.bellmanOperator^[n] v) atTop (𝓝 M.optimalValue) :=
  M.bellmanOperator_contracting.tendsto_iterate_fixedPoint v

/-- The supremum-norm value-iteration error contracts by `discount^n`. See [puterman1994],
Chapter 6, specialized to finite state and action types. -/
@[main_result, cite puterman1994 "Chapter 6, contraction error bounds" (relation := specializes),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := lastIterate)
    (rate := "discount^n times initial value error")]
theorem valueIteration_error_le (v : S → ℝ) (n : ℕ) :
    ‖M.bellmanOperator^[n] v - M.optimalValue‖ ≤
      (M.discount : ℝ) ^ n * ‖v - M.optimalValue‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      ‖M.bellmanOperator^[n + 1] v - M.optimalValue‖ ≤
          M.discount * ‖M.bellmanOperator^[n] v - M.optimalValue‖ := by
        simpa only [iterate_succ_apply', M.optimalValue_fixed, dist_eq_norm] using
          M.bellmanOperator_contracting.dist_le_mul (M.bellmanOperator^[n] v) M.optimalValue
      _ ≤ M.discount * ((M.discount : ℝ) ^ n * ‖v - M.optimalValue‖) :=
        mul_le_mul_of_nonneg_left ih M.discount.coe_nonneg
      _ = _ := by ring

/-- An a posteriori bound uses only consecutive computed value vectors. -/
@[folklore,
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := lastIterate)
    (rate := "successive-iterate residual / (1 - discount)")]
theorem valueIteration_error_le_residual (v : S → ℝ) (n : ℕ) :
    ‖M.bellmanOperator^[n] v - M.optimalValue‖ ≤
      ‖M.bellmanOperator^[n] v - M.bellmanOperator^[n + 1] v‖ / (1 - M.discount) := by
  simpa only [dist_eq_norm, optimalValue] using
    M.bellmanOperator_contracting.aposteriori_dist_iterate_fixedPoint_le v n

end OptimizationDynamics.FiniteMDP
