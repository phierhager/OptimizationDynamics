/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.Sequences.Contraction
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Exact policy iteration for finite discounted MDPs

Every step evaluates its current policy exactly and selects a deterministic greedy policy.
The values converge geometrically from any stationary randomized initial policy. This is
value convergence, not a claim that tie-breaking yields a unique policy or finite termination.
-/

@[expose] public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (M : FiniteMDP S A)

/-- Policy iteration with exact evaluation and greedy improvement. -/
noncomputable def policyIteration (π : StationaryPolicy S A) (n : ℕ) : StationaryPolicy S A :=
  M.improvePolicy^[n] π

/-- One greedy policy-improvement step contracts the optimal-value error. -/
@[folklore,
  convergence (problem := discountedMDP) (algorithm := policyIteration) (mode := lastIterate)
    (rate := "one-step contraction by discount")]
theorem policyIteration_one_step_error_le (π : StationaryPolicy S A) :
    ‖M.policyValue (M.improvePolicy π) - M.optimalValue‖ ≤
      M.discount * ‖M.policyValue π - M.optimalValue‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg M.discount.coe_nonneg (norm_nonneg _))).2
  intro s
  change |M.policyValue (M.improvePolicy π) s - M.optimalValue s| ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (M.optimalValue_le_policyValue _ s))]
  calc
    M.policyValue (M.improvePolicy π) s - M.optimalValue s ≤
        M.bellmanOperator (M.policyValue π) s - M.bellmanOperator M.optimalValue s := by
      rw [M.optimalValue_fixed]
      exact sub_le_sub_right (M.policyValue_improvePolicy_le_bellman π s) _
    _ ≤ |M.bellmanOperator (M.policyValue π) s - M.bellmanOperator M.optimalValue s| :=
      le_abs_self _
    _ ≤ ‖M.bellmanOperator (M.policyValue π) - M.bellmanOperator M.optimalValue‖ := by
      exact norm_le_pi_norm
        (M.bellmanOperator (M.policyValue π) - M.bellmanOperator M.optimalValue) s
    _ ≤ _ := by
      simpa only [dist_eq_norm] using
        M.bellmanOperator_contracting.dist_le_mul (M.policyValue π) M.optimalValue

/-- Exact policy-iteration values converge to the optimal value. See [puterman1994],
Chapter 6, specialized to finite states and actions with arbitrary greedy tie-breaking. -/
@[main_result, cite puterman1994 "Chapter 6, policy iteration" (relation := specializes),
  convergence (problem := discountedMDP) (algorithm := policyIteration) (mode := lastIterate)
    (rate := "geometric with factor discount")]
theorem policyIteration_last_iterate_convergence (π : StationaryPolicy S A) :
    Tendsto (fun n ↦ M.policyValue (M.policyIteration π n)) atTop (𝓝 M.optimalValue) := by
  apply tendsto_of_dist_succ_le_mul M.discount.coe_nonneg
    (show (M.discount : ℝ) < 1 from M.discount_lt_one)
  intro n
  simpa only [dist_eq_norm, policyIteration, iterate_succ_apply'] using
    M.policyIteration_one_step_error_le (M.policyIteration π n)

end OptimizationDynamics.FiniteMDP
