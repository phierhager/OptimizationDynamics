/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality

/-!
# Bellman verification for full-history policies

Conditional Bellman inequalities for every sampled history imply upper or lower bounds on
the policy's expected discounted return. The proof uses the constructed history probabilities,
their local marginal balances, and the discounted potential identity. It applies to arbitrary
potentials, so it can also verify minimax guarantees in stochastic games.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- The joint marginal's expected advantage equals the average of conditional advantages
over the actual finite history laws. -/
theorem history_step_advantage_eq (π : FullHistoryPolicy A) (μ : S → ℝ) (n : ℕ) (v : S → ℝ) :
    (∑ s, ∑ a, M.historyJointLaw π μ n s a * (M.actionValue v s a - v s)) =
      ∑ s, ∑ h, M.historyStateLaw π μ n h s * (M.policyOperator (π n h) v s - v s) := by
  simp only [FiniteControlledProcess.historyJointLaw, sum_mul, mul_assoc]
  apply sum_congr rfl
  intro s _
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  rw [← mul_sum]
  change M.historyStateLaw π μ n h s *
    FiniteProbability.expectation (π n h s).1 (M.actionValue v s - fun _ ↦ v s) = _
  rw [FiniteProbability.expectation_sub, FiniteProbability.expectation_const (π n h s).2]
  rfl

/-- Bellman supersolution inequalities for each history bound the expected discounted cost
from above, without restricting how the policy uses previous sampled states and actions. -/
theorem historyReturn_le_of_policyOperator_le (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (v : S → ℝ)
    (hv : ∀ n h, M.policyOperator (π n h) v ≤ v) :
    M.historyReturn π μ ≤ FiniteProbability.expectation μ v := by
  apply (M.isMarginalFlow_historyJointLaw π hμ).return_le_of_step_advantage_nonpos M hμ v
  intro n
  rw [M.history_step_advantage_eq]
  exact sum_nonpos fun s _ ↦ sum_nonpos fun h _ ↦ mul_nonpos_of_nonneg_of_nonpos
    (M.historyStateLaw_nonneg π hμ n h s) (sub_nonpos.mpr (hv n h s))

/-- Bellman subsolution inequalities for every history bound the expected cost from below. -/
theorem le_historyReturn_of_le_policyOperator (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (v : S → ℝ)
    (hv : ∀ n h, v ≤ M.policyOperator (π n h) v) :
    FiniteProbability.expectation μ v ≤ M.historyReturn π μ := by
  apply (M.isMarginalFlow_historyJointLaw π hμ).le_return_of_step_advantage_nonneg M hμ v
  intro n
  rw [M.history_step_advantage_eq]
  exact sum_nonneg fun s _ ↦ sum_nonneg fun h _ ↦ mul_nonneg
    (M.historyStateLaw_nonneg π hμ n h s) (sub_nonneg.mpr (hv n h s))

/-- A uniform conditional Bellman error accumulates to at most `c / (1-discount)` in
expected discounted cost, for any full-history policy and probability initial law. -/
theorem historyReturn_le_of_policyOperator_le_add (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (v : S → ℝ) (c : ℝ)
    (hv : ∀ n h s, M.policyOperator (π n h) v s ≤ v s + c) :
    M.historyReturn π μ ≤ FiniteProbability.expectation μ v + c / (1 - M.discount) := by
  have hγ : (1 - (M.discount : ℝ)) ≠ 0 := ne_of_gt (sub_pos.mpr M.discount_lt_one)
  have heq : c + M.discount * (c / (1 - M.discount)) = c / (1 - M.discount) := by
    field_simp [hγ]
    ring
  calc
    M.historyReturn π μ ≤
        FiniteProbability.expectation μ (fun s ↦ v s + c / (1 - M.discount)) := by
      apply M.historyReturn_le_of_policyOperator_le π hμ
      intro n h s
      rw [M.policyOperator_add_const]
      linarith [hv n h s]
    _ = _ := by
      change FiniteProbability.expectation μ (v + fun _ ↦ c / (1 - M.discount)) = _
      rw [FiniteProbability.expectation_add, FiniteProbability.expectation_const hμ]

/-- A lower conditional Bellman bound with uniform slack gives the corresponding lower
discounted-return bound against arbitrary full-history policies. -/
theorem le_historyReturn_of_sub_le_policyOperator (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (v : S → ℝ) (c : ℝ)
    (hv : ∀ n h s, v s - c ≤ M.policyOperator (π n h) v s) :
    FiniteProbability.expectation μ v - c / (1 - M.discount) ≤ M.historyReturn π μ := by
  have hγ : (1 - (M.discount : ℝ)) ≠ 0 := ne_of_gt (sub_pos.mpr M.discount_lt_one)
  have heq : -c + M.discount * (-(c / (1 - M.discount))) = -(c / (1 - M.discount)) := by
    field_simp [hγ]
    ring
  have hbound := M.le_historyReturn_of_le_policyOperator π hμ
    (fun s ↦ v s + -(c / (1 - M.discount))) (fun n h s ↦ by
      rw [M.policyOperator_add_const]
      linarith [hv n h s])
  have hex : FiniteProbability.expectation μ (fun s ↦ v s + -(c / (1 - M.discount))) =
      FiniteProbability.expectation μ v - c / (1 - M.discount) := by
    change FiniteProbability.expectation μ (v + fun _ ↦ -(c / (1 - M.discount))) = _
    rw [FiniteProbability.expectation_add, FiniteProbability.expectation_const hμ]
    rfl
  rwa [hex] at hbound

end OptimizationDynamics.FiniteMDP
