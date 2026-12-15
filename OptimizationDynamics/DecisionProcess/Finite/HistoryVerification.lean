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

end OptimizationDynamics.FiniteMDP
