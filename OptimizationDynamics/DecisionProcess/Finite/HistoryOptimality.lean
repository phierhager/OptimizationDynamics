/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.MarginalFlow
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import OptimizationDynamics.DecisionProcess.Finite.Optimality
public import OptimizationDynamics.Probability.FiniteHistory
import OptimizationDynamics.Meta.Provenance

/-!
# Discounted optimality against full-history policies

The finite history laws include every previously sampled state and action. Their constructed
one-time marginals satisfy the balance equations, so the occupancy reconstruction theorem
produces a stationary randomized policy with exactly the same discounted occupation and cost.
Consequently the deterministic Bellman policy is optimal against all randomized full-history
policies, for every initial distribution. Infinite-path measures are not needed to define the
discounted expected cost: it is the summable series of finite-dimensional expectations.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- Expected discounted cost of the constructed full-history policy laws. -/
noncomputable def historyReturn (π : FullHistoryPolicy A) (μ : S → ℝ) : ℝ :=
  M.marginalReturn (M.historyJointLaw π μ)

/-- The constructed full-history policy laws meet the marginal-flow hypotheses. -/
theorem isMarginalFlow_historyJointLaw (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) : M.IsMarginalFlow μ (M.historyJointLaw π μ) :=
  ⟨M.historyJointLaw_nonneg π hμ, M.historyJointLaw_initial π μ,
    M.historyJointLaw_balance π μ⟩

/-- Ignoring the history recovers the stationary policy's discounted occupation. -/
theorem marginalOccupancy_stationary_history (σ : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    M.marginalOccupancy (M.historyJointLaw (fun _ _ ↦ σ) μ) = M.occupancy σ μ := by
  let x := M.historyJointLaw (fun _ _ ↦ σ) μ
  have hx : M.IsMarginalFlow μ x := M.isMarginalFlow_historyJointLaw _ hμ
  apply ((hx.occupancy_feasible M hμ).eq_occupancy M hμ σ ?_).symm
  intro s a
  have hrow (n : ℕ) : (∑ b, x n s b) * (σ s).1 a = x n s a := by
    rw [M.historyJointLaw_row]
    change (∑ h, M.historyStateLaw (fun _ _ ↦ σ) μ n h s) * (σ s).1 a =
      ∑ h, M.historyStateLaw (fun _ _ ↦ σ) μ n h s * (σ s).1 a
    rw [sum_mul]
  calc
    (∑ b, M.marginalOccupancy x s b) * (σ s).1 a =
        (∑' n, (M.discount : ℝ) ^ n * ∑ b, x n s b) * (σ s).1 a := by
      congr 1
      simp only [marginalOccupancy, mul_sum]
      exact (Summable.tsum_finsetSum (fun b _ ↦ hx.summable_discounted M hμ s b)).symm
    _ = M.marginalOccupancy x s a := by
      rw [← tsum_mul_right]
      apply tsum_congr
      intro n
      rw [mul_assoc, hrow]

/-- A stationary policy has the same value in the full-history and Bellman APIs. -/
theorem historyReturn_stationary (σ : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    M.historyReturn (fun _ _ ↦ σ) μ = FiniteProbability.expectation μ (M.policyValue σ) := by
  rw [historyReturn, (M.isMarginalFlow_historyJointLaw _ hμ).return_eq_occupancyCost M hμ,
    M.marginalOccupancy_stationary_history σ hμ, M.occupancyCost_eq_policyValue σ hμ]

variable [∀ s, Nonempty (A s)]

/-- A stationary randomized policy realizes the discounted occupation and expected cost of
any randomized full-history policy under the prescribed initial distribution [puterman1994]. -/
@[main_result, cite puterman1994 "Section 6.9" (relation := specializes)]
theorem stationary_realization_of_history_policy (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) : ∃ σ : StationaryPolicy S A,
      M.occupancy σ μ = M.marginalOccupancy (M.historyJointLaw π μ) ∧
      FiniteProbability.expectation μ (M.policyValue σ) = M.historyReturn π μ :=
  M.stationary_realization_of_marginal_flow (M.isMarginalFlow_historyJointLaw π hμ) hμ

/-- The constructed deterministic stationary Bellman policy is optimal against every
randomized policy observing the complete past state-action history [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := specializes)]
theorem optimalValue_le_historyReturn (π : FullHistoryPolicy A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    FiniteProbability.expectation μ M.optimalValue ≤ M.historyReturn π μ :=
  M.optimalValue_le_marginalReturn (M.isMarginalFlow_historyJointLaw π hμ) hμ

/-- The same deterministic stationary policy attains the full-history optimum for every
initial law, rather than only attaining a separate optimum for a specified initial state. -/
theorem exists_optimal_full_history_policy : ∃ π : FullHistoryPolicy A,
    ∀ μ ∈ simplex S, M.historyReturn π μ = FiniteProbability.expectation μ M.optimalValue ∧
      ∀ σ : FullHistoryPolicy A, M.historyReturn π μ ≤ M.historyReturn σ μ := by
  refine ⟨fun _ _ ↦ M.optimalPolicy, fun μ hμ ↦ ?_⟩
  have heq : M.historyReturn (fun _ _ ↦ M.optimalPolicy) μ =
      FiniteProbability.expectation μ M.optimalValue := by
    rw [M.historyReturn_stationary _ hμ, M.policyValue_optimalPolicy]
  exact ⟨heq, fun σ ↦ heq.symm ▸ M.optimalValue_le_historyReturn σ hμ⟩

end OptimizationDynamics.FiniteMDP
