/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.PolicyGradient
public import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.Meta.Provenance

/-!
# Policy-gradient domination under state coverage

The greedy policy-improvement direction attains the largest linearized decrease over the
product of policy simplexes. Its gradient gap equals the occupancy-weighted Bellman residual.
A positive lower bound on every discounted state occupancy controls the global optimal-value
error by this gradient gap. Consequently first-order stationary tabular policies are globally
optimal under that coverage hypothesis.

Coverage is explicit: a state which is never visited has no weight in the policy gradient.
The results are optimality certificates, not convergence theorems for a policy-gradient
algorithm. The discount and occupancy conventions agree with `PolicyGradient`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (M : FiniteMDP S A)

/-- The policy-gradient decrease in the constructed greedy improvement direction. -/
noncomputable def policyImprovementGap (π : StationaryPolicy S A) (μ : S → ℝ) : ℝ :=
  M.policyGradient π μ (fun s a ↦ (π s).1 a - (M.improvePolicy π s).1 a)

/-- The greedy gradient gap is the discounted occupancy-weighted Bellman residual. -/
theorem policyImprovementGap_eq (π : StationaryPolicy S A) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    M.policyImprovementGap π μ = ∑ s, M.stateOccupancy π μ s *
      (M.policyValue π s - M.bellmanOperator (M.policyValue π) s) := by
  rw [policyImprovementGap, M.policy_gradient_formula π hμ]
  apply sum_congr rfl
  intro s _
  congr 1
  change FiniteProbability.expectation ((π s).1 - (M.improvePolicy π s).1)
    (M.actionValue (M.policyValue π) s) = _
  have heq : FiniteProbability.expectation ((π s).1 - (M.improvePolicy π s).1)
      (M.actionValue (M.policyValue π) s) =
      M.policyOperator π (M.policyValue π) s -
        M.policyOperator (M.improvePolicy π) (M.policyValue π) s := by
    simp only [FiniteProbability.expectation, policyOperator, Pi.sub_apply, sub_mul,
      sum_sub_distrib]
  rw [heq, M.policyValue_fixed]
  change _ - M.policyOperator
    (FiniteControlledProcess.purePolicy (M.greedyPolicy (M.policyValue π)))
    (M.policyValue π) s = _
  rw [M.policyOperator_greedyPolicy]

/-- The greedy improvement direction has nonnegative linearized improvement. -/
theorem policyImprovementGap_nonneg (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) : 0 ≤ M.policyImprovementGap π μ := by
  rw [M.policyImprovementGap_eq π hμ]
  apply sum_nonneg
  intro s _
  apply mul_nonneg (M.stateOccupancy_nonneg π hμ s)
  exact sub_nonneg.mpr (by simpa only [M.policyValue_fixed] using
    M.bellmanOperator_le_policyOperator π (M.policyValue π) s)

/-- Positive occupancy coverage controls the Bellman residual by the policy-gradient gap. -/
theorem policy_bellman_residual_le_gradient_gap (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) {m : ℝ} (hm : 0 < m)
    (hcover : ∀ s, m ≤ M.stateOccupancy π μ s) :
    ‖M.policyValue π - M.bellmanOperator (M.policyValue π)‖ ≤ M.policyImprovementGap π μ / m := by
  have hr (s : S) : 0 ≤ M.policyValue π s - M.bellmanOperator (M.policyValue π) s :=
    sub_nonneg.mpr (by simpa only [M.policyValue_fixed] using
      M.bellmanOperator_le_policyOperator π (M.policyValue π) s)
  apply (pi_norm_le_iff_of_nonneg (div_nonneg (M.policyImprovementGap_nonneg π hμ) hm.le)).2
  intro s
  change |M.policyValue π s - M.bellmanOperator (M.policyValue π) s| ≤ _
  rw [abs_of_nonneg (hr s)]
  apply (le_div_iff₀ hm).2
  rw [M.policyImprovementGap_eq π hμ]
  calc
    (M.policyValue π s - M.bellmanOperator (M.policyValue π) s) * m ≤
      M.stateOccupancy π μ s * (M.policyValue π s - M.bellmanOperator (M.policyValue π) s) := by
        simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hcover s) (hr s)
    _ ≤ _ := single_le_sum (fun t _ ↦ mul_nonneg (M.stateOccupancy_nonneg π hμ t) (hr t))
      (mem_univ s)

/-- The greedy direction attains the largest feasible linearized policy improvement. -/
theorem policy_gradient_direction_le_gap (π σ : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    M.policyGradient π μ (fun s a ↦ (π s).1 a - (σ s).1 a) ≤ M.policyImprovementGap π μ := by
  rw [M.policy_gradient_formula π hμ, M.policyImprovementGap_eq π hμ]
  apply sum_le_sum
  intro s _
  apply mul_le_mul_of_nonneg_left _ (M.stateOccupancy_nonneg π hμ s)
  have heq : (∑ a, ((π s).1 a - (σ s).1 a) * M.actionValue (M.policyValue π) s a) =
      M.policyOperator π (M.policyValue π) s - M.policyOperator σ (M.policyValue π) s := by
    simp only [policyOperator, FiniteProbability.expectation, sub_mul, sum_sub_distrib]
  rw [heq, M.policyValue_fixed]
  exact sub_le_sub_left (M.bellmanOperator_le_policyOperator σ (M.policyValue π) s) _

/-- First-order stationarity on the policy simplex is equivalent to a zero greedy gradient gap. -/
theorem policy_gradient_stationary_iff_gap_eq_zero (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    (∀ σ : StationaryPolicy S A,
      0 ≤ M.policyGradient π μ (fun s a ↦ (σ s).1 a - (π s).1 a)) ↔
      M.policyImprovementGap π μ = 0 := by
  have hdir (σ : StationaryPolicy S A) :
      (fun s a ↦ (σ s).1 a - (π s).1 a) =
        -(fun s a ↦ (π s).1 a - (σ s).1 a) := by
    ext s a
    simp only [Pi.neg_apply]
    ring
  constructor
  · intro hstat
    have hs := hstat (M.improvePolicy π)
    rw [hdir, map_neg] at hs
    change 0 ≤ -M.policyImprovementGap π μ at hs
    exact le_antisymm (by linarith) (M.policyImprovementGap_nonneg π hμ)
  · intro hz σ
    have hs := M.policy_gradient_direction_le_gap π σ hμ
    rw [hz] at hs
    rw [hdir, map_neg]
    linarith

omit [∀ s, Nonempty (A s)] in
/-- The initial distribution is the first nonnegative term of discounted state occupancy. -/
theorem initial_le_stateOccupancy (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (s : S) : μ s ≤ M.stateOccupancy π μ s := by
  rw [M.stateOccupancy_flow π hμ]
  exact le_add_of_nonneg_right (mul_nonneg M.discount.coe_nonneg
    (sum_nonneg fun t _ ↦ mul_nonneg (M.stateOccupancy_nonneg π hμ t)
      ((M.policyTransition_mem π t).1 s)))

/-- Under a positive discounted-state-coverage bound, the policy-gradient gap controls the
global supremum-norm optimal-value error. -/
@[main_result, folklore]
theorem policy_gradient_domination (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) {m : ℝ} (hm : 0 < m)
    (hcover : ∀ s, m ≤ M.stateOccupancy π μ s) :
    ‖M.policyValue π - M.optimalValue‖ ≤
      M.policyImprovementGap π μ / ((1 - M.discount) * m) := by
  calc
    _ ≤ ‖M.policyValue π - M.bellmanOperator (M.policyValue π)‖ / (1 - M.discount) :=
      M.norm_sub_optimalValue_le_residual _
    _ ≤ (M.policyImprovementGap π μ / m) / (1 - M.discount) :=
      div_le_div_of_nonneg_right (M.policy_bellman_residual_le_gradient_gap π hμ hm hcover)
        (sub_nonneg.mpr (show (M.discount : ℝ) ≤ 1 from M.discount_lt_one.le))
    _ = _ := by rw [div_div, mul_comm m (1 - M.discount)]

/-- A first-order stationary tabular policy is globally optimal when every discounted state
occupancy is bounded below by a positive constant. -/
@[main_result, folklore]
theorem policy_gradient_stationary_is_optimal (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) {m : ℝ} (hm : 0 < m)
    (hcover : ∀ s, m ≤ M.stateOccupancy π μ s)
    (hstat : ∀ σ : StationaryPolicy S A,
      0 ≤ M.policyGradient π μ (fun s a ↦ (σ s).1 a - (π s).1 a)) : M.IsOptimalPolicy π := by
  have hz := (M.policy_gradient_stationary_iff_gap_eq_zero π hμ).1 hstat
  have hb := M.policy_gradient_domination π hμ hm hcover
  rw [hz, zero_div] at hb
  apply (M.isOptimalPolicy_iff_policyValue_eq π).2
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hb (norm_nonneg _)))

/-- A positive lower bound on initial state probabilities suffices for gradient domination. -/
theorem policy_gradient_domination_of_initial_coverage (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) {m : ℝ} (hm : 0 < m) (hcover : ∀ s, m ≤ μ s) :
    ‖M.policyValue π - M.optimalValue‖ ≤
      M.policyImprovementGap π μ / ((1 - M.discount) * m) :=
  M.policy_gradient_domination π hμ hm
    (fun s ↦ (hcover s).trans (M.initial_le_stateOccupancy π hμ s))

end OptimizationDynamics.FiniteMDP
