/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Occupancy
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Algebra.Order.Field.Power
import OptimizationDynamics.Meta.Provenance

/-!
# Time-dependent controlled marginal flows

One-time state-action laws obey a local balance equation, whether the control which generated
them is stationary or not. This module proves that every such finite discounted flow has the
same occupation vector and discounted cost as a stationary randomized policy. Flow feasibility
and summability are derived from the one-step balances and the probability initial law.

The input is a sequence of joint marginals satisfying those balances, not a supplied discounted
occupation or convergence certificate. Connecting arbitrary full-history policy trajectory laws
to these marginal balances is a separate probability-theoretic interface.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- Nonnegative state-action laws with the prescribed initial state law and one-step balance. -/
def IsMarginalFlow (μ : S → ℝ) (x : ℕ → (s : S) → A s → ℝ) : Prop :=
  (∀ n s a, 0 ≤ x n s a) ∧ (∀ s, ∑ a, x 0 s a = μ s) ∧
    ∀ n t, (∑ a, x (n + 1) t a) = ∑ s, ∑ a, x n s a * M.transition s a t

theorem IsMarginalFlow.mass_one {μ : S → ℝ} {x : ℕ → (s : S) → A s → ℝ}
    (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) (n : ℕ) :
    (∑ s, ∑ a, x n s a) = 1 := by
  induction n with
  | zero => simpa only [hx.2.1] using hμ.2
  | succ n ih =>
    calc
      (∑ t, ∑ a, x (n + 1) t a) = ∑ t, ∑ s, ∑ a, x n s a * M.transition s a t :=
        sum_congr rfl fun t _ ↦ hx.2.2 n t
      _ = ∑ s, ∑ a, x n s a := by
        rw [sum_comm]
        apply sum_congr rfl
        intro s _
        rw [sum_comm]
        simp only [← mul_sum, (M.transition_mem _ _).2, mul_one]
      _ = 1 := ih

theorem IsMarginalFlow.row_le_one {μ : S → ℝ} {x : ℕ → (s : S) → A s → ℝ}
    (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) (n : ℕ) (s : S) :
    (∑ a, x n s a) ≤ 1 := by
  have h : (∑ a, x n s a) ≤ ∑ t, ∑ a, x n t a := single_le_sum
    (f := fun t : S ↦ ∑ a : A t, x n t a)
    (fun t _ ↦ sum_nonneg fun a _ ↦ hx.1 n t a) (mem_univ s)
  exact h.trans_eq (hx.mass_one M hμ n)

theorem IsMarginalFlow.entry_le_one {μ : S → ℝ} {x : ℕ → (s : S) → A s → ℝ}
    (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) (n : ℕ) (s : S) (a : A s) :
    x n s a ≤ 1 :=
  (single_le_sum (fun b _ ↦ hx.1 n s b) (mem_univ a)).trans (hx.row_le_one M hμ n s)

theorem IsMarginalFlow.summable_discounted {μ : S → ℝ} {x : ℕ → (s : S) → A s → ℝ}
    (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) (s : S) (a : A s) :
    Summable (fun n ↦ (M.discount : ℝ) ^ n * x n s a) := by
  apply Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg M.discount.coe_nonneg _) (hx.1 n s a))
    (fun n ↦ mul_le_of_le_one_right (pow_nonneg M.discount.coe_nonneg _)
      (hx.entry_le_one M hμ n s a))
  exact summable_geometric_of_lt_one M.discount.coe_nonneg M.discount_lt_one

/-- Discounted state-action occupation formed from one-time joint laws. -/
noncomputable def marginalOccupancy (x : ℕ → (s : S) → A s → ℝ) (s : S) (a : A s) : ℝ :=
  ∑' n, (M.discount : ℝ) ^ n * x n s a

/-- Local state-flow conservation implies discounted occupation feasibility. -/
theorem IsMarginalFlow.occupancy_feasible {μ : S → ℝ} {x : ℕ → (s : S) → A s → ℝ}
    (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) :
    M.IsOccupancy μ (M.marginalOccupancy x) := by
  constructor
  · intro s a
    exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg M.discount.coe_nonneg _) (hx.1 n s a)
  · intro t
    have hsrow : Summable (fun n ↦ (M.discount : ℝ) ^ n * ∑ a, x n t a) := by
      apply Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (pow_nonneg M.discount.coe_nonneg _)
          (sum_nonneg fun a _ ↦ hx.1 n t a))
        (fun n ↦ mul_le_of_le_one_right (pow_nonneg M.discount.coe_nonneg _)
          (hx.row_le_one M hμ n t))
      exact summable_geometric_of_lt_one M.discount.coe_nonneg M.discount_lt_one
    calc
      (∑ a, M.marginalOccupancy x t a) =
          ∑' n, (M.discount : ℝ) ^ n * ∑ a, x n t a := by
        simp only [marginalOccupancy, mul_sum]
        exact (Summable.tsum_finsetSum (fun a _ ↦ hx.summable_discounted M hμ t a)).symm
      _ = μ t + ∑' n, (M.discount : ℝ) ^ (n + 1) * ∑ a, x (n + 1) t a := by
        rw [tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hsrow)]
        simp only [pow_zero, one_mul, hx.2.1]
      _ = μ t + M.discount * ∑' n, ∑ s, ∑ a,
          ((M.discount : ℝ) ^ n * x n s a) * M.transition s a t := by
        congr 1
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        rw [hx.2.2 n t, pow_succ]
        simp only [mul_sum]
        exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by ring
      _ = μ t + M.discount * ∑ s, ∑' n, ∑ a,
          ((M.discount : ℝ) ^ n * x n s a) * M.transition s a t := by
        congr 2
        exact Summable.tsum_finsetSum (fun s _ ↦
          (hasSum_sum (fun a _ ↦ ((hx.summable_discounted M hμ s a).mul_right _).hasSum)).summable)
      _ = μ t + M.discount * ∑ s, ∑ a, M.marginalOccupancy x s a * M.transition s a t := by
        congr 2
        apply sum_congr rfl
        intro s _
        rw [Summable.tsum_finsetSum (fun a _ ↦
          (hx.summable_discounted M hμ s a).mul_right (M.transition s a t))]
        simp only [tsum_mul_right, marginalOccupancy]

/-- Expected discounted running cost, expressed through its one-time joint laws. -/
noncomputable def marginalReturn (x : ℕ → (s : S) → A s → ℝ) : ℝ :=
  ∑' n, (M.discount : ℝ) ^ n * ∑ s, ∑ a, x n s a * M.cost s a

/-- Any finite observable has the same discounted marginal sum and occupation objective. -/
theorem IsMarginalFlow.weighted_sum_eq {μ : S → ℝ}
    {x : ℕ → (s : S) → A s → ℝ} (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S)
    (g : (s : S) → A s → ℝ) :
    (∑' n, (M.discount : ℝ) ^ n * ∑ s, ∑ a, x n s a * g s a) =
      ∑ s, ∑ a, M.marginalOccupancy x s a * g s a := by
  have hs (s : S) : Summable (fun n ↦ ∑ a,
      ((M.discount : ℝ) ^ n * x n s a) * g s a) :=
    (hasSum_sum (fun a _ ↦
      ((hx.summable_discounted M hμ s a).mul_right (g s a)).hasSum)).summable
  calc
    _ = ∑' n, ∑ s, ∑ a, ((M.discount : ℝ) ^ n * x n s a) * g s a := by
      simp only [mul_sum, mul_assoc]
    _ = ∑ s, ∑' n, ∑ a, ((M.discount : ℝ) ^ n * x n s a) * g s a :=
      Summable.tsum_finsetSum (fun s _ ↦ hs s)
    _ = _ := by
      apply sum_congr rfl
      intro s _
      rw [Summable.tsum_finsetSum (fun a _ ↦
        (hx.summable_discounted M hμ s a).mul_right (g s a))]
      simp only [tsum_mul_right, marginalOccupancy]

/-- Discounted return equals the linear objective of the discounted occupation. -/
theorem IsMarginalFlow.return_eq_occupancyCost {μ : S → ℝ}
    {x : ℕ → (s : S) → A s → ℝ} (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) :
    M.marginalReturn x = M.occupancyCost (M.marginalOccupancy x) :=
  hx.weighted_sum_eq M hμ M.cost

/-- The discounted sum of expected Bellman advantages telescopes to return minus potential. -/
theorem IsMarginalFlow.return_sub_expectation_eq {μ : S → ℝ}
    {x : ℕ → (s : S) → A s → ℝ} (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S)
    (v : S → ℝ) :
    M.marginalReturn x - FiniteProbability.expectation μ v =
      ∑' n, (M.discount : ℝ) ^ n * ∑ s, ∑ a, x n s a * (M.actionValue v s a - v s) := by
  rw [hx.return_eq_occupancyCost M hμ,
    ← (hx.occupancy_feasible M hμ).advantage_identity M v]
  exact (hx.weighted_sum_eq M hμ _).symm

/-- Nonpositive expected Bellman advantages at every time give an upper return bound. -/
theorem IsMarginalFlow.return_le_of_step_advantage_nonpos {μ : S → ℝ}
    {x : ℕ → (s : S) → A s → ℝ} (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S)
    (v : S → ℝ) (hv : ∀ n, (∑ s, ∑ a, x n s a * (M.actionValue v s a - v s)) ≤ 0) :
    M.marginalReturn x ≤ FiniteProbability.expectation μ v := by
  rw [← sub_nonpos, hx.return_sub_expectation_eq M hμ v]
  exact tsum_nonpos fun n ↦ mul_nonpos_of_nonneg_of_nonpos
    (pow_nonneg M.discount.coe_nonneg _) (hv n)

/-- Nonnegative expected Bellman advantages at every time give a lower return bound. -/
theorem IsMarginalFlow.le_return_of_step_advantage_nonneg {μ : S → ℝ}
    {x : ℕ → (s : S) → A s → ℝ} (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S)
    (v : S → ℝ) (hv : ∀ n, 0 ≤ ∑ s, ∑ a, x n s a * (M.actionValue v s a - v s)) :
    FiniteProbability.expectation μ v ≤ M.marginalReturn x := by
  rw [← sub_nonneg, hx.return_sub_expectation_eq M hμ v]
  exact tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg M.discount.coe_nonneg _) (hv n)

variable [∀ s, Nonempty (A s)]

/-- Every admissible finite discounted marginal flow has a stationary randomized realization
with the same occupation and total expected discounted cost. -/
@[main_result, folklore]
theorem stationary_realization_of_marginal_flow {μ : S → ℝ}
    {x : ℕ → (s : S) → A s → ℝ} (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) :
    ∃ π : StationaryPolicy S A,
      M.occupancy π μ = M.marginalOccupancy x ∧
      FiniteProbability.expectation μ (M.policyValue π) = M.marginalReturn x := by
  obtain ⟨π, hπ⟩ := (M.isOccupancy_iff_exists_policy hμ _).1 (hx.occupancy_feasible M hμ)
  refine ⟨π, hπ, ?_⟩
  rw [← M.occupancyCost_eq_policyValue π hμ, hπ, hx.return_eq_occupancyCost M hμ]

/-- The stationary Bellman optimum bounds every admissible time-dependent marginal flow. -/
theorem optimalValue_le_marginalReturn {μ : S → ℝ} {x : ℕ → (s : S) → A s → ℝ}
    (hx : M.IsMarginalFlow μ x) (hμ : μ ∈ simplex S) :
    FiniteProbability.expectation μ M.optimalValue ≤ M.marginalReturn x := by
  rw [hx.return_eq_occupancyCost M hμ]
  exact (hx.occupancy_feasible M hμ).optimalValue_le_cost M

end OptimizationDynamics.FiniteMDP

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- State laws under a time-dependent sequence of randomized Markov policies. -/
def scheduledStateDistribution (π : ℕ → StationaryPolicy S A) (μ : S → ℝ) : ℕ → S → ℝ
  | 0 => μ
  | n + 1 => M.nextDistribution (π n) (scheduledStateDistribution π μ n)

theorem scheduledStateDistribution_mem (π : ℕ → StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (n : ℕ) : M.scheduledStateDistribution π μ n ∈ simplex S := by
  induction n with
  | zero => exact hμ
  | succ n ih => exact M.nextDistribution_mem (π n) ih

/-- Joint state-action laws of a randomized Markov schedule. -/
def scheduledJointDistribution (π : ℕ → StationaryPolicy S A) (μ : S → ℝ)
    (n : ℕ) (s : S) (a : A s) : ℝ :=
  M.scheduledStateDistribution π μ n s * (π n s).1 a

/-- A constructed randomized Markov schedule satisfies all marginal balance conditions. -/
theorem isMarginalFlow_scheduledJointDistribution (π : ℕ → StationaryPolicy S A)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    M.IsMarginalFlow μ (M.scheduledJointDistribution π μ) := by
  refine ⟨fun n s a ↦ mul_nonneg ((M.scheduledStateDistribution_mem π hμ n).1 s)
    ((π n s).2.1 a), ?_, ?_⟩
  · intro s
    simp only [scheduledJointDistribution, scheduledStateDistribution,
      ← mul_sum, (π 0 s).2.2, mul_one]
  · intro n t
    simp only [scheduledJointDistribution, ← mul_sum, (π (n + 1) t).2.2, mul_one]
    change (∑ s, M.scheduledStateDistribution π μ n s * M.policyTransition (π n) s t) = _
    exact sum_congr rfl fun s _ ↦ by
      simp only [FiniteControlledProcess.policyTransition, FiniteProbability.mix,
        mul_sum, mul_assoc]

variable [∀ s, Nonempty (A s)]

/-- Every time-dependent randomized Markov schedule has a stationary randomized policy with
the same discounted cost for the specified initial law. -/
theorem exists_stationary_policy_of_markov_schedule (π : ℕ → StationaryPolicy S A)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ σ : StationaryPolicy S A, FiniteProbability.expectation μ (M.policyValue σ) =
      M.marginalReturn (M.scheduledJointDistribution π μ) := by
  obtain ⟨σ, _, hσ⟩ := M.stationary_realization_of_marginal_flow
    (M.isMarginalFlow_scheduledJointDistribution π hμ) hμ
  exact ⟨σ, hσ⟩

/-- The constructed stationary Bellman policy is optimal among all randomized Markov
schedules, not just stationary policies. Full-history policies need their marginal-law bridge. -/
theorem optimalValue_le_markov_schedule_return (π : ℕ → StationaryPolicy S A)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) : FiniteProbability.expectation μ M.optimalValue ≤
      M.marginalReturn (M.scheduledJointDistribution π μ) :=
  M.optimalValue_le_marginalReturn (M.isMarginalFlow_scheduledJointDistribution π hμ) hμ

end OptimizationDynamics.FiniteMDP
