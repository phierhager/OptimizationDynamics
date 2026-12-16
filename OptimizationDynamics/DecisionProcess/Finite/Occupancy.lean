/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.DecisionProcess.Finite.Optimality
public import OptimizationDynamics.DecisionProcess.Finite.Basic
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Algebra.Order.Field.Power
import OptimizationDynamics.Meta.Provenance

/-!
# Discounted occupancy, performance differences, and linear programming

Occupancies are unnormalized: their total mass is `1 / (1 - discount)` for a probability
initial law. State occupancies are constructed as convergent discounted visitation series.
Multiplication by a stationary policy gives state-action occupancies satisfying the flow
constraints. Flow duality identifies their cost with the policy value and proves the finite
MDP linear program has an attained optimum, without assuming a supplied feasible occupancy.
-/

@[expose] public section

open Finset Function

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  (M : FiniteMDP S A)

/-- State law after `n` environment steps under a stationary policy. -/
def stateDistribution (π : StationaryPolicy S A) (μ : S → ℝ) (n : ℕ) : S → ℝ :=
  (M.toFiniteControlledProcess.nextDistribution π)^[n] μ

theorem stateDistribution_mem (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (n : ℕ) : M.stateDistribution π μ n ∈ simplex S := by
  induction n with
  | zero => exact hμ
  | succ n ih =>
    rw [stateDistribution, iterate_succ_apply']
    exact M.toFiniteControlledProcess.nextDistribution_mem π ih

theorem stateDistribution_succ (π : StationaryPolicy S A) (μ : S → ℝ) (n : ℕ) (t : S) :
    M.stateDistribution π μ (n + 1) t =
      ∑ s, M.stateDistribution π μ n s * M.toFiniteControlledProcess.policyTransition π s t := by
  rw [stateDistribution, iterate_succ_apply']
  rfl

theorem summable_discounted_visits (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (s : S) :
    Summable (fun n ↦ (M.discount : ℝ) ^ n * M.stateDistribution π μ n s) := by
  apply Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (pow_nonneg M.discount.coe_nonneg _) ((M.stateDistribution_mem π hμ n).1 s))
    (fun n ↦ mul_le_of_le_one_right (pow_nonneg M.discount.coe_nonneg _)
      (le_one_of_mem_simplex (M.stateDistribution_mem π hμ n) s))
  exact summable_geometric_of_lt_one M.discount.coe_nonneg
    (show (M.discount : ℝ) < 1 from M.discount_lt_one)

/-- Expected discounted number of visits to a state. -/
noncomputable def stateOccupancy (π : StationaryPolicy S A) (μ : S → ℝ) (s : S) : ℝ :=
  ∑' n, (M.discount : ℝ) ^ n * M.stateDistribution π μ n s

theorem stateOccupancy_nonneg (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (s : S) : 0 ≤ M.stateOccupancy π μ s :=
  tsum_nonneg fun n ↦ mul_nonneg (pow_nonneg M.discount.coe_nonneg _)
    ((M.stateDistribution_mem π hμ n).1 s)

/-- Discounted visitation satisfies the resolvent flow equation. -/
theorem stateOccupancy_flow (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) (t : S) :
    M.stateOccupancy π μ t = μ t + M.discount *
      ∑ s, M.stateOccupancy π μ s * M.toFiniteControlledProcess.policyTransition π s t := by
  let K := M.toFiniteControlledProcess.policyTransition π
  have hs := M.summable_discounted_visits π hμ t
  rw [stateOccupancy, tsum_eq_zero_add' ((summable_nat_add_iff 1).2 hs)]
  simp only [pow_zero, stateDistribution, iterate_zero_apply, one_mul]
  congr 1
  change (∑' n, (M.discount : ℝ) ^ (n + 1) * M.stateDistribution π μ (n + 1) t) = _
  calc
    (∑' n, (M.discount : ℝ) ^ (n + 1) * M.stateDistribution π μ (n + 1) t) =
        ∑' n, M.discount * ∑ s, ((M.discount : ℝ) ^ n * M.stateDistribution π μ n s) * K s t := by
      apply tsum_congr
      intro n
      rw [M.stateDistribution_succ, pow_succ]
      simp only [mul_sum]
      exact sum_congr rfl fun s _ ↦ by ring
    _ = M.discount * ∑' n, ∑ s,
        ((M.discount : ℝ) ^ n * M.stateDistribution π μ n s) * K s t := tsum_mul_left
    _ = M.discount * ∑ s, ∑' n,
        ((M.discount : ℝ) ^ n * M.stateDistribution π μ n s) * K s t := by
      congr 1
      exact Summable.tsum_finsetSum (fun s _ ↦ (M.summable_discounted_visits π hμ s).mul_right _)
    _ = _ := by simp only [tsum_mul_right, stateOccupancy, K]

/-- A nonnegative state-action vector satisfying discounted flow conservation. -/
def IsOccupancy (μ : S → ℝ) (x : (s : S) → A s → ℝ) : Prop :=
  (∀ s a, 0 ≤ x s a) ∧ ∀ t, (∑ a, x t a) = μ t + M.discount *
    ∑ s, ∑ a, x s a * M.transition s a t

/-- Discounted state-action visitation induced by a stationary randomized policy. -/
noncomputable def occupancy (π : StationaryPolicy S A) (μ : S → ℝ) (s : S) (a : A s) : ℝ :=
  M.stateOccupancy π μ s * (π s).1 a

theorem occupancy_feasible (π : StationaryPolicy S A) {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    M.IsOccupancy μ (M.occupancy π μ) := by
  constructor
  · intro s a
    exact mul_nonneg (M.stateOccupancy_nonneg π hμ s) ((π s).2.1 a)
  · intro t
    simp only [occupancy, ← mul_sum, (π t).2.2, mul_one]
    rw [M.stateOccupancy_flow π hμ t]
    congr 2
    exact sum_congr rfl fun s _ ↦ by
      simp only [FiniteControlledProcess.policyTransition, FiniteProbability.mix,
        mul_sum, mul_assoc]

/-- Cost of a state-action occupancy vector. -/
def occupancyCost (x : (s : S) → A s → ℝ) : ℝ := ∑ s, ∑ a, x s a * M.cost s a

/-- Flow conservation is dual to the discounted potential difference. -/
theorem IsOccupancy.potential_identity {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) (v : S → ℝ) :
    (∑ s, ∑ a, x s a * (v s - M.discount *
      FiniteProbability.expectation (M.transition s a) v)) =
      FiniteProbability.expectation μ v := by
  have hflow : (∑ s, ∑ a, x s a * v s) =
      FiniteProbability.expectation μ v +
        ∑ t, (M.discount * ∑ s, ∑ a, x s a * M.transition s a t) * v t := by
    simp only [← sum_mul, hx.2, add_mul, sum_add_distrib, FiniteProbability.expectation]
  have hswap : (∑ s, ∑ a, x s a * (M.discount *
      FiniteProbability.expectation (M.transition s a) v)) =
        ∑ t, (M.discount * ∑ s, ∑ a, x s a * M.transition s a t) * v t := by
    simp only [FiniteProbability.expectation, mul_sum, sum_mul]
    rw [sum_congr rfl (fun s _ ↦ sum_comm), sum_comm]
    exact sum_congr rfl fun t _ ↦ sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by ring
  simp only [mul_sub, sum_sub_distrib]
  linarith only [hflow, hswap]

/-- The occupancy advantage identity underlies both LP duality and policy improvement. -/
theorem IsOccupancy.advantage_identity {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) (v : S → ℝ) :
    (∑ s, ∑ a, x s a * (M.actionValue v s a - v s)) =
      M.occupancyCost x - FiniteProbability.expectation μ v := by
  have h := hx.potential_identity M v
  have heq : (∑ s, ∑ a, x s a * (M.actionValue v s a - v s)) =
      M.occupancyCost x - ∑ s, ∑ a, x s a *
        (v s - M.discount * FiniteProbability.expectation (M.transition s a) v) := by
    simp only [occupancyCost, ← sum_sub_distrib, actionValue]
    exact sum_congr rfl fun s _ ↦ sum_congr rfl fun a _ ↦ by ring
  rw [heq, h]

/-- Unnormalized discounted occupancies have the initial mass divided by `1-discount`. -/
theorem IsOccupancy.total_mass {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) :
    (∑ s, ∑ a, x s a) = (∑ s, μ s) / (1 - M.discount) := by
  have h := hx.potential_identity M (fun _ ↦ 1)
  simp only [FiniteProbability.expectation_const (M.transition_mem _ _),
    mul_one, ← sum_mul] at h
  rw [FiniteProbability.expectation] at h
  simp only [mul_one] at h
  apply (eq_div_iff (ne_of_gt (sub_pos.mpr
    (show (M.discount : ℝ) < 1 from M.discount_lt_one)))).2
  exact h

/-- Discounted occupancy cost agrees with the constructed Bellman policy value. -/
theorem occupancyCost_eq_policyValue (π : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    M.occupancyCost (M.occupancy π μ) = FiniteProbability.expectation μ (M.policyValue π) := by
  have h := (M.occupancy_feasible π hμ).advantage_identity M (M.policyValue π)
  have hz : (∑ s, ∑ a, M.occupancy π μ s a *
      (M.actionValue (M.policyValue π) s a - M.policyValue π s)) = 0 := by
    apply sum_eq_zero
    intro s _
    simp only [occupancy, mul_assoc, ← mul_sum]
    change M.stateOccupancy π μ s * FiniteProbability.expectation (π s).1
      (M.actionValue (M.policyValue π) s - fun _ ↦ M.policyValue π s) = 0
    rw [FiniteProbability.expectation_sub, FiniteProbability.expectation_const (π s).2]
    change M.stateOccupancy π μ s * (M.policyOperator π (M.policyValue π) s - M.policyValue π s) = 0
    rw [M.policyValue_fixed, sub_self, mul_zero]
  linarith only [h, hz]

/-- Performance difference for two stationary randomized policies, with unnormalized
discounted visitation. Costs and advantages use the minimization sign convention. -/
@[main_result, folklore]
theorem performance_difference (π σ : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) :
    FiniteProbability.expectation μ (M.policyValue σ) -
        FiniteProbability.expectation μ (M.policyValue π) =
      ∑ s, ∑ a, M.occupancy σ μ s a *
        (M.actionValue (M.policyValue π) s a - M.policyValue π s) := by
  rw [(M.occupancy_feasible σ hμ).advantage_identity M, M.occupancyCost_eq_policyValue σ hμ]

variable [∀ s, Nonempty (A s)]

/-- Every feasible occupancy has cost at least the initial expectation of the Bellman value. -/
theorem IsOccupancy.optimalValue_le_cost {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) :
    FiniteProbability.expectation μ M.optimalValue ≤ M.occupancyCost x := by
  have hnonneg : 0 ≤ ∑ s, ∑ a, x s a * (M.actionValue M.optimalValue s a - M.optimalValue s) := by
    apply sum_nonneg
    intro s _
    apply sum_nonneg
    intro a _
    apply mul_nonneg (hx.1 s a)
    have h := M.bellmanOperator_le_actionValue M.optimalValue s a
    rw [M.optimalValue_fixed] at h
    exact sub_nonneg.mpr h
  rw [hx.advantage_identity M] at hnonneg
  linarith only [hnonneg]

/-- The state-action occupancy linear program attains the optimal discounted cost.
This is the finite discounted occupancy formulation of [puterman1994], Chapter 6. -/
@[main_result, cite puterman1994 "Chapter 6, linear programming formulation"
  (relation := specializes)]
theorem occupancy_linear_program {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ x, M.IsOccupancy μ x ∧
      M.occupancyCost x = FiniteProbability.expectation μ M.optimalValue ∧
      ∀ y, M.IsOccupancy μ y → M.occupancyCost x ≤ M.occupancyCost y := by
  refine ⟨M.occupancy M.optimalPolicy μ, M.occupancy_feasible _ hμ, ?_, ?_⟩
  · rw [M.occupancyCost_eq_policyValue _ hμ, M.policyValue_optimalPolicy]
  · intro y hy
    rw [M.occupancyCost_eq_policyValue _ hμ, M.policyValue_optimalPolicy]
    exact hy.optimalValue_le_cost M

end OptimizationDynamics.FiniteMDP
