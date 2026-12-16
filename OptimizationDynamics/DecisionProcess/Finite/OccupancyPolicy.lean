/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.Occupancy
import OptimizationDynamics.Probability.FiniteMarkovKernel
import OptimizationDynamics.Meta.Provenance

/-!
# Reconstructing stationary policies from discounted occupancies

Every nonnegative finite state-action vector satisfying discounted flow conservation is the
discounted occupancy of a stationary randomized policy. Normalize each positive state row;
at a zero row, choose a uniform policy. Nonnegativity proves that all entries of a zero row
vanish, so the arbitrary action choice there has no effect on the reconstructed occupancy.
Uniqueness of discounted state flow supplies the reverse identity, not an assumed certificate.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteMDP

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)] (M : FiniteMDP S A)

/-- Normalize a feasible occupancy, using the uniform policy at states with zero occupancy. -/
noncomputable def policyOfOccupancy {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) : StationaryPolicy S A := by
  classical
  intro s
  by_cases hz : (∑ a, x s a) = 0
  · exact ⟨simplexBarycenter (A s), simplexBarycenter_mem_simplex⟩
  · refine ⟨fun a ↦ x s a / ∑ b, x s b, ?_⟩
    constructor
    · intro a
      exact div_nonneg (hx.1 s a) (sum_nonneg fun b _ ↦ hx.1 s b)
    · simp only [div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hz

/-- Multiplying the reconstructed conditional policy by its row mass recovers every entry. -/
theorem policyOfOccupancy_mul_row {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) (s : S) (a : A s) :
    (∑ b, x s b) * (M.policyOfOccupancy hx s).1 a = x s a := by
  classical
  by_cases hz : (∑ b, x s b) = 0
  · have ha : x s a ≤ ∑ b, x s b :=
      single_le_sum (fun b _ ↦ hx.1 s b) (mem_univ a)
    have hzero : x s a = 0 := le_antisymm (hz ▸ ha) (hx.1 s a)
    rw [hz, zero_mul, hzero]
  · simp only [policyOfOccupancy, dite_eq_right hz]
    field_simp

omit [∀ s, Nonempty (A s)] in
/-- The row masses of a feasible occupancy solve the policy's discounted state-flow equation. -/
theorem IsOccupancy.row_flow {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) (π : StationaryPolicy S A)
    (hπ : ∀ s a, (∑ b, x s b) * (π s).1 a = x s a) :
    (fun s ↦ ∑ a, x s a) = fun t ↦ μ t + M.discount *
      FiniteProbability.mix (fun s ↦ ∑ a, x s a) (M.policyTransition π) t := by
  funext t
  rw [hx.2 t]
  congr 2
  apply sum_congr rfl
  intro s _
  simp only [FiniteProbability.mix, FiniteControlledProcess.policyTransition, mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← mul_assoc, hπ s a]

omit [∀ s, Nonempty (A s)] in
/-- Any conditional policy that factors a feasible occupancy realizes that occupancy. -/
theorem IsOccupancy.eq_occupancy {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) (hμ : μ ∈ simplex S) (π : StationaryPolicy S A)
    (hπ : ∀ s a, (∑ b, x s b) * (π s).1 a = x s a) : M.occupancy π μ = x := by
  have hd : (fun s ↦ ∑ a, x s a) = M.stateOccupancy π μ :=
    FiniteProbability.eq_of_discounted_flow (M.policyTransition_mem π) M.discount_lt_one
      (hx.row_flow M π hπ) (funext fun t ↦ M.stateOccupancy_flow π hμ t)
  funext s a
  rw [occupancy, ← congrFun hd s, hπ s a]

/-- Reconstruct a stationary policy from any feasible finite discounted occupancy.
See [puterman1994], Chapter 6, for the finite occupation-measure formulation. -/
@[main_result, cite puterman1994 "Chapter 6, stationary policies from occupation measures"
  (relation := specializes)]
theorem occupancy_policyOfOccupancy {μ : S → ℝ} {x : (s : S) → A s → ℝ}
    (hμ : μ ∈ simplex S) (hx : M.IsOccupancy μ x) :
    M.occupancy (M.policyOfOccupancy hx) μ = x :=
  hx.eq_occupancy M hμ _ (M.policyOfOccupancy_mul_row hx)

/-- Discounted flow feasibility is equivalent to realization by a stationary randomized policy. -/
theorem isOccupancy_iff_exists_policy {μ : S → ℝ} (hμ : μ ∈ simplex S)
    (x : (s : S) → A s → ℝ) :
    M.IsOccupancy μ x ↔ ∃ π : StationaryPolicy S A, M.occupancy π μ = x := by
  constructor
  · intro hx
    exact ⟨M.policyOfOccupancy hx, M.occupancy_policyOfOccupancy hμ hx⟩
  · rintro ⟨π, rfl⟩
    exact M.occupancy_feasible π hμ

/-- Bellman inequalities are the dual feasibility constraints in cost convention. -/
def IsBellmanSubsolution (v : S → ℝ) : Prop := ∀ s a, v s ≤ M.actionValue v s a

omit [∀ s, Nonempty (A s)] in
/-- Weak LP duality follows directly from nonnegative occupancy and flow conservation. -/
theorem IsOccupancy.weak_duality {μ v : S → ℝ} {x : (s : S) → A s → ℝ}
    (hx : M.IsOccupancy μ x) (hv : M.IsBellmanSubsolution v) :
    FiniteProbability.expectation μ v ≤ M.occupancyCost x := by
  have hnonneg : 0 ≤ ∑ s, ∑ a, x s a * (M.actionValue v s a - v s) :=
    sum_nonneg fun s _ ↦ sum_nonneg fun a _ ↦ mul_nonneg (hx.1 s a) (sub_nonneg.mpr (hv s a))
  rw [hx.advantage_identity M] at hnonneg
  linarith only [hnonneg]

theorem optimalValue_isBellmanSubsolution : M.IsBellmanSubsolution M.optimalValue := by
  intro s a
  simpa only [M.optimalValue_fixed] using M.bellmanOperator_le_actionValue M.optimalValue s a

/-- Both discounted finite occupancy LPs attain the same value: minimize occupancy cost,
or maximize the initial expectation over Bellman subsolutions. See [puterman1994], Chapter 6. -/
@[main_result, cite puterman1994 "Chapter 6, discounted linear programming duality"
  (relation := specializes)]
theorem occupancy_primal_dual {μ : S → ℝ} (hμ : μ ∈ simplex S) :
    ∃ (x : (s : S) → A s → ℝ) (v : S → ℝ),
      M.IsOccupancy μ x ∧ M.IsBellmanSubsolution v ∧
      M.occupancyCost x = FiniteProbability.expectation μ v ∧
      (∀ y, M.IsOccupancy μ y → M.occupancyCost x ≤ M.occupancyCost y) ∧
      ∀ w, M.IsBellmanSubsolution w →
        FiniteProbability.expectation μ w ≤ FiniteProbability.expectation μ v := by
  obtain ⟨x, hx, hc, hopt⟩ := M.occupancy_linear_program hμ
  refine ⟨x, M.optimalValue, hx, M.optimalValue_isBellmanSubsolution, hc, hopt, ?_⟩
  intro w hw
  rw [← hc]
  exact hx.weak_duality M hw

end OptimizationDynamics.FiniteMDP
