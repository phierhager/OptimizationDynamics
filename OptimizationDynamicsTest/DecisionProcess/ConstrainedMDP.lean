/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.ConstrainedMDP

/-!
# Tests for Altman (1999) Constrained MDPs

Concrete 1-state, 2-action discounted CMDP (`γ = 1/2`, total occupation mass `= 2`) where:
- Action `0` has cost `0` and constraint usage `2`.
- Action `1` has cost `2` and constraint usage `0`.
- Constraint budget is `b = 2`.
Proves:
1. Slater's condition holds (strictly feasible action `1` uses `0 < 2`).
2. **NO deterministic policy is optimal** (action `0` violates `4 ≤ 2`; action `1` has cost `4`,
   strictly worse than the randomized `50/50` policy with cost `2` and constraint `2`!).
3. Altman strong duality gives **exact zero duality gap**!
-/

@[expose] public section

namespace OptimizationDynamics.Test.DecisionProcess.Finite.Altman

open OptimizationDynamics
open OptimizationDynamics.DecisionProcess.Finite.Altman

/-- Concrete 1-state, 2-action discounted CMDP (`γ = 1/2`). -/
noncomputable def randCMDP : FiniteMDP (Fin 1) (fun _ ↦ Fin 2) where
  transition _ _ _ := 1
  transition_mem _ _ := ⟨fun _ ↦ by norm_num, by simp⟩
  cost _ a := if a = 0 then 0 else 2
  discount := 1 / 2
  discount_lt_one := by norm_num

/-- Constraint cost: action `0` uses `2`, action `1` uses `0`. -/
def randConstraint : Fin 1 → (s : Fin 1) → Fin 2 → ℝ :=
  fun _ _ a ↦ if a = 0 then 2 else 0

/-- Budget `b = 2` (total occupation mass is `(1 - 1/2)⁻¹ = 2`). -/
def randBudget : Fin 1 → ℝ := fun _ ↦ 2

/-- Initial distribution `μ = δ_0`. -/
def initDist : Fin 1 → ℝ := fun _ ↦ 1

/-- The strictly randomized `50/50` occupancy measure (`x(0, 0) = 1, x(0, 1) = 1`). -/
def halfOcc : (s : Fin 1) → Fin 2 → ℝ := fun _ _ ↦ 1

theorem halfOcc_feasible :
    IsConstrainedOccupancy randCMDP initDist randConstraint randBudget halfOcc := by
  refine ⟨⟨fun _ _ ↦ by norm_num [halfOcc], fun _ ↦ ?_⟩, fun _ ↦ ?_⟩
  · simp [randCMDP, initDist, halfOcc]; norm_num
  · simp [occPairing, randConstraint, randBudget, halfOcc]

theorem randCMDP_strong_duality_and_no_det_opt :
    (∃ (xStar : (s : Fin 1) → Fin 2 → ℝ) (lamStar : Fin 1 → ℝ),
      IsConstrainedOccupancy randCMDP initDist randConstraint randBudget xStar ∧
      (∀ k, 0 ≤ lamStar k) ∧
      cmdpLagrangian randCMDP randConstraint randBudget xStar lamStar =
        randCMDP.occupancyCost xStar) ∧
    (∀ a : Fin 2,
      let xDet : (s : Fin 1) → Fin 2 → ℝ := fun _ j ↦ if j = a then 2 else 0
      ¬ (IsConstrainedOccupancy randCMDP initDist randConstraint randBudget xDet ∧
          randCMDP.occupancyCost xDet ≤ randCMDP.occupancyCost halfOcc)) := by
  constructor
  · have hslater : ∃ xS, randCMDP.IsOccupancy initDist xS ∧
        ∀ k : Fin 1, occPairing xS (randConstraint k) < randBudget k := by
      refine ⟨fun _ j ↦ if j = 1 then 2 else 0,
        ⟨fun _ j ↦ by fin_cases j <;> norm_num, fun _ ↦ by simp [randCMDP, initDist]; norm_num⟩,
        fun _ ↦ by simp [occPairing, randConstraint, randBudget]⟩
    obtain ⟨xStar, lamStar, hxStar, hlam, _, _, _, _, hval⟩ :=
      altman_strong_duality randCMDP initDist randConstraint randBudget hslater
    exact ⟨xStar, lamStar, hxStar, hlam, hval⟩
  · intro a xDet hpair
    rcases hpair with ⟨hfeas, hle⟩
    fin_cases a
    · have hc := hfeas.2 0
      simp [occPairing, randConstraint, randBudget, xDet] at hc
    · simp [FiniteMDP.occupancyCost, randCMDP, halfOcc, xDet] at hle

end OptimizationDynamics.Test.DecisionProcess.Finite.Altman
