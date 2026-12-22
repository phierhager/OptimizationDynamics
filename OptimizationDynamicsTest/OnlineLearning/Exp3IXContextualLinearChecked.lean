/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.OnlineLearning.ContextualBandits
import OptimizationDynamics.Convergence.OnlineLearning.Exp3IX
import OptimizationDynamics.Convergence.OnlineLearning.LinearBandits

/-!
# Regression tests for `12.13` (EXP3-IX), `12.14` (Contextual Bandits), `12.15` (Linear Bandits)

Covers concrete non-vacuous witnesses for each topic and verifies `#print axioms` on all 12
`@[main_result]` declarations.
-/

open OptimizationDynamics OptimizationDynamics.OnlineLearning Finset Set

section Exp3IXWitness

/-- Concrete witness for Neu's Lemma 1 at `p = 1/2, γ = 1/2, ℓ = 1, β = 1`. -/
example : (1 / 2 : ℝ) * Real.exp (1 * 1 / (1 / 2 + 1 / 2)) + (1 - 1 / 2) ≤ Real.exp (1 * 1) :=
  exp3ix_lemma1_mgf (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)

/-- Concrete witness for the exact IX implicit-exploration bias identity on `Fin 2`. -/
example :
    (fun _ : Fin 2 ↦ (1 : ℝ)) 0 -
      ∑ i : Fin 2, (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) i *
        exp3IXEst (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 2) 0 i =
    (1 / 2 : ℝ) * ∑ i : Fin 2, exp3IXEst (fun _ ↦ 1 / 2) (fun _ ↦ 1) (1 / 2) 0 i :=
  exp3IX_realized_sub_expected_est (K := 2) (p := fun _ ↦ 1 / 2) (ℓ := fun _ ↦ 1) (γ := 1 / 2)
    (by norm_num) (fun _ ↦ by norm_num) 0

end Exp3IXWitness

section ContextualWitness

/-- Concrete EXP4 deterministic potential witness with `N = 2` policies and `K = 2` actions. -/
example :
    let ξ : ℕ → Fin 2 → Fin 2 → ℝ := fun _ π a ↦ if π = a then 1 else 0
    let ℓhat : ℕ → Fin 2 → ℝ := fun _ a ↦ if a = 0 then 1 / 2 else 1
    let rhat : ℕ → Fin 2 → ℝ := fun t π ↦ exp4PolicyEst (ξ t) (ℓhat t) π
    let p : ℕ → Fin 2 → ℝ := fun t a ↦ exp4ActionProb (exp3IXPolicy 1 rhat t) (ξ t) a
    (∑ t ∈ range 3, ∑ a : Fin 2, p t a * ℓhat t a) -
      (∑ t ∈ range 3, rhat t 0) ≤
      Real.log 2 / 1 + (1 / 2) * ∑ t ∈ range 3, ∑ a : Fin 2, p t a * (ℓhat t a) ^ 2 :=
  exp4_estimated_regret_le (by norm_num) (by norm_num)
    (fun _ π a ↦ by split_ifs <;> norm_num)
    (fun _ π ↦ by fin_cases π <;> simp)
    (fun _ a ↦ by split_ifs <;> norm_num)
    3 0

/-- Concrete regression-oracle reduction witness on `Fin 2`. -/
example :
    (∑ t ∈ range 4, ((fun _ a ↦ if a = (0 : Fin 2) then (0 : ℝ) else 1) t 0 -
      (fun _ a ↦ if a = (0 : Fin 2) then (0 : ℝ) else 1) t 1)) ≤
      2 * Real.sqrt ((4 : ℝ) / (1 / 2 : ℝ)) *
        Real.sqrt (∑ _t ∈ range 4, ∑ a : Fin 2, (1 / 2 : ℝ) *
          ((0 : ℝ) - (if a = (0 : Fin 2) then (0 : ℝ) else 1)) ^ 2) :=
  contextual_bandit_iw_reg_reduction (K := 2) (p_min := 1 / 2) 4 (by norm_num)
    (p := fun _ _ ↦ 1 / 2) (ℓ := fun _ a ↦ if a = 0 then 0 else 1) (fhat := fun _ _ ↦ 0)
    (aPol := fun _ ↦ 0) (πStar := fun _ ↦ 1)
    (fun _ _ ↦ le_rfl) (fun _ ↦ le_rfl)

end ContextualWitness

section LinearBanditWitness

/-- Concrete elliptical potential witness in `ℝ^2` with orthogonal unit basis actions. -/
example :
    let x : ℕ → Fin 2 → ℝ := fun t ↦ if t % 2 = 0 then ![1, 0] else ![0, 1]
    let V : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun t ↦ ridgeGram 1 (fun k (_ : Unit) ↦ x k) t ()
    ∑ t ∈ range 4, min 1 (x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) ≤
      2 * (2 : ℝ) * Real.log (1 + (4 : ℝ) * 1 ^ 2 / ((2 : ℝ) * 1)) := by
  refine elliptical_potential_lemma (d := 2) (by norm_num) (by norm_num) (by norm_num) _ ?_ 4
  intro t
  split_ifs <;> simp [Fin.sum_univ_two]

end LinearBanditWitness

#print axioms OptimizationDynamics.OnlineLearning.exp3ix_lemma1_mgf
#print axioms OptimizationDynamics.OnlineLearning.exp3ix_estimated_regret_le
#print axioms OptimizationDynamics.OnlineLearning.exp3ix_estimator_high_prob_le
#print axioms OptimizationDynamics.OnlineLearning.exp3ix_high_prob_regret_le
#print axioms OptimizationDynamics.OnlineLearning.exp4_estimated_regret_le
#print axioms OptimizationDynamics.OnlineLearning.exp4_expected_regret_le
#print axioms OptimizationDynamics.OnlineLearning.exp4_ix_high_prob_regret_le
#print axioms OptimizationDynamics.OnlineLearning.contextual_bandit_iw_reg_reduction
#print axioms OptimizationDynamics.OnlineLearning.elliptical_potential_lemma
#print axioms OptimizationDynamics.OnlineLearning.oful_confidence_ellipsoid_contains_true
#print axioms OptimizationDynamics.OnlineLearning.oful_regret_le_on_good_event
#print axioms OptimizationDynamics.OnlineLearning.oful_high_prob_regret_le
