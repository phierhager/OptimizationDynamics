/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.EquilibriumSensitivity

/-!
# Regression tests for equilibrium sensitivity (`10.26`)
-/

open Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.EquilibriumSensitivity

/-- Parameterized family of 1D variational inequalities `F p x = (2 * x - p) * (·)` on `[0, 10]`,
giving unique solution `g p = p / 2` with `1 / 2`-Lipschitz dependence on `p`. -/
noncomputable def toyParamField (p : ℝ) (x : ℝ) : StrongDual ℝ ℝ :=
  (2 * x - p) • ContinuousLinearMap.id ℝ ℝ

private lemma toyParamField_strongMon (p : ℝ) :
    IsStronglyMonotoneOn (2 : ℝ) (toyParamField p) (Icc 0 10) := by
  intro x _ y _
  simp only [toyParamField, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  nlinarith

private lemma toyParamField_hemi (p : ℝ) :
    IsHemicontinuousOn (toyParamField p) (Icc 0 10) := by
  intro x _ y _
  change ContinuousWithinAt (fun t : ℝ ↦ (2 * (x + t * (y - x)) - p) * (y - x)) (Ioc 0 1) 0
  fun_prop

example :
    ∃ g : ℝ → ℝ,
      (∀ p, IsVISolution (toyParamField p) (Icc 0 10) (g p)) ∧
      LipschitzWith (Real.toNNReal (1 / 2)) g := by
  refine exists_lipschitzWith_parametric_solutionMap toyParamField (convex_Icc 0 10) isClosed_Icc
    ⟨0, left_mem_Icc.mpr (by norm_num)⟩ (by norm_num) zero_le_one
    toyParamField_strongMon toyParamField_hemi fun p q x _ ↦ ?_
  have hdiff : toyParamField p x - toyParamField q x = (q - p) • ContinuousLinearMap.id ℝ ℝ := by
    ext
    simp only [toyParamField, sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    ring
  rw [hdiff, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs,
    abs_sub_comm, Real.dist_eq, one_mul]

/-- Perturbing Matching Pennies payoffs by at most `ε = 1 / 10` preserves equilibrium up to
`2 / 10` approximate Nash slack. -/
def matchingPennies (δ : Bool → (Bool → Bool) → ℝ) (i : Bool) (a : Bool → Bool) : ℝ :=
  (if i == (a false == a true) then 1 else -1) + δ i a

example (δ : Bool → (Bool → Bool) → ℝ) (hδ : ∀ i a, |δ i a| ≤ 1 / 10)
    (x : Bool → Bool → ℝ)
    (hx : (Game.mixedExtension (matchingPennies fun _ _ ↦ 0)).IsNashEquilibrium x) :
    (Game.mixedExtension (matchingPennies δ)).IsApproxNashEquilibrium (0 + 2 * (1 / 10)) x := by
  have hbound : ∀ i a,
      |matchingPennies (fun _ _ ↦ 0) i a - matchingPennies δ i a| ≤ 1 / 10 := fun i a ↦ by
    simpa [matchingPennies] using hδ i a
  exact (mixedExtension_approxNash_of_lossPerturbation _ _ hbound).2 x
    (Game.IsNashEquilibrium.isApproxNashEquilibrium hx le_rfl)

end OptimizationDynamicsTest.EquilibriumSensitivity
