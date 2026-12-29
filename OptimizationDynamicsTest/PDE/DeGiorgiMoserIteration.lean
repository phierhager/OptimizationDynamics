/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
import OptimizationDynamics.Meta.Provenance

/-! # Tests for De Giorgi–Nash–Moser `L^{p₀} → L^∞` local boundedness -/

open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration

-- Abstract Moser exponent sum checks for `χ = 3/2` (`χ/(χ-1) = 3`, `χ/(χ-1)² = 6`).
example (k : ℕ) :
    ∑ j ∈ Finset.range k, ((3 / 2 : ℝ)⁻¹) ^ j ≤ 3 ∧
      ∑ j ∈ Finset.range k, (j : ℝ) * ((3 / 2 : ℝ)⁻¹) ^ j ≤ 6 := by
  have h1 := moser_exp_sum_le (χ := 3 / 2) (by norm_num) k
  have h2 := moser_weighted_sum_le (χ := 3 / 2) (by norm_num) k
  have h3 : (3 / 2 : ℝ) / (3 / 2 - 1) = 3 := by norm_num
  have h4 : (3 / 2 : ℝ) / (3 / 2 - 1) ^ 2 = 6 := by norm_num
  rw [h3] at h1
  rw [h4] at h2
  exact ⟨h1, h2⟩

-- Discontinuous uniformly elliptic matrix `A(x) = (if x 0 < 0 then 1 else 4) • I_3` (`d = 3`).
example (x₀ : Fin 3 → ℝ) {R : ℝ} (hR : 0 < R)
    {u : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hsub : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct
        (((if x 0 < 0 then (1 : ℝ) else 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ gradVec u x)
        (gradVec φ x) ≤ 0) :
    let C₁ : ℝ := (((3 - 1 : ℝ) / (3 - 2)) ^ 2 / 3) * (2 * (1 + 4 * (4 / 1) ^ 2)) * 144
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
      ENNReal.ofReal (u x) ≤
        ENNReal.ofReal (C₁ ^ ((3 : ℝ) / (2 * 2)) * (4 : ℝ) ^ ((3 : ℝ) * (3 - 2) / (4 * 2)) *
            R ^ (-(3 : ℝ) / 2)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
  let A : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ :=
    fun x ↦ (if x 0 < 0 then (1 : ℝ) else 4) • 1
  have hmeas : ∀ i j : Fin 3, Measurable (fun x : Fin 3 → ℝ ↦ A x i j) := fun i j ↦ by
    dsimp [A]
    have hs : MeasurableSet {x : Fin 3 → ℝ | x 0 < 0} :=
      (isOpen_lt (continuous_apply 0) continuous_const).measurableSet
    exact (Measurable.ite hs measurable_const measurable_const).mul measurable_const
  have hell : ∀ x ξ, (1 : ℝ) * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ := fun x ξ ↦ by
    dsimp [A, euclNormSq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, smul_dotProduct, smul_eq_mul, one_mul]
    have hnn : 0 ≤ dotProduct ξ ξ := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    have hdot : dotProduct ξ ξ = ∑ i : Fin 3, ξ i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ (sq _).symm
    rw [hdot] at hnn ⊢
    split_ifs <;> linarith
  have hbd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ (4 : ℝ) ^ 2 * euclNormSq ξ := fun x ξ ↦ by
    dsimp [A, euclNormSq]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow,
      ← Finset.mul_sum]
    have hnn : 0 ≤ ∑ i : Fin 3, ξ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    split_ifs <;> nlinarith
  have h := moser_local_boundedness_ball (n := 0) (A := A) (lam := 1) (Lam := 4) (p₀ := 2)
    x₀ zero_lt_one (by norm_num) le_rfl hR hmeas hell hbd hu hu_nn hsub
  norm_num at h ⊢
  exact h

-- Concrete `d = 4` (`χ = 2`) exponent verification.
example :
    ((4 : ℝ) / ((4 : ℝ) - 2)) = 2 ∧
      ((4 : ℝ) / ((4 : ℝ) - 2)) / (((4 : ℝ) / ((4 : ℝ) - 2)) - 1) = 2 ∧
      ((4 : ℝ) / ((4 : ℝ) - 2)) / (((4 : ℝ) / ((4 : ℝ) - 2)) - 1) ^ 2 = 2 := by
  norm_num
