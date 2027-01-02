/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.MoserHarnack
import OptimizationDynamics.Meta.Provenance

/-! # Tests for full De Giorgi–Nash–Moser Harnack inequality and `C^{0,α}` decay -/

open MeasureTheory Set Matrix
open scoped ENNReal Matrix
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.MoserHarnack

-- Concrete Harnack oscillation shrink at `C_H = 3` (`(C_H - 1)/(C_H + 1) = 1/2`, `θ = 1/2`).
example {m_R M_R m_half M_half : ℝ}
    (h_lo : M_half - m_R ≤ 3 * (m_half - m_R))
    (h_hi : M_R - m_half ≤ 3 * (M_R - M_half)) :
    M_half - m_half ≤ (1 / 2 : ℝ) * (M_R - m_R) := by
  have h := harnack_oscillation_shrink (C_H := 3) (by norm_num) h_lo h_hi
  norm_num at h
  linarith

-- Concrete `d = 3` discontinuous elliptic matrix `A(x) = (if x 0 < 0 then 1 else 4) • I_3`:
-- instantiates `log_caccioppoli`, `caccioppoli_inv_power_weighted`, and `moser_inf_bound_ball`.
example (x₀ : Fin 3 → ℝ) {R p₀ : ℝ} (hR : 0 < R) (hp₀ : 0 < p₀)
    {u ζ : (Fin 3 → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hsuper : ∀ φ : (Fin 3 → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, dotProduct
        (((if x 0 < 0 then (1 : ℝ) else 4) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) *ᵥ gradVec u x)
        (gradVec φ x)) :
    (∫⁻ x : Fin 3 → ℝ,
        ENNReal.ofReal (ζ x ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)) ≤
      ENNReal.ofReal 64 * ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x))) ∧
    (∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ ζ y * u y ^ (-(1 / 2 : ℝ))) x))
      ≤ ENNReal.ofReal 34 *
        ∫⁻ x : Fin 3 → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (-(1 : ℝ)))) ∧
    (let C₁ : ℝ := (((3 - 1 : ℝ) / (3 - 2)) ^ 2 / 3) * (2 * (1 + (4 / 1) ^ 2)) * 144
     ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
      ENNReal.ofReal (u x)⁻¹ ≤
        ENNReal.ofReal (C₁ ^ ((3 : ℝ) / (2 * p₀)) * (4 : ℝ) ^ ((3 : ℝ) * (3 - 2) / (4 * p₀)) *
            R ^ (-(3 : ℝ) / p₀)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y)⁻¹ ^ p₀) ^ p₀⁻¹) := by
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
  refine ⟨?_, ?_, ?_⟩
  · have h := log_caccioppoli (A := A) (lam := 1) (Lam := 4)
      zero_lt_one (by norm_num) hmeas hell hbd hu hu_pos hζ hζ_cs hsuper
    norm_num at h ⊢; exact h
  · have h := caccioppoli_inv_power_weighted (A := A) (lam := 1) (Lam := 4) (β := 1 / 2)
      zero_lt_one (by norm_num) (by norm_num) hmeas hell hbd hu hu_pos hζ hζ_cs hsuper
    norm_num at h ⊢; exact h
  · have h := moser_inf_bound_ball (n := 0) (A := A) (lam := 1) (Lam := 4) (p₀ := p₀)
      x₀ zero_lt_one (by norm_num) hp₀ hR hmeas hell hbd hu hu_pos hsuper
    norm_num at h ⊢; exact h
