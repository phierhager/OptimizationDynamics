/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.YoungODE

/-!
Smoke tests for Young ODEs and Gubinelli controlled rough paths:
1. Scalar quadratic geometric rough path `𝕏_{s,t} = (X t - X s)² / 2` satisfies Chen's relation.
2. Exact geometric rough integral `∫_s^t X d𝐗 = (X t² - X s²) / 2` (for ANY `γ`-Hölder `X` with
   `γ > 1/3`, including rough paths where classical Young integration fails!).
3. Trivial linear Young ODE `Y_t = Y₀ + ∫_{t₀}^t 0 dX_s` returns `Y_t ≡ Y₀`.
-/

open OptimizationDynamics.Foundations.Analysis Set

/-- **Scalar geometric rough path:** `𝕏_{s,t} = (X t - X s)² / 2` satisfies Chen's relation
and yields the exact chain-rule rough integral `∫_s^t X d𝐗 = (X t² - X s²) / 2`. -/
example {X : ℝ → ℝ} {a b γ C_X : ℝ} (hγ : 1 / 3 < γ) (hCX : 0 ≤ C_X)
    (hX : ∀ s t, a ≤ s → s ≤ t → t ≤ b → |X t - X s| ≤ C_X * (t - s) ^ γ)
    {s t : ℝ} (has : a ≤ s) (hst : s ≤ t) (htb : t ≤ b) :
    let tens : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ)
    let 𝕏 : ℝ → ℝ → ℝ := fun u v ↦ (X v - X u) ^ 2 / 2
    let Y : ℝ → ℝ →L[ℝ] ℝ := fun u ↦ X u • ContinuousLinearMap.id ℝ ℝ
    let Y' : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ ContinuousLinearMap.id ℝ ℝ
    IsRoughPath tens X 𝕏 a b γ C_X (C_X ^ 2 / 2) ∧
    IsControlledPath tens X Y Y' a b γ 0 0 ∧
    sewingGerm (roughGerm Y Y' X 𝕏) s t = (X t ^ 2 - X s ^ 2) / 2 := by
  intro tens 𝕏 Y Y'
  have hRP : IsRoughPath tens X 𝕏 a b γ C_X (C_X ^ 2 / 2) := by
    refine ⟨hγ, hCX, by positivity, ?_, ?_, ?_⟩
    · intro p q r _ _ _ _
      simp only [𝕏, tens, ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.id_apply, _root_.smul_apply, smul_eq_mul]
      ring
    · intro p q h1 h2 h3
      simpa [Real.norm_eq_abs] using hX p q h1 h2 h3
    · intro p q h1 h2 h3
      simp only [𝕏, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      have hx := hX p q h1 h2 h3
      have hsq : (X q - X p) ^ 2 ≤ (C_X * (q - p) ^ γ) ^ 2 := by
        have h := sq_le_sq' (by linarith [abs_nonneg (X q - X p), hx]) hx
        simpa [sq_abs] using h
      have hpow : ((q - p) ^ γ) ^ 2 = (q - p) ^ (2 * γ) := by
        rw [← Real.rpow_natCast ((q - p) ^ γ) 2,
          ← Real.rpow_mul (sub_nonneg.mpr h2)]
        congr 1; ring
      have heq : (C_X * (q - p) ^ γ) ^ 2 = C_X ^ 2 * (q - p) ^ (2 * γ) := by
        rw [mul_pow, hpow]
      linarith
  have hCtrl : IsControlledPath tens X Y Y' a b γ 0 0 := by
    refine ⟨le_rfl, le_rfl, ?_, ?_⟩
    · intro p q _ _ _ v
      simp only [Y, Y', tens, _root_.sub_apply, _root_.smul_apply,
        ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      have : X q * v - X p * v - (X q - X p) * v = 0 := by ring
      rw [this, norm_zero]
      simp
    · intro p q _ _ _
      simp [Y']
  have hri := gubinelli_rough_integral_exists_unique hRP hCtrl
  have hval : ∀ n : ℕ,
      dyadicSum (roughGerm Y Y' X 𝕏) s t n = (X t ^ 2 - X s ^ 2) / 2 := by
    intro n
    unfold dyadicSum roughGerm
    have hstep : ∀ k : ℕ,
        Y (dyadicPt s t n k) (X (dyadicPt s t n (k + 1)) - X (dyadicPt s t n k)) +
          Y' (dyadicPt s t n k) (𝕏 (dyadicPt s t n k) (dyadicPt s t n (k + 1))) =
        X (dyadicPt s t n (k + 1)) ^ 2 / 2 - X (dyadicPt s t n k) ^ 2 / 2 := by
      intro k
      simp only [Y, Y', 𝕏, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    simp_rw [hstep]
    rw [Finset.sum_range_sub (fun k ↦ X (dyadicPt s t n k) ^ 2 / 2) (2 ^ n),
      dyadicPt_zero, dyadicPt_end]
    ring
  have ht := (tendsto_dyadicSum_sewingGerm hri.1 has hst htb).congr fun n ↦ hval n
  exact ⟨hRP, hCtrl, tendsto_nhds_unique ht tendsto_const_nhds⟩

/-- Instantiation of `young_ode_exists_unique` on the zero vector field `σ = 0`. -/
example (X : ℝ → ℝ) (t₀ t₁ γ C_X Y₀ : ℝ) (hγ : 1 / 2 < γ) (hCX : 0 ≤ C_X) (ht : t₀ ≤ t₁)
    (hX : ∀ s t, t₀ ≤ s → s ≤ t → t ≤ t₁ → ‖X t - X s‖ ≤ C_X * (t - s) ^ γ) :
    ∃! Y : ℝ → ℝ,
      InHolderBall t₀ t₁ γ (2 * 0 * C_X) Y₀ Y ∧
      (∀ t ∈ Icc t₀ t₁, Y t = youngPicard (fun _ ↦ 0) X t₀ Y₀ Y t) ∧
      (∀ t ∉ Icc t₀ t₁, Y t = Y₀) := by
  have hσ : HasYoungVectorFieldBound (fun _ : ℝ ↦ (0 : ℝ →L[ℝ] ℝ)) 0 0 0 :=
    ⟨le_rfl, le_rfl, le_rfl, fun _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ _ ↦ by simp⟩
  exact young_ode_exists_unique hσ hγ hCX ht hX (by norm_num)
