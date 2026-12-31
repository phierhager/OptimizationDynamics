/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! # Tests for Calderón–Zygmund `L^p` Riesz transforms and elliptic Hessian estimates

Verifies exact Riesz kernel constants in dimensions `d = 1, 2, 3` (`π⁻¹`, `(2π)⁻¹`, `π⁻²`),
non-trivial `L²` Miranda–Talenti and Riesz sum identities on `ℝ²`, strong `L^p` Hessian bounds
across all three regimes (`p = 3/2`, `p = 2`, `p = 4`), and the `p = ∞` sharpness witness on `ℝ²`.
-/

noncomputable section

open MeasureTheory Real
open scoped ENNReal BigOperators FourierTransform SchwartzMap
open OptimizationDynamics.PDE.Elliptic.CalderonZygmundLp

namespace OptimizationDynamicsTest.PDE.Elliptic.CalderonZygmundLp

/-- Exact 1D Hilbert transform normalization constant `c₁ = Γ(1) / π = 1 / π`. -/
theorem rieszKernelConst_one : rieszKernelConst 1 = Real.pi⁻¹ := by
  unfold rieszKernelConst
  norm_num [Real.Gamma_one, Real.rpow_one]

/-- Exact 2D Riesz kernel constant `c₂ = Γ(3/2) / π^{3/2} = 1 / (2π)`. -/
theorem rieszKernelConst_two : rieszKernelConst 2 = (2 * Real.pi)⁻¹ := by
  unfold rieszKernelConst
  have h1 : (((2 : ℕ) : ℝ) + 1) / 2 = 1 / 2 + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq,
    Real.rpow_add Real.pi_pos, ← Real.sqrt_eq_rpow, Real.rpow_one]
  field_simp [Real.pi_ne_zero, (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Exact 3D Riesz kernel constant `c₃ = Γ(2) / π² = 1 / π²`. -/
theorem rieszKernelConst_three : rieszKernelConst 3 = (Real.pi ^ 2)⁻¹ := by
  unfold rieszKernelConst
  have h1 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  rw [h1, show (2 : ℝ) = ((1 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial,
    show ((1 : ℕ) : ℝ) + 1 = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp

/-- Exact 2D Beurling–Stein `L²` Riesz transform identity on `𝓢(ℝ², ℂ)`. -/
theorem rieszTransform_l2_sum_2d (f : 𝓢(EuclideanSpace ℝ (Fin 2), ℂ)) :
    (∫ x, ‖rieszTransform 0 f x‖ ^ 2) + (∫ x, ‖rieszTransform 1 f x‖ ^ 2) = ∫ x, ‖f x‖ ^ 2 := by
  simpa [Fin.sum_univ_two] using rieszTransform_l2_sum_eq (d := 2) (by norm_num) f

/-- Exact 2D real Miranda–Talenti identity on `𝓢(ℝ², ℝ)`. -/
theorem miranda_talenti_2d_real (u : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) :
    ((∫ x, (schwartzPartialReal 0 (schwartzPartialReal 0 u) x) ^ 2) +
     (∫ x, (schwartzPartialReal 0 (schwartzPartialReal 1 u) x) ^ 2)) +
    ((∫ x, (schwartzPartialReal 1 (schwartzPartialReal 0 u) x) ^ 2) +
     (∫ x, (schwartzPartialReal 1 (schwartzPartialReal 1 u) x) ^ 2)) =
      ∫ x, (schwartzLaplacianReal u x) ^ 2 := by
  have h := miranda_talenti_l2_eq_real u
  simpa [Fin.sum_univ_two] using h

/-- Concrete `L^{3/2}` Calderón–Zygmund Hessian estimate on `ℝ²` (`1 < p < 2` regime). -/
theorem cz_hessian_2d_three_halves (u : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ)) :
    eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) (ENNReal.ofReal (3 / 2)) volume ≤
      ENNReal.ofReal ((rieszLpConst 2 (3 / 2)) ^ 2) *
        eLpNorm (schwartzLaplacianReal u) (ENNReal.ofReal (3 / 2)) volume :=
  calderon_zygmund_hessian_Lp_real (d := 2) (by norm_num) 0 1 (by norm_num) u

/-- Concrete `L^2` Calderón–Zygmund Hessian estimate on `ℝ³` (`p = 2` regime, sharp constant 1). -/
theorem cz_hessian_3d_two (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 2 u)) (ENNReal.ofReal 2) volume ≤
      eLpNorm (schwartzLaplacianReal u) (ENNReal.ofReal 2) volume := by
  have h := calderon_zygmund_hessian_Lp_real (d := 3) (by norm_num) 0 2 (p := 2) (by norm_num) u
  have hc : rieszLpConst 3 2 = 1 := by simp [rieszLpConst]
  simpa [hc] using h

/-- Concrete `L^4` Calderón–Zygmund Hessian estimate on `ℝ³` (`p > 2` duality regime). -/
theorem cz_hessian_3d_four (u : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    eLpNorm (schwartzPartialReal 1 (schwartzPartialReal 2 u)) (ENNReal.ofReal 4) volume ≤
      ENNReal.ofReal ((rieszLpConst 3 4) ^ 2) *
        eLpNorm (schwartzLaplacianReal u) (ENNReal.ofReal 4) volume :=
  calderon_zygmund_hessian_Lp_real (d := 3) (by norm_num) 1 2 (by norm_num) u

/-- Concrete `L^∞` sharpness failure on `ℝ²` at constant `C = 100`. -/
theorem cz_hessian_2d_linfty_fails_100 :
    ∃ u : 𝓢(EuclideanSpace ℝ (Fin 2), ℝ),
      eLpNorm (schwartzLaplacianReal u) ⊤ volume < ⊤ ∧
      ENNReal.ofReal 100 * eLpNorm (schwartzLaplacianReal u) ⊤ volume <
        eLpNorm (schwartzPartialReal 0 (schwartzPartialReal 1 u)) ⊤ volume :=
  calderon_zygmund_hessian_Linfty_fails 100

/-- Full `L^{3/2}(ℝ², ℂ)` boundedness of the extended Riesz transform `rieszTransformLp`. -/
theorem riesz_lp_2d_three_halves [Fact (1 ≤ ENNReal.ofReal (3 / 2 : ℝ))]
    (f : Lp ℂ (ENNReal.ofReal (3 / 2)) (volume : Measure (EuclideanSpace ℝ (Fin 2)))) :
    eLpNorm (rieszTransformLp (d := 2) (by norm_num) 0 (by norm_num) f)
        (ENNReal.ofReal (3 / 2)) volume ≤
      ENNReal.ofReal (rieszLpConst 2 (3 / 2)) *
        eLpNorm f (ENNReal.ofReal (3 / 2)) volume :=
  rieszTransformLp_strong_lp (d := 2) (by norm_num) 0 (by norm_num) f

/-- Sharp operator norm bound `‖R_j‖_{L² → L²} ≤ 1` on all of `L²(ℝ³, ℂ)`. -/
theorem riesz_lp_3d_two_opNorm [Fact (1 ≤ ENNReal.ofReal (2 : ℝ))] :
    ‖rieszTransformLp (d := 3) (by norm_num) 1 (p := 2) (by norm_num)‖ ≤ 1 := by
  have h := rieszTransformLp_opNorm_le (d := 3) (by norm_num) 1 (p := 2) (by norm_num)
  have hc : rieszLpConst 3 2 = 1 := by simp [rieszLpConst]
  rwa [hc] at h

/-- Full weak `(1, 1)` inequality for the exact Riesz transform on all of `L¹(ℝ², ℂ)`. -/
theorem riesz_l1_2d_weak_one_one
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Integrable f volume)
    {lam : ℝ} (hlam : 0 < lam) :
    ENNReal.ofReal lam *
        volume {x | ENNReal.ofReal lam <
          ‖rieszTransformL1 (d := 2) (by norm_num) 0 f x‖ₑ} ≤
      ENNReal.ofReal (rieszWeakConst 2) * ∫⁻ x, ‖f x‖ₑ :=
  rieszTransformL1_weak_one_one (d := 2) (by norm_num) 0 hf hlam

/-- Off-support singular-integral representation for compactly supported `f ∈ L¹(ℝ², ℂ)`. -/
theorem riesz_l1_2d_kernel_off_support
    {f : EuclideanSpace ℝ (Fin 2) → ℂ} (hf : Integrable f volume) (hf_cs : HasCompactSupport f) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin 2), x ∉ tsupport f →
      rieszTransformL1 (d := 2) (by norm_num) 1 f x =
        ∫ y, (rieszKernel 1 (x - y) : ℂ) * f y :=
  rieszTransformL1_eq_kernel_off_support (d := 2) (by norm_num) 1 hf hf_cs

/-- Full Calderón–Zygmund Hessian estimate on real `W^{2,4}(ℝ³, ℝ)`. -/
theorem cz_hessian_w24_3d_real
    {u : EuclideanSpace ℝ (Fin 3) → ℝ}
    {g : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    {h : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ}
    (hu : MemW2p (ENNReal.ofReal 4) u g h) :
    eLpNorm (h 0 2) (ENNReal.ofReal 4) volume ≤
      ENNReal.ofReal ((rieszLpConst 3 4) ^ 2) *
        eLpNorm (fun x ↦ ∑ k : Fin 3, h k k x) (ENNReal.ofReal 4) volume :=
  calderon_zygmund_hessian_W2p_real (d := 3) (by norm_num) 0 2 (by norm_num) hu

/-- Real weak-Laplacian `L^{3/2}(ℝ², ℝ)` regularity yielding weak second derivatives in `L^{3/2}`.
-/
theorem cz_weak_lap_2d_three_halves_real
    {u f : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemLp u (ENNReal.ofReal (3 / 2)) volume)
    (hf : MemLp f (ENNReal.ofReal (3 / 2)) volume)
    (hw : HasWeakLaplacian u f) :
    ∃ w : EuclideanSpace ℝ (Fin 2) → ℝ,
      MemLp w (ENNReal.ofReal (3 / 2)) volume ∧
      HasWeakPartialTwo 0 1 u w ∧
      eLpNorm w (ENNReal.ofReal (3 / 2)) volume ≤
        ENNReal.ofReal ((rieszLpConst 2 (3 / 2)) ^ 2) *
          eLpNorm f (ENNReal.ofReal (3 / 2)) volume :=
  calderon_zygmund_hessian_Lp_of_weakLaplacian_real (d := 2) (by norm_num) 0 1 (by norm_num)
    hu hf hw

/-- Exact Miranda–Talenti `L²` identity on real `W^{2,2}(ℝ², ℝ)`. -/
theorem miranda_talenti_w22_2d_real
    {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {g : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    {h : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ}
    (hu : MemW2p 2 u g h) :
    ((∫ x, (h 0 0 x) ^ 2) + (∫ x, (h 0 1 x) ^ 2)) +
    ((∫ x, (h 1 0 x) ^ 2) + (∫ x, (h 1 1 x) ^ 2)) =
      ∫ x, (h 0 0 x + h 1 1 x) ^ 2 := by
  simpa [Fin.sum_univ_two] using miranda_talenti_l2_eq_W22_real hu

end OptimizationDynamicsTest.PDE.Elliptic.CalderonZygmundLp
