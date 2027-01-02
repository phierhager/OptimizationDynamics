/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyBoxTheorem
import OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial
import OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox
import OptimizationDynamics.Meta.Provenance

/-! # Tests for end-to-end `C²` focusing NLS Glassey–Kavian blow-up on star-shaped boxes -/

open MeasureTheory Set
open OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyBoxTheorem
open OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial
open OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityBox

-- Exact integral-form Glassey nonexistence test: `V₀ = 1, I₀ = 0, E₀ = -1/8` (`T* = 1 < 2`).
example {V I : ℝ → ℝ} (hinit : V 0 = 1 ∧ I 0 = 0)
    (hV_eq : V 2 - V 0 = ∫ s in (0 : ℝ)..2, 4 * I s)
    (hI_int : IntervalIntegrable I volume 0 2)
    (hI_le : ∀ r ∈ Icc (0 : ℝ) 2, 4 * I r ≤ 4 * I 0 + 16 * (-1 / 8 : ℝ) * r)
    (hV2_nn : 0 ≤ V 2) : False := by
  refine glassey_parabola_blowup_from_integral (T := 2) (E₀ := -1 / 8) (V₀ := 1) (I₀ := 0)
    (by norm_num) (by norm_num) ?_ hinit hV_eq hI_int hI_le hV2_nn
  have h4 : (4 * (0 : ℝ)) ^ 2 - 32 * (-1 / 8 : ℝ) * 1 = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num

-- 2D mass-critical cubic NLS (`d = 2, p = 3`): nonnegativity of Kavian defect & face flux.
example (s : ℝ) (hs : 0 ≤ s) (i : Fin 2) (x da db : Fin 2 → ℝ)
    (hx_hi : 0 ≤ x i)
    (hta : ∀ j ≠ i, da j = 0) (htb : ∀ j ≠ i, db j = 0) :
    0 ≤ (2 : ℝ) * s ^ (((3 : ℝ) - 1) / 2) * s -
        ((2 : ℝ) + 2) * ((2 / ((3 : ℝ) + 1)) * s ^ (((3 : ℝ) + 1) / 2)) ∧
      0 ≤ x i * (0 * 0 - 0 * 0 - ((∑ j : Fin 2, da j ^ 2) + (∑ j : Fin 2, db j ^ 2))) +
        2 * (da i * (∑ j : Fin 2, x j * da j) + db i * (∑ j : Fin 2, x j * db j)) +
        (2 : ℝ) * (0 * da i + 0 * db i) := by
  refine ⟨?_, ?_⟩
  · have h := nls_power_virial_defect (d := 2) (p := 3) (by norm_num) hs
    dsimp only at h
    norm_num at h ⊢
    linarith
  · have hf := schrodinger_flux_on_face i x da db 0 0 0 0 rfl rfl rfl rfl hta htb
    push_cast at hf
    rw [hf]
    exact mul_nonneg hx_hi (by positivity)

-- 3D mass-supercritical cubic NLS (`d = 3, p = 3`): strictly nonnegative defect & face flux.
example (s : ℝ) (hs : 0 ≤ s) (i : Fin 3) (x da db : Fin 3 → ℝ)
    (hx_hi : 0 ≤ x i)
    (hta : ∀ j ≠ i, da j = 0) (htb : ∀ j ≠ i, db j = 0) :
    0 ≤ (3 : ℝ) * s ^ (((3 : ℝ) - 1) / 2) * s -
        ((3 : ℝ) + 2) * ((2 / ((3 : ℝ) + 1)) * s ^ (((3 : ℝ) + 1) / 2)) ∧
      0 ≤ x i * (0 * 0 - 0 * 0 - ((∑ j : Fin 3, da j ^ 2) + (∑ j : Fin 3, db j ^ 2))) +
        2 * (da i * (∑ j : Fin 3, x j * da j) + db i * (∑ j : Fin 3, x j * db j)) +
        (3 : ℝ) * (0 * da i + 0 * db i) := by
  refine ⟨?_, ?_⟩
  · have h := nls_power_virial_defect (d := 3) (p := 3) (by norm_num) hs
    dsimp only at h
    norm_num at h ⊢
    nlinarith [sq_nonneg s]
  · have hf := schrodinger_flux_on_face i x da db 0 0 0 0 rfl rfl rfl rfl hta htb
    push_cast at hf
    rw [hf]
    exact mul_nonneg hx_hi (by positivity)

-- Also verify `T* = 1` sharpness: `V(t) = 1 - t²`, `I(t) = -t / 2` satisfies `V(1) = 0`.
example :
    (1 : ℝ) - 1 ^ 2 = 0 ∧
      ((4 * (0 : ℝ) + Real.sqrt ((4 * 0) ^ 2 - 32 * (-1 / 8 : ℝ) * 1)) /
        (16 * (-(-1 / 8 : ℝ)))) = 1 ∧
      ((1 : ℝ) - 2 ^ 2) - ((1 : ℝ) - 0 ^ 2) = ∫ s in (0 : ℝ)..2, 4 * (-s / 2) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · have h4 : (4 * (0 : ℝ)) ^ 2 - 32 * (-1 / 8 : ℝ) * 1 = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  · have hlin : Continuous (fun s : ℝ ↦ 4 * (-s / 2)) := by
      have heq : (fun s : ℝ ↦ 4 * (-s / 2)) = fun s ↦ (-2) * s := by ext s; ring
      rw [heq]; exact continuous_const.mul continuous_id
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ 1 - t ^ 2) (f' := fun t : ℝ ↦ 4 * (-t / 2)) (a := 0) (b := 2)
      (fun t _ ↦ ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)).congr_deriv (by ring))
      (hlin.intervalIntegrable 0 2)
    linarith [hftc]
