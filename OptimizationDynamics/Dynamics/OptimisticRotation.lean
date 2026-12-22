/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Popov
public import Mathlib.Analysis.Complex.Basic
import OptimizationDynamics.Foundations.Analysis.Complex.Polynomial.SchurCohn

/-!
# The bilinear rotation mode of optimistic gradient

In the coordinate `x + I y`, the saddle field of `x*y` is multiplication by
`-I`. The two-step update has a quadratic characteristic equation.
-/

@[expose] public section

open ComplexConjugate

namespace OptimizationDynamics

/-- The monic characteristic expression of OGDA on the unit rotation mode. -/
noncomputable def optimisticRotationChar (η : ℝ) (r : ℂ) : ℂ :=
  r ^ 2 + (-(1 + 2 * (η : ℂ) * Complex.I)) * r + (η : ℂ) * Complex.I

/-- A nonzero positive step has both roots inside the unit disc precisely when
`3 η² < 1`. -/
theorem optimisticRotation_roots_stable_iff {η : ℝ} (hη : 0 < η) :
    (∀ r, optimisticRotationChar η r = 0 → ‖r‖ < 1) ↔ 3 * η ^ 2 < 1 := by
  let a : ℂ := -(1 + 2 * (η : ℂ) * Complex.I)
  let b : ℂ := (η : ℂ) * Complex.I
  change (∀ r, r ^ 2 + a * r + b = 0 → ‖r‖ < 1) ↔ _
  rw [Complex.forall_norm_lt_one_iff_schurCohn]
  have hb : ‖b‖ = η := by
    rw [show b = (η : ℂ) * Complex.I by rfl, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hη.le]
  have htransform : a - b * conj a = ((2 * η ^ 2 - 1 : ℝ) : ℂ) - (η : ℂ) * Complex.I := by
    apply Complex.ext <;>
      simp [a, b, pow_two, Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im] <;> ring
  have hs : ‖a - b * conj a‖ ^ 2 = (2 * η ^ 2 - 1) ^ 2 + η ^ 2 := by
    rw [htransform, Complex.sq_norm, Complex.normSq_apply]
    simp [pow_two, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [hb]
  have hcriterion : ‖a - b * conj a‖ ^ 2 - (1 - η ^ 2) ^ 2 = η ^ 2 * (3 * η ^ 2 - 1) := by
    rw [hs]
    ring
  constructor
  · rintro ⟨hb1, h⟩
    have hright : 0 ≤ 1 - η ^ 2 := le_trans (norm_nonneg _) h.le
    have hsq := (sq_lt_sq₀ (norm_nonneg _) hright).mpr h
    have hneg : η ^ 2 * (3 * η ^ 2 - 1) < 0 := by linarith only [hcriterion, hsq]
    linarith only [neg_of_mul_neg_right hneg (sq_nonneg η)]
  · intro h
    have hb1 : η < 1 := by
      by_contra! hη₁
      have hsq : 1 ≤ η ^ 2 := by
        simpa only [one_pow] using pow_le_pow_left₀ zero_le_one hη₁ 2
      linarith only [h, hsq]
    refine ⟨hb1, ?_⟩
    have hright : 0 ≤ 1 - η ^ 2 := by linarith
    apply (sq_lt_sq₀ (norm_nonneg _) hright).mp
    have hneg := mul_neg_of_pos_of_neg (sq_pos_of_pos hη) (sub_neg.mpr h)
    linarith only [hcriterion, hneg]

/-- The bilinear rotation orbit is a second-order complex recurrence. -/
theorem optimisticRotation_recurrence (η : ℝ) (w₀ : ℂ) (n : ℕ) :
    let e := fun k ↦ ((optimisticGradientStep η (fun w : ℂ ↦ -Complex.I * w))^[k] (w₀, w₀)).1
    e (n + 2) = (1 + 2 * (η : ℂ) * Complex.I) * e (n + 1) -
      (η : ℂ) * Complex.I * e n := by
  let step := optimisticGradientStep η (fun w : ℂ ↦ -Complex.I * w)
  change ((step^[n + 2]) (w₀, w₀)).1 = _
  rw [Function.iterate_succ_apply']
  have h₂ : (step^[n + 1] (w₀, w₀)).2 = (step^[n] (w₀, w₀)).1 := by
    rw [Function.iterate_succ_apply']
    rfl
  change (step^[n + 1] (w₀, w₀)).1 - (2 * η) • (-Complex.I * (step^[n + 1] (w₀, w₀)).1) +
      η • (-Complex.I * (step^[n + 1] (w₀, w₀)).2) =
    (1 + 2 * (η : ℂ) * Complex.I) * (step^[n + 1] (w₀, w₀)).1 -
      (η : ℂ) * Complex.I * (step^[n] (w₀, w₀)).1
  rw [h₂]
  simp only [Complex.real_smul, Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

alias ogdaRotationChar := optimisticRotationChar

alias ogdaRotation_roots_stable_iff := optimisticRotation_roots_stable_iff

alias ogdaRotation_recurrence := optimisticRotation_recurrence

end OptimizationDynamics
