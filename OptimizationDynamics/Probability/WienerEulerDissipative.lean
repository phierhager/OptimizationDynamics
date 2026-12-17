/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEuler
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Raw nonlinear dissipative original Wiener Euler moments

The original adapted Brownian one-step identity and raw quadratic
dissipativity derive geometric moment control and fixed-step mean-square
stability for actual nonlinear Euler states.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal

namespace OptimizationDynamics

private theorem lipschitz_wiener_comp_memLp {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {Z : C(ℝ≥0, ℝ) → ℝ} (hZ : MemLp Z 2 wienerMeasure) :
    MemLp (fun ω ↦ g (Z ω)) 2 wienerMeasure := by
  have hsub : LipschitzWith L (fun x ↦ g x - g 0) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, show g x - g 0 - (g y - g 0) = g x - g y by ring]
    simpa only [Real.dist_eq] using hg.dist_le_mul x y
  have hm := (hsub.comp_memLp (by simp) hZ).add (memLp_const (g 0))
  simpa only [Function.comp_def, Pi.add_def, sub_add_cancel] using hm



/-- Raw quadratic dissipativity and a Lipschitz drift vanishing at the origin
control the actual deterministic part of one Euler step. -/
theorem dissipative_euler_pointwise {b σ : ℝ → ℝ} {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hb0 : b 0 = 0) {κ : ℝ}
    (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) (h : ℝ≥0) (x : ℝ) :
    (x + (h : ℝ) * b x) ^ 2 + (h : ℝ) * σ x ^ 2 ≤
      (1 - κ * (h : ℝ) + (Lb : ℝ) ^ 2 * (h : ℝ) ^ 2) * x ^ 2 := by
  have hab : |b x| ≤ (Lb : ℝ) * |x| := by
    simpa only [Real.dist_eq, hb0, sub_zero] using hb.dist_le_mul x 0
  have hsq : b x ^ 2 ≤ (Lb : ℝ) ^ 2 * x ^ 2 := by
    simpa only [mul_pow, sq_abs] using
      (sq_le_sq₀ (abs_nonneg (b x)) (mul_nonneg Lb.coe_nonneg (abs_nonneg x))).mpr hab
  have h1 := mul_le_mul_of_nonneg_left (hd x) h.coe_nonneg
  have h2 := mul_le_mul_of_nonneg_left hsq (sq_nonneg (h : ℝ))
  nlinarith

/-- The dissipative Euler factor is nonnegative for every nonnegative
step: the pointwise inequality at state one bounds a sum of squares. -/
theorem dissipative_euler_factor_nonneg {b σ : ℝ → ℝ} {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hb0 : b 0 = 0) {κ : ℝ}
    (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) (h : ℝ≥0) :
    0 ≤ 1 - κ * (h : ℝ) + (Lb : ℝ) ^ 2 * (h : ℝ) ^ 2 := by
  have hbound := dissipative_euler_pointwise hb hb0 hd h 1
  nlinarith [sq_nonneg (1 + (h : ℝ) * b 1),
    mul_nonneg h.coe_nonneg (sq_nonneg (σ 1))]

/-- **Actual original dissipative Euler moments.**
This differs from [mathfin2026calculus] by combining the completed original
adapted Brownian increment identity with raw nonlinear quadratic
dissipativity. Genuine integrability is derived from the original Lipschitz
coefficients, and the actual raw Euler moments obey the geometric bound.
-/
@[main_result, cite mathfin2026calculus "ItoIsometryAdapted: original one-step energy"
  (relation := adapted)]
theorem wienerEulerState_dissipative_second_moment {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (hb0 : b 0 = 0) {κ : ℝ}
    (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2)
    (h : ℝ≥0) (x₀ : ℝ) (N : ℕ) :
    (∫ ω, wienerEulerState b σ h x₀ N ω ^ 2 ∂wienerMeasure) ≤
      x₀ ^ 2 * (1 - κ * (h : ℝ) + (Lb : ℝ) ^ 2 * (h : ℝ) ^ 2) ^ N := by
  let q := 1 - κ * (h : ℝ) + (Lb : ℝ) ^ 2 * (h : ℝ) ^ 2
  have hq : 0 ≤ q := dissipative_euler_factor_nonneg hb hb0 hd h
  induction N with
  | zero => simp [wienerEulerState]
  | succ n hn =>
    let Z := wienerEulerState b σ h x₀ n
    have hZ : MemLp Z 2 wienerMeasure := wienerEulerState_memLp hb hσ h x₀ n
    have hA : Integrable (fun ω ↦ (Z ω + (h : ℝ) * b (Z ω)) ^ 2) wienerMeasure :=
      (hZ.add ((lipschitz_wiener_comp_memLp hb hZ).const_mul (h : ℝ))).integrable_sq
    have hS := (lipschitz_wiener_comp_memLp hσ hZ).integrable_sq
    have hqZ := hZ.integrable_sq.const_mul q
    have hstep : (∫ ω, wienerEulerState b σ h x₀ (n + 1) ω ^ 2 ∂wienerMeasure) ≤
        q * ∫ ω, Z ω ^ 2 ∂wienerMeasure := by
      rw [wienerEulerState_second_moment_succ hb hσ, ← integral_const_mul,
        ← integral_add hA (hS.const_mul (h : ℝ)), ← integral_const_mul]
      exact integral_mono (hA.add (hS.const_mul (h : ℝ))) hqZ
        (fun ω ↦ dissipative_euler_pointwise hb hb0 hd h (Z ω))
    calc
      _ ≤ q * ∫ ω, Z ω ^ 2 ∂wienerMeasure := hstep
      _ ≤ q * (x₀ ^ 2 * q ^ n) := mul_le_mul_of_nonneg_left hn hq
      _ = x₀ ^ 2 * q ^ (n + 1) := by ring

/-- Positive raw Euler steps with squared drift-Lipschitz constant times
step smaller than the dissipativity rate give actual mean-square decay. -/
theorem wienerEulerState_dissipative_tendsto_zero {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (hb0 : b 0 = 0) {κ : ℝ}
    (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2)
    {h : ℝ≥0} (hh : 0 < h) (hstep : (Lb : ℝ) ^ 2 * (h : ℝ) < κ) (x₀ : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, wienerEulerState b σ h x₀ N ω ^ 2 ∂wienerMeasure)
      atTop (𝓝 0) := by
  let q := 1 - κ * (h : ℝ) + (Lb : ℝ) ^ 2 * (h : ℝ) ^ 2
  have hq : 0 ≤ q := dissipative_euler_factor_nonneg hb hb0 hd h
  have hq1 : q < 1 := by
    have hhR : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh
    have hm := mul_lt_mul_of_pos_right hstep hhR
    dsimp [q]
    nlinarith
  have hlim : Tendsto (fun N : ℕ ↦ x₀ ^ 2 * q ^ N) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).const_mul (x₀ ^ 2)
  exact squeeze_zero (fun N ↦ integral_nonneg (fun ω ↦ sq_nonneg _))
    (wienerEulerState_dissipative_second_moment hb hσ hb0 hd h x₀) hlim

end OptimizationDynamics
