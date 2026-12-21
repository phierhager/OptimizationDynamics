/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.WienerDissipative
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Calculus.Deriv.Abs

/-! # Original nonlinear dissipativity with nonsmooth coefficients -/

open MeasureTheory Filter ProbabilityTheory OptimizationDynamics
open scoped Topology NNReal

namespace WienerDissipativeRegression

private lemma abs_diffusion_lipschitz : LipschitzWith 1 (fun x : ℝ ↦ |x|) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using abs_abs_sub_abs_le_abs_sub x y

private lemma nonsmooth_drift_lipschitz : LipschitzWith 3 (fun x : ℝ ↦ -2 * x - |x|) := by
  have hmul : LipschitzWith 2 (fun x : ℝ ↦ -2 * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul]
    norm_num
  convert hmul.sub abs_diffusion_lipschitz using 1; norm_num

private lemma nonsmooth_dissipativity (x : ℝ) :
    2 * x * (-2 * x - |x|) + |x| ^ 2 ≤ -(1 : ℝ) * x ^ 2 := by
  have h := mul_le_mul_of_nonneg_right (neg_abs_le x) (abs_nonneg x)
  nlinarith [sq_abs x]

example (x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -2 * x - |x|) (fun x ↦ |x|) x₀ X ∧
      (∀ t : ℝ≥0, MemLp (X t) 2 wienerMeasure ∧
        (∫ ω, X t ω ^ 2 ∂wienerMeasure) ≤ x₀ ^ 2 * Real.exp (-(t : ℝ))) ∧
      (∀ᵐ ω ∂wienerMeasure, Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) := by
  obtain ⟨X, hX, _hc, hm, _hMS, hAE, _hu⟩ :=
    exists_global_wiener_dissipative_attracting nonsmooth_drift_lipschitz abs_diffusion_lipschitz
      (by norm_num) (κ := 1) (by norm_num) nonsmooth_dissipativity x₀
  refine ⟨X, hX, ?_, hAE⟩
  intro t
  simpa only [neg_one_mul] using hm t

example (h : ℝ≥0) (x₀ : ℝ) (N : ℕ) :
    (∫ ω, wienerEulerState (fun x ↦ -2 * x - |x|) (fun x ↦ |x|) h x₀ N ω ^ 2
      ∂wienerMeasure) ≤ x₀ ^ 2 * (1 - (h : ℝ) + 9 * (h : ℝ) ^ 2) ^ N := by
  have hm := wienerEulerState_dissipative_second_moment nonsmooth_drift_lipschitz
    abs_diffusion_lipschitz (by norm_num) nonsmooth_dissipativity h x₀ N
  norm_num at hm
  simpa only [neg_mul] using hm


-- Both original coefficients are genuinely nondifferentiable at the origin.
example : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 :=
  not_differentiableAt_abs_zero

example : ¬ DifferentiableAt ℝ (fun x : ℝ ↦ -2 * x - |x|) 0 := by
  intro hd
  have hlin : DifferentiableAt ℝ (fun x : ℝ ↦ -2 * x) 0 :=
    differentiableAt_id.const_mul (-2)
  have ha : DifferentiableAt ℝ (fun x : ℝ ↦ |x|) 0 := by
    convert hlin.sub hd using 1
    ext x
    change |x| = -2 * x - (-2 * x - |x|)
    ring
  exact not_differentiableAt_abs_zero ha

-- A concrete positive mesh satisfies the derived original Euler stability
-- condition, with a checked geometric second-moment factor 35/36.
example (x₀ : ℝ) (N : ℕ) :
    (∫ ω, wienerEulerState (fun x ↦ -2 * x - |x|) (fun x ↦ |x|)
      (1 / 18) x₀ N ω ^ 2 ∂wienerMeasure) ≤ x₀ ^ 2 * (35 / 36 : ℝ) ^ N := by
  have hm := wienerEulerState_dissipative_second_moment nonsmooth_drift_lipschitz
    abs_diffusion_lipschitz (by norm_num) nonsmooth_dissipativity (1 / 18) x₀ N
  norm_num at hm
  simpa only [neg_mul] using hm

example (x₀ : ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ ω, wienerEulerState (fun x ↦ -2 * x - |x|) (fun x ↦ |x|)
      (1 / 18) x₀ N ω ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
  exact wienerEulerState_dissipative_tendsto_zero nonsmooth_drift_lipschitz
    abs_diffusion_lipschitz (by norm_num) nonsmooth_dissipativity (by norm_num) (by norm_num) x₀

end WienerDissipativeRegression
