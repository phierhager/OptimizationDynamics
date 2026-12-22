/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.EulerMaruyama
import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Probability.WienerPredictableSteps
import Mathlib.Tactic.NormNum

/-! # Original Euler refinement, exact constant-coefficient coupling and empty grids -/

open MeasureTheory ProbabilityTheory OptimizationDynamics Filter
open scoped NNReal

namespace WienerEulerConvergenceRegression

-- Both raw coefficients are unbounded and have nonzero origin values.
-- The solution and Euler states are on the same original Wiener probability.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 5),
      IsWienerSDESolution 5 (fun x ↦ x + 2) (fun x ↦ x + 3) 7 X H ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (X 5 ω -
        wienerEulerState (fun x ↦ x + 2) (fun x ↦ x + 3) (5 / (N + 1 : ℕ)) 7
          (N + 1) ω) ^ 2 ∂wienerMeasure) atTop (nhds 0) := by
  have hLip (c : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x + c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, NNReal.coe_one, one_mul, le_refl]
  obtain ⟨X, H, hX, _hcont, _hrate, hlimit⟩ :=
    exists_wiener_euler_mean_square_convergence 5 (hLip 2) (hLip 3) 7
  exact ⟨X, H, hX, hlimit⟩

private theorem constant_solution_euler_eq (T : ℝ≥0)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T (fun _ ↦ 2) (fun _ ↦ 3) 5 X H)
    (h : ℝ≥0) (N : ℕ) (hNT : wienerEulerTime h N ≤ T) :
    X (wienerEulerTime h N) =ᵐ[wienerMeasure]
      wienerEulerState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N := by
  let G := wienerStepIntegrand T 0 T zero_le le_rfl
    (fun _ω : C(ℝ≥0, ℝ) ↦ (3 : ℝ)) measurable_const (memLp_const 3)
  have hG : ⇑G =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) T wienerFiltration] fun _ ↦ (3 : ℝ) := by
    filter_upwards [wienerStepIntegrand_ae T 0 T zero_le le_rfl
        (fun _ω : C(ℝ≥0, ℝ) ↦ (3 : ℝ)) measurable_const (memLp_const 3),
      MathFin.FilteredIto.CommonPredictable.ae_fst_mem_Ioc_trimMeasureT
        (μ := wienerMeasure) T wienerFiltration] with z hz ht
    have hm : z ∈ Set.Ioc (0 : ℝ≥0) T ×ˢ Set.univ := ⟨ht, Set.mem_univ z.2⟩
    rw [show G z = (Set.Ioc (0 : ℝ≥0) T ×ˢ Set.univ).indicator
      (fun _ ↦ (3 : ℝ)) z from hz, Set.indicator_of_mem hm]
  have hH : H = G := Lp.ext (hX.diffusion.trans hG.symm)
  subst H
  have hi (t : ℝ≥0) : (∫ _s in Set.Ioc 0 t, (2 : ℝ) ∂brownianTimeMeasure) =
      2 * (t : ℝ) := by
    simp [integral_const, measureReal_def, MathFin.ItoIntegralL2.timeMeasure_Ioc, mul_comm]
  filter_upwards [hX.integral_equation, wienerStepIntegrand_process T 0 T zero_le le_rfl
    (fun _ω : C(ℝ≥0, ℝ) ↦ (3 : ℝ)) measurable_const (memLp_const 3)] with ω hx hm
  have hv := hx (wienerEulerTime h N) hNT
  have hn := hm (wienerEulerTime h N) hNT
  rw [min_eq_right hNT, min_eq_left (show (0 : ℝ≥0) ≤ wienerEulerTime h N from zero_le)] at hn
  change X (wienerEulerTime h N) ω = 5 +
    (∫ _s in Set.Ioc 0 (wienerEulerTime h N), (2 : ℝ) ∂brownianTimeMeasure) +
      wienerItoIntegralProcess T G (wienerEulerTime h N) ω at hv
  calc
    _ = 5 + 2 * (wienerEulerTime h N : ℝ) +
        3 * (ω (wienerEulerTime h N) - ω 0) := by rw [hi, hn] at hv; exact hv
    _ = _ := (wienerEulerState_const 2 3 h 5 N ω).symm

-- Nonzero constant drift and diffusion give zero actual error on every grid,
-- not just a vanishing upper bound. The original integral and raw coordinates agree.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 5),
      IsWienerSDESolution 5 (fun _ ↦ 2) (fun _ ↦ 3) 5 X H ∧
      ∀ (h : ℝ≥0) (N : ℕ), wienerEulerTime h N ≤ 5 →
        MemLp (fun ω ↦ X (wienerEulerTime h N) ω -
          wienerEulerState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N ω) 2 wienerMeasure ∧
        (∫ ω, (X (wienerEulerTime h N) ω -
          wienerEulerState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N ω) ^ 2 ∂wienerMeasure) = 0 := by
  obtain ⟨X, H, hX, _hcont, hrate, _hlimit⟩ :=
    exists_wiener_euler_mean_square_convergence 5
      (LipschitzWith.const 2) (LipschitzWith.const 3) 5
  obtain ⟨C, _hC, hbound⟩ := hrate
  refine ⟨X, H, hX, ?_⟩
  intro h N hNT
  refine ⟨(hbound h N hNT).1, ?_⟩
  have he := constant_solution_euler_eq 5 hX h N hNT
  calc
    _ = ∫ _ω : C(ℝ≥0, ℝ), (0 : ℝ) ∂wienerMeasure := by
      apply integral_congr_ae
      filter_upwards [he] with ω hω
      rw [hω, sub_self, zero_pow (by norm_num)]
    _ = 0 := by simp

-- With no steps, a positive step size still fits the zero horizon. The actual
-- initial state error is square-integrable and zero even with nonzero coefficients.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 0),
      IsWienerSDESolution 0 (fun _ ↦ 2) (fun _ ↦ 3) 5 X H ∧
      MemLp (fun ω ↦ X 0 ω - wienerEulerState (fun _ ↦ 2) (fun _ ↦ 3) 2 5 0 ω)
        2 wienerMeasure ∧
      (∫ ω, (X 0 ω - wienerEulerState (fun _ ↦ 2) (fun _ ↦ 3) 2 5 0 ω) ^ 2
        ∂wienerMeasure) = 0 := by
  obtain ⟨X, H, hX, _hcont, hrate, _hlimit⟩ :=
    exists_wiener_euler_mean_square_convergence 0
      (LipschitzWith.const 2) (LipschitzWith.const 3) 5
  obtain ⟨C, _hC, hbound⟩ := hrate
  have hcap : wienerEulerTime 2 0 ≤ 0 := by simp [wienerEulerTime]
  refine ⟨X, H, hX, ?_, ?_⟩
  · simpa only [wienerEulerTime, Nat.cast_zero, zero_mul] using (hbound 2 0 hcap).1
  · calc
      _ = ∫ _ω : C(ℝ≥0, ℝ), (0 : ℝ) ∂wienerMeasure := by
        apply integral_congr_ae
        filter_upwards [hX.initial] with ω hω
        norm_num [wienerEulerState, hω]
      _ = 0 := by simp

end WienerEulerConvergenceRegression
