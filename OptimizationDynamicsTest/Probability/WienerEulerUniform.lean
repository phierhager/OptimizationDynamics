/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.EulerMaruyamaUniform
import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Probability.WienerPredictableSteps
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Explicit continuous Euler paths and actual strong uniform convergence -/

open MeasureTheory ProbabilityTheory OptimizationDynamics Filter
open scoped NNReal

namespace WienerEulerUniformRegression

-- At an interior time, later cells contribute zero and the current cell freezes
-- its actual past raw state. Both drift and multiplicative noise are nonzero.
example (ω : C(ℝ≥0, ℝ)) :
    wienerEulerContinuousState (fun x ↦ -x) id (1 / 2) 1 4 (3 / 4) ω =
      (1 / 2 + ω (1 / 2) - ω 0) * (3 / 4 + ω (3 / 4) - ω (1 / 2)) := by
  simp only [wienerEulerContinuousState]
  norm_num [wienerEulerTime, min_def, ← NNReal.coe_le_coe]
  norm_num [wienerEulerState, wienerEulerTime]
  ring

-- Raw adaptation and predictability also apply to discontinuous Borel drift.
example : IsStronglyPredictable wienerFiltration
    (wienerEulerContinuousState (fun x : ℝ ↦ if 0 ≤ x then 1 else -1) id (1 / 2) 0 3) := by
  apply wienerEulerContinuousState_predictable
  · exact measurable_const.piecewise (s := Set.Ici (0 : ℝ)) measurableSet_Ici measurable_const
  · exact measurable_id

-- Unbounded affine drift and diffusion, both nonzero at the origin, construct
-- one actual solution and convergence in the expected squared uniform path norm.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 5),
      IsWienerSDESolution 5 (fun x ↦ x + 2) (fun x ↦ x + 3) 7 X H ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (⨆ t : Set.Iic (5 : ℝ≥0),
        |X t ω - wienerEulerContinuousState (fun x ↦ x + 2) (fun x ↦ x + 3)
          (5 / (N + 1 : ℕ)) 7 (N + 1) t ω|) ^ 2 ∂wienerMeasure) atTop (nhds 0) := by
  have hLip (c : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x + c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, NNReal.coe_one, one_mul, le_refl]
  obtain ⟨X, H, hX, _hcont, _hrate, hlimit⟩ :=
    exists_wiener_euler_continuous_mean_square_convergence 5 (hLip 2) (hLip 3) 7
  exact ⟨X, H, hX, hlimit⟩

private theorem constant_solution_continuous_eq (T : ℝ≥0)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T (fun _ ↦ 2) (fun _ ↦ 3) 5 X H)
    (h : ℝ≥0) (N : ℕ) (hfull : wienerEulerTime h N = T) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      X t ω = wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N t ω := by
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
    (fun _ω : C(ℝ≥0, ℝ) ↦ (3 : ℝ)) measurable_const (memLp_const 3)] with ω hx hm t ht
  have hv := hx t ht
  have hn := hm t ht
  rw [min_eq_right ht, min_eq_left (show (0 : ℝ≥0) ≤ t from zero_le)] at hn
  change X t ω = 5 + (∫ _s in Set.Ioc 0 t, (2 : ℝ) ∂brownianTimeMeasure) +
    wienerItoIntegralProcess T G t ω at hv
  have hraw := wienerEulerContinuousState_const 2 3 h 5 N t ω
  rw [hfull, min_eq_right ht] at hraw
  rw [hi, hn] at hv
  exact hv.trans hraw.symm

private theorem constant_solution_uniform_error_zero (T : ℝ≥0)
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T (fun _ ↦ 2) (fun _ ↦ 3) 5 X H)
    (h : ℝ≥0) (N : ℕ) (hfull : wienerEulerTime h N = T) :
    MemLp (fun ω ↦ ⨆ t : Set.Iic T,
      |X t ω - wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N t ω|) 2 wienerMeasure ∧
    (∫ ω, (⨆ t : Set.Iic T,
      |X t ω - wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N t ω|) ^ 2
        ∂wienerMeasure) = 0 := by
  let : Nonempty (Set.Iic T) := ⟨⟨T, show T ≤ T from le_rfl⟩⟩
  have he : (fun ω ↦ ⨆ t : Set.Iic T,
      |X t ω - wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N t ω|)
      =ᵐ[wienerMeasure] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [constant_solution_continuous_eq T hX h N hfull] with ω hω
    have ht (t : Set.Iic T) : |X t ω -
        wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N t ω| = 0 := by
      rw [hω t t.property, sub_self, abs_zero]
    simp only [ht, ciSup_const]
  refine ⟨(memLp_const (0 : ℝ)).ae_eq he.symm, ?_⟩
  calc
    _ = ∫ _ : C(ℝ≥0, ℝ), (0 : ℝ) ^ 2 ∂wienerMeasure :=
      integral_congr_ae (he.mono (fun _ hω ↦ congrArg (fun x : ℝ ↦ x ^ 2) hω))
    _ = 0 := by simp

-- Nonzero constant coefficients give exactly zero expected squared path maximum
-- on every full mesh, for one actual original solution.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 5),
      IsWienerSDESolution 5 (fun _ ↦ 2) (fun _ ↦ 3) 5 X H ∧
      ∀ (h : ℝ≥0) (N : ℕ), wienerEulerTime h N = 5 →
        (∫ ω, (⨆ t : Set.Iic (5 : ℝ≥0), |X t ω -
          wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) h 5 N t ω|) ^ 2
            ∂wienerMeasure) = 0 := by
  obtain ⟨X, H, hX, _hcont, _hrate, _hlimit⟩ :=
    exists_wiener_euler_continuous_mean_square_convergence 5
      (LipschitzWith.const 2) (LipschitzWith.const 3) 5
  exact ⟨X, H, hX, fun h N hfull ↦ (constant_solution_uniform_error_zero 5 hX h N hfull).2⟩

-- A positive step with no cells still covers the zero horizon. Its actual
-- error maximum is square-integrable and has exactly zero second moment.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 0),
      IsWienerSDESolution 0 (fun _ ↦ 2) (fun _ ↦ 3) 5 X H ∧
      MemLp (fun ω ↦ ⨆ t : Set.Iic (0 : ℝ≥0),
        |X t ω - wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) 2 5 0 t ω|) 2 wienerMeasure ∧
      (∫ ω, (⨆ t : Set.Iic (0 : ℝ≥0),
        |X t ω - wienerEulerContinuousState (fun _ ↦ 2) (fun _ ↦ 3) 2 5 0 t ω|) ^ 2
          ∂wienerMeasure) = 0 := by
  obtain ⟨X, H, hX, _hcont, _hrate, _hlimit⟩ :=
    exists_wiener_euler_continuous_mean_square_convergence 0
      (LipschitzWith.const 2) (LipschitzWith.const 3) 5
  exact ⟨X, H, hX, constant_solution_uniform_error_zero 0 hX 2 0 (by simp [wienerEulerTime])⟩

end WienerEulerUniformRegression
