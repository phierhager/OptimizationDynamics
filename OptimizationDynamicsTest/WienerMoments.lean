/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.WienerIntervals
import OptimizationDynamics.Probability.WienerPredictableSteps
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Actual interval moments and constructed scalar solution moment bounds -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace WienerMomentsRegression

private theorem coordinate_one_measurable :
    Measurable[wienerFiltration 1] (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) :=
  (isFilteredPreBrownian_wienerMeasure.stronglyAdapted 1).measurable

private theorem coordinate_one_memLp : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) 2 wienerMeasure :=
  (isBrownianReal_wienerMeasure.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two

private theorem coordinate_one_second_moment :
    (∫ ω : C(ℝ≥0, ℝ), ω 1 ^ 2 ∂wienerMeasure) = 1 := by
  have hc := isBrownianReal_wienerMeasure.covariance_eval (1 : ℝ≥0) 1
  have hm := isBrownianReal_wienerMeasure.integral_eval (1 : ℝ≥0)
  simpa only [covariance, hm, sub_zero, min_self, NNReal.coe_one, pow_two] using hc

private noncomputable def coordinateStep : PredictableL2 wienerMeasure wienerFiltration 5 :=
  wienerStepIntegrand 5 1 3 (by norm_num) (by norm_num)
    (fun ω ↦ ω 1) coordinate_one_measurable coordinate_one_memLp

private noncomputable def rawStep (s : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  (Set.Ioc (1 : ℝ≥0) 3 ×ˢ (Set.univ : Set C(ℝ≥0, ℝ))).indicator
    (fun z ↦ z.2 1) (s, ω)

private theorem coordinateStep_ae : ⇑coordinateStep
    =ᵐ[MathFin.FilteredIto.CommonPredictable.trimMeasureT
      (μ := wienerMeasure) 5 wienerFiltration] Function.uncurry rawStep :=
  wienerStepIntegrand_ae 5 1 3 (by norm_num) (by norm_num)
    (fun ω ↦ ω 1) coordinate_one_measurable coordinate_one_memLp

-- The raw unbounded coefficient W_1 has energy one on the strict sub-band (2,3].
private theorem overlapping_band_energy : ‖wienerBandIntegrand 5 2 3 coordinateStep‖ ^ 2 = 1 := by
  rw [wienerBandIntegrand_norm_sq_of_ae 5 2 3 (by norm_num) (by norm_num)
    coordinateStep rawStep coordinateStep_ae]
  calc
    _ = ∫ _s in Set.Ioc (2 : ℝ≥0) 3, (1 : ℝ) ∂brownianTimeMeasure := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hs13 : s ∈ Set.Ioc (1 : ℝ≥0) 3 := ⟨lt_trans (by norm_num) hs.1, hs.2⟩
      calc
        _ = ∫ ω : C(ℝ≥0, ℝ), ω 1 ^ 2 ∂wienerMeasure := by
          apply integral_congr_ae
          apply ae_of_all
          intro ω
          have hmem : (s, ω) ∈ Set.Ioc (1 : ℝ≥0) 3 ×ˢ Set.univ := ⟨hs13, Set.mem_univ ω⟩
          simp only [rawStep, Set.indicator_of_mem hmem]
        _ = 1 := coordinate_one_second_moment
    _ = 1 := by
      norm_num [integral_const, measureReal_def, MathFin.ItoIntegralL2.timeMeasure_Ioc]

-- This is the second moment of the actual continuous integral increment.
example : (∫ ω, (wienerItoIntegralProcess 5 coordinateStep 3 ω -
    wienerItoIntegralProcess 5 coordinateStep 2 ω) ^ 2 ∂wienerMeasure) = 1 := by
  rw [wienerItoIntegralProcess_increment_second_moment 5 2 3 (by norm_num) (by norm_num),
    overlapping_band_energy]

-- The same original coefficient has zero energy on a band before it starts.
example : ‖wienerBandIntegrand 5 0 (1 / 2) coordinateStep‖ ^ 2 = 0 := by
  rw [wienerBandIntegrand_norm_sq_of_ae 5 0 (1 / 2) (by norm_num)
    (by exact_mod_cast (by norm_num : (1 / 2 : ℝ) ≤ 5))
    coordinateStep rawStep coordinateStep_ae]
  calc
    _ = ∫ _s in Set.Ioc (0 : ℝ≥0) (1 / 2), (0 : ℝ) ∂brownianTimeMeasure := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro s hs
      have hs13 : s ∉ Set.Ioc (1 : ℝ≥0) 3 := by
        intro h
        have : (1 : ℝ≥0) < 1 / 2 := h.1.trans_le hs.2
        norm_num at this
      calc
        _ = ∫ _ω : C(ℝ≥0, ℝ), (0 : ℝ) ∂wienerMeasure := by
          apply integral_congr_ae
          apply ae_of_all
          intro ω
          have hmem : (s, ω) ∉ Set.Ioc (1 : ℝ≥0) 3 ×ˢ Set.univ := fun h ↦ hs13 h.1
          norm_num [rawStep, Set.indicator_of_notMem hmem]
        _ = 0 := by simp
    _ = 0 := by simp

-- Unbounded affine drift and diffusion both have nonzero origin values.
-- Raw coefficients construct the actual solution and both uniform moment bounds.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 5),
      IsWienerSDESolution 5 (fun x ↦ x + 2) (fun x ↦ x + 3) 7 X H ∧
      ∃ K C : ℝ, 0 ≤ K ∧ 0 ≤ C ∧
        (∀ s ≤ 5, MemLp (X s) 2 wienerMeasure ∧
          (∫ ω, X s ω ^ 2 ∂wienerMeasure) ≤ K) ∧
        ∀ a d : ℝ≥0, a ≤ d → d ≤ 5 →
          MemLp (fun ω ↦ X d ω - X a ω) 2 wienerMeasure ∧
          (∫ ω, (X d ω - X a ω) ^ 2 ∂wienerMeasure) ≤ C * ((d : ℝ) - a) := by
  have hLip (c : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ x + c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, add_sub_add_right_eq_sub, NNReal.coe_one, one_mul, le_refl]
  obtain ⟨X, H, hX, _hcont, hbounds⟩ :=
    exists_wiener_lipschitz_second_moment_bounds 5 (hLip 2) (hLip 3) 7
  exact ⟨X, H, hX, hbounds⟩

-- A zero horizon still constructs the original nonzero-coefficient solution,
-- and its actual initial second moment is 25, with square integrability derived.
example :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration 0),
      IsWienerSDESolution 0 (fun _ ↦ 2) (fun _ ↦ 3) 5 X H ∧
      MemLp (X 0) 2 wienerMeasure ∧ (∫ ω, X 0 ω ^ 2 ∂wienerMeasure) = 25 := by
  obtain ⟨X, H, hX, _hcont, K, C, _hK, _hC, hbound, _hinc⟩ :=
    exists_wiener_lipschitz_second_moment_bounds 0
      (LipschitzWith.const 2) (LipschitzWith.const 3) 5
  refine ⟨X, H, hX, (hbound 0 le_rfl).1, ?_⟩
  calc
    _ = ∫ _ω : C(ℝ≥0, ℝ), (5 : ℝ) ^ 2 ∂wienerMeasure :=
      integral_congr_ae (hX.initial.mono fun ω hω ↦ congrArg (fun x : ℝ ↦ x ^ 2) hω)
    _ = 25 := by norm_num

end WienerMomentsRegression
