/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.WienerInfiniteIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Original infinite Wiener integrals with noncompact time support -/

open MeasureTheory ProbabilityTheory OptimizationDynamics
open scoped NNReal

namespace WienerInfiniteRegression

private theorem timeMeasure_map_coe :
    Measure.map ((↑) : ℝ≥0 → ℝ) MathFin.ItoIntegralL2.timeMeasure =
      volume.restrict (Set.Ici 0) := by
  have hrange : Set.range ((↑) : ℝ≥0 → ℝ) = Set.Ici 0 := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.coe_nonneg, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  rw [MathFin.ItoIntegralL2.timeMeasure,
    MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.map_comap, hrange]

private theorem exp_square (x : ℝ) : Real.exp (-x) ^ 2 = Real.exp (-2 * x) := by
  rw [← Real.exp_nat_mul]
  congr 1
  ring

private theorem exponential_memLp :
    MemLp (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))) 2 MathFin.ItoIntegralL2.timeMeasure := by
  have hsq : IntegrableOn (fun x : ℝ ↦ Real.exp (-x) ^ 2) (Set.Ici 0) := by
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    simp_rw [exp_square]
    exact integrableOn_exp_mul_Ioi (a := -2) (by norm_num) 0
  have hreal : MemLp (fun x : ℝ ↦ Real.exp (-x)) 2 (volume.restrict (Set.Ici 0)) :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hsq
  rw [← timeMeasure_map_coe] at hreal
  exact (MathFin.ItoIntegralL2.measurableEmbedding_nnrealCoe.memLp_map_measure_iff).mp hreal

private noncomputable def exponentialIntegrand :
    PredictableL2Infinite wienerMeasure wienerFiltration :=
  predictableTimeL2Infinite wienerFiltration (fun t ↦ Real.exp (-(t : ℝ)))
    (by fun_prop) exponential_memLp

private theorem exponential_energy :
    (∫ t : ℝ≥0, Real.exp (-(t : ℝ)) ^ 2 ∂MathFin.ItoIntegralL2.timeMeasure) = 1 / 2 := by
  calc
    _ = ∫ x : ℝ, Real.exp (-x) ^ 2
        ∂Measure.map ((↑) : ℝ≥0 → ℝ) MathFin.ItoIntegralL2.timeMeasure :=
      (integral_map (by fun_prop) (by fun_prop)).symm
    _ = ∫ x : ℝ in Set.Ioi 0, Real.exp (-2 * x) := by
      rw [timeMeasure_map_coe, ← restrict_Ioi_eq_restrict_Ici]
      simp_rw [exp_square]
    _ = _ := by
      rw [integral_exp_mul_Ioi (a := -2) (by norm_num)]
      norm_num

-- The time coefficient is strictly positive at every time, so the original
-- integrand has no finite terminal time. Its global terminal integral is centered.
example : (∫ ω, wienerItoIntegralInfinite exponentialIntegrand ω ∂wienerMeasure) = 0 :=
  wienerItoIntegralInfinite_integral_eq_zero exponentialIntegrand

-- The actual full-time stochastic integral is nonzero: its original variance
-- is exactly the integral of exp(-2t), namely 1/2.
example : variance (fun ω ↦ wienerItoIntegralInfinite exponentialIntegrand ω)
    wienerMeasure = 1 / 2 := by
  rw [wienerItoIntegralInfinite_variance]
  have hφ := predictableTimeL2Infinite_ae (μ := wienerMeasure) wienerFiltration
    (fun t ↦ Real.exp (-(t : ℝ))) (by fun_prop) exponential_memLp
  have hsq := (predictableTime_memLpInfinite (μ := wienerMeasure) wienerFiltration
    (by fun_prop : Continuous (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ))))
    exponential_memLp).integrable_sq.aestronglyMeasurable
  calc
    _ = ∫ z, Real.exp (-(z.1 : ℝ)) ^ 2
        ∂(MathFin.ItoIntegralL2.timeMeasure.prod wienerMeasure).trim
          wienerFiltration.predictable_le_prod := by
      apply integral_congr_ae
      filter_upwards [hφ] with z hz
      exact congrArg (fun r : ℝ ↦ r ^ 2) hz
    _ = ∫ z : ℝ≥0 × C(ℝ≥0, ℝ), Real.exp (-(z.1 : ℝ)) ^ 2
        ∂MathFin.ItoIntegralL2.timeMeasure.prod wienerMeasure :=
      (integral_trim_ae wienerFiltration.predictable_le_prod hsq).symm
    _ = _ := by
      have h := integral_fun_fst (μ := MathFin.ItoIntegralL2.timeMeasure) (ν := wienerMeasure)
        (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) ^ 2)
      simpa only [probReal_univ, one_smul, exponential_energy] using h

-- One constructed process works on every time horizon for the same original
-- full-time class; its total L2 energy is finite.
example :
    ∃ M : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      (∀ ω, Continuous (fun t ↦ M t ω)) ∧
      Martingale M wienerNullAugmentedFiltration wienerMeasure ∧
      ∀ T, ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
        M t ω = wienerItoIntegralProcess T
          (wienerRestrictIntegrand T exponentialIntegrand) t ω := by
  obtain ⟨M, hc, hm, _hmod, hf, _hu⟩ := exists_wiener_infinite_integral_process exponentialIntegrand
  exact ⟨M, hc, hm, hf⟩

end WienerInfiniteRegression
