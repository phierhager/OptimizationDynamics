/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.GlobalWienerAttraction
import OptimizationDynamics.Foundations.Probability.Martingale.ContinuousVilleInfinite
import Mathlib.Tactic.NormNum

/-! # Unbounded-time tail probabilities and actual original SDE attraction -/

open MeasureTheory ProbabilityTheory OptimizationDynamics Filter
open scoped NNReal

namespace GlobalWienerAttractionRegression

private noncomputable def fullFiltration :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
  Filtration.const ℝ≥0 inferInstance le_rfl

private noncomputable def scaledSquare (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (-(t : ℝ)) * ω 1 ^ 2

private theorem coordinate_memLp : MemLp (fun ω : C(ℝ≥0, ℝ) ↦ ω 1) 2 wienerMeasure :=
  (isBrownianReal_wienerMeasure.isGaussianProcess.hasGaussianLaw_eval 1).memLp_two

private theorem coordinate_second_moment :
    (∫ ω : C(ℝ≥0, ℝ), ω 1 ^ 2 ∂wienerMeasure) = 1 := by
  have hc := isBrownianReal_wienerMeasure.covariance_eval (1 : ℝ≥0) 1
  have hm := isBrownianReal_wienerMeasure.integral_eval (1 : ℝ≥0)
  simpa only [covariance, hm, sub_zero, min_self, NNReal.coe_one, pow_two] using hc

private theorem scaledSquare_measurable (t : ℝ≥0) : StronglyMeasurable (scaledSquare t) :=
  ((ContinuousMap.measurable_eval (1 : ℝ≥0)).stronglyMeasurable.pow 2).const_mul _

private theorem scaledSquare_integrable (t : ℝ≥0) : Integrable (scaledSquare t) wienerMeasure :=
  coordinate_memLp.integrable_sq.const_mul _

private theorem scaledSquare_nonneg (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : 0 ≤ scaledSquare t ω :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

private theorem scaledSquare_continuous (ω : C(ℝ≥0, ℝ)) :
    Continuous (fun t : ℝ≥0 ↦ scaledSquare t ω) := by
  have hcoe : Continuous (fun t : ℝ≥0 ↦ (t : ℝ)) := continuous_subtype_val
  exact (Real.continuous_exp.comp hcoe.neg).mul continuous_const

private theorem scaledSquare_supermartingale :
    Supermartingale scaledSquare fullFiltration wienerMeasure := by
  have hadapt : StronglyAdapted fullFiltration scaledSquare := by
    intro t
    change StronglyMeasurable (scaledSquare t)
    exact scaledSquare_measurable t
  refine ⟨hadapt, ?_, scaledSquare_integrable⟩
  intro s t hst
  have hmt : StronglyMeasurable[fullFiltration s] (scaledSquare t) := by
    change StronglyMeasurable (scaledSquare t)
    exact scaledSquare_measurable t
  rw [condExp_of_stronglyMeasurable (fullFiltration.le s) hmt (scaledSquare_integrable t)]
  exact ae_of_all _ (fun ω ↦ mul_le_mul_of_nonneg_right
    (Real.exp_le_exp.mpr (neg_le_neg (NNReal.coe_le_coe.mpr hst))) (sq_nonneg (ω 1)))

private theorem scaledSquare_mean (t : ℝ≥0) :
    (∫ ω, scaledSquare t ω ∂wienerMeasure) = Real.exp (-(t : ℝ)) := by
  unfold scaledSquare
  rw [integral_const_mul, coordinate_second_moment, mul_one]

-- The random initial observable W_1² is unbounded. The actual tail crossing
-- over the noncompact time axis is controlled from the original mean at time 3.
example : wienerMeasure.real {ω | ∃ t : ℝ≥0, 3 ≤ t ∧
    2 ≤ Real.exp (-(t : ℝ)) * ω 1 ^ 2} ≤ Real.exp (-3) / 2 := by
  have h := scaledSquare_supermartingale.ville_continuous_tail scaledSquare_nonneg
    (ae_of_all _ scaledSquare_continuous) 3 (a := 2) (by norm_num)
  rw [scaledSquare_mean] at h
  norm_num at h
  exact h

-- Vanishing actual expectations give almost-sure convergence on the entire
-- continuous time axis, using the proved native supermartingale and tail bound.
example : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
    Tendsto (fun t : ℝ≥0 ↦ Real.exp (-(t : ℝ)) * ω 1 ^ 2) atTop (nhds 0) := by
  have hco : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have hneg : Tendsto (fun t : ℝ≥0 ↦ -(t : ℝ)) atTop atBot := by
    simpa only [neg_one_mul] using hco.const_mul_atTop_of_neg (show (-1 : ℝ) < 0 by norm_num)
  have hmean : Tendsto (fun t : ℝ≥0 ↦ ∫ ω, scaledSquare t ω ∂wienerMeasure) atTop (nhds 0) := by
    simpa only [scaledSquare_mean, Function.comp_def] using Real.tendsto_exp_atBot.comp hneg
  exact scaledSquare_supermartingale.continuous_attraction_of_mean_tendsto_zero
    scaledSquare_nonneg (ae_of_all _ scaledSquare_continuous) hmean

-- Nonzero multiplicative noise gives one original global solution with actual
-- almost-sure continuous-time attraction and actual mean-square convergence.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -1 * x) (fun x ↦ 1 * x) 2 X ∧
      (∀ᵐ ω ∂wienerMeasure, Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (nhds 0)) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (nhds 0) := by
  obtain ⟨X, hX, _hc, hAE, hMS, _hm⟩ :=
    exists_global_wiener_linear_attracting (a := 1) (c := 1) (by norm_num) 2
  exact ⟨X, hX, hAE, hMS⟩

-- Negative initial data and negative noise are included; the same actual
-- solution has the exact original second moment at every time.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -2 * x) (fun x ↦ -1 * x) (-3) X ∧
      (∀ᵐ ω ∂wienerMeasure, Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (nhds 0)) ∧
      ∀ t : ℝ≥0, (∫ ω, X t ω ^ 2 ∂wienerMeasure) = 9 * Real.exp (-3 * (t : ℝ)) := by
  obtain ⟨X, hX, _hc, hAE, _hMS, hm⟩ :=
    exists_global_wiener_linear_attracting (a := 2) (c := -1) (by norm_num) (-3)
  refine ⟨X, hX, hAE, ?_⟩
  intro t
  have h := (hm t).2
  norm_num at h
  simpa only [neg_mul] using h

end GlobalWienerAttractionRegression
