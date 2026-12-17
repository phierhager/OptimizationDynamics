/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.FirstOrderLinearQuadratic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Original finite-horizon controls, moving populations and master values

The original real initial law has equal atoms at one and three. Actual native
control states and population laws give changing second moments with preserved
mean two. The native value and its space, time and coherent law derivatives
have independently evaluated rational values. An actual compactly supported
Schwartz test checks the nonzero weak Fokker–Planck derivative. Native law-
derivative uniqueness rejects an extra spatial factor in the master derivative.

A nonconstant native ramp control has the optimal terminal state but strictly
larger original integrated kinetic cost. Zero terminal weight and zero duration
check the endpoint hypotheses.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open OptimizationDynamics OptimizationDynamics.MeanFieldLQ
open scoped ENNReal SchwartzMap
namespace OptimizationDynamicsTest.FirstOrderMeanField
private def sample : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 1 + (1 / 2 : ℝ≥0∞) • Measure.dirac 3
private lemma half_sum : (2 : ℝ≥0∞)⁻¹ + 2⁻¹ = 1 := by
  simpa only [one_div] using ENNReal.add_halves (1 : ℝ≥0∞)
private instance : IsProbabilityMeasure sample := ⟨by norm_num [sample]; exact half_sum⟩
private lemma second_moment : (∫⁻ x, edist x (0 : ℝ) ^ 2 ∂sample) = 5 := by
  norm_num [sample, lintegral_add_measure, lintegral_smul_measure, edist_dist, Real.dist_eq]
  calc
    _ = ((2 : ℝ≥0∞)⁻¹ + 2⁻¹) * 5 := by ring
    _ = 5 := by rw [half_sum, one_mul]
private def initial : WassersteinTwoProbability (0 : ℝ) :=
  ⟨sample.toProbabilityMeasure, by
    change (∫⁻ x, edist x 0 ^ 2 ∂sample) < ∞
    rw [second_moment]
    norm_num⟩
private lemma half_integral (f : ℝ → ℝ) (a b : ℝ) :
    (∫ x, f x ∂((1 / 2 : ℝ≥0∞) • Measure.dirac a +
      (1 / 2 : ℝ≥0∞) • Measure.dirac b)) = f a / 2 + f b / 2 := by
  have ha : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac a) :=
    (integrable_dirac (by finiteness) : Integrable f (Measure.dirac a)).smul_measure (by norm_num)
  have hb : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac b) :=
    (integrable_dirac (by finiteness) : Integrable f (Measure.dirac b)).smul_measure (by norm_num)
  rw [integral_add_measure ha hb, integral_smul_measure, integral_smul_measure]
  norm_num
  ring
private lemma integral_initial (f : ℝ → ℝ) :
    (∫ x, f x ∂(initial.toProbabilityMeasure : Measure ℝ)) = f 1 / 2 + f 3 / 2 :=
  half_integral f 1 3
private lemma mean_initial : Lions.mean initial = 2 := by
  rw [Lions.mean, integral_initial]
  norm_num
private lemma map_sample (f : ℝ → ℝ) (hf : Measurable f) :
    sample.map f = (1 / 2 : ℝ≥0∞) • Measure.dirac (f 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (f 3) := by
  rw [sample, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac, Measure.map_dirac]
private lemma actual_population (t : ℝ) :
    ((population 1 1 initial t).toProbabilityMeasure : Measure ℝ) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 + t / 2) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (3 - t / 2) := by
  rw [population_toMeasure]
  change sample.map (particle 1 1 initial t) = _
  rw [map_sample _ (by change Measurable (fun v : ℝ ↦
    v - t * riccati 1 1 * (v - Lions.mean initial)); fun_prop)]
  have h₁ : particle 1 1 initial t 1 = 1 + t / 2 := by
    simp only [particle, mean_initial]
    norm_num [riccati]
    ring
  have h₃ : particle 1 1 initial t 3 = 3 - t / 2 := by
    simp only [particle, mean_initial]
    norm_num [riccati]
    ring
  rw [h₁, h₃]
private lemma integral_population (t : ℝ) (f : ℝ → ℝ) :
    (∫ x, f x ∂((population 1 1 initial t).toProbabilityMeasure : Measure ℝ)) =
      f (1 + t / 2) / 2 + f (3 - t / 2) / 2 := by
  rw [actual_population]
  exact half_integral _ _ _

example : ((population 1 1 initial (1 / 2)).toProbabilityMeasure : Measure ℝ) =
    (1 / 2 : ℝ≥0∞) • Measure.dirac (5 / 4) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (11 / 4) := by
  rw [actual_population]
  norm_num
example : Lions.mean (population 1 1 initial (1 / 2)) = 2 := by
  rw [population_mean, mean_initial]
example : Lions.secondMoment (population 1 1 initial (1 / 2)) = 73 / 16 := by
  rw [Lions.secondMoment, integral_population]
  norm_num
example : Lions.variance (population 1 1 initial 1) = 1 / 4 := by
  rw [Lions.variance, Lions.secondMoment, integral_population, population_mean, mean_initial]
  norm_num
example : population 1 1 initial 1 ≠ initial := by
  intro he
  have hm := congrArg Lions.secondMoment he
  rw [Lions.secondMoment, integral_population, Lions.secondMoment, integral_initial] at hm
  norm_num at hm

example : optimalControl 1 1 1 (Lions.mean initial) = constantControl 1 (1 / 2) := by
  norm_num [optimalControl, riccati, mean_initial]
example : optimalControl 1 1 3 (Lions.mean initial) = constantControl 1 (-1 / 2) := by
  norm_num [optimalControl, riccati, mean_initial]
example : trajectory 1 1 (optimalControl 1 1 1 (Lions.mean initial)) (1 / 2) = 5 / 4 := by
  rw [particle_trajectory (by norm_num) (by norm_num)]
  norm_num [particle, riccati, mean_initial]
example : controlCost 1 1 1 (Lions.mean (population 1 1 initial 1))
    (optimalControl 1 1 1 (Lions.mean initial)) = 1 / 4 := by
  rw [equilibrium_optimal_control (by norm_num) (by norm_num)]
  norm_num [masterValue, value, riccati, mean_initial]
example (a : Control 1) (y : ℝ → ℝ) (hy : AbsolutelyContinuousOnInterval y 0 1)
    (h0 : y 0 = 1)
    (hdy : ∀ᵐ s ∂volume, s ∈ Icc (0 : ℝ) 1 → HasDerivAt y (a s) s) :
    (1 / 4 : ℝ) ≤ (1 / 2 : ℝ) * (∫ s, a s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1))) +
      (1 / 2 : ℝ) * (y 1 - 2) ^ 2 := by
  have he := equilibrium_deviation (by norm_num : 0 ≤ (1 : ℝ))
    (by norm_num : 0 ≤ (1 : ℝ)) initial 1 a hy h0 hdy
  norm_num [masterValue, value, riccati, mean_initial, population_mean] at he
  exact he

example : masterValue 1 1 (1 / 2) 4 initial = 4 / 3 := by
  norm_num [masterValue, value, riccati, mean_initial]
example : HasDerivAt (fun s ↦ masterValue 1 1 s 4 initial) (8 / 9) (1 / 2) := by
  have he := hasDerivAt_value_time (by norm_num : 0 ≤ (1 : ℝ))
    (by norm_num : (1 / 2 : ℝ) ≤ 1) 4 (Lions.mean initial)
  norm_num [masterValue, riccati, mean_initial] at he ⊢
  exact he
example : HasDerivAt (fun z ↦ masterValue 1 1 (1 / 2) z initial) (4 / 3) 4 := by
  have he := hasDerivAt_value_space 1 (1 - 1 / 2) 4 (Lions.mean initial)
  norm_num [masterValue, riccati, mean_initial] at he ⊢
  exact he
example : Lions.HasLionsDerivativeAt (masterValue 1 1 (1 / 2) 4) initial
    (fun _ ↦ -(4 / 3 : ℝ)) := by
  convert! masterValue_lions_derivative 1 1 (1 / 2) 4 initial using 1
  funext v
  norm_num [masterLawDerivative, riccati, mean_initial]
example : (∫ v, masterLawDerivative 1 1 (1 / 2) 4 (population 1 1 initial (1 / 2)) v *
    feedback 1 1 (1 / 2) v (population 1 1 initial (1 / 2))
      ∂((population 1 1 initial (1 / 2)).toProbabilityMeasure : Measure ℝ)) = 0 :=
  master_transport_zero _ _ _ _ _
example : (∫ v, (-(4 / 3 : ℝ) * v) * feedback 1 1 (1 / 2) v
    (population 1 1 initial (1 / 2))
      ∂((population 1 1 initial (1 / 2)).toProbabilityMeasure : Measure ℝ)) = 1 / 2 := by
  rw [integral_population]
  norm_num [feedback, population_mean, mean_initial, riccati]

private def bump : ContDiffBump (0 : ℝ) := ⟨4, 5, by norm_num, by norm_num⟩
private def momentTest : 𝓢(ℝ, ℝ) :=
  (bump.hasCompactSupport.mul_left (f := fun v : ℝ ↦ v ^ 2)).toSchwartzMap
    ((contDiff_id.pow 2).mul bump.contDiff)
private lemma momentTest_eq {v : ℝ} (hv : |v| < 4) : momentTest v = v ^ 2 := by
  change v ^ 2 * bump v = v ^ 2
  rw [bump.one_of_mem_closedBall (by simpa [Metric.mem_closedBall, Real.dist_eq, bump] using hv.le),
    mul_one]
private lemma momentTest_deriv {v : ℝ} (hv : |v| < 4) : deriv momentTest v = 2 * v := by
  have hb : bump =ᶠ[𝓝 v] (fun _ ↦ (1 : ℝ)) :=
    bump.eventuallyEq_one_of_mem_ball (by simpa [Metric.mem_ball, Real.dist_eq, bump] using hv)
  have he : (momentTest : ℝ → ℝ) =ᶠ[𝓝 v] (fun r ↦ r ^ 2) := by
    filter_upwards [hb] with r hr
    change r ^ 2 * bump r = r ^ 2
    rw [hr, mul_one]
  rw [he.deriv_eq]
  convert! ((hasDerivAt_id v).pow 2).deriv using 1
  norm_num

example : (∫ v, momentTest v
    ∂((population 1 1 initial (1 / 2)).toProbabilityMeasure : Measure ℝ)) = 73 / 16 := by
  rw [integral_population]
  norm_num only [show (1 : ℝ) + (1 / 2) / 2 = 5 / 4 by norm_num,
    show (3 : ℝ) - (1 / 2) / 2 = 11 / 4 by norm_num,
    momentTest_eq (by norm_num : |(5 / 4 : ℝ)| < 4),
    momentTest_eq (by norm_num : |(11 / 4 : ℝ)| < 4)]

example : HasDerivAt (fun t ↦ ∫ v, momentTest v
    ∂((population 1 1 initial t).toProbabilityMeasure : Measure ℝ)) (-3 / 4) (1 / 2) := by
  have he := fokker_planck (by norm_num : 0 ≤ (1 : ℝ))
    (by norm_num : 0 ≤ (1 : ℝ)) (by norm_num : (1 / 2 : ℝ) ≤ 1) initial momentTest
  convert! he using 1
  rw [integral_population]
  norm_num [feedback, population_mean, mean_initial, riccati,
    momentTest_deriv (by norm_num : |(5 / 4 : ℝ)| < 4),
    momentTest_deriv (by norm_num : |(11 / 4 : ℝ)| < 4)]

example : ¬ Lions.HasLionsDerivativeAt (masterValue 1 1 (1 / 2) 4)
    (population 1 1 initial (1 / 2)) (fun v ↦ -(4 / 3 : ℝ) * v) := by
  intro hw
  have he := Lions.HasLionsDerivativeAt.unique_ae (population 1 1 initial (1 / 2)) hw
    (masterValue_lions_derivative 1 1 (1 / 2) 4 (population 1 1 initial (1 / 2)))
  change (∀ᵐ v ∂((population 1 1 initial (1 / 2)).toProbabilityMeasure : Measure ℝ),
    -(4 / 3 : ℝ) * v = masterLawDerivative 1 1 (1 / 2) 4
      (population 1 1 initial (1 / 2)) v) at he
  rw [actual_population, ae_add_measure_iff] at he
  have ha := (Measure.ae_ennreal_smul_measure_iff (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)).mp he.1
  simp only [ae_dirac_eq, Filter.eventually_pure] at ha
  norm_num [masterLawDerivative, riccati, population_mean, mean_initial] at ha

private lemma ramp_memLp : MemLp (fun s : ℝ ↦ s) 2 (volume.restrict (Icc (0 : ℝ) 1)) := by
  apply MemLp.of_bound (by fun_prop) 1
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa only [Real.norm_eq_abs, abs_of_nonneg hs.1] using hs.2
private def ramp : Control 1 := ramp_memLp.toLp (fun s : ℝ ↦ s)
private lemma ramp_ae : ramp =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] (fun s : ℝ ↦ s) :=
  ramp_memLp.coeFn_toLp
private lemma integral_ramp : totalControl 1 ramp = 1 / 2 := by
  rw [totalControl_apply, integral_congr_ae ramp_ae]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1),
    integral_id]
  norm_num
private lemma norm_ramp_sq : ‖ramp‖ ^ 2 = 1 / 3 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  have he : (∫ s, inner ℝ (ramp s) (ramp s) ∂(volume.restrict (Icc (0 : ℝ) 1))) =
      ∫ s, s ^ 2 ∂(volume.restrict (Icc (0 : ℝ) 1)) := by
    apply integral_congr_ae
    filter_upwards [ramp_ae] with s hs
    simp only [hs, Real.inner_apply, pow_two]
  rw [he, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1), integral_pow]
  norm_num
private lemma ramp_trajectory {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    trajectory 1 1 ramp t = 1 + t ^ 2 / 2 := by
  rw [trajectory]
  have ha := (ae_restrict_iff' measurableSet_Icc).mp ramp_ae
  have he : (∫ s in 0..t, ramp s) = ∫ s in (0 : ℝ)..t, s := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [ha] with s hs hmem
    rw [uIoc_of_le ht.1] at hmem
    exact hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
  rw [he, integral_id]
  norm_num
example : trajectory 1 1 ramp (1 / 2) = 9 / 8 := by
  rw [ramp_trajectory (by norm_num : (1 / 2 : ℝ) ∈ Icc 0 1)]
  norm_num
example : trajectory 1 1 ramp 1 = 3 / 2 := by
  rw [ramp_trajectory (by norm_num : (1 : ℝ) ∈ Icc 0 1)]
  norm_num
example : controlCost 1 1 1 (Lions.mean (population 1 1 initial 1)) ramp = 7 / 24 := by
  rw [population_mean, mean_initial, controlCost_eq (by norm_num), norm_ramp_sq, integral_ramp]
  norm_num
example : controlCost 1 1 1 (Lions.mean initial) ramp -
    controlCost 1 1 1 (Lions.mean initial)
      (optimalControl 1 1 1 (Lions.mean initial)) = 1 / 24 := by
  rw [controlCost_optimal (by norm_num) (by norm_num), mean_initial,
    controlCost_eq (by norm_num), norm_ramp_sq, integral_ramp]
  norm_num [value, riccati]
example : population 0 1 initial (1 / 2) = initial := by
  simp only [population, velocityVariable, riccati, zero_div, neg_zero, zero_smul,
    Lions.transportPath, Lions.affineRV, smul_zero, add_zero, Lions.law_identityVariable]
example : controlCost 0 1 7 2 (optimalControl 0 1 7 2) = 0 := by
  rw [controlCost_optimal (by norm_num) (by norm_num)]
  norm_num [value, riccati]
example : controlCost 1 0 3 2 (optimalControl 1 0 3 2) = 1 / 2 := by
  rw [controlCost_optimal (by norm_num) (by norm_num)]
  norm_num [value, riccati]

end OptimizationDynamicsTest.FirstOrderMeanField
