/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.CommonNoiseLinearQuadratic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Original common-noise populations, progressive controls and physical costs

The native initial law has equal atoms at one and three. Actual conditional
populations have computed moving atoms and variances, and their mean has the
original nondegenerate Wiener law. Its conditional mean differs from the
original unconditional mean. Actual feasible controls and state paths have
computed original expected costs; a zero-control competitor is strictly worse.
Zero noise, terminal weight and duration and the almost-sure initial condition
check the exact scope of the native equilibrium construction.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open OptimizationDynamics OptimizationDynamics.CommonNoiseLQ
open scoped ENNReal NNReal
namespace OptimizationDynamicsTest.CommonNoiseMeanField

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

private lemma law_mid (ω : CommonNoiseLQ.Path) :
    ((population 1 1 1 initial (1 / 2) ω).toProbabilityMeasure : Measure ℝ) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (5 / 4 + ω (1 / 2)) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (11 / 4 + ω (1 / 2)) := by
  rw [population_toMeasure]
  change sample.map _ = _
  rw [map_sample _ (by unfold particle MeanFieldLQ.particle; fun_prop)]
  norm_num [particle, MeanFieldLQ.particle, MeanFieldLQ.riccati, mean_initial]

private lemma law_terminal (ω : CommonNoiseLQ.Path) :
    ((population 1 1 1 initial 1 ω).toProbabilityMeasure : Measure ℝ) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (3 / 2 + ω 1) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (5 / 2 + ω 1) := by
  rw [population_toMeasure]
  change sample.map _ = _
  rw [map_sample _ (by unfold particle MeanFieldLQ.particle; fun_prop)]
  norm_num [particle, MeanFieldLQ.particle, MeanFieldLQ.riccati, mean_initial]

example (ω : CommonNoiseLQ.Path) :
    Lions.mean (population 1 1 1 initial 1 ω) = 2 + ω 1 := by
  rw [population_mean, mean_initial, one_mul]

example (ω : CommonNoiseLQ.Path) :
    Lions.variance (population 1 1 1 initial (1 / 2) ω) = 9 / 16 := by
  rw [Lions.variance, Lions.secondMoment, law_mid, half_integral,
    population_mean, mean_initial]
  ring

example (ω : CommonNoiseLQ.Path) : Lions.variance (population 1 1 1 initial 1 ω) = 1 / 4 := by
  rw [Lions.variance, Lions.secondMoment, law_terminal, half_integral,
    population_mean, mean_initial]
  ring

private lemma mean_law :
    HasLaw (fun ω : CommonNoiseLQ.Path ↦ Lions.mean (population 1 1 1 initial 1 ω) - 2)
      (gaussianReal 0 1) wienerMeasure := by
  simpa only [mean_initial] using centered_mean_hasLaw 1 1 initial (1 : ℝ≥0)

example : wienerMeasure {ω | Lions.mean (population 1 1 1 initial 1 ω) = 2} = 0 := by
  let : NullSingletonClass (gaussianReal 0 (1 : ℝ≥0)) :=
    nullSingletonClass_gaussianReal (by norm_num)
  have he := mean_law.measure_eq (p := fun x : ℝ ↦ x = 0) (measurableSet_singleton 0)
  simpa only [sub_eq_zero, Set.ofPred_eq_eq_singleton, measure_singleton] using he

example : (∫ z, particle 1 1 1 initial 1 z
    ∂(wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ))) = 2 := by
  rw [integral_prod _ (particle_integrable 1 1 1 initial 1)]
  have hi (ω : CommonNoiseLQ.Path) :
      (∫ x, particle 1 1 1 initial 1 (ω, x)
        ∂(initial.toProbabilityMeasure : Measure ℝ)) = 2 + ω 1 := by
    calc
      _ = Lions.mean (population 1 1 1 initial 1 ω) :=
        (integral_population 1 1 1 initial 1 ω id measurable_id).symm
      _ = _ := by rw [population_mean, mean_initial, one_mul]
  simp_rw [hi]
  rw [integral_add (integrable_const 2)
    (isBrownianReal_wienerMeasure.toIsPreBrownianReal.integrable_eval 1),
    isBrownianReal_wienerMeasure.toIsPreBrownianReal.integral_eval 1]
  simp

example : IsStronglyProgressive individualFiltration (rawControl 1 1 initial) :=
  rawControl_progressive 1 1 initial

example : FeasiblePair 1 1 initial (optimalControl 1 1 initial) (particle 1 1 1 initial) :=
  optimal_feasible 1 1 1 initial

example (t : ℝ≥0) (ω : CommonNoiseLQ.Path) :
    rawControl 1 1 initial t (ω, 1) = 1 / 2 ∧
      rawControl 1 1 initial t (ω, 3) = -1 / 2 := by
  norm_num [rawControl, MeanFieldLQ.riccati, mean_initial]

example (ω : CommonNoiseLQ.Path) : particle 1 1 1 initial (1 / 2) (ω, 1) =
    5 / 4 + ω (1 / 2) := by
  norm_num [particle, MeanFieldLQ.particle, MeanFieldLQ.riccati, mean_initial]

example (ω : CommonNoiseLQ.Path) :
    originalCost 1 1 (population 1 1 1 initial) (optimalControl 1 1 initial)
      (particle 1 1 1 initial) (ω, 1) = 1 / 4 := by
  have he := optimal_cost (c := 1) (σ := 1) (by norm_num) (1 : ℝ≥0) initial (ω, 1)
  norm_num [MeanFieldLQ.value, MeanFieldLQ.riccati, mean_initial] at he
  exact he

private lemma expected_optimal :
    (∫ z, originalCost 1 1 (population 1 1 1 initial) (optimalControl 1 1 initial)
      (particle 1 1 1 initial) z
        ∂(wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ))) = 1 / 4 := by
  have he (z : CommonNoiseLQ.Path × ℝ) :
      originalCost 1 1 (population 1 1 1 initial) (optimalControl 1 1 initial)
        (particle 1 1 1 initial) z = MeanFieldLQ.value 1 1 z.2 2 := by
    simpa only [NNReal.coe_one, mean_initial] using
      optimal_cost (c := 1) (σ := 1) (by norm_num) (1 : ℝ≥0) initial z
  have hi := value_integrable 1 (1 : ℝ≥0) initial
  simp only [NNReal.coe_one, mean_initial] at hi
  simp_rw [he]
  rw [integral_prod _ hi]
  simp_rw [integral_initial]
  norm_num [MeanFieldLQ.value, MeanFieldLQ.riccati, mean_initial]

example (A : CommonNoiseLQ.Path × ℝ → MeanFieldLQ.Control 1)
    (Y : ℝ≥0 → CommonNoiseLQ.Path × ℝ → ℝ) (hY : FeasiblePair 1 1 initial A Y)
    (hcost : Integrable (originalCost 1 1 (population 1 1 1 initial) A Y)
      (wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ))) :
    (1 / 4 : ℝ) ≤ ∫ z, originalCost 1 1 (population 1 1 1 initial) A Y z
      ∂(wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ)) := by
  have he := expected_original_cost_minimal (by norm_num : (0 : ℝ) ≤ 1) 1 initial A Y hY hcost
  simp only [NNReal.coe_one] at he
  rwa [expected_optimal] at he

private lemma zero_cost (z : CommonNoiseLQ.Path × ℝ) :
    originalCost 1 1 (population 1 1 1 initial) (optimalControl 0 1 initial)
      (particle 0 1 1 initial) z = (z.2 - 2) ^ 2 / 2 := by
  have he := optimal_controlled_state 0 1 1 initial (le_refl (1 : ℝ≥0)) z
  simp only [NNReal.coe_one] at he
  unfold originalCost
  rw [← he]
  change originalCost 1 1 (population 1 1 1 initial) (optimalControl 0 1 initial)
    (controlledState 1 1 (optimalControl 0 1 initial)) z = _
  have hc := originalCost_controlled 1 1 (1 : ℝ≥0) initial (optimalControl 0 1 initial) z
  simp only [NNReal.coe_one, mean_initial] at hc
  rw [hc]
  change MeanFieldLQ.controlCost 1 ((1 : ℝ≥0) : ℝ) z.2 2
    (optimalControl 0 (1 : ℝ≥0) initial z) = _
  rw [MeanFieldLQ.controlCost_eq (h := ((1 : ℝ≥0) : ℝ)) (by norm_num)]
  norm_num [optimalControl, MeanFieldLQ.optimalControl, MeanFieldLQ.constantControl,
    MeanFieldLQ.riccati, MeanFieldLQ.totalControl, mean_initial]
  ring

private lemma expected_zero :
    (∫ z, originalCost 1 1 (population 1 1 1 initial) (optimalControl 0 1 initial)
      (particle 0 1 1 initial) z
        ∂(wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ))) = 1 / 2 := by
  have hh : MemLp (fun x : ℝ ↦ x - 2) 2 (initial.toProbabilityMeasure : Measure ℝ) :=
    (Lions.memLp_id initial).sub (memLp_const 2)
  have hi := (hh.integrable_sq.div_const 2).comp_snd wienerMeasure
  simp_rw [zero_cost]
  rw [integral_prod _ hi]
  simp_rw [integral_initial]
  norm_num

example : FeasiblePair 1 1 initial (optimalControl 0 1 initial) (particle 0 1 1 initial) ∧
    (∫ z, originalCost 1 1 (population 1 1 1 initial) (optimalControl 1 1 initial)
      (particle 1 1 1 initial) z
        ∂(wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ))) <
      ∫ z, originalCost 1 1 (population 1 1 1 initial) (optimalControl 0 1 initial)
        (particle 0 1 1 initial) z
          ∂(wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ)) := by
  refine ⟨optimal_feasible 0 1 1 initial, ?_⟩
  rw [expected_optimal, expected_zero]
  norm_num

private def zeroPath : CommonNoiseLQ.Path := ⟨fun _ ↦ 0, continuous_const⟩
private def linePath : CommonNoiseLQ.Path := ⟨fun t ↦ (t : ℝ), by fun_prop⟩
private def onePath : CommonNoiseLQ.Path := ⟨fun _ ↦ 1, continuous_const⟩

example : ((population 1 1 1 initial 1 zeroPath).toProbabilityMeasure : Measure ℝ) (Iio 2) =
    (1 / 2 : ℝ≥0∞) := by
  rw [law_terminal]
  norm_num [zeroPath, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iio]

example : ((population 1 1 1 initial 1 linePath).toProbabilityMeasure : Measure ℝ) (Iio 2) = 0 := by
  rw [law_terminal]
  norm_num [linePath, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply' _ measurableSet_Iio]

example (t : ℝ≥0) :
    (fun z : CommonNoiseLQ.Path × ℝ ↦
      ((population 1 1 1 initial t z.1).toProbabilityMeasure : Measure ℝ).real (Iio 2))
      =ᵐ[wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ)]
        (wienerMeasure.prod (initial.toProbabilityMeasure : Measure ℝ))[
          fun z ↦ (Iio (2 : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (particle 1 1 1 initial t z)
            | commonSigma t] := by
  let φ : ℝ → ℝ := (Iio 2).indicator (fun _ ↦ 1)
  have hm : Measurable φ := measurable_const.indicator measurableSet_Iio
  have hb (x : ℝ) : |φ x| ≤ 1 := by
    by_cases hx : x ∈ Iio (2 : ℝ) <;> simp [φ, hx]
  have he := conditional_population 1 1 1 initial t φ hm 1 hb
  simpa only [φ, integral_indicator measurableSet_Iio, setIntegral_const,
    smul_eq_mul, mul_one] using he

example : ∀ᵐ ω ∂wienerMeasure, population 1 1 1 initial 0 ω = initial :=
  population_initial 1 1 1 initial

example : population 1 1 1 initial 0 onePath ≠ initial := by
  intro h
  have he := congrArg Lions.mean h
  rw [population_mean, mean_initial] at he
  norm_num [onePath] at he

example (c T : ℝ) (t : ℝ≥0) (ω : CommonNoiseLQ.Path) :
    population c T 0 initial t ω = MeanFieldLQ.population c T initial t := by
  simp [population, stateVariable, MeanFieldLQ.population, Lions.transportPath]

example (ω : CommonNoiseLQ.Path) :
    originalCost 0 1 (population 0 1 1 initial) (optimalControl 0 1 initial)
      (particle 0 1 1 initial) (ω, 1) = 0 := by
  have he := optimal_cost (c := 0) (σ := 1) (by norm_num) (1 : ℝ≥0) initial (ω, 1)
  norm_num [MeanFieldLQ.value, MeanFieldLQ.riccati] at he
  exact he

example (ω : CommonNoiseLQ.Path) :
    originalCost 1 0 (population 1 0 1 initial) (optimalControl 1 0 initial)
      (particle 1 0 1 initial) (ω, 1) = 1 / 2 := by
  have he := optimal_cost (c := 1) (σ := 1) (by norm_num) (0 : ℝ≥0) initial (ω, 1)
  norm_num [MeanFieldLQ.value, MeanFieldLQ.riccati, mean_initial] at he
  exact he

end OptimizationDynamicsTest.CommonNoiseMeanField
