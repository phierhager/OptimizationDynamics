/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.MeanField.Lions
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Original two-atom law derivatives and actual transport paths

The original law has equal atoms at 1 and 3. Its variance is 1, but its second
moment is 5. Actual dilation and translation paths have independently computed
laws and energy polynomials. Their different derivatives check centering and
state-transport differentiation. Native almost-everywhere uniqueness rules out
a probability-weight first variation as a Lions spatial derivative.
-/

noncomputable section
open MeasureTheory OptimizationDynamics.Lions
open ProbabilityTheory (WassersteinTwoProbability)
open scoped ENNReal
namespace OptimizationDynamicsTest.Lions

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
private lemma mean_initial : mean initial = 2 := by
  rw [mean, integral_initial]
  norm_num
private lemma moment_initial : secondMoment initial = 5 := by
  rw [secondMoment, integral_initial]
  norm_num
private lemma variance_initial : variance initial = 1 := by
  rw [variance, moment_initial, mean_initial]
  norm_num

private lemma map_sample (f : ℝ → ℝ) (hf : Measurable f) :
    sample.map f = (1 / 2 : ℝ≥0∞) • Measure.dirac (f 1) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (f 3) := by
  rw [sample, Measure.map_add _ _ hf, Measure.map_smul _ hf.aemeasurable,
    Measure.map_smul _ hf.aemeasurable, Measure.map_dirac, Measure.map_dirac]

private def dilation (t : ℝ) := transportPath initial (identityVariable initial) t
private def translation (t : ℝ) :=
  transportPath initial (Lp.const 2 (initial.toProbabilityMeasure : Measure ℝ) (1 : ℝ)) t

private lemma dilation_law (t : ℝ) :
    ((dilation t).toProbabilityMeasure : Measure ℝ) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 + t) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (3 + 3 * t) := by
  rw [dilation, transportPath_toMeasure]
  change sample.map (fun x ↦ x + t * identityVariable initial x) = _
  have he : (fun x ↦ x + t * identityVariable initial x) =ᵐ[sample] (fun x ↦ x + t * x) := by
    filter_upwards [identityVariable_ae initial] with x hx
    simp only [hx, id_eq]
  rw [Measure.map_congr he]
  simpa only [mul_one, mul_comm] using map_sample (fun x ↦ x + t * x) (by fun_prop)

private lemma translation_law (t : ℝ) :
    ((translation t).toProbabilityMeasure : Measure ℝ) =
      (1 / 2 : ℝ≥0∞) • Measure.dirac (1 + t) +
        (1 / 2 : ℝ≥0∞) • Measure.dirac (3 + t) := by
  rw [translation, transportPath_toMeasure]
  change sample.map (fun x ↦ x + t *
    (Lp.const 2 (initial.toProbabilityMeasure : Measure ℝ) (1 : ℝ)) x) = _
  have he : (fun x ↦ x + t * (Lp.const 2 (initial.toProbabilityMeasure : Measure ℝ) 1) x)
      =ᵐ[sample] (fun x ↦ x + t) := by
    filter_upwards [Lp.coeFn_const 2 (initial.toProbabilityMeasure : Measure ℝ) (1 : ℝ)]
      with x hx
    simp only [hx, Function.const_apply, mul_one]
  rw [Measure.map_congr he]
  exact map_sample (fun x ↦ x + t) (by fun_prop)

private lemma dilation_variance (t : ℝ) : variance (dilation t) = (1 + t) ^ 2 := by
  rw [variance, secondMoment, mean, dilation_law, half_integral, half_integral]
  ring
private lemma translation_variance (t : ℝ) : variance (translation t) = 1 := by
  rw [variance, secondMoment, mean, translation_law, half_integral, half_integral]
  ring
private lemma dilation_secondMoment (t : ℝ) : secondMoment (dilation t) = 5 * (1 + t) ^ 2 := by
  rw [secondMoment, dilation_law, half_integral]
  ring
private lemma translation_secondMoment (t : ℝ) :
    secondMoment (translation t) = 5 + 4 * t + t ^ 2 := by
  rw [secondMoment, translation_law, half_integral]
  ring

example : variance initial = 1 ∧ secondMoment initial = 5 ∧ mean initial = 2 :=
  ⟨variance_initial, moment_initial, mean_initial⟩
example : variance (dilation 1) = 4 ∧ variance (translation 1) = 1 ∧
    secondMoment (dilation 1) = 20 ∧ secondMoment (translation 1) = 10 := by
  rw [dilation_variance, translation_variance, dilation_secondMoment, translation_secondMoment]
  norm_num

-- Different original law functionals have different transported-state derivatives.
example : HasDerivAt (fun t ↦ variance (dilation t)) 2 0 := by
  have hv : HasLionsDerivativeAt variance initial (fun x ↦ 2 * (x - mean initial)) :=
    hasLionsDerivativeAt_variance initial
  have h := HasLionsDerivativeAt.hasDerivAt_transport initial hv (identityVariable initial)
  have hi : (∫ x, 2 * (x - mean initial) * identityVariable initial x
      ∂(initial.toProbabilityMeasure : Measure ℝ)) = 2 := by
    calc
      _ = ∫ x, 2 * (x - 2) * x ∂(initial.toProbabilityMeasure : Measure ℝ) := by
        apply integral_congr_ae
        filter_upwards [identityVariable_ae initial] with x hx
        simp only [hx, id_eq, mean_initial]
      _ = 2 := by rw [integral_initial]; norm_num
  rw [hi] at h
  exact h

example : HasDerivAt (fun t ↦ secondMoment (dilation t)) 10 0 := by
  have h := HasLionsDerivativeAt.hasDerivAt_transport initial
    (hasLionsDerivativeAt_secondMoment initial) (identityVariable initial)
  have hi : (∫ x, 2 * x * identityVariable initial x
      ∂(initial.toProbabilityMeasure : Measure ℝ)) = 10 := by
    calc
      _ = ∫ x, 2 * x * x ∂(initial.toProbabilityMeasure : Measure ℝ) := by
        apply integral_congr_ae
        filter_upwards [identityVariable_ae initial] with x hx
        simp only [hx, id_eq]
      _ = 10 := by rw [integral_initial]; norm_num
  rw [hi] at h
  exact h

example : HasDerivAt (fun t ↦ variance (translation t)) 0 0 := by
  have hv : HasLionsDerivativeAt variance initial (fun x ↦ 2 * (x - mean initial)) :=
    hasLionsDerivativeAt_variance initial
  have h := HasLionsDerivativeAt.hasDerivAt_transport initial hv
    (Lp.const 2 (initial.toProbabilityMeasure : Measure ℝ) (1 : ℝ))
  have hi : (∫ x, 2 * (x - mean initial) *
      (Lp.const 2 (initial.toProbabilityMeasure : Measure ℝ) (1 : ℝ)) x
      ∂(initial.toProbabilityMeasure : Measure ℝ)) = 0 := by
    calc
      _ = ∫ x, 2 * (x - 2) ∂(initial.toProbabilityMeasure : Measure ℝ) := by
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_const 2 (initial.toProbabilityMeasure : Measure ℝ) (1 : ℝ)]
          with x hx
        simp only [hx, Function.const_apply, mul_one, mean_initial]
      _ = 0 := by rw [integral_initial]; norm_num
  rw [hi] at h
  exact h

example (a : ℝ) : variance (WassersteinTwoProbability.dirac (0 : ℝ) a) = 0 := by
  simp [variance, mean, secondMoment, WassersteinTwoProbability.dirac]


example : HasLionsDerivativeAt (fun ν ↦ secondMoment ν + mean ν) initial (fun x ↦ 2 * x + 1) :=
  HasLionsDerivativeAt.add initial (hasLionsDerivativeAt_secondMoment initial)
    (hasLionsDerivativeAt_mean initial)

example : HasLionsDerivativeAt (fun ν ↦ variance ν ^ 2) initial (fun x ↦ 4 * (x - 2)) := by
  have hφ : HasDerivAt (fun y : ℝ ↦ y ^ 2) 2 (variance initial) := by
    rw [variance_initial]
    convert! (hasDerivAt_id (1 : ℝ)).pow 2 using 1
    norm_num
  have hv : HasLionsDerivativeAt variance initial (fun x ↦ 2 * (x - mean initial)) :=
    hasLionsDerivativeAt_variance initial
  have h : HasLionsDerivativeAt (fun ν ↦ variance ν ^ 2) initial
      (fun x ↦ 2 * (2 * (x - mean initial))) := HasLionsDerivativeAt.comp initial hv hφ
  have he : (fun x : ℝ ↦ 2 * (2 * (x - mean initial))) = fun x ↦ 4 * (x - 2) := by
    funext x
    rw [mean_initial]
    ring
  rw [he] at h
  exact h

-- A probability-weight first variation differs from a Lions spatial derivative.
example : ¬ HasLionsDerivativeAt variance initial
    (fun x ↦ x ^ 2 - 2 * mean initial * x) := by
  intro h
  have hv : HasLionsDerivativeAt variance initial (fun x ↦ 2 * (x - mean initial)) :=
    hasLionsDerivativeAt_variance initial
  have he := HasLionsDerivativeAt.unique_ae initial h hv
  change (∀ᵐ x ∂sample, x ^ 2 - 2 * mean initial * x = 2 * (x - mean initial)) at he
  rw [sample, ae_add_measure_iff] at he
  have h1 := (Measure.ae_ennreal_smul_measure_iff (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)).mp he.1
  simp only [ae_dirac_eq, Filter.eventually_pure] at h1
  norm_num [mean_initial] at h1

example (t : ℝ) : dist (translation t) initial ≤ |t| := by
  have h := transportPath_dist_le initial
    (Lp.const 2 (initial.toProbabilityMeasure : Measure ℝ) (1 : ℝ)) t
  simpa [translation, Lp.norm_const] using h

end OptimizationDynamicsTest.Lions
