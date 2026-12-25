/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity
public import OptimizationDynamics.Operator.Tikhonov
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.MeanInequalities
import OptimizationDynamics.Meta.Provenance

/-!
# Bayesian Inverse Problems: Well-Posedness, Hellinger Stability, and Gaussian Conjugacy

This module formalizes the abstract Bayesian approach to inverse problems following Stuart (2010),
*Acta Numerica*:

- **Radon–Nikodym Bayesian posterior** for arbitrary probability priors `μ₀` on a measurable space
  `U`: `bayesNorm`, `bayesDensity`, `bayesPosterior`, strict positivity and finiteness of the
  normalization constant (`bayesNorm_pos`, `bayesDensity_integrable`), probability measure property
  (`isProbabilityMeasure_bayesPosterior`), and expectation formula (`integral_bayesPosterior_eq`).
- **Hellinger distance and expectation Lipschitz stability** (Stuart 2010, Lemma 6.14):
  `hellingerDistSq`, `hellingerDist`, symmetry, nonnegativity, upper bound `≤ 1`, and
  `hellingerDist_expectation_lip`:
  `|∫ f ρ₁ dμ₀ - ∫ f ρ₂ dμ₀| ≤ 2 * √(∫ f² ρ₁ + ∫ f² ρ₂) * d_H(ρ₁, ρ₂)`.
- **Stuart's well-posedness theorem** (Stuart 2010, Theorem 4.1 / 6.31):
  under a lower bound `-M₀ ≤ Φ(u; y)` and Lipschitzness `|Φ(u; y₁) - Φ(u; y₂)| ≤ M(u) ‖y₁ - y₂‖`
  with `M ∈ L²(μ₀)`, proves `bayesNorm_lip_bound`, `stuart_hellinger_lip_sq`,
  `stuart_hellinger_wellposed` (`d_H(μ^{y₁}, μ^{y₂}) ≤ C ‖y₁ - y₂‖`), and
  `stuart_expectation_wellposed` (`|E_{μ^{y₁}}[f] - E_{μ^{y₂}}[f]| ≤ C_f ‖y₁ - y₂‖`).
- **Conjugate 1D Gaussian linear-inverse posterior and Tikhonov MAP bridge**:
  `linearPotential`, `gaussPostVar`, `gaussPostMean`, `gaussian_conjugate_square_completion`,
  `bayesPosterior_gaussian_linear_eq`, and `gaussPostMean_zero_eq_tikhonovSol` (connecting directly
  to `OptimizationDynamics.InverseProblems.tikhonovSol`).

Standard background references include Stuart (2010), *Inverse problems: A Bayesian perspective*,
*Acta Numerica* 19, 451–559, and Dashti & Stuart (2017).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real
open scoped ENNReal NNReal

namespace OptimizationDynamics.InverseProblems.Bayesian

section RadonNikodymPosterior

variable {U : Type*} [MeasurableSpace U]

/-- Normalization constant `Z(Φ) = ∫ exp(-Φ(u)) dμ₀(u)`. -/
def bayesNorm (μ₀ : Measure U) (Φ : U → ℝ) : ℝ :=
  ∫ u, exp (-Φ u) ∂μ₀

/-- Normalized Radon–Nikodym density `ρ(u) = Z(Φ)⁻¹ exp(-Φ(u))` with respect to `μ₀`. -/
def bayesDensity (μ₀ : Measure U) (Φ : U → ℝ) (u : U) : ℝ :=
  (bayesNorm μ₀ Φ)⁻¹ * exp (-Φ u)

/-- Bayesian posterior measure `dμ^Φ = Z(Φ)⁻¹ exp(-Φ(u)) dμ₀(u)`. -/
def bayesPosterior (μ₀ : Measure U) (Φ : U → ℝ) : Measure U :=
  μ₀.withDensity fun u ↦ ENNReal.ofReal (bayesDensity μ₀ Φ u)

/-- Strict positivity of `bayesNorm μ₀ Φ` whenever `μ₀` is a probability measure and
`exp(-Φ) ∈ L¹(μ₀)`. -/
@[main_result, folklore]
theorem bayesNorm_pos (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ : U → ℝ} (hint : Integrable (fun u ↦ exp (-Φ u)) μ₀) :
    0 < bayesNorm μ₀ Φ := by
  unfold bayesNorm
  rw [integral_pos_iff_support_of_nonneg (fun u ↦ (exp_pos _).le) hint]
  have hsupp : Function.support (fun u ↦ exp (-Φ u)) = univ := by
    ext u; simp [(exp_pos _).ne']
  rw [hsupp, measure_univ]
  exact one_pos

/-- Finiteness and integrability of `exp(-Φ)` whenever `Φ` is measurable and bounded below. -/
lemma integrable_exp_neg_of_bddBelow (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ : U → ℝ} {M₀ : ℝ} (hmeas : Measurable Φ) (hlow : ∀ u, -M₀ ≤ Φ u) :
    Integrable (fun u ↦ exp (-Φ u)) μ₀ := by
  refine (integrable_const (exp M₀)).mono' hmeas.neg.exp.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun u ↦ ?_
  rw [Real.norm_eq_abs, abs_of_pos (exp_pos _)]
  exact exp_le_exp.mpr (by linarith [hlow u])

lemma bayesDensity_nonneg (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ : U → ℝ} (hint : Integrable (fun u ↦ exp (-Φ u)) μ₀) (u : U) :
    0 ≤ bayesDensity μ₀ Φ u :=
  mul_nonneg (inv_nonneg.mpr (bayesNorm_pos μ₀ hint).le) (exp_pos _).le

lemma bayesDensity_integrable (μ₀ : Measure U) {Φ : U → ℝ}
    (hint : Integrable (fun u ↦ exp (-Φ u)) μ₀) :
    Integrable (bayesDensity μ₀ Φ) μ₀ :=
  hint.const_mul (bayesNorm μ₀ Φ)⁻¹

lemma integral_bayesDensity_eq_one (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ : U → ℝ} (hint : Integrable (fun u ↦ exp (-Φ u)) μ₀) :
    ∫ u, bayesDensity μ₀ Φ u ∂μ₀ = 1 := by
  unfold bayesDensity
  rw [integral_const_mul]
  exact inv_mul_cancel₀ (bayesNorm_pos μ₀ hint).ne'

/-- **The Bayesian posterior is a probability measure** for any probability prior `μ₀` and
potential `Φ` with `exp(-Φ) ∈ L¹(μ₀)`. -/
@[main_result, folklore]
theorem isProbabilityMeasure_bayesPosterior (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ : U → ℝ} (hint : Integrable (fun u ↦ exp (-Φ u)) μ₀) :
    IsProbabilityMeasure (bayesPosterior μ₀ Φ) where
  measure_univ := by
    unfold bayesPosterior
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hnn : ∀ᵐ u ∂μ₀, 0 ≤ bayesDensity μ₀ Φ u :=
      Filter.Eventually.of_forall (bayesDensity_nonneg μ₀ hint)
    rw [← ofReal_integral_eq_lintegral_ofReal (bayesDensity_integrable μ₀ hint) hnn,
      integral_bayesDensity_eq_one μ₀ hint, ENNReal.ofReal_one]

/-- Posterior expectation formula `∫ f dμ^Φ = ∫ f(u) ρ(u) dμ₀(u)`. -/
lemma integral_bayesPosterior_eq (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ : U → ℝ} {f : U → ℝ}
    (hint : Integrable (fun u ↦ exp (-Φ u)) μ₀) :
    ∫ u, f u ∂bayesPosterior μ₀ Φ = ∫ u, bayesDensity μ₀ Φ u • f u ∂μ₀ := by
  unfold bayesPosterior
  have hmeas : AEMeasurable (fun u ↦ ENNReal.ofReal (bayesDensity μ₀ Φ u)) μ₀ :=
    (bayesDensity_integrable μ₀ hint).aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ u ∂μ₀, ENNReal.ofReal (bayesDensity μ₀ Φ u) < ⊤ :=
    Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hmeas hlt]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (bayesDensity_nonneg μ₀ hint u)]

end RadonNikodymPosterior

section HellingerDistance

variable {U : Type*} [MeasurableSpace U]

/-- Squared Hellinger distance between two densities `ρ₁, ρ₂ ≥ 0` relative to `μ₀`:
`d_H²(ρ₁, ρ₂) = (1 / 2) ∫ (√ρ₁(u) - √ρ₂(u))² dμ₀(u)`. -/
def hellingerDistSq (μ₀ : Measure U) (ρ₁ ρ₂ : U → ℝ) : ℝ :=
  (1 / 2) * ∫ u, (√(ρ₁ u) - √(ρ₂ u)) ^ 2 ∂μ₀

/-- Hellinger distance `d_H(ρ₁, ρ₂) = √(d_H²(ρ₁, ρ₂))`. -/
def hellingerDist (μ₀ : Measure U) (ρ₁ ρ₂ : U → ℝ) : ℝ :=
  √(hellingerDistSq μ₀ ρ₁ ρ₂)

lemma hellingerDistSq_nonneg (μ₀ : Measure U) (ρ₁ ρ₂ : U → ℝ) :
    0 ≤ hellingerDistSq μ₀ ρ₁ ρ₂ :=
  mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _)

lemma hellingerDistSq_self (μ₀ : Measure U) (ρ : U → ℝ) :
    hellingerDistSq μ₀ ρ ρ = 0 := by
  simp [hellingerDistSq]

lemma hellingerDistSq_symm (μ₀ : Measure U) (ρ₁ ρ₂ : U → ℝ) :
    hellingerDistSq μ₀ ρ₁ ρ₂ = hellingerDistSq μ₀ ρ₂ ρ₁ := by
  unfold hellingerDistSq
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)

lemma hellingerDist_nonneg (μ₀ : Measure U) (ρ₁ ρ₂ : U → ℝ) :
    0 ≤ hellingerDist μ₀ ρ₁ ρ₂ :=
  Real.sqrt_nonneg _

lemma hellingerDist_self (μ₀ : Measure U) (ρ : U → ℝ) :
    hellingerDist μ₀ ρ ρ = 0 := by
  simp [hellingerDist, hellingerDistSq_self]

lemma hellingerDist_symm (μ₀ : Measure U) (ρ₁ ρ₂ : U → ℝ) :
    hellingerDist μ₀ ρ₁ ρ₂ = hellingerDist μ₀ ρ₂ ρ₁ := by
  rw [hellingerDist, hellingerDist, hellingerDistSq_symm]

/-- For probability densities `ρ₁, ρ₂ ≥ 0` with `∫ ρ₁ = ∫ ρ₂ = 1`, `d_H²(ρ₁, ρ₂) ≤ 1`. -/
theorem hellingerDistSq_le_one (μ₀ : Measure U) {ρ₁ ρ₂ : U → ℝ}
    (h1_nn : ∀ u, 0 ≤ ρ₁ u) (h2_nn : ∀ u, 0 ≤ ρ₂ u)
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (h1_one : ∫ u, ρ₁ u ∂μ₀ = 1) (h2_one : ∫ u, ρ₂ u ∂μ₀ = 1) :
    hellingerDistSq μ₀ ρ₁ ρ₂ ≤ 1 := by
  have hpt : ∀ u, (√(ρ₁ u) - √(ρ₂ u)) ^ 2 ≤ ρ₁ u + ρ₂ u := fun u ↦ by
    have hs1 : √(ρ₁ u) ^ 2 = ρ₁ u := Real.sq_sqrt (h1_nn u)
    have hs2 : √(ρ₂ u) ^ 2 = ρ₂ u := Real.sq_sqrt (h2_nn u)
    have hprod : 0 ≤ √(ρ₁ u) * √(ρ₂ u) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hsum_int : Integrable (fun u ↦ ρ₁ u + ρ₂ u) μ₀ := h1_int.add h2_int
  have hsq1_m : AEStronglyMeasurable (fun u ↦ √(ρ₁ u)) μ₀ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h1_int.aestronglyMeasurable
  have hsq2_m : AEStronglyMeasurable (fun u ↦ √(ρ₂ u)) μ₀ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h2_int.aestronglyMeasurable
  have hsq_int : Integrable (fun u ↦ (√(ρ₁ u) - √(ρ₂ u)) ^ 2) μ₀ := by
    refine hsum_int.mono' ((hsq1_m.sub hsq2_m).pow 2) (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hpt u
  unfold hellingerDistSq
  calc (1 / 2) * ∫ u, (√(ρ₁ u) - √(ρ₂ u)) ^ 2 ∂μ₀
      ≤ (1 / 2) * ∫ u, (ρ₁ u + ρ₂ u) ∂μ₀ :=
        mul_le_mul_of_nonneg_left (integral_mono hsq_int hsum_int hpt) (by norm_num)
    _ = (1 / 2) * (∫ u, ρ₁ u ∂μ₀ + ∫ u, ρ₂ u ∂μ₀) := by rw [integral_add h1_int h2_int]
    _ = 1 := by rw [h1_one, h2_one]; norm_num

/-- **Hellinger Lipschitz bound for observable expectations** (Stuart 2010, Lemma 6.14):
for any `f : U → ℝ` with `f² ρ₁, f² ρ₂ ∈ L¹(μ₀)`,
`|∫ f ρ₁ dμ₀ - ∫ f ρ₂ dμ₀| ≤ 2 * √(∫ f² ρ₁ + ∫ f² ρ₂) * d_H(ρ₁, ρ₂)`. -/
@[main_result, folklore]
theorem hellingerDist_expectation_lip (μ₀ : Measure U) {ρ₁ ρ₂ f : U → ℝ}
    (h1_nn : ∀ u, 0 ≤ ρ₁ u) (h2_nn : ∀ u, 0 ≤ ρ₂ u)
    (h1_int : Integrable ρ₁ μ₀) (h2_int : Integrable ρ₂ μ₀)
    (hf1_int : Integrable (fun u ↦ f u * ρ₁ u) μ₀)
    (hf2_int : Integrable (fun u ↦ f u * ρ₂ u) μ₀)
    (hsq1_int : Integrable (fun u ↦ f u ^ 2 * ρ₁ u) μ₀)
    (hsq2_int : Integrable (fun u ↦ f u ^ 2 * ρ₂ u) μ₀)
    (hf_meas : AEStronglyMeasurable f μ₀) :
    |∫ u, f u * ρ₁ u ∂μ₀ - ∫ u, f u * ρ₂ u ∂μ₀| ≤
      2 * √(∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) *
        hellingerDist μ₀ ρ₁ ρ₂ := by
  let a : U → ℝ := fun u ↦ |f u| * (√(ρ₁ u) + √(ρ₂ u))
  let b : U → ℝ := fun u ↦ |√(ρ₁ u) - √(ρ₂ u)|
  have ha_sq : ∀ u, a u ^ 2 ≤ 2 * (f u ^ 2 * ρ₁ u + f u ^ 2 * ρ₂ u) := fun u ↦ by
    dsimp [a]
    have hs1 : √(ρ₁ u) ^ 2 = ρ₁ u := Real.sq_sqrt (h1_nn u)
    have hs2 : √(ρ₂ u) ^ 2 = ρ₂ u := Real.sq_sqrt (h2_nn u)
    have hf2 : |f u| ^ 2 = f u ^ 2 := sq_abs (f u)
    nlinarith [sq_nonneg (√(ρ₁ u) - √(ρ₂ u)), sq_nonneg (f u)]
  have hb_sq : ∀ u, b u ^ 2 = (√(ρ₁ u) - √(ρ₂ u)) ^ 2 := fun u ↦ sq_abs _
  have hsum_int : Integrable (fun u ↦ 2 * (f u ^ 2 * ρ₁ u + f u ^ 2 * ρ₂ u)) μ₀ :=
    (hsq1_int.add hsq2_int).const_mul 2
  have hsq1_m : AEStronglyMeasurable (fun u ↦ √(ρ₁ u)) μ₀ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h1_int.aestronglyMeasurable
  have hsq2_m : AEStronglyMeasurable (fun u ↦ √(ρ₂ u)) μ₀ :=
    Real.continuous_sqrt.comp_aestronglyMeasurable h2_int.aestronglyMeasurable
  have ha_m : AEStronglyMeasurable a μ₀ := hf_meas.norm.mul (hsq1_m.add hsq2_m)
  have hb_m : AEStronglyMeasurable b μ₀ := (hsq1_m.sub hsq2_m).norm
  have ha_memLp : MemLp a 2 μ₀ := by
    refine (memLp_two_iff_integrable_sq ha_m).mpr ?_
    refine hsum_int.mono' (ha_m.pow 2) (Filter.Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact ha_sq u
  have hb_memLp : MemLp b 2 μ₀ := by
    refine (memLp_two_iff_integrable_sq hb_m).mpr ?_
    refine (h1_int.add h2_int).mono' (hb_m.pow 2) (Filter.Eventually.of_forall fun u ↦ ?_)
    dsimp only [Pi.add_apply]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hb_sq u]
    have hs1 : √(ρ₁ u) ^ 2 = ρ₁ u := Real.sq_sqrt (h1_nn u)
    have hs2 : √(ρ₂ u) ^ 2 = ρ₂ u := Real.sq_sqrt (h2_nn u)
    have hp : 0 ≤ √(ρ₁ u) * √(ρ₂ u) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  have hdiff_le : ∀ u, |f u * ρ₁ u - f u * ρ₂ u| ≤ a u * b u := fun u ↦ by
    have hfac : f u * ρ₁ u - f u * ρ₂ u =
        f u * (√(ρ₁ u) + √(ρ₂ u)) * (√(ρ₁ u) - √(ρ₂ u)) := by
      have hs1 : √(ρ₁ u) ^ 2 = ρ₁ u := Real.sq_sqrt (h1_nn u)
      have hs2 : √(ρ₂ u) ^ 2 = ρ₂ u := Real.sq_sqrt (h2_nn u)
      have hdiff : (√(ρ₁ u) + √(ρ₂ u)) * (√(ρ₁ u) - √(ρ₂ u)) = ρ₁ u - ρ₂ u := by
        nlinarith [hs1, hs2]
      calc f u * ρ₁ u - f u * ρ₂ u = f u * (ρ₁ u - ρ₂ u) := by ring
        _ = f u * ((√(ρ₁ u) + √(ρ₂ u)) * (√(ρ₁ u) - √(ρ₂ u))) := by rw [hdiff]
        _ = f u * (√(ρ₁ u) + √(ρ₂ u)) * (√(ρ₁ u) - √(ρ₂ u)) := by ring
    rw [hfac, abs_mul, abs_mul,
      abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  have hcs : ∫ u, a u * b u ∂μ₀ ≤ √(∫ u, a u ^ 2 ∂μ₀) * √(∫ u, b u ^ 2 ∂μ₀) := by
    have ha2 : MemLp a (ENNReal.ofReal 2) μ₀ := by simpa only [ENNReal.ofReal_ofNat] using ha_memLp
    have hb2 : MemLp b (ENNReal.ofReal 2) μ₀ := by simpa only [ENNReal.ofReal_ofNat] using hb_memLp
    have h := integral_mul_le_Lp_mul_Lq_of_nonneg (p := 2) (q := 2) (f := a) (g := b)
      Real.HolderConjugate.two_two
      (Filter.Eventually.of_forall fun u ↦
        mul_nonneg (abs_nonneg _) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      (Filter.Eventually.of_forall fun u ↦ abs_nonneg _)
      ha2 hb2
    simpa only [← Real.sqrt_eq_rpow, Real.rpow_two] using h
  have hA_le : ∫ u, a u ^ 2 ∂μ₀ ≤ 2 * (∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) := by
    calc ∫ u, a u ^ 2 ∂μ₀
        ≤ ∫ u, 2 * (f u ^ 2 * ρ₁ u + f u ^ 2 * ρ₂ u) ∂μ₀ :=
          integral_mono ha_memLp.integrable_sq hsum_int ha_sq
      _ = 2 * (∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) := by
          rw [integral_const_mul, integral_add hsq1_int hsq2_int]
  have hB_eq : ∫ u, b u ^ 2 ∂μ₀ = 2 * hellingerDistSq μ₀ ρ₁ ρ₂ := by
    unfold hellingerDistSq
    have : ∫ u, b u ^ 2 ∂μ₀ = ∫ u, (√(ρ₁ u) - √(ρ₂ u)) ^ 2 ∂μ₀ :=
      integral_congr_ae (Filter.Eventually.of_forall hb_sq)
    linarith
  have h1 : |∫ u, f u * ρ₁ u ∂μ₀ - ∫ u, f u * ρ₂ u ∂μ₀| ≤ ∫ u, a u * b u ∂μ₀ := by
    rw [← integral_sub hf1_int hf2_int]
    have hn : |∫ u, (f u * ρ₁ u - f u * ρ₂ u) ∂μ₀| ≤
        ∫ u, |f u * ρ₁ u - f u * ρ₂ u| ∂μ₀ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun u ↦ f u * ρ₁ u - f u * ρ₂ u)
    exact hn.trans (integral_mono (hf1_int.sub hf2_int).abs
      (ha_memLp.integrable_mul hb_memLp) hdiff_le)
  have hprod : √(2 * (∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀)) *
      √(2 * hellingerDistSq μ₀ ρ₁ ρ₂) =
      2 * √(∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) *
        hellingerDist μ₀ ρ₁ ρ₂ := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2),
      hellingerDist]
    have h2 : √(2 : ℝ) * √(2 : ℝ) = 2 := Real.mul_self_sqrt (by norm_num)
    calc √(2 : ℝ) * √(∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) *
            (√(2 : ℝ) * √(hellingerDistSq μ₀ ρ₁ ρ₂))
        = (√(2 : ℝ) * √(2 : ℝ)) *
            √(∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) *
            √(hellingerDistSq μ₀ ρ₁ ρ₂) := by ring
      _ = 2 * √(∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) *
            √(hellingerDistSq μ₀ ρ₁ ρ₂) := by rw [h2]
  calc |∫ u, f u * ρ₁ u ∂μ₀ - ∫ u, f u * ρ₂ u ∂μ₀|
      ≤ √(∫ u, a u ^ 2 ∂μ₀) * √(∫ u, b u ^ 2 ∂μ₀) := h1.trans hcs
    _ ≤ √(2 * (∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀)) *
          √(2 * hellingerDistSq μ₀ ρ₁ ρ₂) := by
        rw [hB_eq]; gcongr
    _ = 2 * √(∫ u, f u ^ 2 * ρ₁ u ∂μ₀ + ∫ u, f u ^ 2 * ρ₂ u ∂μ₀) *
          hellingerDist μ₀ ρ₁ ρ₂ := hprod

end HellingerDistance

section StuartWellPosedness

variable {U Y : Type*} [MeasurableSpace U] [NormedAddCommGroup Y]

/-- Elementary Lipschitz inequality for `t ↦ exp(-t)`:
`|exp(-a) - exp(-b)| ≤ exp(M₀) * |a - b|` whenever `-M₀ ≤ a` and `-M₀ ≤ b`. -/
lemma abs_exp_neg_sub_exp_neg_le {a b M₀ : ℝ} (ha : -M₀ ≤ a) (hb : -M₀ ≤ b) :
    |exp (-a) - exp (-b)| ≤ exp M₀ * |a - b| := by
  have hcase : ∀ x y : ℝ, -M₀ ≤ x → x ≤ y → exp (-x) - exp (-y) ≤ exp M₀ * (y - x) :=
    fun x y hx hxy ↦ by
      have h1 : exp (-y) = exp (-x) * exp (-(y - x)) := by
        rw [← exp_add]; congr 1; ring
      have h2 : 1 - (y - x) ≤ exp (-(y - x)) := by
        linarith [add_one_le_exp (-(y - x))]
      have h3 : exp (-x) * (1 - (y - x)) ≤ exp (-x) * exp (-(y - x)) :=
        mul_le_mul_of_nonneg_left h2 (exp_pos _).le
      have h4 : exp (-x) ≤ exp M₀ := exp_le_exp.mpr (by linarith)
      nlinarith [sub_nonneg.mpr hxy]
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (exp_le_exp.mpr (by linarith))),
      abs_of_nonpos (sub_nonpos.mpr hab), neg_sub]
    exact hcase a b ha hab
  · rw [abs_of_nonpos (sub_nonpos.mpr (exp_le_exp.mpr (by linarith))), neg_sub,
      abs_of_nonneg (sub_nonneg.mpr hba)]
    exact hcase b a hb hba

/-- Normalization constant Lipschitz continuity:
`|Z(Φ₁) - Z(Φ₂)| ≤ exp(M₀) * (∫ M dμ₀) * ‖y₁ - y₂‖`. -/
theorem bayesNorm_lip_bound (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ₁ Φ₂ M : U → ℝ} {M₀ : ℝ} {y₁ y₂ : Y}
    (hmeas₁ : Measurable Φ₁) (hmeas₂ : Measurable Φ₂)
    (hlow₁ : ∀ u, -M₀ ≤ Φ₁ u) (hlow₂ : ∀ u, -M₀ ≤ Φ₂ u)
    (hM_int : Integrable M μ₀)
    (hlip : ∀ u, |Φ₁ u - Φ₂ u| ≤ M u * ‖y₁ - y₂‖) :
    |bayesNorm μ₀ Φ₁ - bayesNorm μ₀ Φ₂| ≤
      exp M₀ * (∫ u, M u ∂μ₀) * ‖y₁ - y₂‖ := by
  have hint₁ := integrable_exp_neg_of_bddBelow μ₀ hmeas₁ hlow₁
  have hint₂ := integrable_exp_neg_of_bddBelow μ₀ hmeas₂ hlow₂
  unfold bayesNorm
  rw [← integral_sub hint₁ hint₂]
  have hpt : ∀ u, |exp (-Φ₁ u) - exp (-Φ₂ u)| ≤ exp M₀ * M u * ‖y₁ - y₂‖ := fun u ↦ by
    calc |exp (-Φ₁ u) - exp (-Φ₂ u)|
        ≤ exp M₀ * |Φ₁ u - Φ₂ u| := abs_exp_neg_sub_exp_neg_le (hlow₁ u) (hlow₂ u)
      _ ≤ exp M₀ * (M u * ‖y₁ - y₂‖) := mul_le_mul_of_nonneg_left (hlip u) (exp_pos _).le
      _ = exp M₀ * M u * ‖y₁ - y₂‖ := by ring
  have hbd_int : Integrable (fun u ↦ exp M₀ * M u * ‖y₁ - y₂‖) μ₀ :=
    (hM_int.const_mul (exp M₀)).mul_const ‖y₁ - y₂‖
  have hn : |∫ u, (exp (-Φ₁ u) - exp (-Φ₂ u)) ∂μ₀| ≤
      ∫ u, |exp (-Φ₁ u) - exp (-Φ₂ u)| ∂μ₀ := by
    simpa only [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (fun u ↦ exp (-Φ₁ u) - exp (-Φ₂ u))
  calc |∫ u, (exp (-Φ₁ u) - exp (-Φ₂ u)) ∂μ₀|
      ≤ ∫ u, |exp (-Φ₁ u) - exp (-Φ₂ u)| ∂μ₀ := hn
    _ ≤ ∫ u, exp M₀ * M u * ‖y₁ - y₂‖ ∂μ₀ := integral_mono (hint₁.sub hint₂).abs hbd_int hpt
    _ = exp M₀ * (∫ u, M u ∂μ₀) * ‖y₁ - y₂‖ := by
        rw [integral_mul_const, integral_const_mul]

/-- **Stuart's Bayesian inverse well-posedness theorem (2010, Theorem 4.1)**:
for any probability prior `μ₀`, potentials `Φ₁, Φ₂ ≥ -M₀`, and `L²(μ₀)` local Lipschitz envelope
`|Φ₁ u - Φ₂ u| ≤ M u * ‖y₁ - y₂‖`, the squared Hellinger distance between the posteriors is
bounded by `C * ‖y₁ - y₂‖²` (hence `d_H(μ^{y₁}, μ^{y₂}) ≤ √C * ‖y₁ - y₂‖`). -/
@[main_result, folklore]
theorem stuart_hellinger_lip_sq (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ₁ Φ₂ M : U → ℝ} {M₀ : ℝ} {y₁ y₂ : Y}
    (hmeas₁ : Measurable Φ₁) (hmeas₂ : Measurable Φ₂)
    (hlow₁ : ∀ u, -M₀ ≤ Φ₁ u) (hlow₂ : ∀ u, -M₀ ≤ Φ₂ u)
    (hM_nn : ∀ u, 0 ≤ M u)
    (hM_sq_int : Integrable (fun u ↦ M u ^ 2) μ₀)
    (hM_meas : AEStronglyMeasurable M μ₀)
    (hlip : ∀ u, |Φ₁ u - Φ₂ u| ≤ M u * ‖y₁ - y₂‖) :
    let Z₁ := bayesNorm μ₀ Φ₁
    let C := (Z₁⁻¹ * exp M₀ / 4) * (∫ u, M u ^ 2 ∂μ₀) +
      (Z₁⁻¹ ^ 2 * exp (2 * M₀)) * (∫ u, M u ∂μ₀) ^ 2
    hellingerDistSq μ₀ (bayesDensity μ₀ Φ₁) (bayesDensity μ₀ Φ₂) ≤ C * ‖y₁ - y₂‖ ^ 2 := by
  intro Z₁ C
  let Z₂ := bayesNorm μ₀ Φ₂
  have hint₁ := integrable_exp_neg_of_bddBelow μ₀ hmeas₁ hlow₁
  have hint₂ := integrable_exp_neg_of_bddBelow μ₀ hmeas₂ hlow₂
  have hZ₁_pos : 0 < Z₁ := bayesNorm_pos μ₀ hint₁
  have hZ₂_pos : 0 < Z₂ := bayesNorm_pos μ₀ hint₂
  have hM_int : Integrable M μ₀ := by
    refine ((integrable_const (1 : ℝ)).add hM_sq_int).mono' hM_meas ?_
    refine Filter.Eventually.of_forall fun u ↦ ?_
    change ‖M u‖ ≤ 1 + M u ^ 2
    rw [Real.norm_eq_abs, abs_of_nonneg (hM_nn u)]
    nlinarith [sq_nonneg (M u - 1)]
  -- Split `√ρ₁ - √ρ₂ = Z₁^{-1/2} (e^{-Φ₁/2} - e^{-Φ₂/2}) + (Z₁^{-1/2} - Z₂^{-1/2}) e^{-Φ₂/2}`.
  have hpt : ∀ u,
      (√(bayesDensity μ₀ Φ₁ u) - √(bayesDensity μ₀ Φ₂ u)) ^ 2 ≤
        2 * (Z₁⁻¹ * (exp (-Φ₁ u / 2) - exp (-Φ₂ u / 2)) ^ 2) +
        2 * ((√Z₁⁻¹ - √Z₂⁻¹) ^ 2 * exp (-Φ₂ u)) := fun u ↦ by
    have hsq1 : √(bayesDensity μ₀ Φ₁ u) = √Z₁⁻¹ * exp (-Φ₁ u / 2) := by
      unfold bayesDensity
      rw [Real.sqrt_mul (inv_nonneg.mpr hZ₁_pos.le)]
      congr 1
      have : exp (-Φ₁ u) = (exp (-Φ₁ u / 2)) ^ 2 := by
        rw [← exp_nat_mul]; congr 1; ring
      rw [this, Real.sqrt_sq (exp_pos _).le]
    have hsq2 : √(bayesDensity μ₀ Φ₂ u) = √Z₂⁻¹ * exp (-Φ₂ u / 2) := by
      unfold bayesDensity
      rw [Real.sqrt_mul (inv_nonneg.mpr hZ₂_pos.le)]
      congr 1
      have : exp (-Φ₂ u) = (exp (-Φ₂ u / 2)) ^ 2 := by
        rw [← exp_nat_mul]; congr 1; ring
      rw [this, Real.sqrt_sq (exp_pos _).le]
    rw [hsq1, hsq2]
    have h1 : √Z₁⁻¹ ^ 2 = Z₁⁻¹ := Real.sq_sqrt (inv_nonneg.mpr hZ₁_pos.le)
    have h2 : exp (-Φ₂ u / 2) ^ 2 = exp (-Φ₂ u) := by
      rw [← exp_nat_mul]; congr 1; ring
    have hadd : √Z₁⁻¹ * exp (-Φ₁ u / 2) - √Z₂⁻¹ * exp (-Φ₂ u / 2) =
        √Z₁⁻¹ * (exp (-Φ₁ u / 2) - exp (-Φ₂ u / 2)) +
        (√Z₁⁻¹ - √Z₂⁻¹) * exp (-Φ₂ u / 2) := by ring
    rw [hadd]
    nlinarith [sq_nonneg (√Z₁⁻¹ * (exp (-Φ₁ u / 2) - exp (-Φ₂ u / 2)) -
      (√Z₁⁻¹ - √Z₂⁻¹) * exp (-Φ₂ u / 2))]
  have hterm1 : ∀ u,
      (exp (-Φ₁ u / 2) - exp (-Φ₂ u / 2)) ^ 2 ≤ (exp M₀ / 4) * M u ^ 2 * ‖y₁ - y₂‖ ^ 2 :=
    fun u ↦ by
      have hlip_h := abs_exp_neg_sub_exp_neg_le (M₀ := M₀ / 2)
        (a := Φ₁ u / 2) (b := Φ₂ u / 2) (by linarith [hlow₁ u]) (by linarith [hlow₂ u])
      have hdiff_eq : |Φ₁ u / 2 - Φ₂ u / 2| = |Φ₁ u - Φ₂ u| / 2 := by
        rw [show Φ₁ u / 2 - Φ₂ u / 2 = (Φ₁ u - Φ₂ u) / 2 by ring, abs_div,
          abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      rw [hdiff_eq] at hlip_h
      have hle1 : |exp (-(Φ₁ u / 2)) - exp (-(Φ₂ u / 2))| ≤
          exp (M₀ / 2) * (M u * ‖y₁ - y₂‖ / 2) :=
        hlip_h.trans (mul_le_mul_of_nonneg_left (by linarith [hlip u]) (exp_pos _).le)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hle1 2
      rw [sq_abs] at hsq
      have hexp2 : exp (M₀ / 2) ^ 2 = exp M₀ := by rw [← exp_nat_mul]; congr 1; ring
      have heq_neg : -(Φ₁ u / 2) = -Φ₁ u / 2 := by ring
      have heq_neg2 : -(Φ₂ u / 2) = -Φ₂ u / 2 := by ring
      rw [heq_neg, heq_neg2] at hsq
      calc (exp (-Φ₁ u / 2) - exp (-Φ₂ u / 2)) ^ 2
          ≤ (exp (M₀ / 2) * (M u * ‖y₁ - y₂‖ / 2)) ^ 2 := hsq
        _ = (exp M₀ / 4) * M u ^ 2 * ‖y₁ - y₂‖ ^ 2 := by rw [mul_pow, div_pow, hexp2]; ring
  have hZ_diff : (√Z₁⁻¹ - √Z₂⁻¹) ^ 2 * Z₂ ≤
      Z₁⁻¹ ^ 2 * exp (2 * M₀) * (∫ u, M u ∂μ₀) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
    have hnorm := bayesNorm_lip_bound μ₀ hmeas₁ hmeas₂ hlow₁ hlow₂ hM_int hlip
    have hfac : |√Z₁⁻¹ - √Z₂⁻¹| ≤ |Z₁⁻¹ - Z₂⁻¹| / √Z₂⁻¹ := by
      have hmul : (√Z₁⁻¹ - √Z₂⁻¹) * (√Z₁⁻¹ + √Z₂⁻¹) = Z₁⁻¹ - Z₂⁻¹ := by
        nlinarith [Real.sq_sqrt (inv_nonneg.mpr hZ₁_pos.le),
          Real.sq_sqrt (inv_nonneg.mpr hZ₂_pos.le)]
      have hspos : 0 < √Z₂⁻¹ := Real.sqrt_pos.mpr (inv_pos.mpr hZ₂_pos)
      rw [le_div_iff₀ hspos]
      calc |√Z₁⁻¹ - √Z₂⁻¹| * √Z₂⁻¹
          ≤ |√Z₁⁻¹ - √Z₂⁻¹| * (√Z₁⁻¹ + √Z₂⁻¹) := by
            gcongr; linarith [Real.sqrt_nonneg Z₁⁻¹]
        _ = |Z₁⁻¹ - Z₂⁻¹| := by
            rw [← abs_of_pos (add_pos (Real.sqrt_pos.mpr (inv_pos.mpr hZ₁_pos)) hspos),
              ← abs_mul, hmul]
    have hinv : |Z₁⁻¹ - Z₂⁻¹| = |Z₁ - Z₂| / (Z₁ * Z₂) := by
      rw [show Z₁⁻¹ - Z₂⁻¹ = (Z₂ - Z₁) / (Z₁ * Z₂) by
        field_simp [hZ₁_pos.ne', hZ₂_pos.ne'], abs_div, abs_sub_comm,
        abs_of_pos (mul_pos hZ₁_pos hZ₂_pos)]
    have hsq : (√Z₁⁻¹ - √Z₂⁻¹) ^ 2 ≤ (Z₁⁻¹ - Z₂⁻¹) ^ 2 / Z₂⁻¹ := by
      have h := pow_le_pow_left₀ (abs_nonneg _) hfac 2
      rw [sq_abs, div_pow, sq_abs, Real.sq_sqrt (inv_nonneg.mpr hZ₂_pos.le)] at h
      exact h
    calc (√Z₁⁻¹ - √Z₂⁻¹) ^ 2 * Z₂
        ≤ ((Z₁⁻¹ - Z₂⁻¹) ^ 2 / Z₂⁻¹) * Z₂ := mul_le_mul_of_nonneg_right hsq hZ₂_pos.le
      _ = (Z₁ - Z₂) ^ 2 * Z₁⁻¹ ^ 2 := by
          rw [show (Z₁⁻¹ - Z₂⁻¹) ^ 2 = (Z₁ - Z₂) ^ 2 / (Z₁ * Z₂) ^ 2 by
            rw [← sq_abs (Z₁⁻¹ - Z₂⁻¹), hinv, div_pow, sq_abs]]
          field_simp [hZ₁_pos.ne', hZ₂_pos.ne']
      _ ≤ (exp M₀ * (∫ u, M u ∂μ₀) * ‖y₁ - y₂‖) ^ 2 * Z₁⁻¹ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          rw [← sq_abs (Z₁ - Z₂)]
          exact pow_le_pow_left₀ (abs_nonneg _) hnorm 2
      _ = Z₁⁻¹ ^ 2 * exp (2 * M₀) * (∫ u, M u ∂μ₀) ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
          have : exp M₀ ^ 2 = exp (2 * M₀) := by rw [← exp_nat_mul]; congr 1
          rw [mul_pow, mul_pow, this]; ring
  have hrhs_int : Integrable
      (fun u ↦ (Z₁⁻¹ * exp M₀ / 4) * M u ^ 2 * ‖y₁ - y₂‖ ^ 2 +
        (√Z₁⁻¹ - √Z₂⁻¹) ^ 2 * exp (-Φ₂ u)) μ₀ :=
    ((hM_sq_int.const_mul (Z₁⁻¹ * exp M₀ / 4)).mul_const _).add
      (hint₂.const_mul ((√Z₁⁻¹ - √Z₂⁻¹) ^ 2))
  have hlhs_int : Integrable (fun u ↦ (√(bayesDensity μ₀ Φ₁ u) - √(bayesDensity μ₀ Φ₂ u)) ^ 2)
      μ₀ := by
    have hsm1 : AEStronglyMeasurable (fun u ↦ √(bayesDensity μ₀ Φ₁ u)) μ₀ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (bayesDensity_integrable μ₀ hint₁).aestronglyMeasurable
    have hsm2 : AEStronglyMeasurable (fun u ↦ √(bayesDensity μ₀ Φ₂ u)) μ₀ :=
      Real.continuous_sqrt.comp_aestronglyMeasurable
        (bayesDensity_integrable μ₀ hint₂).aestronglyMeasurable
    refine ((bayesDensity_integrable μ₀ hint₁).add (bayesDensity_integrable μ₀ hint₂)).mono'
      ((hsm1.sub hsm2).pow 2) (Filter.Eventually.of_forall fun u ↦ ?_)
    change ‖(√(bayesDensity μ₀ Φ₁ u) - √(bayesDensity μ₀ Φ₂ u)) ^ 2‖ ≤
      bayesDensity μ₀ Φ₁ u + bayesDensity μ₀ Φ₂ u
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have h1 := Real.sq_sqrt (bayesDensity_nonneg μ₀ hint₁ u)
    have h2 := Real.sq_sqrt (bayesDensity_nonneg μ₀ hint₂ u)
    have hp : 0 ≤ √(bayesDensity μ₀ Φ₁ u) * √(bayesDensity μ₀ Φ₂ u) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    nlinarith
  unfold hellingerDistSq
  have hbound_int : (1 / 2) * ∫ u, (√(bayesDensity μ₀ Φ₁ u) - √(bayesDensity μ₀ Φ₂ u)) ^ 2 ∂μ₀ ≤
      ∫ u, ((Z₁⁻¹ * exp M₀ / 4) * M u ^ 2 * ‖y₁ - y₂‖ ^ 2 +
        (√Z₁⁻¹ - √Z₂⁻¹) ^ 2 * exp (-Φ₂ u)) ∂μ₀ := by
    rw [← integral_const_mul]
    refine integral_mono (hlhs_int.const_mul (1 / 2)) hrhs_int fun u ↦ ?_
    have h1 := hpt u
    have h2 := hterm1 u
    nlinarith [inv_nonneg.mpr hZ₁_pos.le]
  calc (1 / 2) * ∫ u, (√(bayesDensity μ₀ Φ₁ u) - √(bayesDensity μ₀ Φ₂ u)) ^ 2 ∂μ₀
      ≤ ∫ u, ((Z₁⁻¹ * exp M₀ / 4) * M u ^ 2 * ‖y₁ - y₂‖ ^ 2 +
          (√Z₁⁻¹ - √Z₂⁻¹) ^ 2 * exp (-Φ₂ u)) ∂μ₀ := hbound_int
    _ = (Z₁⁻¹ * exp M₀ / 4) * (∫ u, M u ^ 2 ∂μ₀) * ‖y₁ - y₂‖ ^ 2 +
          (√Z₁⁻¹ - √Z₂⁻¹) ^ 2 * Z₂ := by
        rw [integral_add ((hM_sq_int.const_mul _).mul_const _) (hint₂.const_mul _),
          integral_mul_const, integral_const_mul, integral_const_mul]
        rfl
    _ ≤ C * ‖y₁ - y₂‖ ^ 2 := by
        dsimp only [C]; linarith [hZ_diff]

/-- **Stuart's Hellinger Lipschitz well-posedness corollary**:
`d_H(μ^{y₁}, μ^{y₂}) ≤ √C * ‖y₁ - y₂‖`. -/
@[main_result, folklore]
theorem stuart_hellinger_wellposed (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ₁ Φ₂ M : U → ℝ} {M₀ : ℝ} {y₁ y₂ : Y}
    (hmeas₁ : Measurable Φ₁) (hmeas₂ : Measurable Φ₂)
    (hlow₁ : ∀ u, -M₀ ≤ Φ₁ u) (hlow₂ : ∀ u, -M₀ ≤ Φ₂ u)
    (hM_nn : ∀ u, 0 ≤ M u)
    (hM_sq_int : Integrable (fun u ↦ M u ^ 2) μ₀)
    (hM_meas : AEStronglyMeasurable M μ₀)
    (hlip : ∀ u, |Φ₁ u - Φ₂ u| ≤ M u * ‖y₁ - y₂‖) :
    let Z₁ := bayesNorm μ₀ Φ₁
    let C := (Z₁⁻¹ * exp M₀ / 4) * (∫ u, M u ^ 2 ∂μ₀) +
      (Z₁⁻¹ ^ 2 * exp (2 * M₀)) * (∫ u, M u ∂μ₀) ^ 2
    hellingerDist μ₀ (bayesDensity μ₀ Φ₁) (bayesDensity μ₀ Φ₂) ≤ √C * ‖y₁ - y₂‖ := by
  intro Z₁ C
  have hsq := stuart_hellinger_lip_sq μ₀ hmeas₁ hmeas₂ hlow₁ hlow₂ hM_nn hM_sq_int hM_meas hlip
  have hZ₁_pos : 0 < Z₁ := bayesNorm_pos μ₀ (integrable_exp_neg_of_bddBelow μ₀ hmeas₁ hlow₁)
  have hC_nn : 0 ≤ C := by
    refine add_nonneg ?_ (mul_nonneg (by positivity) (sq_nonneg _))
    exact mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  calc hellingerDist μ₀ (bayesDensity μ₀ Φ₁) (bayesDensity μ₀ Φ₂)
      ≤ √(C * ‖y₁ - y₂‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = √C * ‖y₁ - y₂‖ := by
        rw [Real.sqrt_mul hC_nn, Real.sqrt_sq (norm_nonneg _)]

/-- **Stuart's posterior expectation Lipschitz stability** (combining `stuart_hellinger_wellposed`
and `hellingerDist_expectation_lip`): for any observable `f ∈ L²(μ^{y₁}) ∩ L²(μ^{y₂})`,
`|E_{μ^{y₁}}[f] - E_{μ^{y₂}}[f]| ≤ 2 √(E_{μ^{y₁}}[f²] + E_{μ^{y₂}}[f²]) * √C * ‖y₁ - y₂‖`. -/
@[main_result, folklore]
theorem stuart_expectation_wellposed (μ₀ : Measure U) [IsProbabilityMeasure μ₀]
    {Φ₁ Φ₂ M f : U → ℝ} {M₀ : ℝ} {y₁ y₂ : Y}
    (hmeas₁ : Measurable Φ₁) (hmeas₂ : Measurable Φ₂)
    (hlow₁ : ∀ u, -M₀ ≤ Φ₁ u) (hlow₂ : ∀ u, -M₀ ≤ Φ₂ u)
    (hM_nn : ∀ u, 0 ≤ M u)
    (hM_sq_int : Integrable (fun u ↦ M u ^ 2) μ₀)
    (hM_meas : AEStronglyMeasurable M μ₀)
    (hlip : ∀ u, |Φ₁ u - Φ₂ u| ≤ M u * ‖y₁ - y₂‖)
    (hf1_int : Integrable (fun u ↦ f u * bayesDensity μ₀ Φ₁ u) μ₀)
    (hf2_int : Integrable (fun u ↦ f u * bayesDensity μ₀ Φ₂ u) μ₀)
    (hsq1_int : Integrable (fun u ↦ f u ^ 2 * bayesDensity μ₀ Φ₁ u) μ₀)
    (hsq2_int : Integrable (fun u ↦ f u ^ 2 * bayesDensity μ₀ Φ₂ u) μ₀)
    (hf_meas : AEStronglyMeasurable f μ₀) :
    let Z₁ := bayesNorm μ₀ Φ₁
    let C := (Z₁⁻¹ * exp M₀ / 4) * (∫ u, M u ^ 2 ∂μ₀) +
      (Z₁⁻¹ ^ 2 * exp (2 * M₀)) * (∫ u, M u ∂μ₀) ^ 2
    |∫ u, f u ∂bayesPosterior μ₀ Φ₁ - ∫ u, f u ∂bayesPosterior μ₀ Φ₂| ≤
      2 * √(∫ u, f u ^ 2 * bayesDensity μ₀ Φ₁ u ∂μ₀ +
          ∫ u, f u ^ 2 * bayesDensity μ₀ Φ₂ u ∂μ₀) * √C * ‖y₁ - y₂‖ := by
  intro Z₁ C
  have hint₁ := integrable_exp_neg_of_bddBelow μ₀ hmeas₁ hlow₁
  have hint₂ := integrable_exp_neg_of_bddBelow μ₀ hmeas₂ hlow₂
  rw [integral_bayesPosterior_eq μ₀ hint₁, integral_bayesPosterior_eq μ₀ hint₂]
  have heq1 : ∫ u, bayesDensity μ₀ Φ₁ u • f u ∂μ₀ = ∫ u, f u * bayesDensity μ₀ Φ₁ u ∂μ₀ :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [mul_comm])
  have heq2 : ∫ u, bayesDensity μ₀ Φ₂ u • f u ∂μ₀ = ∫ u, f u * bayesDensity μ₀ Φ₂ u ∂μ₀ :=
    integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by simp [mul_comm])
  rw [heq1, heq2]
  have h1 := hellingerDist_expectation_lip μ₀
    (bayesDensity_nonneg μ₀ hint₁) (bayesDensity_nonneg μ₀ hint₂)
    (bayesDensity_integrable μ₀ hint₁) (bayesDensity_integrable μ₀ hint₂)
    hf1_int hf2_int hsq1_int hsq2_int hf_meas
  have h2 := stuart_hellinger_wellposed μ₀ hmeas₁ hmeas₂ hlow₁ hlow₂ hM_nn hM_sq_int hM_meas hlip
  calc |∫ u, f u * bayesDensity μ₀ Φ₁ u ∂μ₀ - ∫ u, f u * bayesDensity μ₀ Φ₂ u ∂μ₀|
      ≤ 2 * √(∫ u, f u ^ 2 * bayesDensity μ₀ Φ₁ u ∂μ₀ +
          ∫ u, f u ^ 2 * bayesDensity μ₀ Φ₂ u ∂μ₀) *
          hellingerDist μ₀ (bayesDensity μ₀ Φ₁) (bayesDensity μ₀ Φ₂) := h1
    _ ≤ 2 * √(∫ u, f u ^ 2 * bayesDensity μ₀ Φ₁ u ∂μ₀ +
          ∫ u, f u ^ 2 * bayesDensity μ₀ Φ₂ u ∂μ₀) * (√C * ‖y₁ - y₂‖) :=
        mul_le_mul_of_nonneg_left h2 (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
    _ = 2 * √(∫ u, f u ^ 2 * bayesDensity μ₀ Φ₁ u ∂μ₀ +
          ∫ u, f u ^ 2 * bayesDensity μ₀ Φ₂ u ∂μ₀) * √C * ‖y₁ - y₂‖ := by ring

end StuartWellPosedness

section GaussianConjugateBridge

/-- Negative log-likelihood potential for 1D linear observation `y = k x + η`,
`η ~ N(0, vN)`. -/
def linearPotential (k y : ℝ) (vN : ℝ≥0) (x : ℝ) : ℝ :=
  (k * x - y) ^ 2 / (2 * (vN : ℝ))

/-- Conjugate Gaussian posterior variance `v_post = (v₀⁻¹ + k² / vN)⁻¹`. -/
def gaussPostVar (v₀ vN : ℝ≥0) (k : ℝ) : ℝ≥0 :=
  ((v₀ : ℝ)⁻¹ + k ^ 2 / (vN : ℝ))⁻¹.toNNReal

/-- Conjugate Gaussian posterior mean `m_post = v_post * (m₀ / v₀ + k y / vN)`. -/
def gaussPostMean (m₀ : ℝ) (v₀ vN : ℝ≥0) (k y : ℝ) : ℝ :=
  (gaussPostVar v₀ vN k : ℝ) * (m₀ / (v₀ : ℝ) + k * y / (vN : ℝ))

/-- Exact algebraic square completion for 1D Gaussian conjugate updating. -/
theorem gaussian_conjugate_square_completion {m₀ k y : ℝ} {v₀ vN : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hvN : vN ≠ 0) (x : ℝ) :
    let vp := (gaussPostVar v₀ vN k : ℝ)
    let mp := gaussPostMean m₀ v₀ vN k y
    (x - m₀) ^ 2 / (2 * (v₀ : ℝ)) + (k * x - y) ^ 2 / (2 * (vN : ℝ)) =
      (x - mp) ^ 2 / (2 * vp) +
      (k * m₀ - y) ^ 2 / (2 * (k ^ 2 * (v₀ : ℝ) + (vN : ℝ))) := by
  intro vp mp
  have h0 : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  have hN : (0 : ℝ) < (vN : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  have hden : (0 : ℝ) < (v₀ : ℝ)⁻¹ + k ^ 2 / (vN : ℝ) := by positivity
  have hvp_eq : vp = ((v₀ : ℝ)⁻¹ + k ^ 2 / (vN : ℝ))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hden.le)
  have hvp_pos : 0 < vp := hvp_eq ▸ inv_pos.mpr hden
  have hdenom2 : (0 : ℝ) < k ^ 2 * (v₀ : ℝ) + (vN : ℝ) := by positivity
  dsimp only [mp, gaussPostMean]
  change (x - m₀) ^ 2 / (2 * (v₀ : ℝ)) + (k * x - y) ^ 2 / (2 * (vN : ℝ)) =
    (x - vp * (m₀ / (v₀ : ℝ) + k * y / (vN : ℝ))) ^ 2 / (2 * vp) +
    (k * m₀ - y) ^ 2 / (2 * (k ^ 2 * (v₀ : ℝ) + (vN : ℝ)))
  rw [hvp_eq]
  field_simp [h0.ne', hN.ne', hden.ne', hdenom2.ne']
  ring

/-- **Exact 1D Gaussian conjugate posterior measure identity**:
for `v₀ ≠ 0` and `vN ≠ 0`,
`bayesPosterior (gaussianReal m₀ v₀) (linearPotential k y vN) =
  gaussianReal (gaussPostMean m₀ v₀ vN k y) (gaussPostVar v₀ vN k)`. -/
@[main_result, folklore]
theorem bayesPosterior_gaussian_linear_eq {m₀ k y : ℝ} {v₀ vN : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hvN : vN ≠ 0) :
    bayesPosterior (gaussianReal m₀ v₀) (linearPotential k y vN) =
      gaussianReal (gaussPostMean m₀ v₀ vN k y) (gaussPostVar v₀ vN k) := by
  have h0 : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  have hN : (0 : ℝ) < (vN : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  have hden : (0 : ℝ) < (v₀ : ℝ)⁻¹ + k ^ 2 / (vN : ℝ) := by positivity
  let vp := gaussPostVar v₀ vN k
  let mp := gaussPostMean m₀ v₀ vN k y
  have hvp_coe : (vp : ℝ) = ((v₀ : ℝ)⁻¹ + k ^ 2 / (vN : ℝ))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hden.le)
  have hvp_pos : (0 : ℝ) < (vp : ℝ) := hvp_coe ▸ inv_pos.mpr hden
  have hvp_ne : vp ≠ 0 := fun h ↦ by linarith [show (vp : ℝ) = 0 by simp [h]]
  -- Factor prior times likelihood as `c * gaussianPDFReal mp vp x`.
  let c : ℝ := (√(2 * π * (v₀ : ℝ)))⁻¹ * √(2 * π * (vp : ℝ)) *
    exp (-(k * m₀ - y) ^ 2 / (2 * (k ^ 2 * (v₀ : ℝ) + (vN : ℝ))))
  have hc_pos : 0 < c := by positivity
  have hprod_eq : ∀ x : ℝ,
      gaussianPDFReal m₀ v₀ x * exp (-linearPotential k y vN x) = c * gaussianPDFReal mp vp x :=
    fun x ↦ by
      unfold gaussianPDFReal linearPotential
      have hsq := gaussian_conjugate_square_completion (m₀ := m₀) (k := k) (y := y) hv₀ hvN x
      have hexp : exp (-(x - m₀) ^ 2 / (2 * (v₀ : ℝ))) * exp (-((k * x - y) ^ 2 / (2 * (vN : ℝ)))) =
          exp (-(k * m₀ - y) ^ 2 / (2 * (k ^ 2 * (v₀ : ℝ) + (vN : ℝ)))) *
          exp (-(x - mp) ^ 2 / (2 * (vp : ℝ))) := by
        rw [← exp_add, ← exp_add]; congr 1
        have h1 : -(x - m₀) ^ 2 / (2 * (v₀ : ℝ)) = -((x - m₀) ^ 2 / (2 * (v₀ : ℝ))) := by ring
        have h2 : -(k * m₀ - y) ^ 2 / (2 * (k ^ 2 * (v₀ : ℝ) + (vN : ℝ))) =
            -((k * m₀ - y) ^ 2 / (2 * (k ^ 2 * (v₀ : ℝ) + (vN : ℝ)))) := by ring
        have h3 : -(x - mp) ^ 2 / (2 * (vp : ℝ)) = -((x - mp) ^ 2 / (2 * (vp : ℝ))) := by ring
        rw [h1, h2, h3]
        dsimp only [vp, mp] at hsq ⊢
        linarith [hsq]
      have hs_vp : √(2 * π * (vp : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      calc (√(2 * π * (v₀ : ℝ)))⁻¹ * exp (-(x - m₀) ^ 2 / (2 * (v₀ : ℝ))) *
              exp (-((k * x - y) ^ 2 / (2 * (vN : ℝ))))
          = (√(2 * π * (v₀ : ℝ)))⁻¹ *
              (exp (-(k * m₀ - y) ^ 2 / (2 * (k ^ 2 * (v₀ : ℝ) + (vN : ℝ)))) *
                exp (-(x - mp) ^ 2 / (2 * (vp : ℝ)))) := by rw [mul_assoc, hexp]
        _ = c * ((√(2 * π * (vp : ℝ)))⁻¹ * exp (-(x - mp) ^ 2 / (2 * (vp : ℝ)))) := by
            dsimp only [c]; field_simp [hs_vp]
  have hZ_eq : bayesNorm (gaussianReal m₀ v₀) (linearPotential k y vN) = c := by
    unfold bayesNorm
    rw [gaussianReal_of_var_ne_zero m₀ hv₀]
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF m₀ v₀)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : ∫ x, (gaussianPDF m₀ v₀ x).toReal • exp (-linearPotential k y vN x) ∂volume =
        ∫ x, c * gaussianPDFReal mp vp x ∂volume := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [gaussianPDF_def]; dsimp only
      rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg m₀ v₀ x), smul_eq_mul, hprod_eq x]
    rw [hcongr, integral_const_mul, integral_gaussianPDFReal_eq_one mp hvp_ne, mul_one]
  unfold bayesPosterior
  rw [gaussianReal_of_var_ne_zero m₀ hv₀, gaussianReal_of_var_ne_zero mp hvp_ne]
  have hdm : Measurable fun u ↦ ENNReal.ofReal
      (bayesDensity (volume.withDensity (gaussianPDF m₀ v₀)) (linearPotential k y vN) u) := by
    unfold bayesDensity linearPotential; fun_prop
  refine Measure.ext fun s hs ↦ ?_
  rw [withDensity_apply _ hs, withDensity_apply _ hs,
    setLIntegral_withDensity_eq_setLIntegral_mul _ (measurable_gaussianPDF m₀ v₀) hdm hs]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  change ENNReal.ofReal (gaussianPDFReal m₀ v₀ x) *
      ENNReal.ofReal (bayesDensity (volume.withDensity (gaussianPDF m₀ v₀))
        (linearPotential k y vN) x) =
    ENNReal.ofReal (gaussianPDFReal mp vp x)
  have hZ_eq' : bayesNorm (volume.withDensity (gaussianPDF m₀ v₀)) (linearPotential k y vN) = c :=
    gaussianReal_of_var_ne_zero m₀ hv₀ ▸ hZ_eq
  simp only [bayesDensity, hZ_eq']
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₀ v₀ x)]
  congr 1
  calc gaussianPDFReal m₀ v₀ x * (c⁻¹ * exp (-linearPotential k y vN x))
      = c⁻¹ * (gaussianPDFReal m₀ v₀ x * exp (-linearPotential k y vN x)) := by ring
    _ = c⁻¹ * (c * gaussianPDFReal mp vp x) := by rw [hprod_eq x]
    _ = gaussianPDFReal mp vp x := by field_simp [hc_pos.ne']

/-- **Zero-mean Gaussian posterior mean equals the Tikhonov MAP estimator** from
`OptimizationDynamics.Operator.Tikhonov`: for `m₀ = 0`, `m_post = k y / (k² + vN / v₀)`. -/
@[main_result, folklore]
theorem gaussPostMean_zero_eq_tikhonovSol {k y : ℝ} {v₀ vN : ℝ≥0}
    (hv₀ : v₀ ≠ 0) (hvN : vN ≠ 0) :
    let K : ℝ →L[ℝ] ℝ := k • ContinuousLinearMap.id ℝ ℝ
    let α : ℝ := (vN : ℝ) / (v₀ : ℝ)
    have hα : 0 < α :=
      div_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN))
        (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀))
    gaussPostMean 0 v₀ vN k y =
      OptimizationDynamics.InverseProblems.tikhonovSol K hα y := by
  intro K α hα
  have h0 : (0 : ℝ) < (v₀ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv₀)
  have hN : (0 : ℝ) < (vN : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hvN)
  have hden : (0 : ℝ) < (v₀ : ℝ)⁻¹ + k ^ 2 / (vN : ℝ) := by positivity
  have hvp_eq : (gaussPostVar v₀ vN k : ℝ) = ((v₀ : ℝ)⁻¹ + k ^ 2 / (vN : ℝ))⁻¹ :=
    Real.coe_toNNReal _ (inv_nonneg.mpr hden.le)
  have hm_eq : gaussPostMean 0 v₀ vN k y = k * y / (k ^ 2 + α) := by
    unfold gaussPostMean
    rw [hvp_eq]
    dsimp only [α]
    have hd : k ^ 2 + (vN : ℝ) / (v₀ : ℝ) ≠ 0 := by positivity
    field_simp [h0.ne', hN.ne', hden.ne', hd]
    ring
  rw [hm_eq]
  refine (OptimizationDynamics.InverseProblems.tikhonovSol_isMin_unique K hα y
    (k * y / (k ^ 2 + α))).mpr fun z ↦ ?_
  simp only [OptimizationDynamics.InverseProblems.tikhonovFunctional, K,
    smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  have hd : k ^ 2 + α ≠ 0 := by positivity
  have hid : (k * z - y) ^ 2 + α * z ^ 2 -
      ((k * (k * y / (k ^ 2 + α)) - y) ^ 2 + α * (k * y / (k ^ 2 + α)) ^ 2) =
      (k ^ 2 + α) * (z - k * y / (k ^ 2 + α)) ^ 2 := by
    field_simp [hd]; ring
  nlinarith [sq_nonneg (z - k * y / (k ^ 2 + α))]

end GaussianConjugateBridge

end OptimizationDynamics.InverseProblems.Bayesian
