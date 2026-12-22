/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Convex.Strong
public import OptimizationDynamics.Foundations.Probability.Kernel.WeightedTV
import Mathlib.Probability.Kernel.Composition.RadonNikodym
import OptimizationDynamics.Meta.Provenance
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# Stochastic first-order oracle complexity lower bounds (`9.15`)

Formalizes information-theoretic minimax lower bounds for arbitrary adaptive sequential `T`-query
stochastic first-order optimization algorithms (`[nemirovski1983]`, `[agarwal2012]`):

1. `pinsker_tv_le_sqrt_two_kl`: sharp Pinsker inequality
   `(tvDist μ ν).toReal ≤ √(2 * (klDiv μ ν).toReal)` on arbitrary measurable spaces (matching the
   repo's `L¹` total variation normalization `tvDist μ ν = ∫⁻ |p - q|`).
2. `le_cam_two_point_lower_bound`: Le Cam's two-point minimax lower bound via `tvDist` and
   `klDiv`: `Δ * (1 - √(klDiv μ₀ μ₁ / 2)) ≤ max (∫ L₀ dμ₀) (∫ L₁ dμ₁)`.
3. `klDiv_gaussianReal_same_var`: exact Gaussian shift KL formula
   `klDiv (gaussianReal μ₀ v) (gaussianReal μ₁ v) = ofReal ((μ₀ - μ₁)² / (2 v))`.
4. `klDiv_adaptive_oracle_le`: adaptive sequential KL chain rule bounding the transcript KL
   divergence between any two stochastic oracle Markov kernels `κ₀, κ₁` over `T` adaptive queries
   by `T * η` whenever `∀ x, klDiv (κ₀ x) (κ₁ x) ≤ η`.
5. `stochastic_convex_lipschitz_lower_bound`: minimax `Ω(min (L₀ R) (σ R / √T))` lower bound for
   `L₀`-Lipschitz convex functions on `[-R, R]` with Gaussian gradient noise of variance `σ²`.
6. `stochastic_strongly_convex_lower_bound`: minimax `σ² / (16 μ T)` lower bound for `μ`-strongly
   convex functions with Gaussian gradient noise of variance `σ²`.
-/

@[expose] public section

open Filter InformationTheory MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace OptimizationDynamics

section PinskerAndLeCam

/-- Elementary sharp scalar Pinsker inequality:
`3 * (x - 1) ^ 2 ≤ (4 + 2 * x) * (x * log x - x + 1)` for all `x ≥ 0`. -/
lemma scalar_pinsker_ineq {x : ℝ} (hx : 0 ≤ x) :
    3 * (x - 1) ^ 2 ≤ (4 + 2 * x) * klFun x := by
  by_cases hx0 : x = 0
  · subst hx0; norm_num [klFun]
  have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
  let φ : ℝ → ℝ := fun t ↦ (4 + 2 * t) * klFun t - 3 * (t - 1) ^ 2
  let φ1 : ℝ → ℝ := fun t ↦ (4 * t + 4) * Real.log t - 8 * (t - 1)
  let φ2 : ℝ → ℝ := fun t ↦ 4 * Real.log t + 4 / t - 4
  have hφ2_nn : ∀ t : ℝ, 0 < t → 0 ≤ φ2 t := fun t ht ↦ by
    have hlog : 1 - t⁻¹ ≤ Real.log t := by
      have := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
      rw [Real.log_inv] at this; linarith
    dsimp only [φ2]
    rw [div_eq_mul_inv]; linarith
  have hd1 : ∀ t : ℝ, 0 < t → HasDerivAt φ1 (φ2 t) t := fun t ht ↦ by
    have h1 := ((hasDerivAt_id' t).const_mul 4 |>.add_const 4).mul (Real.hasDerivAt_log ht.ne')
    have h2 := ((hasDerivAt_id' t).sub_const 1).const_mul 8
    exact (h1.sub h2).congr_deriv (by dsimp only [φ2]; field_simp [ht.ne']; ring)
  have hφ1_zero : φ1 1 = 0 := by simp [φ1]
  have hφ1_mono : ∀ t : ℝ, 1 ≤ t → 0 ≤ φ1 t := fun t ht ↦ by
    have h : φ1 1 ≤ φ1 t := monotoneOn_of_deriv_nonneg (convex_Ici 1)
      (fun u hu ↦ (hd1 u (by linarith [mem_Ici.mp hu])).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        exact (hd1 u (by linarith [mem_Ioi.mp hu])).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Ici] at hu
        rw [(hd1 u (by linarith [mem_Ioi.mp hu])).deriv]
        exact hφ2_nn u (by linarith [mem_Ioi.mp hu]))
      (mem_Ici.mpr le_rfl) ht ht
    linarith [hφ1_zero]
  have hφ1_anti : ∀ t : ℝ, 0 < t → t ≤ 1 → φ1 t ≤ 0 := fun t ht ht1 ↦ by
    have h : φ1 t ≤ φ1 1 := monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
      (fun u hu ↦ (hd1 u hu.1).continuousAt.continuousWithinAt)
      (fun u hu ↦ by
        rw [interior_Ioc] at hu
        exact (hd1 u hu.1).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        rw [interior_Ioc] at hu
        rw [(hd1 u hu.1).deriv]; exact hφ2_nn u hu.1)
      ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    linarith [hφ1_zero]
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt φ (φ1 t) t := fun t ht ↦ by
    have hkl : HasDerivAt klFun (Real.log t) t := by
      have h1 := ((hasDerivAt_id' t).mul (Real.hasDerivAt_log ht.ne')).add_const 1
        |>.sub (hasDerivAt_id' t)
      have h2 := h1.congr_deriv (by field_simp [ht.ne']; ring)
      exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by dsimp [klFun])
    have h1 := ((hasDerivAt_id' t).const_mul 2 |>.const_add 4).mul hkl
    have h2 := (((hasDerivAt_id' t).sub_const 1).pow 2).const_mul 3
    exact (h1.sub h2).congr_deriv (by dsimp only [φ1, klFun]; ring)
  have hφ_zero : φ 1 = 0 := by simp [φ, klFun]
  have hφ_nn : 0 ≤ φ x := by
    by_cases hx1 : 1 ≤ x
    · have h : φ 1 ≤ φ x := monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun u hu ↦ (hd u (by linarith [mem_Ici.mp hu])).continuousAt.continuousWithinAt)
        (fun u hu ↦ by
          rw [interior_Ici] at hu
          exact (hd u (by linarith [mem_Ioi.mp hu])).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Ici] at hu
          rw [(hd u (by linarith [mem_Ioi.mp hu])).deriv]
          exact hφ1_mono u (mem_Ioi.mp hu).le)
        (mem_Ici.mpr le_rfl) hx1 hx1
      linarith [hφ_zero]
    · push Not at hx1
      have h := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun u hu ↦ (hd u hu.1).continuousAt.continuousWithinAt)
        (fun u hu ↦ by
          rw [interior_Ioc] at hu
          exact (hd u hu.1).differentiableAt.differentiableWithinAt)
        (fun u hu ↦ by
          rw [interior_Ioc] at hu
          rw [(hd u hu.1).deriv]
          exact hφ1_anti u hu.1 hu.2.le)
        ⟨hxp, hx1.le⟩ ⟨zero_lt_one, le_rfl⟩ hx1.le
      linarith [hφ_zero]
  dsimp only [φ] at hφ_nn; linarith

/-- **Sharp Pinsker inequality** on arbitrary measurable spaces in the repo's `L¹` total variation
normalization (`tvDist μ ν = ∫⁻ |p - q|`):
`(tvDist μ ν).toReal ≤ √(2 * (klDiv μ ν).toReal)`.
This differs from `[nemirovski1983]` by normalizing `tvDist` to the `L¹` distance (twice
`sup_A |μ(A) - ν(A)|`) so the factor `2` appears under the square root. -/
@[main_result, cite nemirovski1983 "Pinsker inequality relating TV and KL divergence"
  (relation := adapted)]
theorem pinsker_tv_le_sqrt_two_kl {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hkl : klDiv μ ν ≠ ∞) :
    (tvDist μ ν).toReal ≤ Real.sqrt (2 * (klDiv μ ν).toReal) := by
  have ⟨h_ac, h_int⟩ := klDiv_ne_top_iff.mp hkl
  have htv_eq : (tvDist μ ν).toReal = ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
    rw [tvDist,
      weightedTV_eq_lintegral_of_ac measurable_const h_ac Measure.AbsolutelyContinuous.rfl]
    have h1 : ∫⁻ x, (1 : ℝ≥0∞) * ennrealDist (μ.rnDeriv ν x) (ν.rnDeriv ν x) ∂ν =
        ∫⁻ x, ENNReal.ofReal |(μ.rnDeriv ν x).toReal - 1| ∂ν := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_self ν, Measure.rnDeriv_lt_top μ ν] with x hx htop
      rw [one_mul, hx]; dsimp only [ennrealDist]
      rcases le_or_gt 1 (μ.rnDeriv ν x) with hle | hlt
      · have hle' : (1 : ℝ) ≤ (μ.rnDeriv ν x).toReal := by
          simpa using ENNReal.toReal_mono htop.ne hle
        rw [tsub_eq_zero_of_le hle, add_zero, abs_of_nonneg (sub_nonneg.mpr hle'),
          ENNReal.ofReal_sub _ zero_le_one, ENNReal.ofReal_toReal htop.ne, ENNReal.ofReal_one]
      · have hlt' : (μ.rnDeriv ν x).toReal ≤ 1 := by
          simpa using ENNReal.toReal_mono ENNReal.one_ne_top hlt.le
        rw [tsub_eq_zero_of_le hlt.le, zero_add,
          abs_of_nonpos (sub_nonpos.mpr hlt'), neg_sub,
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_one,
          ENNReal.ofReal_toReal htop.ne]
    simp only [ENNReal.coe_one, h1]
    have hm : AEStronglyMeasurable (fun x ↦ |(μ.rnDeriv ν x).toReal - 1|) ν :=
      (continuous_abs.measurable.comp
        ((Measure.measurable_rnDeriv μ ν).ennreal_toReal.sub measurable_const)).aestronglyMeasurable
    have hi : Integrable (fun x ↦ |(μ.rnDeriv ν x).toReal - 1|) ν := by
      have hp : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
        integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ ν).aemeasurable
          (by rw [Measure.lintegral_rnDeriv h_ac]; exact measure_ne_top μ univ)
      exact (hp.sub (integrable_const (1 : ℝ))).abs
    rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hkl_eq : (klDiv μ ν).toReal = ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν := by
    rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
    have hnn : ∀ x, 0 ≤ klFun (μ.rnDeriv ν x).toReal := fun x ↦ klFun_nonneg ENNReal.toReal_nonneg
    have hlt_top : ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν ≠ ∞ := by
      rwa [← klDiv_eq_lintegral_klFun_of_ac h_ac]
    have hkl_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
      ⟨(measurable_klFun.comp (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable,
        by
          have : ∫⁻ x, ‖klFun (μ.rnDeriv ν x).toReal‖ₑ ∂ν =
              ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν :=
            lintegral_congr fun x ↦ by
              rw [Real.enorm_eq_ofReal (hnn x)]
          change ∫⁻ x, ‖klFun (μ.rnDeriv ν x).toReal‖ₑ ∂ν < ∞
          rw [this]; exact hlt_top.lt_top⟩
    rw [← ofReal_integral_eq_lintegral_ofReal hkl_int (Eventually.of_forall hnn),
      ENNReal.toReal_ofReal (integral_nonneg hnn)]
  rw [htv_eq, hkl_eq]
  have hp_int : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ ν).aemeasurable
      (by rw [Measure.lintegral_rnDeriv h_ac]; exact measure_ne_top μ univ)
  have hkl_int : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν := by
    have hlt_top : ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν ≠ ∞ := by
      rwa [← klDiv_eq_lintegral_klFun_of_ac h_ac]
    refine ⟨(measurable_klFun.comp
      (Measure.measurable_rnDeriv μ ν).ennreal_toReal).aestronglyMeasurable, ?_⟩
    have : ∫⁻ x, ‖klFun (μ.rnDeriv ν x).toReal‖ₑ ∂ν =
        ∫⁻ x, ENNReal.ofReal (klFun (μ.rnDeriv ν x).toReal) ∂ν :=
      lintegral_congr fun x ↦ Real.enorm_eq_ofReal (klFun_nonneg ENNReal.toReal_nonneg)
    change ∫⁻ x, ‖klFun (μ.rnDeriv ν x).toReal‖ₑ ∂ν < ∞
    rw [this]; exact hlt_top.lt_top
  -- Direct AM-GM: for every `t > 0`, `|p - 1| ≤ (t/2)*(4 + 2*p) + (1/(2*t))*(klFun p / 3)`.
  have hamgm : ∀ t : ℝ, 0 < t →
      ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν ≤
        (t / 2) * 6 + (1 / (2 * t)) * ((∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν) / 3) := fun t ht ↦ by
    have hp_val : ∫ x, (μ.rnDeriv ν x).toReal ∂ν = 1 := by
      have h := Measure.lintegral_rnDeriv h_ac
      have h1 : (∫⁻ x, ENNReal.ofReal (μ.rnDeriv ν x).toReal ∂ν) = μ univ := by
        rw [← h]; refine lintegral_congr_ae ?_
        filter_upwards [Measure.rnDeriv_lt_top μ ν] with x hx
        exact ENNReal.ofReal_toReal hx.ne
      rw [← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall fun _ ↦
        ENNReal.toReal_nonneg), measure_univ] at h1
      have := congrArg ENNReal.toReal h1
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
        ENNReal.toReal_one] at this
    have hpt : ∀ x, |(μ.rnDeriv ν x).toReal - 1| ≤
        (t / 2) * (4 + 2 * (μ.rnDeriv ν x).toReal) +
          (1 / (2 * t)) * (klFun (μ.rnDeriv ν x).toReal / 3) := fun x ↦ by
      have hsp := scalar_pinsker_ineq (x := (μ.rnDeriv ν x).toReal) ENNReal.toReal_nonneg
      have h1 : 0 ≤ (t * (4 + 2 * (μ.rnDeriv ν x).toReal) -
          2 * |(μ.rnDeriv ν x).toReal - 1| +
          klFun (μ.rnDeriv ν x).toReal / (3 * t)) := by
        have hsq : 0 ≤ (Real.sqrt (t * (4 + 2 * (μ.rnDeriv ν x).toReal)) -
            Real.sqrt (klFun (μ.rnDeriv ν x).toReal / (3 * t))) ^ 2 := sq_nonneg _
        have ha : 0 ≤ t * (4 + 2 * (μ.rnDeriv ν x).toReal) := by positivity
        have hb : 0 ≤ klFun (μ.rnDeriv ν x).toReal / (3 * t) :=
          div_nonneg (klFun_nonneg ENNReal.toReal_nonneg) (by positivity)
        have hprod : (|(μ.rnDeriv ν x).toReal - 1|) ^ 2 ≤
            (t * (4 + 2 * (μ.rnDeriv ν x).toReal)) * (klFun (μ.rnDeriv ν x).toReal / (3 * t)) := by
          rw [sq_abs]
          have heq : (t * (4 + 2 * (μ.rnDeriv ν x).toReal)) *
              (klFun (μ.rnDeriv ν x).toReal / (3 * t)) =
              (4 + 2 * (μ.rnDeriv ν x).toReal) * klFun (μ.rnDeriv ν x).toReal / 3 := by
            field_simp [ht.ne']
          rw [heq]; linarith
        have hsqrt : |(μ.rnDeriv ν x).toReal - 1| ≤
            Real.sqrt (t * (4 + 2 * (μ.rnDeriv ν x).toReal)) *
              Real.sqrt (klFun (μ.rnDeriv ν x).toReal / (3 * t)) := by
          rw [← Real.sqrt_mul ha]
          calc |(μ.rnDeriv ν x).toReal - 1|
              = Real.sqrt (|(μ.rnDeriv ν x).toReal - 1| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
            _ ≤ _ := Real.sqrt_le_sqrt hprod
        nlinarith [hsq, Real.sq_sqrt ha, Real.sq_sqrt hb, hsqrt]
      field_simp [ht.ne'] at h1 ⊢; linarith
    have hint_rhs : Integrable (fun x ↦
        (t / 2) * (4 + 2 * (μ.rnDeriv ν x).toReal) +
          (1 / (2 * t)) * (klFun (μ.rnDeriv ν x).toReal / 3)) ν :=
      (((integrable_const (4 : ℝ)).add (hp_int.const_mul 2)).const_mul (t / 2)).add
        ((hkl_int.div_const 3).const_mul (1 / (2 * t)))
    have hle := integral_mono ((hp_int.sub (integrable_const 1)).abs) hint_rhs hpt
    have hrhs_eq : ∫ x, ((t / 2) * (4 + 2 * (μ.rnDeriv ν x).toReal) +
        (1 / (2 * t)) * (klFun (μ.rnDeriv ν x).toReal / 3)) ∂ν =
        (t / 2) * 6 + (1 / (2 * t)) * ((∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν) / 3) := by
      have ha_int : Integrable (fun x ↦ (t / 2) * (4 + 2 * (μ.rnDeriv ν x).toReal)) ν :=
        ((integrable_const (4 : ℝ)).add (hp_int.const_mul 2)).const_mul (t / 2)
      have hb_int : Integrable (fun x ↦ (1 / (2 * t)) * (klFun (μ.rnDeriv ν x).toReal / 3)) ν :=
        (hkl_int.div_const 3).const_mul (1 / (2 * t))
      rw [integral_add ha_int hb_int,
        integral_const_mul, integral_add (integrable_const 4) (hp_int.const_mul 2),
        integral_const, probReal_univ, one_smul, integral_const_mul, hp_val,
        integral_const_mul, integral_div]
      ring
    exact hle.trans_eq hrhs_eq
  have hkl_nn : 0 ≤ ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν :=
    integral_nonneg fun _ ↦ klFun_nonneg ENNReal.toReal_nonneg
  by_cases hkl0 : ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν = 0
  · rw [hkl0, mul_zero, Real.sqrt_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h := hamgm (ε / 3) (by positivity)
    rw [hkl0] at h; linarith
  · have hkl_pos : 0 < ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν := lt_of_le_of_ne hkl_nn (Ne.symm hkl0)
    let K := ∫ x, klFun (μ.rnDeriv ν x).toReal ∂ν
    let t := Real.sqrt (K / 18)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by positivity)
    have h := hamgm t ht_pos
    have hsq : t ^ 2 = K / 18 := Real.sq_sqrt (by positivity)
    calc ∫ x, |(μ.rnDeriv ν x).toReal - 1| ∂ν
        ≤ t / 2 * 6 + 1 / (2 * t) * (K / 3) := h
      _ = Real.sqrt (2 * K) := by
          have : t / 2 * 6 + 1 / (2 * t) * (K / 3) = 6 * t := by
            field_simp [ht_pos.ne']; nlinarith [hsq]
          rw [this]
          refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
          rw [mul_pow, hsq, Real.sq_sqrt (by positivity)]; ring

/-- **Le Cam's two-point minimax lower bound** via `tvDist` and `klDiv`:
for any two probability measures `μ₀, μ₁` on an arbitrary measurable space `S` and any nonnegative
integrable losses `L₀, L₁` with pointwise separation `∀ x, 2 * Δ ≤ L₀ x + L₁ x`,
`Δ * (1 - (tvDist μ₀ μ₁).toReal / 2) ≤ max (∫ L₀ ∂μ₀) (∫ L₁ ∂μ₁)`, and if `klDiv μ₀ μ₁ ≠ ∞`,
`Δ * (1 - √((klDiv μ₀ μ₁).toReal / 2)) ≤ max (∫ L₀ ∂μ₀) (∫ L₁ ∂μ₁)`.
This differs from `[nemirovski1983]` by using the repository's `L¹` total variation normalization
and `klDiv` directly on arbitrary measurable spaces. -/
@[main_result, cite nemirovski1983 "Le Cam two-point minimax lower bound via TV and KL"
  (relation := adapted)]
theorem le_cam_two_point_lower_bound {S : Type*} [MeasurableSpace S]
    (μ₀ μ₁ : Measure S) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure μ₁]
    {L₀ L₁ : S → ℝ} (hL₀_nn : ∀ x, 0 ≤ L₀ x) (hL₁_nn : ∀ x, 0 ≤ L₁ x)
    (hL₀_int : Integrable L₀ μ₀) (hL₁_int : Integrable L₁ μ₁)
    {Δ : ℝ} (hΔ : 0 ≤ Δ) (hsep : ∀ x, 2 * Δ ≤ L₀ x + L₁ x) :
    Δ * (1 - (tvDist μ₀ μ₁).toReal / 2) ≤ max (∫ x, L₀ x ∂μ₀) (∫ x, L₁ x ∂μ₁) ∧
    (klDiv μ₀ μ₁ ≠ ∞ →
      Δ * (1 - Real.sqrt ((klDiv μ₀ μ₁).toReal / 2)) ≤
        max (∫ x, L₀ x ∂μ₀) (∫ x, L₁ x ∂μ₁)) := by
  let ρ := μ₀ + μ₁
  have h0 : μ₀ ≪ ρ := Measure.AbsolutelyContinuous.rfl.add_right μ₁
  have h1 : μ₁ ≪ ρ := Measure.AbsolutelyContinuous.mk fun A _ hA ↦
    nonpos_iff_eq_zero.mp ((le_add_self : μ₁ A ≤ μ₀ A + μ₁ A).trans hA.le)
  let p : S → ℝ := fun x ↦ (μ₀.rnDeriv ρ x).toReal
  let q : S → ℝ := fun x ↦ (μ₁.rnDeriv ρ x).toReal
  have hp_int : Integrable p ρ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ₀ ρ).aemeasurable
      (by rw [Measure.lintegral_rnDeriv h0]; exact measure_ne_top μ₀ univ)
  have hq_int : Integrable q ρ :=
    integrable_toReal_of_lintegral_ne_top (Measure.measurable_rnDeriv μ₁ ρ).aemeasurable
      (by rw [Measure.lintegral_rnDeriv h1]; exact measure_ne_top μ₁ univ)
  have hp_one : ∫ x, p x ∂ρ = 1 := by
    have h := Measure.lintegral_rnDeriv h0
    have hl : ∫⁻ x, ENNReal.ofReal (p x) ∂ρ = 1 := by
      rw [← measure_univ (μ := μ₀), ← h]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top μ₀ ρ] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [← ofReal_integral_eq_lintegral_ofReal hp_int (Eventually.of_forall fun _ ↦
      ENNReal.toReal_nonneg)] at hl
    have := congrArg ENNReal.toReal hl
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.toReal_one] at this
  have hq_one : ∫ x, q x ∂ρ = 1 := by
    have h := Measure.lintegral_rnDeriv h1
    have hl : ∫⁻ x, ENNReal.ofReal (q x) ∂ρ = 1 := by
      rw [← measure_univ (μ := μ₁), ← h]
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top μ₁ ρ] with x hx
      exact ENNReal.ofReal_toReal hx.ne
    rw [← ofReal_integral_eq_lintegral_ofReal hq_int (Eventually.of_forall fun _ ↦
      ENNReal.toReal_nonneg)] at hl
    have := congrArg ENNReal.toReal hl
    rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg),
      ENNReal.toReal_one] at this
  have htv_eq : (tvDist μ₀ μ₁).toReal = ∫ x, |p x - q x| ∂ρ := by
    rw [tvDist_def]
    have hl : ∫⁻ x, ennrealDist (μ₀.rnDeriv ρ x) (μ₁.rnDeriv ρ x) ∂ρ =
        ∫⁻ x, ENNReal.ofReal |p x - q x| ∂ρ := by
      refine lintegral_congr_ae ?_
      filter_upwards [Measure.rnDeriv_lt_top μ₀ ρ, Measure.rnDeriv_lt_top μ₁ ρ] with x hpx hqx
      dsimp only [ennrealDist]
      rcases le_or_gt (μ₁.rnDeriv ρ x) (μ₀.rnDeriv ρ x) with hle | hlt
      · have hle' : q x ≤ p x := ENNReal.toReal_mono hpx.ne hle
        rw [tsub_eq_zero_of_le hle, add_zero, abs_of_nonneg (sub_nonneg.mpr hle'),
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hpx.ne,
          ENNReal.ofReal_toReal hqx.ne]
      · have hlt' : p x ≤ q x := ENNReal.toReal_mono hqx.ne hlt.le
        rw [tsub_eq_zero_of_le hlt.le, zero_add,
          abs_of_nonpos (sub_nonpos.mpr hlt'), neg_sub,
          ENNReal.ofReal_sub _ ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hqx.ne,
          ENNReal.ofReal_toReal hpx.ne]
    have habs_int : Integrable (fun x ↦ |p x - q x|) ρ := (hp_int.sub hq_int).abs
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal habs_int
        (Eventually.of_forall fun _ ↦ abs_nonneg _),
      ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
  have hmin_int : Integrable (fun x ↦ min (p x) (q x)) ρ := hp_int.inf hq_int
  have hmin_val : ∫ x, min (p x) (q x) ∂ρ = 1 - (tvDist μ₀ μ₁).toReal / 2 := by
    have hpt : ∀ x, min (p x) (q x) = (p x + q x - |p x - q x|) / 2 := fun x ↦ by
      rcases le_total (p x) (q x) with hle | hle
      · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [min_eq_right hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    have hadd_int : Integrable (fun x ↦ p x + q x) ρ := hp_int.add hq_int
    have habs_int : Integrable (fun x ↦ |p x - q x|) ρ := (hp_int.sub hq_int).abs
    simp_rw [hpt]
    rw [integral_div, integral_sub hadd_int habs_int,
      integral_add hp_int hq_int, hp_one, hq_one, ← htv_eq]
    ring
  have hI0 : ∫ x, L₀ x ∂μ₀ = ∫ x, p x * L₀ x ∂ρ := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ₀ ρ h0]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ₀ ρ)
      (Measure.rnDeriv_lt_top μ₀ ρ)]
    rfl
  have hI1 : ∫ x, L₁ x ∂μ₁ = ∫ x, q x * L₁ x ∂ρ := by
    conv_lhs => rw [← Measure.withDensity_rnDeriv_eq μ₁ ρ h1]
    rw [integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv μ₁ ρ)
      (Measure.rnDeriv_lt_top μ₁ ρ)]
    rfl
  have hI0_int : Integrable (fun x ↦ p x * L₀ x) ρ := by
    have hL0' : Integrable L₀ (ρ.withDensity (μ₀.rnDeriv ρ)) := by
      rwa [Measure.withDensity_rnDeriv_eq μ₀ ρ h0]
    exact (integrable_withDensity_iff_integrable_smul₀'
      (Measure.measurable_rnDeriv μ₀ ρ).aemeasurable (Measure.rnDeriv_lt_top μ₀ ρ)).mp hL0'
  have hI1_int : Integrable (fun x ↦ q x * L₁ x) ρ := by
    have hL1' : Integrable L₁ (ρ.withDensity (μ₁.rnDeriv ρ)) := by
      rwa [Measure.withDensity_rnDeriv_eq μ₁ ρ h1]
    exact (integrable_withDensity_iff_integrable_smul₀'
      (Measure.measurable_rnDeriv μ₁ ρ).aemeasurable (Measure.rnDeriv_lt_top μ₁ ρ)).mp hL1'
  have hsum_ge : 2 * Δ * (1 - (tvDist μ₀ μ₁).toReal / 2) ≤
      (∫ x, L₀ x ∂μ₀) + (∫ x, L₁ x ∂μ₁) := by
    rw [← hmin_val, ← integral_const_mul, hI0, hI1, ← integral_add hI0_int hI1_int]
    refine integral_mono (hmin_int.const_mul (2 * Δ)) (hI0_int.add hI1_int) fun x ↦ ?_
    have hmn : 0 ≤ min (p x) (q x) := le_min ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    calc 2 * Δ * min (p x) (q x)
        ≤ (L₀ x + L₁ x) * min (p x) (q x) := mul_le_mul_of_nonneg_right (hsep x) hmn
      _ = min (p x) (q x) * L₀ x + min (p x) (q x) * L₁ x := by ring
      _ ≤ p x * L₀ x + q x * L₁ x := add_le_add
          (mul_le_mul_of_nonneg_right (min_le_left _ _) (hL₀_nn x))
          (mul_le_mul_of_nonneg_right (min_le_right _ _) (hL₁_nn x))
  have htv_bound : Δ * (1 - (tvDist μ₀ μ₁).toReal / 2) ≤ max (∫ x, L₀ x ∂μ₀) (∫ x, L₁ x ∂μ₁) := by
    linarith [le_max_left (∫ x, L₀ x ∂μ₀) (∫ x, L₁ x ∂μ₁),
      le_max_right (∫ x, L₀ x ∂μ₀) (∫ x, L₁ x ∂μ₁)]
  refine ⟨htv_bound, fun hkl ↦ ?_⟩
  have hp_k := pinsker_tv_le_sqrt_two_kl μ₀ μ₁ hkl
  have hsq_eq : Real.sqrt (2 * (klDiv μ₀ μ₁).toReal) / 2 =
      Real.sqrt ((klDiv μ₀ μ₁).toReal / 2) := by
    refine (sq_eq_sq₀ (by positivity) (Real.sqrt_nonneg _)).mp ?_
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; ring
  have hle : Δ * (1 - Real.sqrt ((klDiv μ₀ μ₁).toReal / 2)) ≤
      Δ * (1 - (tvDist μ₀ μ₁).toReal / 2) := by
    rw [← hsq_eq]; nlinarith
  exact hle.trans htv_bound

end PinskerAndLeCam

section GaussianAndAdaptiveKL

/-- Exact Kullback–Leibler divergence between two real Gaussians with equal positive variance:
`klDiv (gaussianReal μ₀ v) (gaussianReal μ₁ v) = ENNReal.ofReal ((μ₀ - μ₁)² / (2 * v))`. -/
lemma klDiv_gaussianReal_same_var (μ₀ μ₁ : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    klDiv (gaussianReal μ₀ v) (gaussianReal μ₁ v) =
      ENNReal.ofReal ((μ₀ - μ₁) ^ 2 / (2 * (v : ℝ))) := by
  have hv_pos : (0 : ℝ) < (v : ℝ) := by positivity
  have h0 : gaussianReal μ₀ v = volume.withDensity (gaussianPDF μ₀ v) :=
    gaussianReal_of_var_ne_zero μ₀ hv
  have h1 : gaussianReal μ₁ v = volume.withDensity (gaussianPDF μ₁ v) :=
    gaussianReal_of_var_ne_zero μ₁ hv
  have hvol_ac : volume ≪ gaussianReal μ₁ v := Measure.AbsolutelyContinuous.mk fun s hs h0s ↦ by
    rw [h1, withDensity_apply _ hs, lintegral_eq_zero_iff (measurable_gaussianPDF μ₁ v)] at h0s
    have hfalse : ∀ᵐ x ∂volume.restrict s, False := h0s.mono fun x hx ↦
      (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos μ₁ v x hv)).ne' hx
    rw [ae_iff, not_false_eq_true] at hfalse
    simpa [Measure.restrict_apply_univ] using hfalse
  have hac : gaussianReal μ₀ v ≪ gaussianReal μ₁ v :=
    (by rw [h0]; exact withDensity_absolutelyContinuous _ _ : gaussianReal μ₀ v ≪ volume).trans
      hvol_ac
  have hllr : llr (gaussianReal μ₀ v) (gaussianReal μ₁ v) =ᵐ[gaussianReal μ₀ v]
      fun x ↦ ((μ₀ - μ₁) / (v : ℝ)) * (x - μ₀) + (μ₀ - μ₁) ^ 2 / (2 * (v : ℝ)) := by
    rw [llr_def]
    have hrn : (gaussianReal μ₀ v).rnDeriv (gaussianReal μ₁ v) =ᵐ[volume]
        fun x ↦ gaussianPDF μ₀ v x / gaussianPDF μ₁ v x := by
      have hmul := Measure.rnDeriv_mul_rnDeriv (μ := gaussianReal μ₀ v)
        (ν := gaussianReal μ₁ v) (κ := volume) hac
      have h0v : (gaussianReal μ₀ v).rnDeriv volume =ᵐ[volume] gaussianPDF μ₀ v := by
        rw [h0]; exact Measure.rnDeriv_withDensity volume (measurable_gaussianPDF μ₀ v)
      have h1v : (gaussianReal μ₁ v).rnDeriv volume =ᵐ[volume] gaussianPDF μ₁ v := by
        rw [h1]; exact Measure.rnDeriv_withDensity volume (measurable_gaussianPDF μ₁ v)
      filter_upwards [hmul, h0v, h1v] with x hx hx0 hx1
      have h1p : gaussianPDF μ₁ v x ≠ 0 :=
        (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos μ₁ v x hv)).ne'
      have h1t : gaussianPDF μ₁ v x ≠ ∞ := ENNReal.ofReal_ne_top
      dsimp only [Pi.mul_apply] at hx
      rw [hx0, hx1] at hx
      exact (ENNReal.eq_div_iff h1p h1t).mpr (by rw [mul_comm]; exact hx)
    have hvol : ∀ᵐ x ∂(gaussianReal μ₀ v),
        (gaussianReal μ₀ v).rnDeriv (gaussianReal μ₁ v) x =
          gaussianPDF μ₀ v x / gaussianPDF μ₁ v x :=
      (by rw [h0]; exact withDensity_absolutelyContinuous _ _ : gaussianReal μ₀ v ≪ volume) hrn
    filter_upwards [hvol] with x hx
    rw [hx, gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos μ₁ v x hv),
      ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg μ₀ v x)
        (gaussianPDFReal_nonneg μ₁ v x))]
    rw [gaussianPDFReal_def, gaussianPDFReal_def]
    have hc_pos : 0 < (√(2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    rw [mul_div_mul_left _ _ hc_pos.ne', ← Real.exp_sub, Real.log_exp]
    field_simp [hv_pos.ne']; ring
  have hid_int : Integrable (fun a : ℝ ↦ a) (gaussianReal μ₀ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hint : Integrable (llr (gaussianReal μ₀ v) (gaussianReal μ₁ v)) (gaussianReal μ₀ v) := by
    refine Integrable.congr ?_ hllr.symm
    exact ((hid_int.sub (integrable_const μ₀)).const_mul _).add (integrable_const _)
  have hlin_int : Integrable (fun a : ℝ ↦ ((μ₀ - μ₁) / (v : ℝ)) * (a - μ₀))
      (gaussianReal μ₀ v) := (hid_int.sub (integrable_const μ₀)).const_mul _
  rw [klDiv_of_ac_of_integrable hac hint, integral_congr_ae hllr,
    integral_add hlin_int (integrable_const _),
    integral_const_mul, integral_sub hid_int (integrable_const μ₀),
    integral_id_gaussianReal, integral_const, probReal_univ, one_smul, sub_self, mul_zero,
    zero_add, integral_const, probReal_univ, one_smul, probReal_univ]
  ring_nf

/-- Conditional KL divergence bound for a composition-product with identical first marginal:
if `∀ x, klDiv (κ x) (η x) ≤ c`, then `klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ c` (for probability `μ`). -/
lemma klDiv_compProd_right_le_const {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace.CountableOrCountablyGenerated α β]
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ η : Kernel α β) [IsMarkovKernel κ] [IsMarkovKernel η]
    {c : ℝ≥0∞} (hbound : ∀ x, klDiv (κ x) (η x) ≤ c) :
    klDiv (μ ⊗ₘ κ) (μ ⊗ₘ η) ≤ c := by
  by_cases hc : c = ∞
  · rw [hc]; exact le_top
  have h_ac_all : ∀ x, κ x ≪ η x := fun x ↦ by
    by_contra hn
    have : klDiv (κ x) (η x) = ∞ := klDiv_of_not_ac hn
    exact hc (top_unique (this ▸ hbound x))
  have h_ac : μ ⊗ₘ κ ≪ μ ⊗ₘ η :=
    Measure.AbsolutelyContinuous.rfl.compProd (Eventually.of_forall h_ac_all)
  rw [klDiv_eq_lintegral_klFun_of_ac h_ac]
  have hrn : (μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) =ᵐ[μ ⊗ₘ η] fun p ↦ κ.rnDeriv η p.1 p.2 :=
    rnDeriv_measure_compProd_right μ κ η
  calc ∫⁻ p, ENNReal.ofReal (klFun ((μ ⊗ₘ κ).rnDeriv (μ ⊗ₘ η) p).toReal) ∂(μ ⊗ₘ η)
      = ∫⁻ p, ENNReal.ofReal (klFun (κ.rnDeriv η p.1 p.2).toReal) ∂(μ ⊗ₘ η) :=
        lintegral_congr_ae (hrn.mono fun p hp ↦ by dsimp only at hp ⊢; rw [hp])
    _ = ∫⁻ x, (∫⁻ y, ENNReal.ofReal (klFun (κ.rnDeriv η x y).toReal) ∂(η x)) ∂μ :=
        Measure.lintegral_compProd (measurable_klFun.comp
          (κ.measurable_rnDeriv η).ennreal_toReal |>.ennreal_ofReal)
    _ = ∫⁻ x, klDiv (κ x) (η x) ∂μ := by
        refine lintegral_congr fun x ↦ ?_
        rw [klDiv_eq_lintegral_klFun_of_ac (h_ac_all x)]
        have hkx : κ.rnDeriv η x =ᵐ[η x] (κ x).rnDeriv (η x) :=
          Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ) (η := η) (a := x)
        exact lintegral_congr_ae (hkx.mono fun y hy ↦ by dsimp only; rw [hy])
    _ ≤ ∫⁻ _ : α, c ∂μ := lintegral_mono hbound
    _ = c := by rw [lintegral_const, measure_univ, mul_one]

/-- Adaptive sequential `T`-query transcript measure generated by a query rule `q` interacting
with a stochastic oracle Markov kernel `κ`. -/
noncomputable def adaptiveTranscript {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (q : ∀ k : ℕ, (Fin k → Y) → X) (hq : ∀ k, Measurable (q k)) :
    ∀ k : ℕ, Measure (Fin k → Y)
  | 0 => Measure.dirac Fin.elim0
  | k + 1 =>
      let μ := adaptiveTranscript κ q hq k
      let step : Kernel (Fin k → Y) Y := κ.comap (q k) (hq k)
      (μ ⊗ₘ step).map fun p ↦ Fin.snoc p.1 p.2

instance adaptiveTranscript_isProbability {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (κ : Kernel X Y) [IsMarkovKernel κ]
    (q : ∀ k : ℕ, (Fin k → Y) → X) (hq : ∀ k, Measurable (q k)) :
    ∀ k : ℕ, IsProbabilityMeasure (adaptiveTranscript κ q hq k)
  | 0 => by dsimp [adaptiveTranscript]; infer_instance
  | k + 1 => by
      have := adaptiveTranscript_isProbability κ q hq k
      dsimp [adaptiveTranscript]
      have hsnoc : Measurable (fun p : (Fin k → Y) × Y ↦
          (Fin.snoc (α := fun _ ↦ Y) p.1 p.2 : Fin (k + 1) → Y)) :=
        measurable_pi_iff.mpr fun i ↦ by
          refine Fin.lastCases ?_ ?_ i
          · simpa only [Fin.snoc_last] using
              (measurable_snd : Measurable fun p : (Fin k → Y) × Y ↦ p.2)
          · intro j
            have h1 : Measurable fun p : (Fin k → Y) × Y ↦ p.1 j :=
              (measurable_pi_apply j).comp measurable_fst
            simpa only [Fin.snoc_castSucc] using h1
      exact ⟨by rw [Measure.map_apply hsnoc MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

/-- **Adaptive sequential stochastic oracle KL chain rule.** For ANY measurable adaptive `T`-query
algorithm `q` interacting with two Markov oracle kernels `κ₀, κ₁ : Kernel X Y` satisfying
`∀ x, klDiv (κ₀ x) (κ₁ x) ≤ η`, the KL divergence between the full `T`-round transcripts satisfies
`klDiv (adaptiveTranscript κ₀ q hq T) (adaptiveTranscript κ₁ q hq T) ≤ T * η`.
This differs from `[agarwal2012]` by stating the chain rule directly for arbitrary Markov kernels
`κ₀, κ₁` on any standard Borel observation space `Y` via Mathlib's `klDiv_compProd_eq_add`. -/
@[main_result, cite agarwal2012 "Adaptive sequential oracle KL divergence chain rule"
  (relation := adapted)]
theorem klDiv_adaptive_oracle_le {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y]
    (κ₀ κ₁ : Kernel X Y) [IsMarkovKernel κ₀] [IsMarkovKernel κ₁]
    (q : ∀ k : ℕ, (Fin k → Y) → X) (hq : ∀ k, Measurable (q k))
    {η : ℝ≥0∞} (hη : ∀ x : X, klDiv (κ₀ x) (κ₁ x) ≤ η) (T : ℕ) :
    klDiv (adaptiveTranscript κ₀ q hq T) (adaptiveTranscript κ₁ q hq T) ≤ (T : ℝ≥0∞) * η := by
  induction T with
  | zero =>
      dsimp [adaptiveTranscript]
      simp [klDiv_self]
  | succ k ih =>
      have := adaptiveTranscript_isProbability κ₀ q hq k
      have := adaptiveTranscript_isProbability κ₁ q hq k
      dsimp only [adaptiveTranscript]
      have hsnoc : Measurable (fun p : (Fin k → Y) × Y ↦
          (Fin.snoc (α := fun _ ↦ Y) p.1 p.2 : Fin (k + 1) → Y)) :=
        measurable_pi_iff.mpr fun i ↦ by
          refine Fin.lastCases ?_ ?_ i
          · simpa only [Fin.snoc_last] using
              (measurable_snd : Measurable fun p : (Fin k → Y) × Y ↦ p.2)
          · intro j
            have h1 : Measurable fun p : (Fin k → Y) × Y ↦ p.1 j :=
              (measurable_pi_apply j).comp measurable_fst
            simpa only [Fin.snoc_castSucc] using h1
      calc klDiv (((adaptiveTranscript κ₀ q hq k) ⊗ₘ (κ₀.comap (q k) (hq k))).map
              fun p ↦ (Fin.snoc (α := fun _ ↦ Y) p.1 p.2 : Fin (k + 1) → Y))
            (((adaptiveTranscript κ₁ q hq k) ⊗ₘ (κ₁.comap (q k) (hq k))).map
              fun p ↦ (Fin.snoc (α := fun _ ↦ Y) p.1 p.2 : Fin (k + 1) → Y))
          ≤ klDiv ((adaptiveTranscript κ₀ q hq k) ⊗ₘ (κ₀.comap (q k) (hq k)))
              ((adaptiveTranscript κ₁ q hq k) ⊗ₘ (κ₁.comap (q k) (hq k))) :=
            klDiv_map_le _ _ hsnoc
        _ = klDiv (adaptiveTranscript κ₀ q hq k) (adaptiveTranscript κ₁ q hq k) +
              klDiv ((adaptiveTranscript κ₀ q hq k) ⊗ₘ (κ₀.comap (q k) (hq k)))
                ((adaptiveTranscript κ₀ q hq k) ⊗ₘ (κ₁.comap (q k) (hq k))) :=
            klDiv_compProd_eq_add _ _ _ _
        _ ≤ (k : ℝ≥0∞) * η + η :=
            add_le_add ih (klDiv_compProd_right_le_const _ _ _ fun h ↦ by
              rw [Kernel.comap_apply, Kernel.comap_apply]; exact hη (q k h))
        _ = ((k + 1 : ℕ) : ℝ≥0∞) * η := by push_cast; ring

end GaussianAndAdaptiveKL

section StochasticLowerBounds

/-- Measurable Gaussian stochastic gradient oracle kernel returning `N(g x, v)` at query `x`. -/
noncomputable def gaussGradOracle (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) : Kernel ℝ ℝ where
  toFun x := gaussianReal (g x) v
  measurable' := measurable_gaussianReal.comp (hg.prodMk measurable_const)

instance gaussGradOracle_isMarkov (g : ℝ → ℝ) (hg : Measurable g) (v : ℝ≥0) :
    IsMarkovKernel (gaussGradOracle g hg v) :=
  ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (gaussianReal (g x) v))⟩

/-- **Minimax stochastic convex Lipschitz oracle lower bound (`[nemirovski1983]`,
`[agarwal2012]`).** For any `L₀ > 0`, `R > 0`, Gaussian noise variance `σ² > 0` (`v = σ²`), horizon
`T ≥ 1`, and ANY adaptive measurable `T`-query algorithm `(q, out)` returning a point in `[-R, R]`,
there exists a linear `L₀`-Lipschitz convex function `f : ℝ → ℝ` with minimizer `p ∈ [-R, R]` such
that the expected optimality gap satisfies:
`(R / 4) * min L₀ (σ / (2 * √T)) ≤ E[f (out transcript) - f p]`.
This differs from `[agarwal2012]` by using an exact two-point Le Cam construction with Gaussian
gradient noise and Mathlib's adaptive `klDiv` chain rule. -/
@[main_result, cite agarwal2012 "Minimax Omega(sigma R / sqrt T) stochastic convex lower bound"
  (relation := adapted)]
theorem stochastic_convex_lipschitz_lower_bound {L₀ R σ : ℝ} {T : ℕ}
    (hL₀ : 0 < L₀) (hR : 0 < R) (hσ : 0 < σ) (hT : 1 ≤ T)
    (q : ∀ k : ℕ, (Fin k → ℝ) → ℝ) (hq : ∀ k, Measurable (q k))
    (out : (Fin T → ℝ) → ℝ) (hout : Measurable out)
    (hfeas : ∀ h, out h ∈ Icc (-R) R) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ∃ (f g : ℝ → ℝ) (hg : Measurable g) (p : ℝ),
      ConvexOn ℝ (Icc (-R) R) f ∧
      (∀ x, HasDerivAt f (g x) x) ∧
      (∀ x, |g x| ≤ L₀) ∧
      IsMinOn f (Icc (-R) R) p ∧
      (R / 4) * min L₀ (σ / (2 * Real.sqrt (T : ℝ))) ≤
        ∫ h, (f (out h) - f p) ∂adaptiveTranscript (gaussGradOracle g hg v) q hq T := by
  -- Use `g₊(x) = δ`, `g₋(x) = -δ` (both constant, so `measurable_const`!).
  intro v
  let δ : ℝ := min L₀ (σ / (2 * Real.sqrt (T : ℝ)))
  have hv_ne : v ≠ 0 := by intro h; have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith [hσ]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  have hδ_pos : 0 < δ := lt_min hL₀ (by positivity)
  have hδ_le_L : δ ≤ L₀ := min_le_left _ _
  have hδ_le_s : δ ≤ σ / (2 * Real.sqrt (T : ℝ)) := min_le_right _ _
  let f₀ : ℝ → ℝ := fun x ↦ δ * x
  let f₁ : ℝ → ℝ := fun x ↦ -δ * x
  let g₀ : ℝ → ℝ := fun _ ↦ δ
  let g₁ : ℝ → ℝ := fun _ ↦ -δ
  let μ₀ := adaptiveTranscript (gaussGradOracle g₀ measurable_const v) q hq T
  let μ₁ := adaptiveTranscript (gaussGradOracle g₁ measurable_const v) q hq T
  let L0 : (Fin T → ℝ) → ℝ := fun h ↦ f₀ (out h) - f₀ (-R)
  let L1 : (Fin T → ℝ) → ℝ := fun h ↦ f₁ (out h) - f₁ R
  have hkl_step : ∀ x : ℝ, klDiv (gaussGradOracle g₀ measurable_const v x)
      (gaussGradOracle g₁ measurable_const v x) ≤ ENNReal.ofReal (2 * δ ^ 2 / σ ^ 2) := fun _ ↦ by
    change klDiv (gaussianReal δ v) (gaussianReal (-δ) v) ≤ _
    rw [klDiv_gaussianReal_same_var δ (-δ) hv_ne]
    refine ENNReal.ofReal_le_ofReal ?_
    change (δ - -δ) ^ 2 / (2 * σ ^ 2) ≤ 2 * δ ^ 2 / σ ^ 2
    field_simp [hσ.ne']; ring_nf; exact le_rfl
  have hkl_tot : klDiv μ₀ μ₁ ≤ ENNReal.ofReal (1 / 2) := by
    calc klDiv μ₀ μ₁
        ≤ (T : ℝ≥0∞) * ENNReal.ofReal (2 * δ ^ 2 / σ ^ 2) :=
          klDiv_adaptive_oracle_le _ _ q hq hkl_step T
      _ = ENNReal.ofReal ((T : ℝ) * (2 * δ ^ 2 / σ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
      _ ≤ ENNReal.ofReal (1 / 2) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq : δ ^ 2 ≤ σ ^ 2 / (4 * (T : ℝ)) := by
            have := pow_le_pow_left₀ hδ_pos.le hδ_le_s 2
            rw [div_pow, mul_pow, Real.sq_sqrt hT_pos.le] at this
            linarith
          calc (T : ℝ) * (2 * δ ^ 2 / σ ^ 2)
              ≤ (T : ℝ) * (2 * (σ ^ 2 / (4 * (T : ℝ))) / σ ^ 2) := by gcongr
            _ = 1 / 2 := by field_simp [hT_pos.ne', hσ.ne']; norm_num
  have hkl_ne_top : klDiv μ₀ μ₁ ≠ ∞ := (hkl_tot.trans_lt ENNReal.ofReal_lt_top).ne
  have hL0_nn : ∀ h, 0 ≤ L0 h := fun h ↦ by
    dsimp only [L0, f₀]; nlinarith [(hfeas h).1, hδ_pos]
  have hL1_nn : ∀ h, 0 ≤ L1 h := fun h ↦ by
    dsimp only [L1, f₁]; nlinarith [(hfeas h).2, hδ_pos]
  have hL0_int : Integrable L0 μ₀ :=
    Integrable.of_bound ((hout.const_mul δ).sub measurable_const).aestronglyMeasurable
      (2 * δ * R) (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hL0_nn h)]
        dsimp only [L0, f₀]; nlinarith [(hfeas h).2, hδ_pos])
  have hL1_int : Integrable L1 μ₁ :=
    Integrable.of_bound ((hout.const_mul (-δ)).sub measurable_const).aestronglyMeasurable
      (2 * δ * R) (Eventually.of_forall fun h ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hL1_nn h)]
        dsimp only [L1, f₁]; nlinarith [(hfeas h).1, hδ_pos])
  have hsep : ∀ h, 2 * (δ * R) ≤ L0 h + L1 h := fun h ↦ by
    dsimp only [L0, L1, f₀, f₁]; linarith
  have hlc := (le_cam_two_point_lower_bound μ₀ μ₁ hL0_nn hL1_nn hL0_int hL1_int
    (by positivity) hsep).2 hkl_ne_top
  have hsqrt_le : Real.sqrt ((klDiv μ₀ μ₁).toReal / 2) ≤ 1 / 2 := by
    have hk : (klDiv μ₀ μ₁).toReal ≤ 1 / 2 := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_tot
    calc Real.sqrt ((klDiv μ₀ μ₁).toReal / 2)
        ≤ Real.sqrt ((1 / 2) / 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := by
        rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : δ * R / 2 ≤ max (∫ h, L0 h ∂μ₀) (∫ h, L1 h ∂μ₁) := by
    have hstep : δ * R / 2 ≤ δ * R * (1 - Real.sqrt ((klDiv μ₀ μ₁).toReal / 2)) := by
      rw [show δ * R / 2 = δ * R * (1 - 1 / 2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hstep.trans hlc
  rcases le_max_iff.mp hmax with h0 | h1
  · refine ⟨f₀, g₀, measurable_const, -R, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab ↦ ?_⟩
      dsimp only [f₀, smul_eq_mul]; linarith
    · intro x; simpa [f₀, g₀] using (hasDerivAt_id' x).const_mul δ
    · intro _; dsimp only [g₀]; rw [abs_of_pos hδ_pos]; exact hδ_le_L
    · intro x hx; change f₀ (-R) ≤ f₀ x; dsimp only [f₀]; nlinarith [hx.1, hδ_pos]
    · have : (R / 4) * min L₀ (σ / (2 * Real.sqrt (T : ℝ))) ≤ δ * R / 2 := by
        change R / 4 * δ ≤ δ * R / 2; nlinarith [hδ_pos, hR]
      exact this.trans h0
  · refine ⟨f₁, g₁, measurable_const, R, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨convex_Icc _ _, fun x _ y _ a b _ _ hab ↦ ?_⟩
      dsimp only [f₁, smul_eq_mul]; linarith
    · intro x; simpa [f₁, g₁] using (hasDerivAt_id' x).const_mul (-δ)
    · intro _; dsimp only [g₁]; rw [abs_neg, abs_of_pos hδ_pos]; exact hδ_le_L
    · intro x hx; change f₁ R ≤ f₁ x; dsimp only [f₁]; nlinarith [hx.2, hδ_pos]
    · have : (R / 4) * min L₀ (σ / (2 * Real.sqrt (T : ℝ))) ≤ δ * R / 2 := by
        change R / 4 * δ ≤ δ * R / 2; nlinarith [hδ_pos, hR]
      exact this.trans h1

lemma measurable_affine_sub (μ c : ℝ) : Measurable (fun x : ℝ ↦ μ * (x - c)) :=
  (measurable_id.sub measurable_const).const_mul μ

lemma measurable_affine_add (μ c : ℝ) : Measurable (fun x : ℝ ↦ μ * (x + c)) :=
  (measurable_id.add measurable_const).const_mul μ

/-- Affine Gaussian gradient oracle returning `N(μ * (x - c), v)` at query `x`. -/
noncomputable def affineGaussOracle (μ c : ℝ) (v : ℝ≥0) : Kernel ℝ ℝ :=
  gaussGradOracle (fun x ↦ μ * (x - c)) (measurable_affine_sub μ c) v

instance affineGaussOracle_isMarkov (μ c : ℝ) (v : ℝ≥0) :
    IsMarkovKernel (affineGaussOracle μ c v) :=
  gaussGradOracle_isMarkov _ _ _

/-- **Minimax stochastic `μ`-strongly convex oracle lower bound (`[nemirovski1983]`,
`[agarwal2012]`).** For any `μ > 0`, Gaussian gradient noise variance `σ² > 0`, horizon `T ≥ 1`,
and ANY adaptive measurable `T`-query algorithm `(q, out)`, there exists a `μ`-strongly convex
quadratic `f : ℝ → ℝ` with minimizer `p` such that:
`σ² / (16 * μ * T) ≤ E[f (out transcript) - f p]`.
This differs from `[agarwal2012]` by using an exact two-point Le Cam construction with Gaussian
gradient noise `N(g x, σ²)` and the adaptive `klDiv` chain rule. -/
@[main_result, cite agarwal2012 "Minimax Omega(sigma^2 / (mu T)) strongly convex lower bound"
  (relation := adapted)]
theorem stochastic_strongly_convex_lower_bound {μ σ : ℝ} {T : ℕ}
    (hμ : 0 < μ) (hσ : 0 < σ) (hT : 1 ≤ T)
    (q : ∀ k : ℕ, (Fin k → ℝ) → ℝ) (hq : ∀ k, Measurable (q k))
    (out : (Fin T → ℝ) → ℝ) (_hout : Measurable out)
    (hint0 : Integrable (fun h ↦ (out h - σ / (2 * μ * Real.sqrt (T : ℝ))) ^ 2)
      (@adaptiveTranscript ℝ ℝ _ _ (affineGaussOracle μ (σ / (2 * μ * Real.sqrt (T : ℝ)))
        ⟨σ ^ 2, sq_nonneg σ⟩) (affineGaussOracle_isMarkov _ _ _) q hq T))
    (hint1 : Integrable (fun h ↦ (out h + σ / (2 * μ * Real.sqrt (T : ℝ))) ^ 2)
      (@adaptiveTranscript ℝ ℝ _ _ (affineGaussOracle μ (-(σ / (2 * μ * Real.sqrt (T : ℝ))))
        ⟨σ ^ 2, sq_nonneg σ⟩) (affineGaussOracle_isMarkov _ _ _) q hq T)) :
    let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
    ∃ (f g : ℝ → ℝ) (hg : Measurable g) (p : ℝ),
      StrongConvexOn Set.univ μ f ∧
      (∀ x, HasDerivAt f (g x) x) ∧
      IsMinOn f Set.univ p ∧
      σ ^ 2 / (16 * μ * (T : ℝ)) ≤
        ∫ h, (f (out h) - f p) ∂adaptiveTranscript (gaussGradOracle g hg v) q hq T := by
  intro v
  have hv_ne : v ≠ 0 := by intro h; have h0 : σ ^ 2 = 0 := congrArg NNReal.toReal h; nlinarith [hσ]
  have hT_pos : (0 : ℝ) < (T : ℝ) := by positivity
  let δ : ℝ := σ / (2 * μ * Real.sqrt (T : ℝ))
  have hδ_pos : 0 < δ := by positivity
  let f₀ : ℝ → ℝ := fun x ↦ (μ / 2) * (x - δ) ^ 2
  let f₁ : ℝ → ℝ := fun x ↦ (μ / 2) * (x + δ) ^ 2
  let g₀ : ℝ → ℝ := fun x ↦ μ * (x - δ)
  let g₁ : ℝ → ℝ := fun x ↦ μ * (x + δ)
  have hg₀ : Measurable g₀ := measurable_affine_sub μ δ
  have hg₁ : Measurable g₁ := measurable_affine_add μ δ
  have hk0 : gaussGradOracle g₀ hg₀ v = affineGaussOracle μ δ v := rfl
  have hk1 : gaussGradOracle g₁ hg₁ v = affineGaussOracle μ (-δ) v := by
    ext x s
    rw [show gaussGradOracle g₁ hg₁ v x = gaussianReal (μ * (x + δ)) v from rfl,
      show affineGaussOracle μ (-δ) v x = gaussianReal (μ * (x - -δ)) v from rfl,
      sub_neg_eq_add]
  let μ₀ := adaptiveTranscript (affineGaussOracle μ δ v) q hq T
  let μ₁ := adaptiveTranscript (affineGaussOracle μ (-δ) v) q hq T
  let L0 : (Fin T → ℝ) → ℝ := fun h ↦ f₀ (out h) - f₀ δ
  let L1 : (Fin T → ℝ) → ℝ := fun h ↦ f₁ (out h) - f₁ (-δ)
  have hkl_step : ∀ x : ℝ, klDiv (affineGaussOracle μ δ v x)
      (affineGaussOracle μ (-δ) v x) ≤ ENNReal.ofReal (2 * μ ^ 2 * δ ^ 2 / σ ^ 2) := fun x ↦ by
    change klDiv (gaussianReal (μ * (x - δ)) v) (gaussianReal (μ * (x - -δ)) v) ≤ _
    rw [klDiv_gaussianReal_same_var (μ * (x - δ)) (μ * (x - -δ)) hv_ne]
    refine ENNReal.ofReal_le_ofReal ?_
    change (μ * (x - δ) - μ * (x - -δ)) ^ 2 / (2 * σ ^ 2) ≤ 2 * μ ^ 2 * δ ^ 2 / σ ^ 2
    field_simp [hσ.ne']; ring_nf; exact le_rfl
  have hkl_tot : klDiv μ₀ μ₁ ≤ ENNReal.ofReal (1 / 2) := by
    calc klDiv μ₀ μ₁
        ≤ (T : ℝ≥0∞) * ENNReal.ofReal (2 * μ ^ 2 * δ ^ 2 / σ ^ 2) :=
          klDiv_adaptive_oracle_le _ _ q hq hkl_step T
      _ = ENNReal.ofReal ((T : ℝ) * (2 * μ ^ 2 * δ ^ 2 / σ ^ 2)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg T)]
      _ = ENNReal.ofReal (1 / 2) := by
          congr 1; dsimp only [δ]
          rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]
          field_simp [hT_pos.ne', hμ.ne', hσ.ne']
  have hkl_ne_top : klDiv μ₀ μ₁ ≠ ∞ := (hkl_tot.trans_lt ENNReal.ofReal_lt_top).ne
  have hL0_eq : L0 = fun h ↦ (μ / 2) * (out h - δ) ^ 2 := funext fun h ↦ by simp [L0, f₀]
  have hL1_eq : L1 = fun h ↦ (μ / 2) * (out h + δ) ^ 2 := funext fun h ↦ by simp [L1, f₁]
  have hL0_int : Integrable L0 μ₀ := by rw [hL0_eq]; exact hint0.const_mul (μ / 2)
  have hL1_int : Integrable L1 μ₁ := by rw [hL1_eq]; exact hint1.const_mul (μ / 2)
  have hsep : ∀ h, 2 * (μ * δ ^ 2 / 2) ≤ L0 h + L1 h := fun h ↦ by
    rw [hL0_eq, hL1_eq]; nlinarith [sq_nonneg (out h), hμ]
  have hlc := (le_cam_two_point_lower_bound μ₀ μ₁
    (fun h ↦ by rw [hL0_eq]; positivity) (fun h ↦ by rw [hL1_eq]; positivity)
    hL0_int hL1_int (by positivity) hsep).2 hkl_ne_top
  have hsqrt_le : Real.sqrt ((klDiv μ₀ μ₁).toReal / 2) ≤ 1 / 2 := by
    have hk : (klDiv μ₀ μ₁).toReal ≤ 1 / 2 := by
      simpa using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl_tot
    calc Real.sqrt ((klDiv μ₀ μ₁).toReal / 2)
        ≤ Real.sqrt ((1 / 2) / 2) := Real.sqrt_le_sqrt (by linarith)
      _ = 1 / 2 := by
        rw [show (1 / 2 : ℝ) / 2 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hmax : σ ^ 2 / (16 * μ * (T : ℝ)) ≤ max (∫ h, L0 h ∂μ₀) (∫ h, L1 h ∂μ₁) := by
    have hval : μ * δ ^ 2 / 2 * (1 - 1 / 2) = σ ^ 2 / (16 * μ * (T : ℝ)) := by
      dsimp only [δ]; rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hT_pos.le]
      field_simp [hT_pos.ne', hμ.ne', hσ.ne']; norm_num
    rw [← hval]
    have hstep : μ * δ ^ 2 / 2 * (1 - 1 / 2) ≤
        μ * δ ^ 2 / 2 * (1 - Real.sqrt ((klDiv μ₀ μ₁).toReal / 2)) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    exact hstep.trans hlc
  rcases le_max_iff.mp hmax with h0 | h1
  · refine ⟨f₀, g₀, hg₀, δ, ?_, ?_, ?_, ?_⟩
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [f₀, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)), hμ]
    · intro x
      have := (((hasDerivAt_id' x).sub_const δ).pow 2).const_mul (μ / 2)
      exact this.congr_deriv (by dsimp only [g₀]; ring)
    · intro x _; change f₀ δ ≤ f₀ x; dsimp only [f₀]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · simpa [hk0] using h0
  · refine ⟨f₁, g₁, hg₁, -δ, ?_, ?_, ?_, ?_⟩
    · refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
      have hb' : b = 1 - a := by linarith
      subst hb'
      simp only [f₁, smul_eq_mul, Real.norm_eq_abs, sq_abs]
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y)), hμ]
    · intro x
      have := (((hasDerivAt_id' x).add_const δ).pow 2).const_mul (μ / 2)
      exact this.congr_deriv (by dsimp only [g₁]; ring)
    · intro x _; change f₁ (-δ) ≤ f₁ x; dsimp only [f₁]
      simp only [neg_add_cancel, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
      positivity
    · simpa [hk1] using h1

end StochasticLowerBounds

end OptimizationDynamics
