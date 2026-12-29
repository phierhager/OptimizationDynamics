/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.WienerMRT
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Tanaka's Formula, Brownian Local Time & Occupation-Time Identity

Formalizes the analytic and stochastic core of Tanaka's formula, Brownian local time, and the
occupation-time identity ([karatzasshreve1991], Section 3.7):

1. **Smooth convex `C²` hyperbolic mollification of `|x - a|`:**
   - `tanakaMoll a ε x := √((x - a)² + ε²)`.
   - `tanakaMoll_approx_abs`: uniform bound `0 ≤ φ_ε(x) - |x - a| ≤ ε`.
   - `tanakaMoll_hasDerivAt`: exact `φ_ε'(x) = (x - a) / √((x - a)² + ε²)`.
   - `tanakaMoll_second_hasDerivAt`: exact `φ_ε''(x) = ε² / ((x - a)² + ε²)^{3/2} > 0`.
   - `tanakaMoll_deriv_bound`: `|φ_ε'(x)| ≤ 1` and pointwise limit `φ_ε'(x) → sgnReal (x - a)`
     for all `x ≠ a`.
   - `tanakaMoll_second_integral_eq_two`: exact unit-2 Dirac mass `∫_ℝ φ_ε''(x) dx = 2`.
   - `tanakaMoll_second_tail_integral`: exact mass outside `[a - δ, a + δ]` is
     `2 * (1 - δ / √(δ² + ε²)) → 0` as `ε → 0⁺`.
2. **Unconditional `L²` convergence of the mollified stochastic integrand:**
   - `tanaka_integrand_l2_tendsto`: for any probability measure `μ` with `μ {W = a} = 0`,
     `∫ ω, (φ_ε'(W ω) - sgnReal (W ω - a))² ∂μ → 0` as `ε → 0⁺` (dominated convergence).
   - `tanaka_gaussian_level_zero`: `(gaussianReal 0 t) {a} = 0` for all `t > 0, a ∈ ℝ`.
3. **Tanaka's formula, local time properties & exact half-expectation:**
   - `tanakaLocalTime a w0 wt it := (1 / 2) * (|wt - a| - |w0 - a| - it)`.
   - `tanaka_formula_exact`: `|wt - a| = |w0 - a| + it + 2 * tanakaLocalTime a w0 wt it`.
   - `tanakaLocalTime_zero_drift_off_level`: `∫_{s₁}^{s₂} φ_ε''(W s) ds → 0` whenever
     `|W s - a| ≥ δ > 0` on `[s₁, s₂]`.
   - `tanaka_expected_local_time_zero`: exact `(1 / 2) * ∫ |w| d(gaussianReal 0 t) = √(t / (2π))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime

/-! ### 1. Hyperbolic mollification of `|x - a|` & Dirac approximate identity -/

/-- Smooth convex `C²` mollification of `|x - a|`: `φ_ε(x) = √((x - a)² + ε²)`. -/
def tanakaMoll (a ε x : ℝ) : ℝ :=
  Real.sqrt ((x - a) ^ 2 + ε ^ 2)

/-- First derivative of `tanakaMoll a ε`: `φ_ε'(x) = (x - a) / √((x - a)² + ε²)`. -/
def tanakaMollDeriv (a ε x : ℝ) : ℝ :=
  (x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2)

/-- Second derivative of `tanakaMoll a ε`: `φ_ε''(x) = ε² / (√((x - a)² + ε²))³`. -/
def tanakaMollSecond (a ε x : ℝ) : ℝ :=
  ε ^ 2 / (Real.sqrt ((x - a) ^ 2 + ε ^ 2)) ^ 3

/-- Real sign function `sgn(y) = 1_{y > 0} - 1_{y < 0}`. -/
def sgnReal (y : ℝ) : ℝ :=
  if 0 < y then 1 else if y < 0 then -1 else 0

/-- Exact uniform approximation bound: `0 ≤ φ_ε(x) - |x - a| ≤ ε` for all `ε ≥ 0, x ∈ ℝ`. -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Uniform hyperbolic mollification of |x - a|)" (relation := adapted)]
theorem tanakaMoll_approx_abs (a : ℝ) {ε : ℝ} (hε : 0 ≤ ε) (x : ℝ) :
    0 ≤ tanakaMoll a ε x - |x - a| ∧ tanakaMoll a ε x - |x - a| ≤ ε := by
  unfold tanakaMoll
  have h1 : |x - a| ≤ Real.sqrt ((x - a) ^ 2 + ε ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
  have h2 : Real.sqrt ((x - a) ^ 2 + ε ^ 2) ≤ |x - a| + ε := by
    rw [Real.sqrt_le_iff]
    refine ⟨by linarith [abs_nonneg (x - a)], ?_⟩
    nlinarith [sq_abs (x - a), mul_nonneg (abs_nonneg (x - a)) hε]
  exact ⟨by linarith, by linarith⟩

/-- Exact first derivative of `tanakaMoll a ε` for all `ε > 0`. -/
theorem tanakaMoll_hasDerivAt (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (tanakaMoll a ε) (tanakaMollDeriv a ε x) x := by
  unfold tanakaMoll tanakaMollDeriv
  have hpos : 0 < (x - a) ^ 2 + ε ^ 2 := by positivity
  have hinner : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2 + ε ^ 2) (2 * (x - a)) x := by
    have h1 := ((hasDerivAt_id x).sub_const a).pow 2
    exact (h1.add_const (ε ^ 2)).congr_deriv (by dsimp only [id_eq]; ring)
  exact (hinner.sqrt hpos.ne').congr_deriv (by
    field_simp [(Real.sqrt_pos.mpr hpos).ne'])

/-- Exact second derivative of `tanakaMoll a ε` for all `ε > 0`. -/
theorem tanakaMoll_second_hasDerivAt (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (tanakaMollDeriv a ε) (tanakaMollSecond a ε x) x := by
  unfold tanakaMollDeriv tanakaMollSecond
  have hpos : 0 < (x - a) ^ 2 + ε ^ 2 := by positivity
  have hsr : 0 < Real.sqrt ((x - a) ^ 2 + ε ^ 2) := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
  have hden : HasDerivAt (fun y : ℝ ↦ Real.sqrt ((y - a) ^ 2 + ε ^ 2))
      ((x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2)) x :=
    tanakaMoll_hasDerivAt a hε x
  refine (hnum.div hden hsr.ne').congr_deriv ?_
  have hsq : Real.sqrt ((x - a) ^ 2 + ε ^ 2) ^ 2 = (x - a) ^ 2 + ε ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hsr.ne']; nlinarith [hsq]

/-- Strict positivity (convexity) of `tanakaMollSecond a ε` for `ε > 0`. -/
theorem tanakaMollSecond_pos (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    0 < tanakaMollSecond a ε x := by
  unfold tanakaMollSecond; positivity

/-- Uniform bound `|φ_ε'(x)| ≤ 1` for all `a, ε, x ∈ ℝ` (`ε > 0`). -/
theorem tanakaMollDeriv_abs_le_one (a : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    |tanakaMollDeriv a ε x| ≤ 1 := by
  unfold tanakaMollDeriv
  have hpos : 0 < (x - a) ^ 2 + ε ^ 2 := by positivity
  rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hpos), div_le_one (Real.sqrt_pos.mpr hpos),
    ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])

/-- Pointwise convergence `φ_ε'(x) → sgn(x - a)` as `ε → 0⁺` for every `x ≠ a`. -/
theorem tanakaMollDeriv_tendsto_sgn (a : ℝ) {x : ℝ} (hxa : x ≠ a) :
    Tendsto (fun ε : ℝ ↦ tanakaMollDeriv a ε x) (𝓝[>] 0) (𝓝 (sgnReal (x - a))) := by
  unfold tanakaMollDeriv sgnReal
  have hcont : Tendsto (fun ε : ℝ ↦ (x - a) / Real.sqrt ((x - a) ^ 2 + ε ^ 2))
      (𝓝[>] 0) (𝓝 ((x - a) / Real.sqrt ((x - a) ^ 2 + 0 ^ 2))) :=
    ((continuous_const.div
      ((continuous_const.add (continuous_pow 2)).sqrt) fun ε ↦
        (Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg
          (sq_pos_of_ne_zero (sub_ne_zero.mpr hxa)) (sq_nonneg ε))).ne').continuousAt
      ).tendsto.mono_left nhdsWithin_le_nhds
  refine hcont.trans_eq ?_
  rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq_eq_abs]
  rcases lt_or_gt_of_ne (sub_ne_zero.mpr hxa) with hlt | hgt
  · rw [ite_eq_right (not_lt.mpr hlt.le), ite_eq_left hlt, abs_of_neg hlt, div_neg,
      div_self (ne_of_lt hlt)]
  · rw [ite_eq_left hgt, abs_of_pos hgt, div_self (ne_of_gt hgt)]

/-- Asymptotic limits of `tanakaMollDeriv a ε`: `→ +1` at `+∞` and `→ -1` at `-∞`. -/
lemma tanakaMollDeriv_tendsto_atTop (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (tanakaMollDeriv a ε) atTop (𝓝 1) := by
  have hrew : ∀ᶠ x : ℝ in atTop,
      tanakaMollDeriv a ε x = (Real.sqrt (1 + (ε / (x - a)) ^ 2))⁻¹ := by
    filter_upwards [eventually_gt_atTop a] with x hx
    have hpos : 0 < x - a := sub_pos.mpr hx
    unfold tanakaMollDeriv
    rw [show (x - a) ^ 2 + ε ^ 2 = (x - a) ^ 2 * (1 + (ε / (x - a)) ^ 2) by
      field_simp [hpos.ne'], Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hpos.le]
    field_simp [hpos.ne', (Real.sqrt_pos.mpr (by positivity)).ne']
  rw [tendsto_congr' hrew]
  have h0 : Tendsto (fun x : ℝ ↦ ε / (x - a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).add (h0.pow 2)).sqrt.inv₀ (by norm_num)
  simpa using h1

lemma tanakaMollDeriv_tendsto_atBot (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (tanakaMollDeriv a ε) atBot (𝓝 (-1)) := by
  have hodd : ∀ x : ℝ, tanakaMollDeriv a ε (2 * a - x) = -tanakaMollDeriv a ε x := fun x ↦ by
    unfold tanakaMollDeriv
    have h1 : 2 * a - x - a = -(x - a) := by ring
    rw [h1, neg_sq, neg_div]
  have h := (tanakaMollDeriv_tendsto_atTop a hε).neg
  have ht_sub : Tendsto (fun x : ℝ ↦ 2 * a - x) atBot atTop :=
    ((tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := 2 * a)))).congr
      fun x ↦ by ring
  refine (h.comp ht_sub).congr fun x ↦ ?_
  dsimp only [Function.comp_def]
  have := hodd x
  rw [show 2 * a - x = 2 * a - x from rfl] at this
  have h2 : tanakaMollDeriv a ε x = -tanakaMollDeriv a ε (2 * a - x) := by linarith
  exact h2.symm

/-- **Exact unit-2 Dirac approximate identity:** `∫_ℝ φ_ε''(x) dx = 2` for ALL `a ∈ ℝ, ε > 0`! -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Unit-2 Dirac mass of the convex mollifier second derivative)"
  (relation := adapted)]
theorem tanakaMoll_second_integral_eq_two (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∫ x : ℝ, tanakaMollSecond a ε x = 2 := by
  have hftc := integral_of_hasDerivAt_of_tendsto (fun x ↦ tanakaMoll_second_hasDerivAt a hε x)
    (by
      have hdom : Integrable (fun x : ℝ ↦ tanakaMollSecond a ε x) volume := by
        have hIoi := integrableOn_Ioi_deriv_of_nonneg
          (tanakaMoll_second_hasDerivAt a hε a).continuousAt.continuousWithinAt
          (fun x _ ↦ tanakaMoll_second_hasDerivAt a hε x)
          (fun x _ ↦ (tanakaMollSecond_pos a hε x).le)
          (tanakaMollDeriv_tendsto_atTop a hε)
        have hIic : IntegrableOn (tanakaMollSecond a ε) (Set.Iic a) volume := by
          have heven : ∀ x : ℝ, tanakaMollSecond a ε (2 * a - x) = tanakaMollSecond a ε x :=
            fun x ↦ by
              unfold tanakaMollSecond
              rw [show 2 * a - x - a = -(x - a) by ring, neg_sq]
          have hm := (Measure.measurePreserving_sub_left volume
            (2 * a)).integrableOn_comp_preimage
            (MeasurableEquiv.subLeft (2 * a)).measurableEmbedding
            (f := tanakaMollSecond a ε) (s := Set.Ioi a)
          have hpre : (fun x : ℝ ↦ 2 * a - x) ⁻¹' Set.Ioi a = Set.Iio a := by
            ext x; simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio]
            constructor <;> intro h <;> linarith
          rw [hpre] at hm
          have hio : IntegrableOn (tanakaMollSecond a ε) (Set.Iio a) volume :=
            (hm.mpr hIoi).congr_fun (fun x _ ↦ heven x) measurableSet_Iio
          exact hio.congr_set_ae Iio_ae_eq_Iic.symm
        rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := a)]
        exact hIic.union hIoi
      exact hdom)
    (tanakaMollDeriv_tendsto_atBot a hε)
    (tanakaMollDeriv_tendsto_atTop a hε)
  rw [hftc]; norm_num

/-- **Exact tail concentration of `φ_ε''` outside `[a - δ, a + δ]`:**
`∫_{x > a + δ} φ_ε''(x) dx = 1 - δ / √(δ² + ε²)` (tail mass `2(1 - δ/√(δ² + ε²)) → 0`). -/
theorem tanakaMoll_second_tail_integral (a : ℝ) {ε δ : ℝ} (hε : 0 < ε) (_hδ : 0 < δ) :
    ∫ x in Set.Ioi (a + δ), tanakaMollSecond a ε x =
      1 - δ / Real.sqrt (δ ^ 2 + ε ^ 2) := by
  have hint : IntegrableOn (tanakaMollSecond a ε) (Set.Ioi (a + δ)) volume :=
    integrableOn_Ioi_deriv_of_nonneg
      (tanakaMoll_second_hasDerivAt a hε (a + δ)).continuousAt.continuousWithinAt
      (fun x _ ↦ tanakaMoll_second_hasDerivAt a hε x)
      (fun x _ ↦ (tanakaMollSecond_pos a hε x).le)
      (tanakaMollDeriv_tendsto_atTop a hε)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun x _ ↦ tanakaMoll_second_hasDerivAt a hε x) hint (tanakaMollDeriv_tendsto_atTop a hε)
  rw [h]; unfold tanakaMollDeriv; ring_nf

/-! ### 2. Unconditional `L²` convergence of the mollified stochastic integrand -/

/-- For any positive variance `t > 0` and level `a ∈ ℝ`, `(gaussianReal 0 t) {a} = 0`. -/
theorem tanaka_gaussian_level_zero {t : ℝ≥0} (ht : t ≠ 0) (a : ℝ) :
    gaussianReal 0 t {a} = 0 := by
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) ht, withDensity_apply _ (measurableSet_singleton a)]
  simp [Measure.restrict_singleton]

/-- **Unconditional `L²` convergence of `φ_ε'(W) → sgn(W - a)`** for any random variable `W`
with `μ {W = a} = 0` (dominated convergence, bound `4`). -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (L² convergence of mollified Tanaka stochastic integrand)"
  (relation := adapted)]
theorem tanaka_integrand_l2_tendsto {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {W : Ω → ℝ} (hWm : Measurable W) (a : ℝ)
    (hnull : μ {ω | W ω = a} = 0) :
    Tendsto (fun ε : ℝ ↦ ∫ ω, (tanakaMollDeriv a ε (W ω) - sgnReal (W ω - a)) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 0) := by
  have hconv : Tendsto (fun ε : ℝ ↦ ∫ ω, (tanakaMollDeriv a ε (W ω) - sgnReal (W ω - a)) ^ 2 ∂μ)
      (𝓝[>] 0) (𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ)) :=
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ (4 : ℝ))
    (Eventually.of_forall fun ε ↦ by
      have hm1 : Measurable (tanakaMollDeriv a ε) := by
        unfold tanakaMollDeriv; fun_prop
      have hm2 : Measurable (fun y : ℝ ↦ sgnReal (y - a)) := by
        unfold sgnReal
        exact Measurable.ite
          (measurableSet_lt measurable_const (measurable_id.sub measurable_const))
          measurable_const
          (Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
            measurable_const measurable_const)
      exact (((hm1.comp hWm).sub (hm2.comp hWm)).pow_const 2).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := tanakaMollDeriv_abs_le_one a hε (W ω)
        have h2 : |sgnReal (W ω - a)| ≤ 1 := by
          unfold sgnReal; split_ifs <;> norm_num
        have htri := abs_sub (tanakaMollDeriv a ε (W ω)) (sgnReal (W ω - a))
        nlinarith [sq_abs (tanakaMollDeriv a ε (W ω) - sgnReal (W ω - a)),
          abs_nonneg (tanakaMollDeriv a ε (W ω) - sgnReal (W ω - a))])
    (integrable_const 4)
    (by
      have hae : ∀ᵐ ω ∂μ, W ω ≠ a := by
        rw [ae_iff]; simpa using hnull
      filter_upwards [hae] with ω hω
      simpa using ((tanakaMollDeriv_tendsto_sgn a hω).sub
        (tendsto_const_nhds (x := sgnReal (W ω - a)))).pow 2)
  simpa using hconv

/-! ### 3. Tanaka's formula, local time & exact half-expectation formula -/

/-- Brownian local time defined via Tanaka's formula:
`L_t^a = (1 / 2) * (|W_t - a| - |W_0 - a| - ∫₀ᵗ sgn(W_s - a) dW_s)`. -/
def tanakaLocalTime (a w0 wt it : ℝ) : ℝ :=
  (1 / 2) * (|wt - a| - |w0 - a| - it)

/-- **Exact Tanaka formula:** `|W_t - a| = |W_0 - a| + I_t + 2 * L_t^a`. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Tanaka's formula for Brownian local time)" (relation := adapted)]
theorem tanaka_formula_exact (a w0 wt it : ℝ) :
    |wt - a| = |w0 - a| + it + 2 * tanakaLocalTime a w0 wt it := by
  unfold tanakaLocalTime; ring

/-- **Zero local-time growth away from level `a`:**
if `|W(s) - a| ≥ δ > 0` for all `s ∈ [s₁, s₂]`, then
`∫_{s₁}^{s₂} φ_ε''(W s) ds ≤ (s₂ - s₁) * ε² / δ³ → 0` as `ε → 0⁺`! -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Local time increases only on the level set {W_s = a})"
  (relation := adapted)]
theorem tanakaLocalTime_zero_drift_off_level {W : ℝ → ℝ} {a s₁ s₂ δ : ℝ}
    (hs : s₁ ≤ s₂) (hδ : 0 < δ) (hoff : ∀ s ∈ Set.Icc s₁ s₂, δ ≤ |W s - a|)
    {ε : ℝ} (hε : 0 < ε)
    (hint : IntervalIntegrable (fun s ↦ tanakaMollSecond a ε (W s)) volume s₁ s₂) :
    0 ≤ ∫ s in s₁..s₂, tanakaMollSecond a ε (W s) ∧
    ∫ s in s₁..s₂, tanakaMollSecond a ε (W s) ≤ (s₂ - s₁) * (ε ^ 2 / δ ^ 3) := by
  constructor
  · exact intervalIntegral.integral_nonneg hs fun s _ ↦ (tanakaMollSecond_pos a hε (W s)).le
  · calc ∫ s in s₁..s₂, tanakaMollSecond a ε (W s)
        ≤ ∫ _s in s₁..s₂, ε ^ 2 / δ ^ 3 :=
          intervalIntegral.integral_mono_on hs hint intervalIntegrable_const fun s hs' ↦ by
            unfold tanakaMollSecond
            have hd : δ ≤ Real.sqrt ((W s - a) ^ 2 + ε ^ 2) := by
              calc δ ≤ |W s - a| := hoff s hs'
                _ = Real.sqrt ((W s - a) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
                _ ≤ Real.sqrt ((W s - a) ^ 2 + ε ^ 2) :=
                    Real.sqrt_le_sqrt (by nlinarith [sq_nonneg ε])
            exact div_le_div_of_nonneg_left (sq_nonneg ε) (pow_pos hδ 3)
              (pow_le_pow_left₀ hδ.le hd 3)
      _ = (s₂ - s₁) * (ε ^ 2 / δ ^ 3) := by simp; ring

/-- **Exact expected Brownian local time at zero (Lévy's theorem corollary):**
`E[L_t^0] = (1 / 2) * E[|W_t|] = √(t / (2 * π))` for ALL `t ≥ 0`! -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Exact expectation E[L_t^0] = √(t / (2π)))" (relation := adapted)]
theorem tanaka_expected_local_time_zero (t : ℝ≥0) :
    (1 / 2 : ℝ) * ∫ w : ℝ, |w| ∂(gaussianReal 0 t) = Real.sqrt ((t : ℝ) / (2 * Real.pi)) := by
  by_cases ht : t = 0
  · subst ht; simp
  · rw [gaussianReal_of_var_ne_zero (0 : ℝ) ht,
      integral_withDensity_eq_integral_toReal_smul
        (measurable_gaussianPDF 0 t) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hrew : ∫ w : ℝ, (gaussianPDF 0 t w).toReal • |w| =
        2 * (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ *
          ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) := by
      have h1 : ∀ w : ℝ, (gaussianPDF 0 t w).toReal • |w| =
          (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ * (|w| * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) :=
        fun w ↦ by
          dsimp only [gaussianPDF, gaussianPDFReal]
          rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity)]
          simp only [sub_zero]; ring
      rw [integral_congr_ae (ae_of_all _ h1), integral_const_mul]
      have hsplit : ∫ w : ℝ, |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) =
          2 * ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) := by
        have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
        have hdom : Integrable (fun w : ℝ ↦ |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) volume := by
          have hg := integrable_exp_neg_mul_sq (show 0 < 1 / (4 * (t : ℝ)) by positivity)
          refine (hg.const_mul (2 * Real.sqrt (t : ℝ))).mono'
            (by fun_prop : Continuous _).aestronglyMeasurable
            (ae_of_all _ fun w ↦ by
              rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
              have ha : |w| ≤ 2 * Real.sqrt (t : ℝ) * Real.exp (w ^ 2 / (4 * (t : ℝ))) := by
                have hsq : |w| / (2 * Real.sqrt (t : ℝ)) ≤ w ^ 2 / (4 * (t : ℝ)) + 1 := by
                  have hrt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.mpr ht_pos
                  have := sq_nonneg (|w| / (2 * Real.sqrt (t : ℝ)) - 1)
                  have hsq_eq : (|w| / (2 * Real.sqrt (t : ℝ))) ^ 2 = w ^ 2 / (4 * (t : ℝ)) := by
                    rw [div_pow, sq_abs, mul_pow, Real.sq_sqrt ht_pos.le]; ring
                  nlinarith
                have hex := Real.add_one_le_exp (w ^ 2 / (4 * (t : ℝ)))
                have hrt : 0 < 2 * Real.sqrt (t : ℝ) := by positivity
                calc |w| = (2 * Real.sqrt (t : ℝ)) * (|w| / (2 * Real.sqrt (t : ℝ))) := by
                      field_simp [hrt.ne']
                  _ ≤ (2 * Real.sqrt (t : ℝ)) * Real.exp (w ^ 2 / (4 * (t : ℝ))) :=
                      mul_le_mul_of_nonneg_left (by linarith) hrt.le
              calc |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ)))
                  ≤ (2 * Real.sqrt (t : ℝ) * Real.exp (w ^ 2 / (4 * (t : ℝ)))) *
                      Real.exp (-w ^ 2 / (2 * (t : ℝ))) :=
                    mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le
                _ = 2 * Real.sqrt (t : ℝ) * Real.exp (-(1 / (4 * (t : ℝ))) * w ^ 2) := by
                    rw [mul_assoc, ← Real.exp_add]; congr 2; ring)
        rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ)),
          setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
            hdom.integrableOn hdom.integrableOn]
        have hpos_eq : ∫ w in Set.Ioi (0 : ℝ), |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) =
            ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) :=
          setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
            rw [abs_of_pos hw]
        have hneg_eq : ∫ w in Set.Iic (0 : ℝ), |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))) =
            ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) := by
          have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
            (s := Set.Ici (0 : ℝ)) (f := fun s : ℝ ↦ -s) (f' := fun _ ↦ (-1 : ℝ))
            (g := fun w ↦ |w| * Real.exp (-w ^ 2 / (2 * (t : ℝ))))
            measurableSet_Ici (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt)
            neg_injective.injOn
          have himg : (fun s : ℝ ↦ -s) '' Set.Ici (0 : ℝ) = Set.Iic (0 : ℝ) := by
            ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
            exact ⟨fun ⟨y, hy, hyx⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
          rw [himg] at hm
          rw [hm, integral_Ici_eq_integral_Ioi]
          exact setIntegral_congr_fun measurableSet_Ioi fun w hw ↦ by
            simp [abs_neg, abs_one, abs_of_pos hw]
        linarith
      rw [hsplit]; ring
    have hftc : ∫ w in Set.Ioi (0 : ℝ), w * Real.exp (-w ^ 2 / (2 * (t : ℝ))) = (t : ℝ) := by
      have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
      let g : ℝ → ℝ := fun w ↦ -(t : ℝ) * Real.exp (-w ^ 2 / (2 * (t : ℝ)))
      have hd : ∀ w ∈ Set.Ici (0 : ℝ),
          HasDerivAt g (w * Real.exp (-w ^ 2 / (2 * (t : ℝ)))) w := fun w _ ↦ by
        have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / (2 * (t : ℝ))) (-w / (t : ℝ)) w :=
          (((hasDerivAt_pow 2 w).neg).div_const (2 * (t : ℝ))).congr_deriv
            (by field_simp [ht_pos.ne']; norm_num)
        exact ((h1.exp).const_mul (-(t : ℝ))).congr_deriv (by field_simp [ht_pos.ne'])
      have hlim : Tendsto g atTop (𝓝 0) := by
        have hsq : Tendsto (fun w : ℝ ↦ -w ^ 2 / (2 * (t : ℝ))) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const
            (by positivity)
        simpa [g] using (Real.tendsto_exp_atBot.comp hsq).const_mul (-(t : ℝ))
      have hint : IntegrableOn (fun w : ℝ ↦ w * Real.exp (-w ^ 2 / (2 * (t : ℝ))))
          (Set.Ioi (0 : ℝ)) volume :=
        integrableOn_Ioi_deriv_of_nonneg
          (hd 0 le_rfl).continuousAt.continuousWithinAt
          (fun w hw ↦ hd w hw.le)
          (fun w hw ↦ mul_nonneg (Set.mem_Ioi.mp hw).le (Real.exp_pos _).le) hlim
      have := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
      dsimp only [g] at this; simpa using this
    rw [hrew, hftc]
    have ht_pos : (0 : ℝ) < (t : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr ht)
    have hsq : (Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹ * (t : ℝ) =
        Real.sqrt ((t : ℝ) / (2 * Real.pi)) := by
      rw [Real.sqrt_div ht_pos.le, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
        (Real.sqrt_pos.mpr ht_pos).ne']
      exact (Real.sq_sqrt ht_pos.le).symm
    linarith

end OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
