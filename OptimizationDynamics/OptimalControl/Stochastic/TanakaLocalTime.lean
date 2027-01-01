/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.WienerMRT
public import OptimizationDynamics.OptimalControl.Stochastic.ItoFormulaPathwiseTD
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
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

/-- Exact uniform approximation bound: `0 ≤ φ_ε(x) - |x - a| ≤ ε` for all `ε ≥ 0, x ∈ ℝ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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

/-- **Exact unit-2 Dirac approximate identity:** `∫_ℝ φ_ε''(x) dx = 2` for ALL `a ∈ ℝ, ε > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
with `μ {W = a} = 0` (dominated convergence, bound `4`).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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

/-- **Exact Tanaka formula:** `|W_t - a| = |W_0 - a| + I_t + 2 * L_t^a`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Tanaka's formula for Brownian local time)" (relation := adapted)]
theorem tanaka_formula_exact (a w0 wt it : ℝ) :
    |wt - a| = |w0 - a| + it + 2 * tanakaLocalTime a w0 wt it := by
  unfold tanakaLocalTime; ring

/-- **Zero local-time growth away from level `a`:**
if `|W(s) - a| ≥ δ > 0` for all `s ∈ [s₁, s₂]`, then
`∫_{s₁}^{s₂} φ_ε''(W s) ds ≤ (s₂ - s₁) * ε² / δ³ → 0` as `ε → 0⁺`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
`E[L_t^0] = (1 / 2) * E[|W_t|] = √(t / (2 * π))` for ALL `t ≥ 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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

/-! ### 4. Unconditional Tanaka's Formula & Local Time on Brownian Motion (`wienerMeasure`) -/

section BrownianTanaka

open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral

lemma wiener_eval_zero_ae : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ω 0 = 0 := by
  have h0 : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) = Measure.dirac 0 := by
    simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
  rw [ae_iff]
  have h := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) h0
  rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
    (measurableSet_singleton 0).compl] at h
  rw [show {a : C(ℝ≥0, ℝ) | ¬a 0 = 0} =
    (fun f : C(ℝ≥0, ℝ) ↦ f 0) ⁻¹' {0}ᶜ from rfl, h]
  simp

lemma measurable_eval_wienerFiltration (t : ℝ≥0) :
    Measurable[wienerFiltration t] (fun ω : C(ℝ≥0, ℝ) ↦ ω t) :=
  (Filtration.stronglyAdapted_natural (u := fun s (ω : C(ℝ≥0, ℝ)) ↦ ω s)
    (fun s ↦ (ContinuousMap.measurable_eval s).stronglyMeasurable) t).measurable

lemma continuous_tanakaMollDeriv (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (tanakaMollDeriv a ε) := by
  unfold tanakaMollDeriv
  exact (continuous_id.sub continuous_const).div
    (((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt
    fun x ↦ (Real.sqrt_pos.mpr (by positivity)).ne'

lemma continuous_tanakaMollSecond (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (tanakaMollSecond a ε) := by
  unfold tanakaMollSecond
  exact continuous_const.div
    ((((continuous_id.sub continuous_const).pow 2).add continuous_const).sqrt.pow 3)
    fun x ↦ pow_ne_zero 3 (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Canonical Brownian evaluation process `(s, ω) ↦ ω s` is predictable for `wienerFiltration`,
proved directly by dyadic left-endpoint approximation (continuous + adapted ⇒ predictable). -/
lemma wienerEval_stronglyPredictable :
    StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ z.2 z.1) := by
  have hIoc_ind : ∀ (a b : ℝ≥0) (g : C(ℝ≥0, ℝ) → ℝ), Measurable[wienerFiltration a] g →
      StronglyMeasurable[wienerFiltration.predictable]
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ if z.1 ∈ Set.Ioc a b then g z.2 else 0) := by
    intro a b g hg
    refine Measurable.stronglyMeasurable (fun U hU ↦ ?_)
    by_cases h0 : (0 : ℝ) ∈ U
    · have heq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ if z.1 ∈ Set.Ioc a b then g z.2 else 0) ⁻¹' U =
          (Set.Ioc a b ×ˢ Set.univ)ᶜ ∪ (Set.Ioc a b ×ˢ (g ⁻¹' U)) := by
        ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc a b
        · simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_prod,
            Set.mem_univ, and_true, hs, ite_true, not_true_eq_false, false_or, true_and]
        · simp only [Set.mem_preimage, Set.mem_union, Set.mem_compl_iff, Set.mem_prod,
            Set.mem_univ, and_true, hs, ite_false, h0, not_false_eq_true, true_or]
      rw [heq]
      exact (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ).compl.union
        (measurableSet_predictable_Ioc_prod a b (hg hU))
    · have heq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ if z.1 ∈ Set.Ioc a b then g z.2 else 0) ⁻¹' U =
          Set.Ioc a b ×ˢ (g ⁻¹' U) := by
        ext ⟨s, ω⟩; by_cases hs : s ∈ Set.Ioc a b
        · simp only [Set.mem_preimage, Set.mem_prod, hs, ite_true, true_and]
        · simp only [Set.mem_preimage, Set.mem_prod, hs, ite_false, h0, false_and]
      rw [heq]
      exact measurableSet_predictable_Ioc_prod a b (hg hU)
  have hbot_ind : ∀ (g : C(ℝ≥0, ℝ) → ℝ), Measurable[wienerFiltration 0] g →
      StronglyMeasurable[wienerFiltration.predictable]
        (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ if z.1 = 0 then g z.2 else 0) := by
    intro g hg
    refine Measurable.stronglyMeasurable (fun U hU ↦ ?_)
    by_cases h0 : (0 : ℝ) ∈ U
    · have heq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ if z.1 = 0 then g z.2 else 0) ⁻¹' U =
          (({0} : Set ℝ≥0) ×ˢ Set.univ)ᶜ ∪ (({0} : Set ℝ≥0) ×ˢ (g ⁻¹' U)) := by
        ext ⟨s, ω⟩; by_cases hs : s = 0 <;> simp [hs, h0]
      rw [heq]
      exact (measurableSet_predictable_singleton_bot_prod MeasurableSet.univ).compl.union
        (measurableSet_predictable_singleton_bot_prod (hg hU))
    · have heq : (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ if z.1 = 0 then g z.2 else 0) ⁻¹' U =
          ({0} : Set ℝ≥0) ×ˢ (g ⁻¹' U) := by
        ext ⟨s, ω⟩; by_cases hs : s = 0 <;> simp [hs, h0]
      rw [heq]
      exact measurableSet_predictable_singleton_bot_prod (hg hU)
  let approx (k : ℕ) (z : ℝ≥0 × C(ℝ≥0, ℝ)) : ℝ :=
    (if z.1 = 0 then z.2 0 else 0) +
    ∑ r ∈ Finset.range (k * 2 ^ k),
      if z.1 ∈ Set.Ioc ((r : ℝ≥0) / (2 ^ k : ℝ≥0)) (((r + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) then
        z.2 ((r : ℝ≥0) / (2 ^ k : ℝ≥0))
      else 0
  have hsm_k : ∀ k : ℕ, StronglyMeasurable[wienerFiltration.predictable] (approx k) := fun k ↦
    (hbot_ind (fun ω ↦ ω 0) (measurable_eval_wienerFiltration 0)).add
      (Finset.stronglyMeasurable_fun_sum _ fun r _ ↦
        hIoc_ind _ _ (fun ω ↦ ω _) (measurable_eval_wienerFiltration _))
  refine stronglyMeasurable_of_tendsto (atTop : Filter ℕ) hsm_k
    (tendsto_pi_nhds.mpr fun ⟨s, ω⟩ ↦ ?_)
  by_cases hs0 : s = 0
  · subst hs0
    refine tendsto_const_nhds.congr fun k ↦ ?_
    simp [approx]
  have hs_pos : 0 < (s : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hs0)
  have hlim_pt : Tendsto (fun k : ℕ ↦
      ((Nat.ceil ((s : ℝ) * (2 ^ k : ℝ)) - 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) atTop (𝓝 s) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ ?_⟩
    change |(((Nat.ceil ((s : ℝ) * (2 ^ k : ℝ)) - 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) - (s : ℝ)| < ε
    set u := (s : ℝ) * (2 ^ k : ℝ)
    have hcp : 0 < Nat.ceil u := Nat.ceil_pos.mpr (by positivity)
    have h1 : ((Nat.ceil u - 1 : ℕ) : ℝ) < u := by
      exact_mod_cast (Nat.lt_ceil.mp (by omega : Nat.ceil u - 1 < Nat.ceil u))
    have h2 : u ≤ ((Nat.ceil u - 1 : ℕ) : ℝ) + 1 := by
      have : ((Nat.ceil u - 1 : ℕ) : ℝ) + 1 = (Nat.ceil u : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil u - 1 + 1 = Nat.ceil u)
      rw [this]; exact Nat.le_ceil u
    have hpow : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
    rw [abs_of_neg (sub_neg.mpr ((div_lt_iff₀ hpow).mpr h1))]
    have hgap : (s : ℝ) - ((Nat.ceil u - 1 : ℕ) : ℝ) / (2 ^ k : ℝ) ≤ 1 / (2 ^ k : ℝ) := by
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hpow]; dsimp [u] at h2; linarith
    have hN_lt : 1 / ε < (2 ^ k : ℝ) := by
      have ht1 : (N : ℝ) < (2 ^ N : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
      have ht2 : (2 ^ N : ℝ) ≤ (2 ^ k : ℝ) := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) hk
      linarith
    have hinv : 1 / (2 ^ k : ℝ) < ε := by
      rw [div_lt_iff₀ hpow]; linarith [(div_lt_iff₀ hε).mp hN_lt]
    linarith
  have hcomp := (ω.continuous.tendsto s).comp hlim_pt
  refine hcomp.congr' ?_
  obtain ⟨K, hK⟩ := exists_nat_gt (s : ℝ)
  filter_upwards [Filter.eventually_ge_atTop K] with k hk
  set u := (s : ℝ) * (2 ^ k : ℝ)
  set r0 := Nat.ceil u - 1
  have hcp : 0 < Nat.ceil u := Nat.ceil_pos.mpr (by positivity)
  have hr0_lt : r0 < k * 2 ^ k := by
    have hk_ge : (s : ℝ) < (k : ℝ) := lt_of_lt_of_le hK (by exact_mod_cast hk)
    have hceil_le : Nat.ceil u ≤ k * 2 ^ k := Nat.ceil_le.mpr (by
      push_cast; dsimp [u]; nlinarith [show (0 : ℝ) < (2 ^ k : ℝ) by positivity])
    omega
  have hmem : s ∈ Set.Ioc ((r0 : ℝ≥0) / (2 ^ k : ℝ≥0))
      (((r0 + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) := by
    constructor
    · rw [← NNReal.coe_lt_coe]; push_cast
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      exact Nat.lt_ceil.mp (by omega : r0 < Nat.ceil u)
    · rw [← NNReal.coe_le_coe]; push_cast
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ k)]
      have heq : ((r0 + 1 : ℕ) : ℝ) = (Nat.ceil u : ℝ) := by
        exact_mod_cast (by omega : r0 + 1 = Nat.ceil u)
      rw [show (r0 : ℝ) + 1 = ((r0 + 1 : ℕ) : ℝ) by push_cast; ring, heq]; exact Nat.le_ceil u
  dsimp [approx]
  rw [ite_eq_right hs0, zero_add, Finset.sum_eq_single r0]
  · rw [ite_eq_left hmem]
  · intro r _ hr
    refine ite_eq_right fun hr_mem ↦ hr ?_
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (((r + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) ≤ (r0 : ℝ≥0) / (2 ^ k : ℝ≥0) := by
        gcongr; exact Nat.succ_le_of_lt hlt
      exact not_lt_of_ge (hr_mem.2.trans h1) hmem.1
    · have h1 : (((r0 + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) ≤ (r : ℝ≥0) / (2 ^ k : ℝ≥0) := by
        gcongr; exact Nat.succ_le_of_lt hgt
      exact not_lt_of_ge (hmem.2.trans h1) hr_mem.1
  · intro hn; exact absurd (Finset.mem_range.mpr hr0_lt) hn

/-- Predictable `L²` lift of `(s, ω) ↦ tanakaMollDeriv a ε (ω s)` on `[0, T]`. -/
def tanakaMollPred (T : ℝ≥0) (a ε : ℝ) (hε : 0 < ε) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  have hsm : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ tanakaMollDeriv a ε (z.2 z.1)) :=
    ((continuous_tanakaMollDeriv a hε).measurable.comp
      wienerEval_stronglyPredictable.measurable).stronglyMeasurable
  have hmem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ tanakaMollDeriv a ε (z.2 z.1)) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) :=
    MemLp.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact tanakaMollDeriv_abs_le_one a hε (z.2 z.1))
  hmem.toLp _

/-- Predictable `L²` lift of `(s, ω) ↦ sgnReal (ω s - a)` on `[0, T]`. -/
def tanakaSgnPred (T : ℝ≥0) (a : ℝ) :
    PredictableL2 wienerMeasure wienerFiltration T :=
  have hm_sgn : Measurable (fun y : ℝ ↦ sgnReal (y - a)) := by
    unfold sgnReal
    exact Measurable.ite
      (measurableSet_lt measurable_const (measurable_id.sub measurable_const))
      measurable_const
      (Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
        measurable_const measurable_const)
  have hsm : StronglyMeasurable[wienerFiltration.predictable]
      (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ sgnReal (z.2 z.1 - a)) :=
    (hm_sgn.comp wienerEval_stronglyPredictable.measurable).stronglyMeasurable
  have hmem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ sgnReal (z.2 z.1 - a)) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration) :=
    MemLp.of_bound hsm.aestronglyMeasurable 1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; unfold sgnReal; split_ifs <;> norm_num)
  hmem.toLp _

lemma tanakaMollPred_ae (T : ℝ≥0) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ⇑(tanakaMollPred T a ε hε) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ tanakaMollDeriv a ε (z.2 z.1) :=
  MemLp.coeFn_toLp (MemLp.of_bound
    (((continuous_tanakaMollDeriv a hε).measurable.comp
      wienerEval_stronglyPredictable.measurable).stronglyMeasurable.aestronglyMeasurable)
    1 (ae_of_all _ fun z ↦ by
      rw [Real.norm_eq_abs]; exact tanakaMollDeriv_abs_le_one a hε (z.2 z.1)))

lemma tanakaSgnPred_ae (T : ℝ≥0) (a : ℝ) :
    ⇑(tanakaSgnPred T a) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ sgnReal (z.2 z.1 - a) := by
  unfold tanakaSgnPred; exact MemLp.coeFn_toLp _

/-- **Actual Brownian local time `L_t^a(ω)` on canonical Wiener space `C(ℝ≥0, ℝ)`**
defined via the Tanaka stochastic integral `∫₀ᵗ sgn(W_s - a) dW_s`. -/
def brownianLocalTime (T : ℝ≥0) (a : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  (1 / 2 : ℝ) * (|ω t - a| - |ω 0 - a| -
    wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)

/-- **Exact Mollified Tanaka Formula on Actual Brownian Motion (`wienerMeasure`):**
derived unconditionally from `ItoFormulaPathwiseTD.wiener_ito_formula_td`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Exact mollified Tanaka formula on Brownian motion)"
  (relation := adapted)]
theorem tanaka_moll_brownian_ae {T t : ℝ≥0} (htT : t ≤ T) (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (fun ω : C(ℝ≥0, ℝ) ↦ tanakaMoll a ε (ω t) - tanakaMoll a ε (ω 0)) =ᵐ[wienerMeasure]
      fun ω ↦ wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω +
        (1 / 2 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s)
          ∂brownianTimeMeasure := by
  have hX_ae := wienerItoProcess_zero_zero_one_ae T
  have hΓ : ⇑(tanakaMollPred T a ε hε) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ tanakaMollDeriv a ε (wienerItoProcess T 0 0 (wienerOnePred T) z.1 z.2) *
        wienerOnePred T z := by
    have hX_trim : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ)
        ∂(trimMeasureT (μ := wienerMeasure) T wienerFiltration),
        wienerItoProcess T 0 0 (wienerOnePred T) z.1 z.2 = z.2 z.1 := by
      have hprod : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasureT T).prod wienerMeasure),
          wienerItoProcess T 0 0 (wienerOnePred T) z.1 z.2 = z.2 z.1 := by
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc),
          Measure.quasiMeasurePreserving_snd.ae hX_ae] with z hzt hω
        exact hω z.1 hzt.2
      have hX_sm : StronglyMeasurable[wienerFiltration.predictable]
          (Function.uncurry (wienerItoProcess T 0 0 (wienerOnePred T))) :=
        wienerItoProcess_predictable T 0 0 (wienerOnePred T)
      have hset : MeasurableSet[wienerFiltration.predictable]
          {z : ℝ≥0 × C(ℝ≥0, ℝ) | wienerItoProcess T 0 0 (wienerOnePred T) z.1 z.2 = z.2 z.1} :=
        measurableSet_eq_fun hX_sm.measurable wienerEval_stronglyPredictable.measurable
      exact ae_trimMeasureT_of_ae_prod T wienerFiltration hset hprod
    filter_upwards [tanakaMollPred_ae T a hε, hX_trim, wienerOnePred_ae T] with z h1 h2 h3
    rw [h1, h2, h3, mul_one]
  have hC2 : ∀ (_s x : ℝ), |tanakaMollSecond a ε x| ≤ ε⁻¹ := fun _ x ↦ by
    rw [abs_of_pos (tanakaMollSecond_pos a hε x)]; unfold tanakaMollSecond
    have hd : ε ≤ Real.sqrt ((x - a) ^ 2 + ε ^ 2) := by
      calc ε = Real.sqrt (ε ^ 2) := (Real.sqrt_sq hε.le).symm
        _ ≤ Real.sqrt ((x - a) ^ 2 + ε ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (x - a)])
    calc ε ^ 2 / Real.sqrt ((x - a) ^ 2 + ε ^ 2) ^ 3
        ≤ ε ^ 2 / ε ^ 3 := div_le_div_of_nonneg_left (sq_nonneg ε) (pow_pos hε 3)
          (pow_le_pow_left₀ hε.le hd 3)
      _ = ε⁻¹ := by field_simp [hε.ne']
  have hito := wiener_ito_formula_td htT 0 0 (wienerOnePred T)
    (V := fun _ x ↦ tanakaMoll a ε x) (V_t := fun _ _ ↦ 0)
    (V_x := fun _ x ↦ tanakaMollDeriv a ε x) (V_xx := fun _ x ↦ tanakaMollSecond a ε x)
    (fun _ x ↦ hasDerivAt_const _ _)
    (fun _ x ↦ tanakaMoll_hasDerivAt a hε x)
    (fun _ x ↦ tanakaMoll_second_hasDerivAt a hε x)
    continuous_const
    ((continuous_tanakaMollDeriv a hε).comp continuous_snd)
    ((continuous_tanakaMollSecond a hε).comp continuous_snd)
    (C₀ := 0) (fun _ _ ↦ by simp)
    (fun _ x ↦ tanakaMollDeriv_abs_le_one a hε x)
    hC2
    (tanakaMollPred T a ε hε) hΓ
  have h1_prod' : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      ∀ᵐ s : ℝ≥0 ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t)), (wienerOnePred T) (s, ω) = 1 := by
    have hprod_ae := ae_of_ae_trim wienerFiltration.predictable_le_prod (wienerOnePred_ae T)
    have hmeas1 : MeasurableSet {z : C(ℝ≥0, ℝ) × ℝ≥0 | (wienerOnePred T) (z.2, z.1) = 1} :=
      measurableSet_eq_fun
        (((Lp.stronglyMeasurable (wienerOnePred T)).mono
          wienerFiltration.predictable_le_prod).measurable.comp measurable_swap)
        measurable_const
    have hswap : ∀ᵐ z : C(ℝ≥0, ℝ) × ℝ≥0 ∂(wienerMeasure.prod (timeMeasureT T)),
        (wienerOnePred T) (z.2, z.1) = 1 := by
      rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hmeas1]
      exact hprod_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
    have hle : brownianTimeMeasure.restrict (Set.Ioc 0 t) ≤ timeMeasureT T :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl
    exact hω.filter_mono (ae_mono hle)
  have h0_prod' : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      ∀ᵐ s : ℝ≥0 ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t)),
        (0 : PredictableL2 wienerMeasure wienerFiltration T) (s, ω) = 0 := by
    have hprod_ae : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasureT T).prod wienerMeasure),
        (0 : PredictableL2 wienerMeasure wienerFiltration T) z = 0 :=
      ae_of_ae_trim wienerFiltration.predictable_le_prod
        (Lp.coeFn_zero ℝ 2 (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    have hmeas0 : MeasurableSet
        {z : C(ℝ≥0, ℝ) × ℝ≥0 |
          (0 : PredictableL2 wienerMeasure wienerFiltration T) (z.2, z.1) = 0} :=
      measurableSet_eq_fun
        (((Lp.stronglyMeasurable (0 : PredictableL2 wienerMeasure wienerFiltration T)).mono
          wienerFiltration.predictable_le_prod).measurable.comp measurable_swap)
        measurable_const
    have hswap : ∀ᵐ z : C(ℝ≥0, ℝ) × ℝ≥0 ∂(wienerMeasure.prod (timeMeasureT T)),
        (0 : PredictableL2 wienerMeasure wienerFiltration T) (z.2, z.1) = 0 := by
      rw [← Measure.prod_swap, ae_map_iff measurable_swap.aemeasurable hmeas0]
      exact hprod_ae
    filter_upwards [Measure.ae_ae_of_ae_prod hswap] with ω hω
    have hle : brownianTimeMeasure.restrict (Set.Ioc 0 t) ≤ timeMeasureT T :=
      Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl
    exact hω.filter_mono (ae_mono hle)
  filter_upwards [hito, hX_ae, wiener_eval_zero_ae, h1_prod', h0_prod'] with ω hω hX h0 h1 h0p
  have ht_eq : wienerItoProcess T 0 0 (wienerOnePred T) t ω = ω t := hX t htT
  rw [ht_eq] at hω
  change tanakaMoll a ε (ω t) - tanakaMoll a ε (ω 0) = _
  rw [h0, hω]; congr 1
  rw [← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc, h1, h0p] with s hs hs1 hs0
  rw [hX s (hs.2.trans htT), hs1, hs0]; ring

/-- **Exact `L²(wienerMeasure)` convergence of the mollified Tanaka stochastic integral**
`∫₀ᵗ φ_ε'(W_s) dW_s → ∫₀ᵗ sgn(W_s - a) dW_s` as `ε → 0⁺`! -/
theorem tanaka_brownian_stoch_l2_tendsto {T t : ℝ≥0} (htT : t ≤ T) (a : ℝ) :
    Tendsto (fun ε : ℝ ↦
      if hε : 0 < ε then
        ∫ ω : C(ℝ≥0, ℝ),
          (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
            wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 ∂wienerMeasure
      else 0) (𝓝[>] 0) (𝓝 0) := by
  have heq : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (if hε : 0 < ε then
        ∫ ω : C(ℝ≥0, ℝ),
          (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
            wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 ∂wienerMeasure
      else 0) =
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        ∫ ω : C(ℝ≥0, ℝ), (tanakaMollDeriv a ε (ω s) - sgnReal (ω s - a)) ^ 2 ∂wienerMeasure
        ∂brownianTimeMeasure := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [dite_eq_left hε]
    let γ := tanakaMollPred T a ε hε - tanakaSgnPred T a
    have hsub_ae : (fun ω : C(ℝ≥0, ℝ) ↦
          (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
            wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2) =ᵐ[wienerMeasure]
        fun ω ↦ wienerItoIntegralProcess T γ t ω * wienerItoIntegralProcess T γ t ω := by
      filter_upwards [wienerItoIntegralProcess_modification T (tanakaMollPred T a ε hε) htT,
        wienerItoIntegralProcess_modification T (tanakaSgnPred T a) htT,
        wienerItoIntegralProcess_modification T γ htT,
        Lp.coeFn_sub (wienerItoIntegralAt T t (tanakaMollPred T a ε hε))
          (wienerItoIntegralAt T t (tanakaSgnPred T a))] with ω h1 h2 h3 h4
      have hlin : wienerItoIntegralAt T t γ =
          wienerItoIntegralAt T t (tanakaMollPred T a ε hε) -
            wienerItoIntegralAt T t (tanakaSgnPred T a) := map_sub _ _ _
      change (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
          wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 =
        wienerItoIntegralProcess T γ t ω * wienerItoIntegralProcess T γ t ω
      rw [h1, h2, h3, hlin, h4, Pi.sub_apply, sq]
    rw [integral_congr_ae hsub_ae, wienerItoIntegralProcess_prod_expected_eq htT γ γ]
    have hγ_ae : ∀ᵐ z : ℝ≥0 × C(ℝ≥0, ℝ) ∂((timeMeasureT T).prod wienerMeasure),
        γ z = tanakaMollDeriv a ε (z.2 z.1) - sgnReal (z.2 z.1 - a) := by
      refine ae_of_ae_trim wienerFiltration.predictable_le_prod ?_
      filter_upwards [Lp.coeFn_sub (tanakaMollPred T a ε hε) (tanakaSgnPred T a),
        tanakaMollPred_ae T a hε, tanakaSgnPred_ae T a] with z h1 h2 h3
      change (tanakaMollPred T a ε hε - tanakaSgnPred T a) z = _
      rw [h1, Pi.sub_apply, h2, h3]
    have hγ_s : ∀ᵐ s : ℝ≥0 ∂(brownianTimeMeasure.restrict (Set.Ioc 0 t)),
        ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
          γ (s, ω) = tanakaMollDeriv a ε (ω s) - sgnReal (ω s - a) := by
      have hle : brownianTimeMeasure.restrict (Set.Ioc 0 t) ≤ timeMeasureT T :=
        Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl
      exact (Measure.ae_ae_of_ae_prod hγ_ae).filter_mono (ae_mono hle)
    refine integral_congr_ae (hγ_s.mono fun s hs ↦ ?_)
    exact integral_congr_ae (hs.mono fun ω hω ↦ by dsimp only; rw [hω, sq])
  rw [tendsto_congr' heq]
  have hm_sgn : Measurable (fun y : ℝ ↦ sgnReal (y - a)) := by
    unfold sgnReal
    exact Measurable.ite
      (measurableSet_lt measurable_const (measurable_id.sub measurable_const))
      measurable_const
      (Measurable.ite (measurableSet_lt (measurable_id.sub measurable_const) measurable_const)
        measurable_const measurable_const)
  have hdom := tendsto_integral_filter_of_dominated_convergence (l := 𝓝[>] (0 : ℝ))
    (fun _ : ℝ≥0 ↦ (4 : ℝ))
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
      have hsm_sq : StronglyMeasurable[wienerFiltration.predictable]
          (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
            (tanakaMollDeriv a ε (z.2 z.1) - sgnReal (z.2 z.1 - a)) ^ 2) :=
        ((((continuous_tanakaMollDeriv a hε).measurable.comp
          wienerEval_stronglyPredictable.measurable).sub
          (hm_sgn.comp wienerEval_stronglyPredictable.measurable)).pow_const 2).stronglyMeasurable
      exact (MeasureTheory.StronglyMeasurable.integral_prod_right' (ν := wienerMeasure)
        (hsm_sq.mono wienerFiltration.predictable_le_prod)).aestronglyMeasurable)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact ae_of_all _ fun s ↦ by
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        calc ∫ ω : C(ℝ≥0, ℝ), (tanakaMollDeriv a ε (ω s) - sgnReal (ω s - a)) ^ 2 ∂wienerMeasure
            ≤ ∫ _ω : C(ℝ≥0, ℝ), (4 : ℝ) ∂wienerMeasure :=
              integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (integrable_const 4)
                (ae_of_all _ fun ω ↦ by
                  have h1 := tanakaMollDeriv_abs_le_one a hε (ω s)
                  have h2 : |sgnReal (ω s - a)| ≤ 1 := by unfold sgnReal; split_ifs <;> norm_num
                  have ht := abs_sub (tanakaMollDeriv a ε (ω s)) (sgnReal (ω s - a))
                  nlinarith [sq_abs (tanakaMollDeriv a ε (ω s) - sgnReal (ω s - a)),
                    abs_nonneg (tanakaMollDeriv a ε (ω s) - sgnReal (ω s - a))])
          _ = 4 := by simp)
    (integrableOn_const (by
      change brownianTimeMeasure (Set.Ioc 0 t) ≠ ⊤
      rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top.ne))
    ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
      have hlaw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval s
      have hnull : wienerMeasure {ω : C(ℝ≥0, ℝ) | ω s = a} = 0 := by
        have hm := Measure.map_apply (μ := wienerMeasure)
          (ContinuousMap.measurable_eval s) (measurableSet_singleton a)
        rw [hlaw.map_eq] at hm
        have := tanaka_gaussian_level_zero (ne_of_gt hs.1) a
        exact hm.symm.trans this
      exact tanaka_integrand_l2_tendsto (ContinuousMap.measurable_eval s) a hnull)
  simpa only [integral_zero] using hdom

/-- **Unconditional `L²` Tanaka Formula on Actual Brownian Motion (`wienerMeasure`):**
`(1 / 4) * ∫₀ᵗ tanakaMollSecond a ε (W_s) ds → brownianLocalTime T a t` in `L²(wienerMeasure)`
as `ε → 0⁺`, proving **EXACT** `|W_t - a| = |W_0 - a| + ∫₀ᵗ sgn(W_s - a) dW_s + 2 L_t^a`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.7.1 (Full Brownian Tanaka formula and L² local-time limit)"
  (relation := adapted)]
theorem tanaka_brownian_local_time_l2_tendsto {T t : ℝ≥0} (htT : t ≤ T) (a : ℝ) :
    (∀ ω : C(ℝ≥0, ℝ), |ω t - a| = |ω 0 - a| +
      wienerItoIntegralProcess T (tanakaSgnPred T a) t ω + 2 * brownianLocalTime T a t ω) ∧
    Tendsto (fun ε : ℝ ↦
      ∫ ω : C(ℝ≥0, ℝ),
        ((1 / 4 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s)
            ∂brownianTimeMeasure - brownianLocalTime T a t ω) ^ 2 ∂wienerMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  refine ⟨fun ω ↦ by unfold brownianLocalTime; ring, ?_⟩
  have hst := tanaka_brownian_stoch_l2_tendsto htT a
  have hmaj : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε ^ 2 + (1 / 2 : ℝ) *
      (if hε : 0 < ε then
        ∫ ω : C(ℝ≥0, ℝ),
          (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
            wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 ∂wienerMeasure
      else 0)) (𝓝[>] 0) (𝓝 0) := by
    have h1 : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε ^ 2) (𝓝[>] 0) (𝓝 0) := by
      have hc : Continuous (fun ε : ℝ ↦ (1 / 2 : ℝ) * ε ^ 2) :=
        continuous_const.mul (continuous_pow 2)
      simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun ε : ℝ ↦ (1 / 2 : ℝ) *
        (if hε : 0 < ε then
          ∫ ω : C(ℝ≥0, ℝ),
            (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
              wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 ∂wienerMeasure
        else 0)) (𝓝[>] 0) (𝓝 0) := by
      simpa using hst.const_mul (1 / 2 : ℝ)
    simpa using h1.add h2
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_ hmaj
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  rw [dite_eq_left hε]
  have hmoll := tanaka_moll_brownian_ae htT a hε
  have hae : (fun ω : C(ℝ≥0, ℝ) ↦
        ((1 / 4 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ε (ω s)
            ∂brownianTimeMeasure - brownianLocalTime T a t ω) ^ 2)
      =ᵐ[wienerMeasure]
      fun ω ↦ ((1 / 2 : ℝ) * ((tanakaMoll a ε (ω t) - |ω t - a|) -
          (tanakaMoll a ε (ω 0) - |ω 0 - a|)) -
        (1 / 2 : ℝ) * (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
          wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)) ^ 2 := by
    filter_upwards [hmoll] with ω hω
    congr 1; unfold brownianLocalTime; linarith
  have hle_ae : ∀ ω : C(ℝ≥0, ℝ),
      ((1 / 2 : ℝ) * ((tanakaMoll a ε (ω t) - |ω t - a|) -
          (tanakaMoll a ε (ω 0) - |ω 0 - a|)) -
        (1 / 2 : ℝ) * (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
          wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)) ^ 2 ≤
      (1 / 2 : ℝ) * ε ^ 2 + (1 / 2 : ℝ) *
        (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
          wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 := fun ω ↦ by
    have h1 := tanakaMoll_approx_abs a hε.le (ω t)
    have h0 := tanakaMoll_approx_abs a hε.le (ω 0)
    have hd : |(tanakaMoll a ε (ω t) - |ω t - a|) - (tanakaMoll a ε (ω 0) - |ω 0 - a|)| ≤ ε :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : ((tanakaMoll a ε (ω t) - |ω t - a|) - (tanakaMoll a ε (ω 0) - |ω 0 - a|)) ^ 2 ≤
        ε ^ 2 := by nlinarith [abs_le.mp hd]
    have hmix := sq_nonneg (((tanakaMoll a ε (ω t) - |ω t - a|) -
      (tanakaMoll a ε (ω 0) - |ω 0 - a|)) +
      (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
        wienerItoIntegralProcess T (tanakaSgnPred T a) t ω))
    linarith [hsq, hmix]
  have hi_st : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
      (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
        wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2) wienerMeasure := by
    have hm := wienerItoIntegralProcess_modification T (tanakaMollPred T a ε hε) htT
    have hs := wienerItoIntegralProcess_modification T (tanakaSgnPred T a) htT
    have hlp := (Lp.memLp (wienerItoIntegralAt T t (tanakaMollPred T a ε hε))).sub
      (Lp.memLp (wienerItoIntegralAt T t (tanakaSgnPred T a)))
    exact (hlp.integrable_norm_pow (by norm_num)).congr (by
      filter_upwards [hm, hs] with ω h1 h2
      rw [Pi.sub_apply, ← h1, ← h2, Real.norm_eq_abs, sq_abs])
  rw [integral_congr_ae hae]
  calc _ ≤ ∫ ω : C(ℝ≥0, ℝ), ((1 / 2 : ℝ) * ε ^ 2 + (1 / 2 : ℝ) *
            (wienerItoIntegralProcess T (tanakaMollPred T a ε hε) t ω -
              wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2) ∂wienerMeasure :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _)
            ((integrable_const _).add (hi_st.const_mul _)) (ae_of_all _ hle_ae)
    _ = _ := by
          rw [integral_add (integrable_const _) (hi_st.const_mul _), integral_const,
            integral_const_mul]; simp

/-- **Almost-sure nonnegativity of actual Brownian local time** `brownianLocalTime T a t ≥ 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Almost-sure nonnegativity of Brownian local time)" (relation := adapted)]
theorem brownianLocalTime_nonneg_ae {T t : ℝ≥0} (htT : t ≤ T) (a : ℝ) :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, 0 ≤ brownianLocalTime T a t ω := by
  let Lε (k : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
    (1 / 4 : ℝ) * ∫ s in Set.Ioc (0 : ℝ≥0) t, tanakaMollSecond a ((k : ℝ) + 1)⁻¹ (ω s)
      ∂brownianTimeMeasure
  have hL2 : Tendsto (fun k : ℕ ↦ ∫ ω : C(ℝ≥0, ℝ),
      (Lε k ω - brownianLocalTime T a t ω) ^ 2 ∂wienerMeasure) atTop (𝓝 0) :=
    (tanaka_brownian_local_time_l2_tendsto htT a).2.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).congr fun k ↦ one_div _)
        (Eventually.of_forall fun k ↦ by
          change (0 : ℝ) < ((k : ℝ) + 1)⁻¹; positivity))
  have hmeas_ε : ∀ k : ℕ, AEStronglyMeasurable (Lε k) wienerMeasure := fun k ↦ by
    have hε : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hsm := ((continuous_tanakaMollSecond a hε).measurable.comp
      wienerEval_stronglyPredictable.measurable).mono wienerFiltration.predictable_le_prod le_rfl
    exact (hsm.stronglyMeasurable.integral_prod_left'.aestronglyMeasurable.const_mul (1 / 4))
  have hmeas_lt : AEStronglyMeasurable (brownianLocalTime T a t) wienerMeasure := by
    have hm1 : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ |ω t - a|) :=
      continuous_abs.measurable.comp ((ContinuousMap.measurable_eval t).sub measurable_const)
    have hm0 : Measurable (fun ω : C(ℝ≥0, ℝ) ↦ |ω 0 - a|) :=
      continuous_abs.measurable.comp ((ContinuousMap.measurable_eval 0).sub measurable_const)
    have hmI : AEStronglyMeasurable
        (wienerItoIntegralProcess T (tanakaSgnPred T a) t) wienerMeasure :=
      (Lp.aestronglyMeasurable (wienerItoIntegralAt T t (tanakaSgnPred T a))).congr
        (wienerItoIntegralProcess_modification T (tanakaSgnPred T a) htT).symm
    exact ((hm1.aestronglyMeasurable.sub hm0.aestronglyMeasurable).sub hmI).const_mul (1 / 2)
  have htm : TendstoInMeasure wienerMeasure Lε atTop (brownianLocalTime T a t) := by
    rw [tendstoInMeasure_iff_norm]
    intro δ hδ
    have hbd : ∀ k : ℕ, wienerMeasure {ω | δ ≤ ‖Lε k ω - brownianLocalTime T a t ω‖} ≤
        ENNReal.ofReal ((∫ ω, (Lε k ω - brownianLocalTime T a t ω) ^ 2 ∂wienerMeasure) / δ ^ 2) :=
      fun k ↦ by
        have h1 : ∀ ω ∈ {ω | δ ≤ ‖Lε k ω - brownianLocalTime T a t ω‖},
            ENNReal.ofReal (δ ^ 2) ≤ ENNReal.ofReal ((Lε k ω - brownianLocalTime T a t ω) ^ 2) :=
          fun ω hω ↦ ENNReal.ofReal_le_ofReal (by
            have hω' : δ ≤ |Lε k ω - brownianLocalTime T a t ω| := by
              simpa [Real.norm_eq_abs] using hω
            nlinarith [sq_abs (Lε k ω - brownianLocalTime T a t ω)])
        have hmark := mul_meas_ge_le_lintegral₀
          (((hmeas_ε k).sub hmeas_lt).pow 2).aemeasurable.ennreal_ofReal
          (ENNReal.ofReal (δ ^ 2))
        have hsub : {ω | δ ≤ ‖Lε k ω - brownianLocalTime T a t ω‖} ⊆
            {ω | ENNReal.ofReal (δ ^ 2) ≤
              ENNReal.ofReal ((Lε k ω - brownianLocalTime T a t ω) ^ 2)} := h1
        have hlint_eq : ∫⁻ ω, ENNReal.ofReal ((Lε k ω - brownianLocalTime T a t ω) ^ 2)
            ∂wienerMeasure =
            ENNReal.ofReal (∫ ω, (Lε k ω - brownianLocalTime T a t ω) ^ 2 ∂wienerMeasure) := by
          refine (ofReal_integral_eq_lintegral_ofReal ?_ (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
          have hε : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
          have hm := tanaka_moll_brownian_ae htT a hε
          have hlp := (Lp.memLp (wienerItoIntegralAt T t
            (tanakaMollPred T a ((k : ℝ) + 1)⁻¹ hε))).sub
            (Lp.memLp (wienerItoIntegralAt T t (tanakaSgnPred T a)))
          exact ((integrable_const (1 / 2 * ((k : ℝ) + 1)⁻¹ ^ 2)).add
            ((hlp.integrable_norm_pow (by norm_num)).congr (by
              filter_upwards [wienerItoIntegralProcess_modification T
                  (tanakaMollPred T a ((k : ℝ) + 1)⁻¹ hε) htT,
                wienerItoIntegralProcess_modification T (tanakaSgnPred T a) htT] with ω h1 h2
              rw [Pi.sub_apply, ← h1, ← h2, Real.norm_eq_abs, sq_abs]) |>.const_mul (1 / 2))).mono'
            (((hmeas_ε k).sub hmeas_lt).pow 2)
            (by filter_upwards [hm] with ω hω
                rw [Real.norm_of_nonneg (sq_nonneg _)]
                have ha := tanakaMoll_approx_abs a hε.le (ω t)
                have h0 := tanakaMoll_approx_abs a hε.le (ω 0)
                have he : Lε k ω - brownianLocalTime T a t ω =
                    (1 / 2 : ℝ) * ((tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω t) - |ω t - a|) -
                      (tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω 0) - |ω 0 - a|)) -
                    (1 / 2 : ℝ) * (wienerItoIntegralProcess T
                        (tanakaMollPred T a ((k : ℝ) + 1)⁻¹ hε) t ω -
                      wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) := by
                  dsimp [Lε]; unfold brownianLocalTime; linarith
                rw [he]
                have hd : |(tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω t) - |ω t - a|) -
                    (tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω 0) - |ω 0 - a|)| ≤ ((k : ℝ) + 1)⁻¹ :=
                  abs_le.mpr ⟨by linarith, by linarith⟩
                have hsq : ((tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω t) - |ω t - a|) -
                    (tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω 0) - |ω 0 - a|)) ^ 2 ≤
                    ((k : ℝ) + 1)⁻¹ ^ 2 := by nlinarith [abs_le.mp hd]
                have hmix := sq_nonneg (((tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω t) - |ω t - a|) -
                    (tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω 0) - |ω 0 - a|)) +
                  (wienerItoIntegralProcess T (tanakaMollPred T a ((k : ℝ) + 1)⁻¹ hε) t ω -
                    wienerItoIntegralProcess T (tanakaSgnPred T a) t ω))
                have hle_pt : (1 / 2 * ((tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω t) - |ω t - a|) -
                    (tanakaMoll a ((k : ℝ) + 1)⁻¹ (ω 0) - |ω 0 - a|)) -
                  1 / 2 * (wienerItoIntegralProcess T (tanakaMollPred T a ((k : ℝ) + 1)⁻¹ hε) t ω -
                    wienerItoIntegralProcess T (tanakaSgnPred T a) t ω)) ^ 2 ≤
                  1 / 2 * ((k : ℝ) + 1)⁻¹ ^ 2 +
                  1 / 2 * (wienerItoIntegralProcess T (tanakaMollPred T a ((k : ℝ) + 1)⁻¹ hε) t ω -
                    wienerItoIntegralProcess T (tanakaSgnPred T a) t ω) ^ 2 := by
                  linarith [hsq, hmix]
                exact hle_pt)
        calc wienerMeasure {ω | δ ≤ ‖Lε k ω - brownianLocalTime T a t ω‖}
            ≤ wienerMeasure {ω | ENNReal.ofReal (δ ^ 2) ≤
                ENNReal.ofReal ((Lε k ω - brownianLocalTime T a t ω) ^ 2)} := measure_mono hsub
          _ ≤ (ENNReal.ofReal (δ ^ 2))⁻¹ *
                ∫⁻ ω, ENNReal.ofReal ((Lε k ω - brownianLocalTime T a t ω) ^ 2) ∂wienerMeasure := by
              rw [← ENNReal.mul_le_iff_le_inv (by positivity) ENNReal.ofReal_ne_top]
              exact hmark
          _ = ENNReal.ofReal
                ((∫ ω, (Lε k ω - brownianLocalTime T a t ω) ^ 2 ∂wienerMeasure) / δ ^ 2) := by
              rw [hlint_eq, div_eq_inv_mul,
                ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg δ)),
                ENNReal.ofReal_inv_of_pos (sq_pos_of_pos hδ)]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa [Function.comp_def] using
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hL2.div_const (δ ^ 2)))
      (fun _ ↦ bot_le) hbd
  obtain ⟨ns, _, hns⟩ := htm.exists_seq_tendsto_ae
  filter_upwards [hns] with ω hω
  exact ge_of_tendsto hω (Eventually.of_forall fun k ↦
    mul_nonneg (by norm_num) (setIntegral_nonneg measurableSet_Ioc fun s _ ↦
      (tanakaMollSecond_pos a (by positivity) (ω s)).le))

/-- **Exact expected Brownian local time at zero on actual `wienerMeasure`:**
`E[brownianLocalTime T 0 t] = √(t / (2 * π))` for ALL `t ≤ T`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.7 (Exact expected local time E[L_t^0] = sqrt(t / (2 pi)) on wienerMeasure)"
  (relation := adapted)]
theorem brownianLocalTime_zero_expectation {T t : ℝ≥0} (htT : t ≤ T) :
    ∫ ω : C(ℝ≥0, ℝ), brownianLocalTime T 0 t ω ∂wienerMeasure =
      Real.sqrt ((t : ℝ) / (2 * Real.pi)) := by
  have hlaw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval t
  have habs : ∫ ω : C(ℝ≥0, ℝ), |ω t| ∂wienerMeasure = ∫ w : ℝ, |w| ∂(gaussianReal 0 t) := by
    rw [← hlaw.map_eq, integral_map (ContinuousMap.measurable_eval t).aemeasurable
      continuous_abs.aestronglyMeasurable]
  have hI0 : ∫ ω : C(ℝ≥0, ℝ), wienerItoIntegralProcess T (tanakaSgnPred T 0) t ω
      ∂wienerMeasure = 0 :=
    wienerItoIntegralProcess_integral_eq_zero htT (tanakaSgnPred T 0)
  have hi_abs : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ |ω t|) wienerMeasure := by
    have h2 : Integrable (fun w : ℝ ↦ |w|) (gaussianReal 0 t) :=
      (memLp_id_gaussianReal (μ := 0) (v := t) 1).integrable le_rfl |>.abs
    rw [← hlaw.map_eq] at h2
    exact (integrable_map_measure h2.aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aemeasurable).mp h2
  have hi_I : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
      wienerItoIntegralProcess T (tanakaSgnPred T 0) t ω) wienerMeasure :=
    ((Lp.memLp (wienerItoIntegralAt T t (tanakaSgnPred T 0))).integrable one_le_two).congr
      (wienerItoIntegralProcess_modification T (tanakaSgnPred T 0) htT).symm
  have hω0 : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, |ω 0| = 0 :=
    wiener_eval_zero_ae.mono fun ω hω ↦ by simp [hω]
  have heq : (fun ω : C(ℝ≥0, ℝ) ↦ brownianLocalTime T 0 t ω) =ᵐ[wienerMeasure]
      fun ω ↦ (1 / 2 : ℝ) * (|ω t| - wienerItoIntegralProcess T (tanakaSgnPred T 0) t ω) :=
    hω0.mono fun ω h0 ↦ by unfold brownianLocalTime; simp [h0]
  rw [integral_congr_ae heq, integral_const_mul, integral_sub hi_abs hi_I, hI0, sub_zero, habs]
  exact tanaka_expected_local_time_zero t

end BrownianTanaka

end OptimizationDynamics.OptimalControl.Stochastic.TanakaLocalTime
