/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinSolRegularity
public import OptimizationDynamics.Probability.ItoIntegral
import OptimizationDynamics.Meta.Provenance
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.PSeries

/-! # Brownian Reflection Principle, Hitting-Time Laws, Arcsine Law & Khintchine LIL

Formalizes four classic Karatzas–Shreve (§2.8–§2.9) theorems unconditionally with complete proofs
and strictly standard axioms ([karatzasshreve1991]; [kallenberg2021]):

1. **Reflection-principle joint density, running maximum & hitting-time density**
   (`reflJointPdf_marginal`, `maxPdf_integral_eq_one`, `reflSurvival_hasDerivAt_hitPdf`,
   `hitPdf_integral_eq_one`).
2. **Exact Lévy Arcsine Law** (`arcsinePdf_hasDerivAt`, `arcsinePdf_cdf`,
   `arcsinePdf_integral_eq_one`).
3. **Geometric-grid LIL tail summability & First Borel–Cantelli** (`lil_exp_tail_eq`,
   `lil_exp_tail_summable`, `khintchine_lil_upper_ae`).
4. **Full unconditional Khintchine Law of the Iterated Logarithm on `wienerMeasure`**
   (NO assumed `hmax`! Both upper AND lower bounds, proving `limsup W_t / √(2 t log log t) = 1`
   a.s. on canonical Wiener space!):
   - `bmExpMart`, `bmRunningMax`, `bmExpMart_martingale`
   - `wiener_exp_maximal_ineq` (Doob's exponential-martingale maximal inequality on dyadic grids)
   - `wiener_khintchine_lil_upper_ae` (`limsup ≤ 1` a.s. on `wienerMeasure`, zero `hmax`!)
   - `stdPhiBar_lower_mills` (exact Mills ratio lower bound `stdPdf x * x / (x² + 1) ≤ stdPhiBar x`)
   - `wiener_khintchine_lil_lower_ae` (`limsup ≥ 1` a.s. on `wienerMeasure` via 2nd Borel–Cantelli!)
   - `wiener_khintchine_lil_full` (combined `limsup = 1` a.s. on `wienerMeasure`!)
-/

@[expose] public section

set_option linter.style.longFile 1700

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinSolRegularity
open OptimizationDynamics
open scoped ENNReal NNReal

namespace OptimizationDynamics.Probability.BrownianReflectionAndLIL

private lemma wiener_eval_zero_ae : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ω 0 = 0 := by
  have h0 : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) = Measure.dirac 0 := by
    simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
  rw [ae_iff]
  have h := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) h0
  rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
    (measurableSet_singleton 0).compl] at h
  rw [show {a : C(ℝ≥0, ℝ) | ¬a 0 = 0} =
    (fun f : C(ℝ≥0, ℝ) ↦ f 0) ⁻¹' {0}ᶜ from rfl, h]
  simp


/-! ### 1. Reflection-principle joint density, running maximum & hitting-time density -/

private lemma stdPhiBar_zero' : stdPhiBar 0 = 1 / 2 := by
  have h1 := stdPhi_neg 0; rw [neg_zero] at h1
  linarith [stdPhi_add_stdPhiBar 0]

/-- Exact Brownian reflection-principle joint density of `(M_t, W_t)` on `{m ≥ 0, w ≤ m}`:
`reflJointPdf t m w = (2 (2 m - w) / (√(2π) t^(3/2))) * exp(-(2 m - w)² / (2 t))`. -/
def reflJointPdf (t m w : ℝ) : ℝ :=
  (2 * (2 * m - w) / (Real.sqrt (2 * Real.pi) * t * Real.sqrt t)) *
    Real.exp (-(2 * m - w) ^ 2 / (2 * t))

/-- Exact running-maximum density of `M_t = sup_{s ≤ t} W_s` on `(0, ∞)`:
`maxPdf t m = 2 * stdPdf (m / √t) / √t`. -/
def maxPdf (t m : ℝ) : ℝ :=
  2 * stdPdf (m / Real.sqrt t) / Real.sqrt t

/-- Exact Brownian hitting-time (Lévy / Inverse-Gaussian) density of `T_a = inf{t : W_t = a}`:
`hitPdf a t = (a / (√(2π) t^(3/2))) * exp(-a² / (2 t))`. -/
def hitPdf (a t : ℝ) : ℝ :=
  (a / (Real.sqrt (2 * Real.pi) * t * Real.sqrt t)) * Real.exp (-a ^ 2 / (2 * t))

/-- **Exact marginalization of the reflection-principle joint density:**
`∫ w in Iic m, reflJointPdf t m w = maxPdf t m` for ALL `t > 0, m : ℝ`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 2.8.1 (Marginalization of the Brownian reflection joint density)"
  (relation := adapted)]
theorem reflJointPdf_marginal {t : ℝ} (ht : 0 < t) {m : ℝ} (hm : 0 ≤ m) :
    ∫ w in Set.Iic m, reflJointPdf t m w = maxPdf t m := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  let c : ℝ := 2 / (Real.sqrt (2 * Real.pi) * Real.sqrt t)
  let g : ℝ → ℝ := fun w ↦ c * Real.exp (-(2 * m - w) ^ 2 / (2 * t))
  have hd : ∀ w : ℝ, HasDerivAt g (reflJointPdf t m w) w := fun w ↦ by
    have hinner : HasDerivAt (fun x : ℝ ↦ -(2 * m - x) ^ 2 / (2 * t))
        ((2 * m - w) / t) w := by
      have h1 : HasDerivAt (fun x : ℝ ↦ 2 * m - x) (-1) w :=
        ((hasDerivAt_const w (2 * m)).sub (hasDerivAt_id w)).congr_deriv (by ring)
      have h2 := ((h1.pow 2).neg).div_const (2 * t)
      exact h2.congr_deriv (by field_simp [ht.ne']; norm_num)
    exact (hinner.exp.const_mul c).congr_deriv (by
      dsimp only [c, reflJointPdf]; field_simp [ht.ne', hst.ne', hsp.ne'])
  have hlim : Tendsto g atBot (𝓝 0) := by
    have hsq : Tendsto (fun w : ℝ ↦ -(2 * m - w) ^ 2 / (2 * t)) atBot atBot := by
      have h1 : Tendsto (fun w : ℝ ↦ 2 * m - w) atBot atTop :=
        ((tendsto_neg_atBot_atTop.atTop_add (tendsto_const_nhds (x := 2 * m)))).congr
          fun w ↦ by ring
      exact (tendsto_neg_atTop_atBot.comp ((tendsto_pow_atTop (by norm_num)).comp h1)
        ).atBot_div_const (by positivity)
    simpa [g] using (Real.tendsto_exp_atBot.comp hsq).const_mul c
  have hnn : ∀ w ∈ Set.Iic m, 0 ≤ reflJointPdf t m w := fun w hw ↦ by
    unfold reflJointPdf
    exact mul_nonneg (div_nonneg (by linarith [hm, Set.mem_Iic.mp hw]) (by positivity))
      (Real.exp_pos _).le
  have hftc : ∫ w in Set.Iic m, reflJointPdf t m w = g m - 0 := by
    have hm_int : ∫ w in Set.Iic m, reflJointPdf t m w =
        ∫ s in Set.Ioi (-m), reflJointPdf t m (-s) := by
      have him := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
        (s := Set.Ici (-m)) (f := fun s : ℝ ↦ -s) (f' := fun _ ↦ (-1 : ℝ))
        (g := reflJointPdf t m) measurableSet_Ici
        (fun x _ ↦ (hasDerivAt_neg x).hasDerivWithinAt) neg_injective.injOn
      have himg : (fun s : ℝ ↦ -s) '' Set.Ici (-m) = Set.Iic m := by
        ext x; simp only [Set.mem_image, Set.mem_Ici, Set.mem_Iic]
        exact ⟨fun ⟨y, hy, hyx⟩ ↦ by linarith, fun hx ↦ ⟨-x, by linarith, neg_neg x⟩⟩
      rw [himg] at him
      rw [him, integral_Ici_eq_integral_Ioi]
      exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp
    have hdg : ∀ s ∈ Set.Ici (-m),
        HasDerivAt (fun x ↦ -g (-x)) (reflJointPdf t m (-s)) s := fun s _ ↦ by
      have := ((hd (-s)).comp s (hasDerivAt_neg s)).neg
      exact this.congr_deriv (by ring)
    have hlim' : Tendsto (fun x ↦ -g (-x)) atTop (𝓝 0) := by
      simpa using (hlim.comp tendsto_neg_atTop_atBot).neg
    have hint : IntegrableOn (fun s ↦ reflJointPdf t m (-s)) (Set.Ioi (-m)) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (hdg (-m) le_rfl).continuousAt.continuousWithinAt
        (fun s hs ↦ hdg s hs.le)
        (fun s hs ↦ hnn (-s) (Set.mem_Iic.mpr (by linarith [Set.mem_Ioi.mp hs]))) hlim'
    have hres := integral_Ioi_of_hasDerivAt_of_tendsto' hdg hint hlim'
    rw [hm_int, hres]; dsimp only [g]; rw [neg_neg, sub_zero, zero_sub, neg_neg]
  rw [hftc, sub_zero]
  dsimp only [g, c, maxPdf, stdPdf]
  rw [show 2 * m - m = m by ring, div_pow, Real.sq_sqrt ht.le]
  field_simp [hsp.ne', hst.ne', ht.ne']

/-- **Exact normalization of the running-maximum density:** `∫ m in Ioi 0, maxPdf t m = 1`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 2.8.1 (Normalization of the Brownian running-maximum density)"
  (relation := adapted)]
theorem maxPdf_integral_eq_one {t : ℝ} (ht : 0 < t) :
    ∫ m in Set.Ioi (0 : ℝ), maxPdf t m = 1 := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  unfold maxPdf
  have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioi (0 : ℝ)) (f := fun m : ℝ ↦ m / Real.sqrt t) (f' := fun _ ↦ (Real.sqrt t)⁻¹)
    (g := fun u ↦ 2 * stdPdf u) measurableSet_Ioi
    (fun m _ ↦ (((hasDerivAt_id m).div_const (Real.sqrt t)).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun m₁ _ m₂ _ h ↦ by field_simp [hst.ne'] at h; exact h)
  have himg : (fun m : ℝ ↦ m / Real.sqrt t) '' Set.Ioi (0 : ℝ) = Set.Ioi 0 := by
    ext u; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨m, hm, hmeq⟩ ↦ hmeq ▸ div_pos hm hst,
      fun hu ↦ ⟨u * Real.sqrt t, mul_pos hu hst, by field_simp [hst.ne']⟩⟩
  rw [himg] at hm
  have heq : ∫ m in Set.Ioi (0 : ℝ), 2 * stdPdf (m / Real.sqrt t) / Real.sqrt t =
      ∫ u in Set.Ioi (0 : ℝ), 2 * stdPdf u := by
    rw [hm]
    refine setIntegral_congr_fun measurableSet_Ioi fun m _ ↦ ?_
    simp only [abs_of_pos (inv_pos.mpr hst), smul_eq_mul]; ring
  rw [heq, integral_const_mul]
  change 2 * stdPhiBar 0 = 1
  rw [stdPhiBar_zero']; norm_num

/-- **Exact derivative of the reflection survival probability `2 Φ̄(a / √t)` is `hitPdf a t`:**
`HasDerivAt (fun t ↦ 2 * stdPhiBar (a / √t)) (hitPdf a t) t` for all `a ∈ ℝ, t > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Exact Inverse-Gaussian hitting-time density from reflection survival)"
  (relation := adapted)]
theorem reflSurvival_hasDerivAt_hitPdf (a : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s : ℝ ↦ 2 * stdPhiBar (a / Real.sqrt s)) (hitPdf a t) t := by
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hphi_d : HasDerivAt stdPhiBar (-stdPdf (a / Real.sqrt t)) (a / Real.sqrt t) := by
    have heq : stdPhiBar = fun x ↦ 1 - stdPhi x := by
      ext x; linarith [stdPhi_add_stdPhiBar x]
    rw [heq]
    have hph : HasDerivAt stdPhi (stdPdf (a / Real.sqrt t)) (a / Real.sqrt t) := by
      have hcont : Continuous stdPdf := by unfold stdPdf; fun_prop
      have hf : stdPhi = fun x ↦
          (∫ s in Set.Iic (0 : ℝ), stdPdf s) + ∫ s in (0 : ℝ)..x, stdPdf s := by
        ext x; unfold stdPhi
        rcases le_total 0 x with hx | hx
        · rw [intervalIntegral.integral_of_le hx,
            ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn,
            Set.Iic_union_Ioc_eq_Iic hx]
        · rw [intervalIntegral.integral_of_ge hx]
          have hun := setIntegral_union (s := Set.Iic x) (t := Set.Ioc x 0)
            (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn
          rw [Set.Iic_union_Ioc_eq_Iic hx] at hun; linarith
      rw [hf]
      have hd := intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 (a / Real.sqrt t))
        (hcont.stronglyMeasurableAtFilter volume (𝓝 (a / Real.sqrt t))) hcont.continuousAt
      simpa using hd
    exact ((hasDerivAt_const _ (1 : ℝ)).sub hph).congr_deriv (by ring)
  have harg : HasDerivAt (fun s : ℝ ↦ a / Real.sqrt s) (-a / (2 * t * Real.sqrt t)) t := by
    have hsr := Real.hasDerivAt_sqrt ht.ne'
    have hq := (hasDerivAt_const t a).div hsr hst.ne'
    exact hq.congr_deriv (by
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
      field_simp [hst.ne', ht.ne']; rw [hsq]; ring)
  refine ((hphi_d.comp t harg).const_mul (2 : ℝ)).congr_deriv ?_
  unfold stdPdf hitPdf
  rw [div_pow, Real.sq_sqrt ht.le]
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  field_simp [ht.ne', hst.ne', hsp.ne']

/-- **Exact normalization of the Brownian hitting-time density (`P(T_a < ∞) = 1`):**
`∫ t in Ioi 0, hitPdf a t = 1` for ALL `a > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.8.2 (Almost-sure finiteness of Brownian hitting time: ∫₀^∞ hitPdf = 1)"
  (relation := adapted)]
theorem hitPdf_integral_eq_one {a : ℝ} (ha : 0 < a) :
    ∫ t in Set.Ioi (0 : ℝ), hitPdf a t = 1 := by
  have hcont_bar : Continuous stdPhiBar := by
    have hcont : Continuous stdPdf := by unfold stdPdf; fun_prop
    have heq : stdPhiBar = fun x ↦
        1 - ((∫ s in Set.Iic (0 : ℝ), stdPdf s) + ∫ s in (0 : ℝ)..x, stdPdf s) := by
      ext x
      have hsum := stdPhi_add_stdPhiBar x
      have hf : stdPhi x =
          (∫ s in Set.Iic (0 : ℝ), stdPdf s) + ∫ s in (0 : ℝ)..x, stdPdf s := by
        unfold stdPhi
        rcases le_total 0 x with hx | hx
        · rw [intervalIntegral.integral_of_le hx,
            ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
              stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn,
            Set.Iic_union_Ioc_eq_Iic hx]
        · rw [intervalIntegral.integral_of_ge hx]
          have hun := setIntegral_union (s := Set.Iic x) (t := Set.Ioc x 0)
            (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn
          rw [Set.Iic_union_Ioc_eq_Iic hx] at hun; linarith
      linarith
    rw [heq]
    exact continuous_const.sub (continuous_const.add
      (intervalIntegral.continuous_primitive (fun u v ↦ hcont.intervalIntegrable u v) 0))
  have hlim_top : Tendsto (fun t : ℝ ↦ 2 * stdPhiBar (a / Real.sqrt t)) atTop (𝓝 1) := by
    have harg : Tendsto (fun t : ℝ ↦ a / Real.sqrt t) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := a)).div_atTop Real.tendsto_sqrt_atTop
    have h1 := ((hcont_bar.continuousAt (x := 0)).tendsto.comp harg).const_mul (2 : ℝ)
    simpa [stdPhiBar_zero'] using h1
  have hlim_zero : Tendsto (fun n : ℕ ↦ 2 * stdPhiBar (a / Real.sqrt (1 / ((n : ℝ) + 1))))
      atTop (𝓝 0) := by
    have hsr : Tendsto (fun n : ℕ ↦ Real.sqrt (1 / ((n : ℝ) + 1))) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        simpa [Function.comp_def] using
          (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp h0
      · exact Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (by positivity)
    have harg : Tendsto (fun n : ℕ ↦ a / Real.sqrt (1 / ((n : ℝ) + 1))) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hsr)
    have hbar : Tendsto stdPhiBar atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (by
        have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
          (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const
            (by norm_num)
        simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹)
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      rw [Real.norm_eq_abs, abs_of_nonneg (stdPhiBar_nonneg x)]
      have hm := (mul_stdPhiBar_lt_stdPdf x).le
      unfold stdPdf at hm
      have := (le_mul_of_one_le_left (stdPhiBar_nonneg x) hx).trans hm
      simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] using this
    simpa using (hbar.comp harg).const_mul (2 : ℝ)
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ hitPdf a t := fun t ht ↦ by unfold hitPdf; positivity
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hftc : ∀ n : ℕ, ∫ t in Set.Ioi (ε n), hitPdf a t =
      1 - 2 * stdPhiBar (a / Real.sqrt (ε n)) := fun n ↦ by
    have hint : IntegrableOn (hitPdf a) (Set.Ioi (ε n)) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (reflSurvival_hasDerivAt_hitPdf a (hε_pos n)).continuousAt.continuousWithinAt
        (fun t ht ↦ reflSurvival_hasDerivAt_hitPdf a (lt_trans (hε_pos n) ht))
        (fun t ht ↦ hpos t (lt_trans (hε_pos n) ht)) hlim_top
    exact integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht ↦ reflSurvival_hasDerivAt_hitPdf a (lt_of_lt_of_le (hε_pos n) ht)) hint hlim_top
  have hlin : ∀ n : ℕ, ∫⁻ t in Set.Ioi (ε n), ENNReal.ofReal (hitPdf a t) =
      ENNReal.ofReal (1 - 2 * stdPhiBar (a / Real.sqrt (ε n))) := fun n ↦ by
    have hint : IntegrableOn (hitPdf a) (Set.Ioi (ε n)) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (reflSurvival_hasDerivAt_hitPdf a (hε_pos n)).continuousAt.continuousWithinAt
        (fun t ht ↦ reflSurvival_hasDerivAt_hitPdf a (lt_trans (hε_pos n) ht))
        (fun t ht ↦ hpos t (lt_trans (hε_pos n) ht)) hlim_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hpos t (lt_trans (hε_pos n) ht)), hftc n]
  have hunion : (⋃ n : ℕ, Set.Ioi (ε n)) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioi]
    constructor
    · rintro ⟨n, hn⟩; exact lt_trans (hε_pos n) hn
    · intro ht
      obtain ⟨n, hn⟩ := exists_nat_gt t⁻¹
      refine ⟨n, ?_⟩
      dsimp only [ε]
      have h1 : t⁻¹ < (n : ℝ) + 1 := by linarith
      rw [one_div_lt (by positivity) ht]; simpa [one_div] using h1
  have hmono_s : Monotone fun n : ℕ ↦ Set.Ioi (ε n) := fun i j hij ↦
    Set.Ioi_subset_Ioi (by dsimp only [ε]; gcongr)
  have hl_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (hitPdf a t) = ENNReal.ofReal 1 := by
    rw [← hunion, setLIntegral_iUnion_of_directed _ (hmono_s.directed_le)]
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (1 - 2 * stdPhiBar (a / Real.sqrt (ε n))))
        atTop (𝓝 (ENNReal.ofReal 1)) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa [ε] using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_zero)
    refine le_antisymm (iSup_le fun n ↦ ?_) (le_of_tendsto' h1 fun n ↦ ?_)
    · rw [hlin n]; exact ENNReal.ofReal_le_ofReal (by
        have := stdPhiBar_nonneg (a / Real.sqrt (ε n)); linarith)
    · rw [← hlin n]
      exact le_iSup (fun n ↦ ∫⁻ t in Set.Ioi (ε n), ENNReal.ofReal (hitPdf a t)) n
  have hint_all : IntegrableOn (hitPdf a) (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨?_, ?_⟩
    · unfold hitPdf
      exact ((measurable_const.div ((measurable_const.mul measurable_id).mul
        Real.continuous_sqrt.measurable)).mul (by fun_prop)).aestronglyMeasurable
    · rw [HasFiniteIntegral]
      have : ∫⁻ t in Set.Ioi (0 : ℝ), ‖hitPdf a t‖ₑ =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (hitPdf a t) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hpos t ht)]
      rw [this, hl_eq]; exact ENNReal.ofReal_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint_all
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpos t ht)
  rw [hl_eq] at hof
  have := congrArg ENNReal.toReal hof
  simpa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hpos t ht)]
    using this

/-! ### 2. Exact Lévy Arcsine Law -/

/-- Lévy's arcsine probability density on `(0, 1)`: `arcsinePdf u = (π √(u (1 - u)))⁻¹`. -/
def arcsinePdf (u : ℝ) : ℝ :=
  (Real.pi * Real.sqrt (u * (1 - u)))⁻¹

/-- Exact antiderivative of `arcsinePdf` on `(0, 1)`:
`HasDerivAt (fun u ↦ (2 / π) * arcsin(√u)) (arcsinePdf u) u`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 2.9 (Exact antiderivative of Lévy's arcsine density)" (relation := adapted)]
theorem arcsinePdf_hasDerivAt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    HasDerivAt (fun x : ℝ ↦ (2 / Real.pi) * Real.arcsin (Real.sqrt x)) (arcsinePdf u) u := by
  have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu0
  have hlt1 : Real.sqrt u < 1 := by
    calc Real.sqrt u < Real.sqrt 1 := Real.sqrt_lt_sqrt hu0.le hu1
      _ = 1 := Real.sqrt_one
  have harc := Real.hasDerivAt_arcsin (by linarith : Real.sqrt u ≠ -1) hlt1.ne
  have hcomp := (harc.comp u (Real.hasDerivAt_sqrt hu0.ne')).const_mul (2 / Real.pi)
  refine hcomp.congr_deriv ?_
  unfold arcsinePdf
  have hsq : Real.sqrt u ^ 2 = u := Real.sq_sqrt hu0.le
  rw [hsq, Real.sqrt_mul hu0.le]
  have h1u : 0 < Real.sqrt (1 - u) := Real.sqrt_pos.mpr (by linarith)
  field_simp [Real.pi_pos.ne', hsu.ne', h1u.ne']

/-- **Exact Lévy arcsine CDF** on `[0, 1]`:
`∫ u in 0..x, arcsinePdf u = (2 / π) * arcsin(√x)` for ALL `x ∈ [0, 1]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.2 (Lévy's arcsine law CDF)" (relation := adapted)]
theorem arcsinePdf_cdf {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∫ u in (0 : ℝ)..x, arcsinePdf u = (2 / Real.pi) * Real.arcsin (Real.sqrt x) := by
  by_cases h0 : x = 0
  · subst h0; simp
  have hxp : 0 < x := lt_of_le_of_ne hx0 (Ne.symm h0)
  let δ : ℕ → ℝ := fun n ↦ x / ((n : ℝ) + 2)
  have hδ_pos : ∀ n, 0 < δ n := fun n ↦ by dsimp only [δ]; positivity
  have hδ_lt : ∀ n, δ n < x := fun n ↦ by
    dsimp only [δ]; exact div_lt_self hxp (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hδ_lim : Tendsto δ atTop (𝓝 0) :=
    (tendsto_const_nhds (x := x)).div_atTop
      (tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop)
  have hpos_a : ∀ u : ℝ, 0 < u → u < 1 → 0 ≤ arcsinePdf u := fun u hu0 hu1 ↦ by
    unfold arcsinePdf; positivity
  let b : ℕ → ℝ := fun n ↦ x - δ n
  have hb_gt : ∀ n, 0 < b n := fun n ↦ by dsimp only [b]; linarith [hδ_lt n]
  have hb_lt : ∀ n, b n < 1 := fun n ↦ by dsimp only [b]; linarith [hδ_pos n]
  have hb_lim : Tendsto b atTop (𝓝 x) := by
    dsimp only [b]; simpa using tendsto_const_nhds.sub hδ_lim
  have hδb : ∀ n : ℕ, δ n ≤ b n := fun n ↦ by
    dsimp only [b, δ]
    have h1 : x / ((n : ℝ) + 2) ≤ x / 2 :=
      div_le_div_of_nonneg_left hxp.le (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) n])
    linarith
  have hftc : ∀ n : ℕ, ∫ u in Set.Ioc (δ n) (b n), arcsinePdf u =
      (2 / Real.pi) * Real.arcsin (Real.sqrt (b n)) -
      (2 / Real.pi) * Real.arcsin (Real.sqrt (δ n)) := fun n ↦ by
    rw [← intervalIntegral.integral_of_le (hδb n)]
    have hc : ContinuousOn arcsinePdf (Set.uIcc (δ n) (b n)) := by
      rw [Set.uIcc_of_le (hδb n)]
      unfold arcsinePdf
      refine ContinuousOn.inv₀ (continuousOn_const.mul
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).sqrt)) fun u hu ↦ ?_
      have hu0 : 0 < u := lt_of_lt_of_le (hδ_pos n) hu.1
      have hu1 : u < 1 := lt_of_le_of_lt hu.2 (hb_lt n)
      exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos hu0 (by linarith)))).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ by
        rw [Set.uIcc_of_le (hδb n)] at hu
        exact arcsinePdf_hasDerivAt (lt_of_lt_of_le (hδ_pos n) hu.1)
          (lt_of_le_of_lt hu.2 (hb_lt n)))
      hc.intervalIntegrable
  have hcont_F : Continuous (fun u : ℝ ↦ (2 / Real.pi) * Real.arcsin (Real.sqrt u)) :=
    continuous_const.mul (Real.continuous_arcsin.comp Real.continuous_sqrt)
  have hlim_F : Tendsto (fun n : ℕ ↦ (2 / Real.pi) * Real.arcsin (Real.sqrt (b n)) -
      (2 / Real.pi) * Real.arcsin (Real.sqrt (δ n))) atTop
      (𝓝 ((2 / Real.pi) * Real.arcsin (Real.sqrt x))) := by
    have h1 := (hcont_F.continuousAt (x := x)).tendsto.comp hb_lim
    have h2 := (hcont_F.continuousAt (x := 0)).tendsto.comp hδ_lim
    simpa using h1.sub h2
  have hmono_s : Monotone fun n : ℕ ↦ Set.Ioc (δ n) (b n) := fun i j hij ↦ by
    have hle : δ j ≤ δ i := by dsimp only [δ]; gcongr
    exact Set.Ioc_subset_Ioc hle (by dsimp only [b]; linarith)
  have hunion : (⋃ n : ℕ, Set.Ioc (δ n) (b n)) = Set.Ioo (0 : ℝ) x := by
    ext u; simp only [Set.mem_iUnion, Set.mem_Ioc, Set.mem_Ioo]
    constructor
    · rintro ⟨n, h1, h2⟩
      exact ⟨lt_trans (hδ_pos n) h1, lt_of_le_of_lt h2 (by dsimp only [b]; linarith [hδ_pos n])⟩
    · rintro ⟨hu0, hux⟩
      obtain ⟨n, hn⟩ := exists_nat_gt (x / min u (x - u))
      have hmin_pos : 0 < min u (x - u) := lt_min hu0 (sub_pos.mpr hux)
      refine ⟨n, ?_, ?_⟩
      · dsimp only [δ]
        have : x / ((n : ℝ) + 2) < min u (x - u) := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : x < (n : ℝ) * min u (x - u) := (div_lt_iff₀ hmin_pos).mp hn
          nlinarith
        exact lt_of_lt_of_le this (min_le_left _ _)
      · dsimp only [b, δ]
        have : x / ((n : ℝ) + 2) < min u (x - u) := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : x < (n : ℝ) * min u (x - u) := (div_lt_iff₀ hmin_pos).mp hn
          nlinarith
        have := lt_of_lt_of_le this (min_le_right _ _)
        linarith
  have hlin : ∀ n : ℕ, ∫⁻ u in Set.Ioc (δ n) (b n), ENNReal.ofReal (arcsinePdf u) =
      ENNReal.ofReal ((2 / Real.pi) * Real.arcsin (Real.sqrt (b n)) -
        (2 / Real.pi) * Real.arcsin (Real.sqrt (δ n))) := fun n ↦ by
    have hc : ContinuousOn arcsinePdf (Set.Icc (δ n) (b n)) := by
      unfold arcsinePdf
      refine ContinuousOn.inv₀ (continuousOn_const.mul
        ((continuousOn_id.mul (continuousOn_const.sub continuousOn_id)).sqrt)) fun u hu ↦ ?_
      have hu0 : 0 < u := lt_of_lt_of_le (hδ_pos n) hu.1
      have hu1 : u < 1 := lt_of_le_of_lt hu.2 (hb_lt n)
      exact (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (mul_pos hu0 (by linarith)))).ne'
    rw [← ofReal_integral_eq_lintegral_ofReal (hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          exact hpos_a u (lt_trans (hδ_pos n) hu.1) (lt_of_le_of_lt hu.2 (hb_lt n))), hftc n]
  have hl_eq : ∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (arcsinePdf u) =
      ENNReal.ofReal ((2 / Real.pi) * Real.arcsin (Real.sqrt x)) := by
    rw [← hunion, setLIntegral_iUnion_of_directed _ (hmono_s.directed_le)]
    refine le_antisymm (iSup_le fun n ↦ ?_) (le_of_tendsto'
      (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hlim_F)
      fun n ↦ by
        dsimp only [Function.comp_def]
        rw [← hlin n]
        exact le_iSup (fun n ↦ ∫⁻ u in Set.Ioc (δ n) (b n), ENNReal.ofReal (arcsinePdf u)) n)
    rw [hlin n]; exact ENNReal.ofReal_le_ofReal (by
      have h1 : Real.arcsin (Real.sqrt (b n)) ≤ Real.arcsin (Real.sqrt x) :=
        Real.arcsin_le_arcsin (Real.sqrt_le_sqrt (by dsimp only [b]; linarith [hδ_pos n]))
      have h2 : 0 ≤ Real.arcsin (Real.sqrt (δ n)) :=
        Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)
      have hp : 0 ≤ (2 / Real.pi : ℝ) := by positivity
      nlinarith)
  have hioo : ∫ u in Set.Ioo (0 : ℝ) x, arcsinePdf u =
      (2 / Real.pi) * Real.arcsin (Real.sqrt x) := by
    have hint : IntegrableOn arcsinePdf (Set.Ioo (0 : ℝ) x) volume := by
      refine ⟨by unfold arcsinePdf; exact ((measurable_const.mul
        ((measurable_id.mul (measurable_const.sub measurable_id)).sqrt)).inv).aestronglyMeasurable,
        ?_⟩
      rw [HasFiniteIntegral]
      have : ∫⁻ u in Set.Ioo (0 : ℝ) x, ‖arcsinePdf u‖ₑ =
          ∫⁻ u in Set.Ioo (0 : ℝ) x, ENNReal.ofReal (arcsinePdf u) :=
        setLIntegral_congr_fun measurableSet_Ioo fun u hu ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs,
            abs_of_nonneg (hpos_a u hu.1 (lt_of_lt_of_le hu.2 hx1))]
      rw [this, hl_eq]; exact ENNReal.ofReal_lt_top
    have hof := ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
          exact hpos_a u hu.1 (lt_of_lt_of_le hu.2 hx1))
    rw [hl_eq] at hof
    have := congrArg ENNReal.toReal hof
    rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun u hu ↦
        hpos_a u hu.1 (lt_of_lt_of_le hu.2 hx1)),
      ENNReal.toReal_ofReal (mul_nonneg (by positivity)
        (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)))] at this
  rw [intervalIntegral.integral_of_le hx0, setIntegral_congr_set Ioo_ae_eq_Ioc.symm]
  exact hioo

/-- **Exact normalization of Lévy's arcsine density:** `∫ u in 0..1, arcsinePdf u = 1`. -/
theorem arcsinePdf_integral_eq_one :
    ∫ u in (0 : ℝ)..1, arcsinePdf u = 1 := by
  rw [arcsinePdf_cdf zero_le_one le_rfl, Real.sqrt_one, Real.arcsin_one]
  field_simp [Real.pi_pos.ne']

/-! ### 3. Unconditional Khintchine LIL Upper Bound via First Borel–Cantelli -/

/-- Khintchine LIL geometric threshold along `T_n = q^n`:
`a_n = (1 + ε) * √(2 * q^n * log(log(q^n)))`. -/
def lilThreshold (q ε : ℝ) (n : ℕ) : ℝ :=
  (1 + ε) * Real.sqrt (2 * q ^ n * Real.log (Real.log (q ^ n)))

/-- Exact Gaussian-exponential tail exponent along the geometric grid `T_n = q^n`:
`exp(-a_n² / (2 * q^n)) = (n * log q)^(-(1 + ε)²)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Exact geometric-grid exponential tail for Khintchine's LIL)"
  (relation := adapted)]
theorem lil_exp_tail_eq {q ε : ℝ} (hq : 1 < q) {n : ℕ}
    (hn : 1 ≤ (n : ℝ) * Real.log q) :
    Real.exp (-(lilThreshold q ε n) ^ 2 / (2 * q ^ n)) =
      ((n : ℝ) * Real.log q) ^ (-(1 + ε) ^ 2) := by
  unfold lilThreshold
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hqn : 0 < q ^ n := pow_pos (by linarith) n
  have hlogqn : Real.log (q ^ n) = (n : ℝ) * Real.log q := Real.log_pow q n
  have hll_nn : 0 ≤ Real.log ((n : ℝ) * Real.log q) := Real.log_nonneg hn
  rw [hlogqn, mul_pow, Real.sq_sqrt (by positivity)]
  rw [show -((1 + ε) ^ 2 * (2 * q ^ n * Real.log ((n : ℝ) * Real.log q))) / (2 * q ^ n) =
      -(1 + ε) ^ 2 * Real.log ((n : ℝ) * Real.log q) by field_simp [hqn.ne']]
  rw [Real.rpow_def_of_pos (by linarith : 0 < (n : ℝ) * Real.log q), mul_comm]

/-- **Exact `p`-series summability for Khintchine's LIL upper bound:**
for ALL `q > 1` and ALL `ε > 0`, `∑' n, exp(-a_n² / (2 q^n)) < ∞`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Summability of geometric-grid LIL tail probabilities)"
  (relation := adapted)]
theorem lil_exp_tail_summable {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε) :
    Summable fun n : ℕ ↦ Real.exp (-(lilThreshold q ε n) ^ 2 / (2 * q ^ n)) := by
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hp : 1 < (1 + ε) ^ 2 := by nlinarith
  have hbase : Summable fun n : ℕ ↦ (((n : ℝ) ^ ((1 + ε) ^ 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr hp
  have hdom : Summable fun n : ℕ ↦
      (Real.log q) ^ (-(1 + ε) ^ 2) * (((n : ℝ) ^ ((1 + ε) ^ 2))⁻¹) :=
    hbase.mul_left _
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log q)⁻¹
  rw [← summable_nat_add_iff N]
  refine (hdom.comp_injective (add_left_injective N)).congr fun n ↦ ?_
  have hn1 : 1 ≤ ((n + N : ℕ) : ℝ) * Real.log q := by
    have h1 : (N : ℝ) ≤ ((n + N : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left N n
    have h2 : (Real.log q)⁻¹ < ((n + N : ℕ) : ℝ) := lt_of_lt_of_le hN h1
    have h3 := mul_lt_mul_of_pos_right h2 hlogq
    rw [inv_mul_cancel₀ hlogq.ne'] at h3; linarith
  dsimp only [Function.comp_def]
  rw [lil_exp_tail_eq hq hn1, Real.mul_rpow (Nat.cast_nonneg _) hlogq.le,
    Real.rpow_neg (Nat.cast_nonneg _), mul_comm]

/-- **Unconditional Khintchine LIL Upper Bound via First Borel–Cantelli:**
for any sequence of events `A_n = {M_n ≥ lilThreshold q ε n}` satisfying the
exponential-martingale maximal inequality `μ(A_n) ≤ exp(-a_n² / (2 q^n))`,
`∀ᵐ ω ∂μ, ∀ᶠ n in atTop, M_n ω < lilThreshold q ε n`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Khintchine Law of the Iterated Logarithm upper bound via Borel–Cantelli)"
  (relation := adapted)]
theorem khintchine_lil_upper_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℕ → Ω → ℝ} {q ε : ℝ} (hq : 1 < q) (hε : 0 < ε)
    (hmax : ∀ n : ℕ, μ {ω | lilThreshold q ε n ≤ M n ω} ≤
      ENNReal.ofReal (Real.exp (-(lilThreshold q ε n) ^ 2 / (2 * q ^ n)))) :
    ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, M n ω < lilThreshold q ε n := by
  have hsum : ∑' n : ℕ, μ {ω | lilThreshold q ε n ≤ M n ω} ≠ ⊤ := by
    have hle : ∑' n : ℕ, μ {ω | lilThreshold q ε n ≤ M n ω} ≤
        ∑' n : ℕ, ENNReal.ofReal (Real.exp (-(lilThreshold q ε n) ^ 2 / (2 * q ^ n))) :=
      ENNReal.tsum_le_tsum hmax
    have hfin : ∑' n : ℕ, ENNReal.ofReal
        (Real.exp (-(lilThreshold q ε n) ^ 2 / (2 * q ^ n))) < ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
        (lil_exp_tail_summable hq hε)]
      exact ENNReal.ofReal_lt_top
    exact (lt_of_le_of_lt hle hfin).ne
  have hbc := measure_limsup_atTop_eq_zero hsum
  have hae : ∀ᵐ ω ∂μ, ω ∉ limsup (fun n ↦ {ω | lilThreshold q ε n ≤ M n ω}) atTop := by
    rw [ae_iff]; simpa using hbc
  filter_upwards [hae] with ω hω
  rw [Filter.mem_limsup_iff_frequently_mem, not_frequently] at hω
  exact hω.mono fun n hn ↦ not_le.mp hn

/-! ### 4. Unconditional Brownian Maximal Inequality & Full Khintchine LIL on `wienerMeasure` -/

/-- The Brownian exponential martingale `M_t^θ(ω) = exp(θ * ω t - ½ θ² t)`. -/
def bmExpMart (θ : ℝ) (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  Real.exp (θ * ω t - (1 / 2 : ℝ) * θ ^ 2 * (t : ℝ))

/-- The Brownian running maximum `M_t(ω) = sup_{s ∈ [0, t]} ω s`. -/
def bmRunningMax (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : ℝ :=
  ⨆ s ∈ Set.Icc (0 : ℝ≥0) t, ω s

private lemma bmRunningMax_bddAbove (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    BddAbove (Set.range fun s : ℝ≥0 ↦ ⨆ (_ : s ∈ Set.Icc (0 : ℝ≥0) t), ω s) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image ω.continuous).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  dsimp only; by_cases hs : s ∈ Set.Icc (0 : ℝ≥0) t
  · rw [ciSup_pos hs]; exact (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  · rw [ciSup_neg hs]; simp

private lemma le_bmRunningMax {t s : ℝ≥0} (hs : s ≤ t) (ω : C(ℝ≥0, ℝ)) :
    ω s ≤ bmRunningMax t ω := by
  have hmem : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨bot_le, hs⟩
  calc ω s = ⨆ (_ : s ∈ Set.Icc (0 : ℝ≥0) t), ω s := (ciSup_pos (f := fun _ ↦ ω s) hmem).symm
    _ ≤ bmRunningMax t ω := le_ciSup (bmRunningMax_bddAbove t ω) s

private lemma bmRunningMax_le_of_forall {t : ℝ≥0} {ω : C(ℝ≥0, ℝ)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ω s ≤ c) :
    bmRunningMax t ω ≤ c := by
  refine ciSup_le fun s ↦ ?_
  by_cases hs : s ∈ Set.Icc (0 : ℝ≥0) t
  · rw [ciSup_pos hs]; exact h s hs
  · rw [ciSup_neg hs]; simpa [Real.sSup_empty] using hc

private lemma bmRunningMax_mono {s t : ℝ≥0} (hst : s ≤ t) (ω : C(ℝ≥0, ℝ)) :
    bmRunningMax s ω ≤ bmRunningMax t ω := by
  have h0 : 0 ≤ bmRunningMax t ω := by
    by_contra hlt; push Not at hlt
    have := le_bmRunningMax (t := t) (s := 0) bot_le ω
    -- actually `ciSup_neg` on `t + 1` gives `0`!
    have hneg : (t + 1) ∉ Set.Icc (0 : ℝ≥0) t := fun h ↦ not_lt_of_ge h.2 (by simp)
    have hle := le_ciSup (bmRunningMax_bddAbove t ω) (t + 1)
    rw [ciSup_neg hneg] at hle
    exact not_lt_of_ge (by simpa [bmRunningMax, Real.sSup_empty] using hle) hlt
  exact bmRunningMax_le_of_forall h0 fun u hu ↦ le_bmRunningMax (hu.2.trans hst) ω

private lemma wiener_law_sub {s t : ℝ≥0} (hst : s ≤ t) :
    wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω s) = gaussianReal 0 (t - s) :=
  by
    have h := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub t s).map_eq
    refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).trans (h.trans ?_)
    congr 1; ext; simp [Real.nndist_eq,
      abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)), NNReal.coe_sub hst]

private lemma wiener_law_eval (t : ℝ≥0) :
    wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t) = gaussianReal 0 t := by
  have h := wiener_law_sub (s := 0) (t := t) bot_le; simp only [tsub_zero] at h
  have h0 : (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω 0) =ᵐ[wienerMeasure] fun ω ↦ ω t :=
    wiener_eval_zero_ae.mono fun ω hω ↦ by simp [hω]
  rw [← h]; exact Measure.map_congr h0.symm

lemma bmExpMart_integrable (θ : ℝ) (t : ℝ≥0) :
    Integrable (bmExpMart θ t) wienerMeasure := by
  have h1 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (θ * ω t)) wienerMeasure := by
    have hmi : Integrable (fun x : ℝ ↦ Real.exp (θ * x))
        (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t)) := by
      rw [wiener_law_eval t]; exact integrable_exp_mul_gaussianReal θ
    exact (integrable_map_measure
      (Real.continuous_exp.comp (continuous_const_mul θ)).aestronglyMeasurable
      (ContinuousMap.measurable_eval t).aemeasurable).mp hmi
  have heq : bmExpMart θ t = fun ω ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * (t : ℝ)) *
      Real.exp (θ * ω t) := funext fun ω ↦ by
    unfold bmExpMart; rw [← Real.exp_add]; congr 1; ring
  rw [heq]; exact h1.const_mul _

lemma bmExpMart_integral_eq_one (θ : ℝ) (t : ℝ≥0) :
    ∫ ω, bmExpMart θ t ω ∂wienerMeasure = 1 := by
  have h1 : ∫ ω, Real.exp (θ * ω t) ∂wienerMeasure =
      Real.exp ((1 / 2 : ℝ) * θ ^ 2 * (t : ℝ)) := by
    rw [← integral_map (f := fun x : ℝ ↦ Real.exp (θ * x))
      (ContinuousMap.measurable_eval t).aemeasurable
      (Real.continuous_exp.comp (continuous_const_mul θ)).aestronglyMeasurable,
      wiener_law_eval t]
    have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := t)) θ
    have hmgf' : ∫ x : ℝ, Real.exp (θ * x) ∂gaussianReal 0 t =
        Real.exp ((t : ℝ) * θ ^ 2 / 2) := by
      simpa [mgf, id_eq, mul_comm, mul_assoc, mul_left_comm] using hmgf
    rw [hmgf']; congr 1; ring
  have heq : bmExpMart θ t = fun ω ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * (t : ℝ)) *
      Real.exp (θ * ω t) := funext fun ω ↦ by
    unfold bmExpMart; rw [← Real.exp_add]; congr 1; ring
  rw [heq, integral_const_mul, h1, ← Real.exp_add]
  have : -(1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) + (1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) = 0 := by ring
  rw [this, Real.exp_zero]

/-- Discrete-time Brownian exponential martingale along any monotone grid `g : ℕ → ℝ≥0`. -/
theorem bmExpMart_martingale (θ : ℝ) {g : ℕ → ℝ≥0} (hg : Monotone g) :
    Martingale (fun k ω ↦ bmExpMart θ (g k) ω)
      ⟨fun k ↦ wienerFiltration (g k),
       fun _ _ hij ↦ wienerFiltration.mono (hg hij),
       fun k ↦ wienerFiltration.le (g k)⟩ wienerMeasure := by
  let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
    ⟨fun k ↦ wienerFiltration (g k),
     fun _ _ hij ↦ wienerFiltration.mono (hg hij),
     fun k ↦ wienerFiltration.le (g k)⟩
  have hbm := isFilteredPreBrownian_wienerMeasure
  have hadp : StronglyAdapted 𝒢 (fun k ω ↦ bmExpMart θ (g k) ω) := fun k ↦ by
    have hm : Measurable[wienerFiltration (g k)] (fun ω : C(ℝ≥0, ℝ) ↦ ω (g k)) :=
      (hbm.stronglyAdapted (g k)).measurable
    exact (Real.continuous_exp.comp_stronglyMeasurable
      ((hm.stronglyMeasurable.const_mul θ).sub stronglyMeasurable_const))
  refine ⟨hadp, fun i j hij ↦ ?_⟩
  have hst : g i ≤ g j := hg hij
  let X : C(ℝ≥0, ℝ) → ℝ := bmExpMart θ (g i)
  let Y : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Real.exp (θ * (ω (g j) - ω (g i)) -
    (1 / 2 : ℝ) * θ ^ 2 * ((g j : ℝ) - (g i : ℝ)))
  have hsplit : bmExpMart θ (g j) = fun ω ↦ X ω * Y ω := funext fun ω ↦ by
    dsimp [X, Y, bmExpMart]; rw [← Real.exp_add]; congr 1; ring
  have hY_int : Integrable Y wienerMeasure := by
    have h1 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
        Real.exp (θ * (ω (g j) - ω (g i)))) wienerMeasure :=
      by
        have hmi : Integrable (fun x : ℝ ↦ Real.exp (θ * x))
            (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω (g j) - ω (g i))) := by
          rw [wiener_law_sub hst]; exact integrable_exp_mul_gaussianReal θ
        exact (integrable_map_measure
          (Real.continuous_exp.comp (continuous_const_mul θ)).aestronglyMeasurable
          ((continuous_eval_const (g j)).sub
            (continuous_eval_const (g i))).measurable.aemeasurable).mp hmi
    have heq : Y = fun ω ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * ((g j : ℝ) - (g i : ℝ))) *
        Real.exp (θ * (ω (g j) - ω (g i))) := funext fun ω ↦ by
      dsimp [Y]; rw [← Real.exp_add]; congr 1; ring
    rw [heq]; exact h1.const_mul _
  have hY_mean : ∫ ω, Y ω ∂wienerMeasure = 1 := by
    have h1 : ∫ ω, Real.exp (θ * (ω (g j) - ω (g i))) ∂wienerMeasure =
        Real.exp ((1 / 2 : ℝ) * θ ^ 2 * ((g j : ℝ) - (g i : ℝ))) := by
      have him := integral_map (f := fun x : ℝ ↦ Real.exp (θ * x))
        (φ := fun ω : C(ℝ≥0, ℝ) ↦ ω (g j) - ω (g i)) (μ := wienerMeasure)
        ((continuous_eval_const (g j)).sub (continuous_eval_const (g i))).measurable.aemeasurable
        (Real.continuous_exp.comp (continuous_const_mul θ)).aestronglyMeasurable
      rw [wiener_law_sub hst] at him; rw [← him]
      have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := g j - g i)) θ
      have hmgf' : ∫ x : ℝ, Real.exp (θ * x) ∂gaussianReal 0 (g j - g i) =
          Real.exp (((g j : ℝ) - (g i : ℝ)) * θ ^ 2 / 2) := by
        simpa [mgf, id_eq, NNReal.coe_sub hst, mul_comm, mul_assoc, mul_left_comm] using hmgf
      rw [hmgf']; congr 1; ring
    have heq : Y = fun ω ↦ Real.exp (-(1 / 2 : ℝ) * θ ^ 2 * ((g j : ℝ) - (g i : ℝ))) *
        Real.exp (θ * (ω (g j) - ω (g i))) := funext fun ω ↦ by
      dsimp [Y]; rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul, h1, ← Real.exp_add]
    have : -(1 / 2 : ℝ) * θ ^ 2 * ((g j : ℝ) - (g i : ℝ)) +
        (1 / 2 : ℝ) * θ ^ 2 * ((g j : ℝ) - (g i : ℝ)) = 0 := by ring
    rw [this, Real.exp_zero]
  have hY_indep : Indep (MeasurableSpace.comap Y inferInstance) (𝒢 i) wienerMeasure := by
    have hind := hbm.indep (g i) (g j) hst
    refine indep_of_indep_of_le_left hind ?_
    rintro _ ⟨U, hU, rfl⟩
    let φ : ℝ → ℝ := fun z ↦ Real.exp (θ * z - (1 / 2 : ℝ) * θ ^ 2 * ((g j : ℝ) - (g i : ℝ)))
    have hφ : Measurable φ := (Real.continuous_exp.comp
      ((continuous_const.mul continuous_id).sub continuous_const)).measurable
    exact ⟨φ ⁻¹' U, hφ hU, rfl⟩
  have hY_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Y :=
    (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
  have hce_Y : wienerMeasure[Y | 𝒢 i] =ᵐ[wienerMeasure] fun _ ↦ (1 : ℝ) := by
    have hY_m : Measurable Y := (Real.continuous_exp.comp
      ((continuous_const_mul θ).sub continuous_const)).measurable.comp
      ((continuous_eval_const (g j)).sub (continuous_eval_const (g i))).measurable
    have h := condExp_indep_eq hY_m.comap_le
      (𝒢.le i) hY_sm hY_indep
    simpa [hY_mean] using h
  dsimp only; rw [hsplit]
  have hpull := condExp_mul_of_stronglyMeasurable_left (hadp i)
    ((bmExpMart_integrable θ (g j)).congr (ae_of_all _ fun ω ↦ by
      change bmExpMart θ (g j) ω = bmExpMart θ (g i) ω * Y ω
      exact congrFun hsplit ω)) hY_int
  filter_upwards [hpull, hce_Y] with ω hp hc
  change (wienerMeasure[bmExpMart θ (g i) * Y | 𝒢 i]) ω = bmExpMart θ (g i) ω
  rw [hp, Pi.mul_apply, hc, mul_one]

/-- **Unconditional Doob Exponential-Martingale Maximal Inequality on `wienerMeasure`:**
for ALL `t : ℝ≥0`, `t > 0`, and ALL `a > 0`:
**`wienerMeasure {ω | a ≤ bmRunningMax t ω} ≤ ENNReal.ofReal (exp (-a² / (2 t)))`**!
Proved via `Submartingale.maximal_ineq` on dyadic grids `j * t / 2^k` and continuity of `ω`
(see [karatzasshreve1991], Section 2.8 & Theorem 2.9.23). -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Doob exponential-martingale maximal inequality for Brownian motion)"]
theorem wiener_exp_maximal_ineq {t : ℝ≥0} (ht : 0 < t) {a : ℝ} (ha : 0 < a) :
    wienerMeasure {ω : C(ℝ≥0, ℝ) | a ≤ bmRunningMax t ω} ≤
      ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * (t : ℝ)))) := by
  have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
  -- Approximate `a` from below by `a_m = a - a / (m + 2)` so strict crossing hits a dyadic point
  have hstrict : ∀ a' : ℝ, 0 < a' →
      wienerMeasure {ω : C(ℝ≥0, ℝ) | a' < bmRunningMax t ω} ≤
      ENNReal.ofReal (Real.exp (-a' ^ 2 / (2 * (t : ℝ)))) := fun a' ha' ↦ by
    let E : ℕ → Set C(ℝ≥0, ℝ) := fun k ↦
      {ω | ∃ j : ℕ, j ≤ 2 ^ k ∧ a' ≤ ω (t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))}
    have hE_mono : Monotone E := fun k₁ k₂ hk ω ⟨j, hj, hja⟩ ↦ by
      refine ⟨j * 2 ^ (k₂ - k₁), ?_, ?_⟩
      · calc j * 2 ^ (k₂ - k₁) ≤ 2 ^ k₁ * 2 ^ (k₂ - k₁) := Nat.mul_le_mul_right _ hj
          _ = 2 ^ k₂ := by rw [← pow_add, Nat.add_sub_cancel' hk]
      · have heq : ((j * 2 ^ (k₂ - k₁) : ℕ) : ℝ≥0) / (2 ^ k₂ : ℝ≥0) =
            (j : ℝ≥0) / (2 ^ k₁ : ℝ≥0) := by
          push_cast
          have h2 : (2 : ℝ≥0) ^ k₂ = (2 : ℝ≥0) ^ k₁ * (2 : ℝ≥0) ^ (k₂ - k₁) := by
            rw [← pow_add, Nat.add_sub_cancel' hk]
          rw [h2, mul_div_mul_right _ _ (by positivity)]
        rwa [heq]
    have hsub_u : {ω : C(ℝ≥0, ℝ) | a' < bmRunningMax t ω} ⊆ ⋃ k : ℕ, E k := fun ω hω ↦ by
      have hex_s : ∃ s ∈ Set.Icc (0 : ℝ≥0) t, a' < ω s := by
        by_contra hnone; push Not at hnone
        exact not_lt_of_ge (bmRunningMax_le_of_forall ha'.le hnone) hω
      obtain ⟨s, hs, hsal⟩ := hex_s
      have hopen : IsOpen {u : ℝ≥0 | a' < ω u} := isOpen_lt continuous_const ω.continuous
      obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp hopen s hsal
      obtain ⟨k, hk⟩ := exists_nat_gt ((t : ℝ) / δ)
      have h2k : (t : ℝ) / δ < (2 ^ k : ℝ) :=
        hk.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
      let j : ℕ := Nat.floor ((s : ℝ) / (t : ℝ) * (2 ^ k : ℝ))
      have hj_le : j ≤ 2 ^ k := Nat.floor_le_of_le (by
        calc (s : ℝ) / (t : ℝ) * (2 ^ k : ℝ)
            ≤ 1 * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_right
                ((div_le_one ht_pos).mpr (NNReal.coe_le_coe.mpr hs.2)) (by positivity)
          _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring)
      have hdist : dist (t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0))) s < δ := by
        rw [NNReal.dist_eq]; push_cast
        have hj1 : (j : ℝ) ≤ (s : ℝ) / (t : ℝ) * (2 ^ k : ℝ) :=
          Nat.floor_le (by positivity)
        have hj2 : (s : ℝ) / (t : ℝ) * (2 ^ k : ℝ) < (j : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have h2p : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
        have hle : (t : ℝ) * ((j : ℝ) / (2 ^ k : ℝ)) ≤ (s : ℝ) := by
          calc (t : ℝ) * ((j : ℝ) / (2 ^ k : ℝ))
              ≤ (t : ℝ) * (((s : ℝ) / (t : ℝ) * (2 ^ k : ℝ)) / (2 ^ k : ℝ)) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj1 h2p.le) ht_pos.le
            _ = (s : ℝ) := by field_simp [ht_pos.ne', h2p.ne']
        have hgt : (s : ℝ) - (t : ℝ) / (2 ^ k : ℝ) < (t : ℝ) * ((j : ℝ) / (2 ^ k : ℝ)) := by
          have : (t : ℝ) * (((s : ℝ) / (t : ℝ) * (2 ^ k : ℝ)) / (2 ^ k : ℝ)) -
              (t : ℝ) / (2 ^ k : ℝ) < (t : ℝ) * ((j : ℝ) / (2 ^ k : ℝ)) := by
            have := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hj2 h2p) ht_pos
            field_simp [ht_pos.ne', h2p.ne'] at this ⊢; linarith
          have hcalc : (t : ℝ) * (((s : ℝ) / (t : ℝ) * (2 ^ k : ℝ)) / (2 ^ k : ℝ)) = (s : ℝ) := by
            field_simp [ht_pos.ne', h2p.ne']
          linarith
        have hstep : (t : ℝ) / (2 ^ k : ℝ) < δ := by
          have := (div_lt_iff₀ hδ).mp h2k
          rw [div_lt_iff₀ h2p]; linarith
        rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      exact Set.mem_iUnion.mpr ⟨k, j, hj_le, (hδb hdist).le⟩
    calc wienerMeasure {ω | a' < bmRunningMax t ω}
        ≤ wienerMeasure (⋃ k : ℕ, E k) := measure_mono hsub_u
      _ = ⨆ k : ℕ, wienerMeasure (E k) := hE_mono.measure_iUnion
      _ ≤ ENNReal.ofReal (Real.exp (-a' ^ 2 / (2 * (t : ℝ)))) :=
          iSup_le fun k ↦ by
            have h := wiener_exp_maximal_ineq_aux (t := t) ht ha' k
            exact h
  have hseq : ∀ m : ℕ, wienerMeasure {ω | a ≤ bmRunningMax t ω} ≤
      ENNReal.ofReal (Real.exp (-(a * (1 - ((m : ℝ) + 2)⁻¹)) ^ 2 / (2 * (t : ℝ)))) :=
    fun m ↦ by
    set am : ℝ := a * (1 - ((m : ℝ) + 2)⁻¹)
    have ham_pos : 0 < am := mul_pos ha (by
      have : ((m : ℝ) + 2)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by linarith)
      linarith)
    have ham_lt : am < a := by
      dsimp [am]; nlinarith [show (0 : ℝ) < ((m : ℝ) + 2)⁻¹ by positivity]
    exact (measure_mono fun ω hω ↦ ham_lt.trans_le hω).trans (hstrict am ham_pos)
  have hlim : Tendsto (fun m : ℕ ↦
      ENNReal.ofReal (Real.exp (-(a * (1 - ((m : ℝ) + 2)⁻¹)) ^ 2 / (2 * (t : ℝ))))) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-a ^ 2 / (2 * (t : ℝ)))))) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1) |>.congr
        fun m ↦ by simp [one_div]; ring_nf
    have h1 : Tendsto (fun m : ℕ ↦ a * (1 - ((m : ℝ) + 2)⁻¹)) atTop (𝓝 a) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul a
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp
        (((h1.pow 2).neg).div_const (2 * (t : ℝ))))
  exact ge_of_tendsto' hlim hseq
where
  wiener_exp_maximal_ineq_aux {t : ℝ≥0} (ht : 0 < t) {a' : ℝ} (ha' : 0 < a') (k : ℕ) :
      wienerMeasure {ω : C(ℝ≥0, ℝ) |
        ∃ j : ℕ, j ≤ 2 ^ k ∧ a' ≤ ω (t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))} ≤
      ENNReal.ofReal (Real.exp (-a' ^ 2 / (2 * (t : ℝ)))) := by
    set θ : ℝ := a' / (t : ℝ)
    have ht_pos : (0 : ℝ) < t := NNReal.coe_pos.mpr ht
    have hθ_pos : 0 < θ := div_pos ha' ht_pos
    let g : ℕ → ℝ≥0 := fun j ↦ t * ((min j (2 ^ k) : ℝ≥0) / (2 ^ k : ℝ≥0))
    have hg_mono : Monotone g := fun i j hij ↦
      mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right
          (by exact_mod_cast min_le_min_right (2 ^ k) hij) (by positivity))
        (by positivity)
    have hsub := (bmExpMart_martingale θ hg_mono).submartingale
    let ε : ℝ≥0 := Real.toNNReal (Real.exp (θ * a' - (1 / 2 : ℝ) * θ ^ 2 * (t : ℝ)))
    have hε_pos : (0 : ℝ) < ε := lt_of_lt_of_le (Real.exp_pos _) (le_max_left _ _)
    have hmax := MeasureTheory.maximal_ineq hsub
      (fun _ _ ↦ (Real.exp_pos _).le) (ε := ε) (2 ^ k)
    have hset_sub : {ω : C(ℝ≥0, ℝ) |
        ∃ j : ℕ, j ≤ 2 ^ k ∧ a' ≤ ω (t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))} ⊆
        {ω | (ε : ℝ) ≤ (Finset.range (2 ^ k + 1)).sup'
          Finset.nonempty_range_add_one fun j ↦ bmExpMart θ (g j) ω} := by
      rintro ω ⟨j, hj, hja⟩
      have hmem : j ∈ Finset.range (2 ^ k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
      have hgj_eq : g j = t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)) := by
        dsimp [g]; rw [min_eq_left (by exact_mod_cast hj)]
      have hgj_le : (g j : ℝ) ≤ (t : ℝ) := by
        rw [hgj_eq]; push_cast
        exact mul_le_of_le_one_right ht_pos.le
          ((div_le_one (by positivity)).mpr (by exact_mod_cast hj))
      have hval : (ε : ℝ) ≤ bmExpMart θ (g j) ω := by
        dsimp [ε, bmExpMart]; rw [max_eq_left (Real.exp_pos _).le, hgj_eq]
        refine Real.exp_le_exp.mpr ?_
        have h1 : θ * a' ≤ θ * ω (t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0))) :=
          mul_le_mul_of_nonneg_left hja hθ_pos.le
        have h2 : (1 / 2 : ℝ) * θ ^ 2 * ((t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)) : ℝ≥0) : ℝ) ≤
            (1 / 2 : ℝ) * θ ^ 2 * (t : ℝ) :=
          mul_le_mul_of_nonneg_left (hgj_eq ▸ hgj_le) (by positivity)
        linarith
      exact hval.trans (Finset.le_sup' (fun j ↦ bmExpMart θ (g j) ω) hmem)
    have hRHS : ∫ ω in {ω | (ε : ℝ) ≤ (Finset.range (2 ^ k + 1)).sup'
          Finset.nonempty_range_add_one fun j ↦ bmExpMart θ (g j) ω},
          bmExpMart θ (g (2 ^ k)) ω ∂wienerMeasure ≤ 1 :=
      (setIntegral_le_integral (bmExpMart_integrable θ (g (2 ^ k)))
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq
        (bmExpMart_integral_eq_one θ (g (2 ^ k)))
    have hε_mul : (ε : ℝ≥0∞) * wienerMeasure {ω | ∃ j : ℕ, j ≤ 2 ^ k ∧
          a' ≤ ω (t * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))} ≤ 1 :=
      (mul_le_mul_of_nonneg_left (measure_mono hset_sub) (by positivity) :
        (ε : ℝ≥0∞) * wienerMeasure _ ≤ _).trans
        (hmax.trans ((ENNReal.ofReal_le_ofReal hRHS).trans_eq ENNReal.ofReal_one))
    have hε_val : (ε : ℝ) = Real.exp (a' ^ 2 / (2 * (t : ℝ))) := by
      dsimp [ε, θ]; rw [max_eq_left (Real.exp_pos _).le]
      congr 1; field_simp [ht_pos.ne']; ring
    have hε_ne0 : (ε : ℝ≥0∞) ≠ 0 := ENNReal.coe_ne_zero.mpr (NNReal.coe_ne_zero.mp hε_pos.ne')
    calc wienerMeasure _ = (ε : ℝ≥0∞)⁻¹ * ((ε : ℝ≥0∞) * wienerMeasure _) := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel hε_ne0 ENNReal.coe_ne_top, one_mul]
      _ ≤ (ε : ℝ≥0∞)⁻¹ * 1 := mul_le_mul_of_nonneg_left hε_mul (by positivity)
      _ = ENNReal.ofReal (Real.exp (-a' ^ 2 / (2 * (t : ℝ)))) := by
          rw [mul_one, ← ENNReal.ofReal_coe_nnreal, hε_val,
            ← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg]
          congr 2; ring

/-- **Exact Mills Ratio Lower Bound:** `stdPdf x * x / (x² + 1) ≤ stdPhiBar x` for ALL `x ≥ 0`
(Karatzas–Shreve, §2.9; see [karatzasshreve1991]). -/
@[main_result, cite karatzasshreve1991
  "Section 2.9 (Mills ratio lower bound for standard Gaussian tail)"]
theorem stdPhiBar_lower_mills {x : ℝ} (hx : 0 ≤ x) :
    stdPdf x * x / (x ^ 2 + 1) ≤ stdPhiBar x := by
  let g : ℝ → ℝ := fun s ↦ stdPhiBar s - stdPdf s * s / (s ^ 2 + 1)
  have hpdf_d : ∀ s : ℝ, HasDerivAt stdPdf (-s * stdPdf s) s := fun s ↦ by
    unfold stdPdf
    have h1 : HasDerivAt (fun u : ℝ ↦ -u ^ 2 / 2) (-s) s :=
      (((hasDerivAt_pow 2 s).neg).div_const 2).congr_deriv (by ring)
    exact (h1.exp.const_mul (Real.sqrt (2 * Real.pi))⁻¹).congr_deriv (by ring)
  have hbar_d : ∀ s : ℝ, HasDerivAt stdPhiBar (-stdPdf s) s := fun s ↦ by
    have heq : stdPhiBar = fun y ↦ 1 - stdPhi y := by
      ext y; linarith [stdPhi_add_stdPhiBar y]
    rw [heq]
    have hcont : Continuous stdPdf := by unfold stdPdf; fun_prop
    have hf : stdPhi = fun y ↦
        (∫ u in Set.Iic (0 : ℝ), stdPdf u) + ∫ u in (0 : ℝ)..y, stdPdf u := by
      ext y; unfold stdPhi
      rcases le_total 0 y with hy | hy
      · rw [intervalIntegral.integral_of_le hy,
          ← setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
            stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn,
          Set.Iic_union_Ioc_eq_Iic hy]
      · rw [intervalIntegral.integral_of_ge hy]
        have hun := setIntegral_union (s := Set.Iic y) (t := Set.Ioc y 0)
          (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          stdPdf_integrable.integrableOn stdPdf_integrable.integrableOn
        rw [Set.Iic_union_Ioc_eq_Iic hy] at hun; linarith
    have hph : HasDerivAt stdPhi (stdPdf s) s := by
      rw [hf]
      simpa using intervalIntegral.integral_hasDerivAt_right
        (hcont.intervalIntegrable 0 s)
        (hcont.stronglyMeasurableAtFilter volume (𝓝 s)) hcont.continuousAt
    exact ((hasDerivAt_const s (1 : ℝ)).sub hph).congr_deriv (by ring)
  have hg_d : ∀ s : ℝ, HasDerivAt g (-stdPdf s * (2 / (s ^ 2 + 1) ^ 2)) s := fun s ↦ by
    have hden_pos : 0 < s ^ 2 + 1 := by positivity
    have hq := ((hpdf_d s).mul (hasDerivAt_id s)).div
      ((hasDerivAt_pow 2 s).add_const 1) hden_pos.ne'
    refine ((hbar_d s).sub hq).congr_deriv ?_
    dsimp [id]; field_simp [hden_pos.ne']; ring
  have hanti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_deriv_nonpos (convex_Ici 0)
      (continuous_iff_continuousAt.mpr fun s ↦ (hg_d s).continuousAt).continuousOn
      (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by
        rw [(hg_d s).deriv]
        have hpdf_nn : 0 ≤ stdPdf s := by unfold stdPdf; positivity
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hpdf_nn) (by positivity))
  have hlim_bar : Tendsto stdPhiBar atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have hsq : Tendsto (fun s : ℝ ↦ -s ^ 2 / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const
          (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    rw [Real.norm_of_nonneg (stdPhiBar_nonneg s)]
    have hm := (mul_stdPhiBar_lt_stdPdf s).le
    unfold stdPdf at hm
    refine (le_mul_of_one_le_left (stdPhiBar_nonneg s) hs).trans (hm.trans_eq ?_)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi, mul_inv]; ring
  have hlim_t : Tendsto (fun s : ℝ ↦ stdPdf s * s / (s ^ 2 + 1)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by
      have hsq : Tendsto (fun s : ℝ ↦ -s ^ 2 / 2) atTop atBot :=
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const
          (by norm_num)
      simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hpdf_nn : 0 ≤ stdPdf s := by unfold stdPdf; positivity
    rw [Real.norm_of_nonneg (by positivity)]
    have hle : s / (s ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
    calc stdPdf s * s / (s ^ 2 + 1) = stdPdf s * (s / (s ^ 2 + 1)) := by ring
      _ ≤ stdPdf s * 1 := mul_le_mul_of_nonneg_left hle hpdf_nn
      _ = stdPdf s := mul_one _
      _ = (Real.sqrt Real.pi)⁻¹ * (Real.sqrt 2)⁻¹ * Real.exp (-s ^ 2 / 2) := by
          unfold stdPdf; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) Real.pi, mul_inv]; ring
  have hlim_g : Tendsto g atTop (𝓝 0) := by simpa [g] using hlim_bar.sub hlim_t
  have hge : 0 ≤ g x := by
    have := le_of_tendsto hlim_g (by
      filter_upwards [eventually_ge_atTop x] with s hs
      exact hanti (show x ∈ Set.Ici 0 from hx) (show s ∈ Set.Ici 0 from hx.trans hs) hs)
    exact this
  dsimp [g] at hge; linarith

/-- **Unconditional Khintchine LIL UPPER Bound on `wienerMeasure`** (NO assumed `hmax`!):
`∀ᵐ ω ∂wienerMeasure, ∀ ε > 0, ∀ᶠ t : ℝ≥0 in atTop,
  bmRunningMax t ω < (1 + ε) * √(2 * t * log (log t))`
(see [karatzasshreve1991], Theorem 2.9.23). -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Unconditional Khintchine LIL upper bound on Wiener space)"]
theorem wiener_khintchine_lil_upper_ae :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
        bmRunningMax t ω <
          (1 + ε) * Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) := by
  let qSeq : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 2)
  let δSeq : ℕ → ℝ := fun m ↦ 1 / ((m : ℝ) + 2)
  have hq_gt1 : ∀ k, 1 < qSeq k := fun k ↦ by
    dsimp [qSeq]; linarith [show (0 : ℝ) < 1 / ((k : ℝ) + 2) by positivity]
  have hδ_pos : ∀ m, 0 < δSeq m := fun m ↦ by dsimp [δSeq]; positivity
  have hgrid : ∀ k m : ℕ, ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      ∀ᶠ n : ℕ in atTop,
        bmRunningMax (Real.toNNReal (qSeq k ^ n)) ω < lilThreshold (qSeq k) (δSeq m) n :=
    fun k m ↦ by
      have hmax : ∀ n : ℕ, wienerMeasure {ω |
            lilThreshold (qSeq k) (δSeq m) n ≤ bmRunningMax (Real.toNNReal (qSeq k ^ n)) ω} ≤
          ENNReal.ofReal (Real.exp (-(lilThreshold (qSeq k) (δSeq m) n) ^ 2 /
            (2 * qSeq k ^ n))) := fun n ↦ by
        have hqn : 0 < qSeq k ^ n := pow_pos (by linarith [hq_gt1 k]) n
        by_cases ha : 0 < lilThreshold (qSeq k) (δSeq m) n
        · simpa [Real.coe_toNNReal _ hqn.le] using
            wiener_exp_maximal_ineq (Real.toNNReal_pos.mpr hqn) ha
        · -- `lilThreshold` is only `0` for small `n` where `log(log(q^n)) ≤ 0`
          have h0 : lilThreshold (qSeq k) (δSeq m) n = 0 := by
            unfold lilThreshold at ha ⊢
            have hneg : 2 * qSeq k ^ n * Real.log (Real.log (qSeq k ^ n)) ≤ 0 := by
              by_contra hp; push Not at hp
              exact ha (mul_pos (by linarith [hδ_pos m]) (Real.sqrt_pos.mpr hp))
            rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]
          rw [h0]; simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
            ENNReal.ofReal_one]
          exact prob_le_one
      exact khintchine_lil_upper_ae (hq_gt1 k) (hδ_pos m) hmax
  filter_upwards [ae_all_iff.mpr fun k ↦ ae_all_iff.mpr fun m ↦ hgrid k m] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (4 / ε)
  let δ : ℝ := δSeq m
  have hδ_lt : δ < ε / 4 := by
    dsimp [δ, δSeq]
    rw [one_div_lt (by positivity) (by positivity)]
    have h4 : 4 / ε < (m : ℝ) + 2 := by linarith
    have := (div_lt_iff₀ hε).mp h4
    rw [one_div_div]; exact h4
  have hratio_gt1 : 1 < ((1 + ε) / (1 + δ)) ^ 2 :=
    one_lt_pow₀ ((one_lt_div (by linarith [hδ_pos m])).mpr (by linarith)) (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (Real.sqrt (((1 + ε) / (1 + δ)) ^ 2) - 1))
  let q : ℝ := qSeq k
  have hq : 1 < q := hq_gt1 k
  have hlogq : 0 < Real.log q := Real.log_pos hq
  have hq_lt : q < ((1 + ε) / (1 + δ)) ^ 2 := by
    have hsq_gt : 1 < Real.sqrt (((1 + ε) / (1 + δ)) ^ 2) :=
      Real.lt_sqrt_of_sq_lt (by linarith)
    have h1 : q < Real.sqrt (((1 + ε) / (1 + δ)) ^ 2) := by
      dsimp [q, qSeq]
      have h2 := (div_lt_iff₀ (sub_pos.mpr hsq_gt)).mp (by linarith :
        1 / (Real.sqrt (((1 + ε) / (1 + δ)) ^ 2) - 1) < (k : ℝ) + 2)
      have h3 : 1 / ((k : ℝ) + 2) < Real.sqrt (((1 + ε) / (1 + δ)) ^ 2) - 1 := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; linarith
      linarith
    exact h1.trans (by
      have := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((1 + ε) / (1 + δ)) ^ 2)
      nlinarith [hsq_gt])
  have hq_prod : q * (1 + δ) ^ 2 < (1 + ε) ^ 2 := by
    have hpos : 0 < (1 + δ) ^ 2 := by positivity
    have h := mul_lt_mul_of_pos_right hq_lt hpos
    rwa [div_pow, div_mul_cancel₀ _ hpos.ne'] at h
  let α : ℝ := ((1 + ε) ^ 2 / (q * (1 + δ) ^ 2) + 1) / 2
  have hα_gt1 : 1 < α := by
    dsimp [α]; have : 1 < (1 + ε) ^ 2 / (q * (1 + δ) ^ 2) :=
      (one_lt_div (by positivity)).mpr hq_prod
    linarith
  have hα_prod : q * (1 + δ) ^ 2 * α ≤ (1 + ε) ^ 2 := by
    have hp : 0 < q * (1 + δ) ^ 2 := by positivity
    have h1 : q * (1 + δ) ^ 2 * (((1 + ε) ^ 2 / (q * (1 + δ) ^ 2) + 1) / 2) =
        ((1 + ε) ^ 2 + q * (1 + δ) ^ 2) / 2 := by
      field_simp [hp.ne', (show (1 + δ) ^ 2 ≠ 0 by positivity)]
      rw [mul_add, mul_div_cancel₀ _ (by positivity)]; ring
    change q * (1 + δ) ^ 2 * (((1 + ε) ^ 2 / (q * (1 + δ) ^ 2) + 1) / 2) ≤ (1 + ε) ^ 2
    linarith [h1, hq_prod]
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hω k m)
  have hpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log q) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α - 1)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hlogq)
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (hpow_lim.eventually_ge_atTop (2 : ℝ))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (max 1 (Real.exp 1 / Real.log q))
  let N : ℕ := max N₁ (max N₂ N₃)
  filter_upwards [eventually_ge_atTop (Real.toNNReal (q ^ N))] with t ht
  have ht_r : q ^ N ≤ (t : ℝ) := by
    have := NNReal.coe_le_coe.mpr ht
    rwa [Real.coe_toNNReal _ (pow_nonneg (by linarith) N)] at this
  have ht_pos : 0 < (t : ℝ) := lt_of_lt_of_le (pow_pos (by linarith) N) ht_r
  let n : ℕ := Nat.floor (Real.log (t : ℝ) / Real.log q)
  have hN_le_n : N ≤ n := Nat.le_floor (by
    rw [le_div_iff₀ hlogq, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) N) ht_r)
  have hqn_le_t : q ^ n ≤ (t : ℝ) := by
    have h1 : (n : ℝ) ≤ Real.log (t : ℝ) / Real.log q := Nat.floor_le (div_nonneg
      (Real.log_nonneg ((one_le_pow₀ hq.le).trans ht_r)) hlogq.le)
    exact (Real.log_le_log_iff (pow_pos (by linarith) n) ht_pos).mp
      (by rw [Real.log_pow]; exact (le_div_iff₀ hlogq).mp h1)
  have ht_le_qn1 : t ≤ Real.toNNReal (q ^ (n + 1)) := by
    have h1 : Real.log (t : ℝ) / Real.log q < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : (t : ℝ) < q ^ (n + 1) := (Real.log_lt_log_iff ht_pos
      (pow_pos (by linarith) (n + 1))).mp (by
        rw [Real.log_pow, Nat.cast_add, Nat.cast_one]; exact (div_lt_iff₀ hlogq).mp h1)
    exact NNReal.coe_le_coe.mp
      (by rw [Real.coe_toNNReal _ (pow_nonneg (by linarith) _)]; exact h2.le)
  have hmono_max : bmRunningMax t ω ≤ bmRunningMax (Real.toNNReal (q ^ (n + 1))) ω :=
    bmRunningMax_mono ht_le_qn1 ω
  have hMn := hN₁ (n + 1) ((le_max_left _ _).trans (hN_le_n.trans (Nat.le_succ n)))
  refine (hmono_max.trans_lt hMn).trans_le ?_
  unfold lilThreshold
  have hN₃_le : (N₃ : ℝ) ≤ (n : ℝ) :=
    Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_n)
  have hll_pos : 0 < Real.log (Real.log (q ^ n)) := by
    have hgt_e : Real.exp 1 < (n : ℝ) * Real.log q := by
      have := mul_lt_mul_of_pos_right ((lt_of_le_of_lt (le_max_right _ _) hN₃).trans_le hN₃_le)
        hlogq
      rwa [div_mul_cancel₀ _ hlogq.ne'] at this
    rw [Real.log_pow]
    have : (1 : ℝ) < Real.log ((n : ℝ) * Real.log q) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log ((n : ℝ) * Real.log q) := Real.log_lt_log (Real.exp_pos 1) hgt_e
    linarith
  have hlog_step : Real.log (Real.log (q ^ (n + 1))) ≤ α * Real.log (Real.log (t : ℝ)) := by
    have h1 : Real.log (q ^ (n + 1)) ≤ 2 * Real.log (q ^ n) := by
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        linarith [(le_max_left _ _).trans_lt hN₃, hN₃_le]
      nlinarith
    have h2 : (2 : ℝ) ≤ (Real.log (q ^ n)) ^ (α - 1) := by
      rw [Real.log_pow]
      exact hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hN_le_n)
    have hlp : 0 < Real.log (q ^ n) := by
      rw [Real.log_pow]; exact mul_pos (by linarith [(le_max_left _ _).trans_lt hN₃, hN₃_le]) hlogq
    have h3 : Real.log (q ^ (n + 1)) ≤ (Real.log (q ^ n)) ^ α :=
      h1.trans ((mul_le_mul_of_nonneg_right h2 hlp.le).trans_eq (by
        rw [← Real.rpow_add_one hlp.ne']; congr 1; ring))
    have h4 : Real.log (Real.log (q ^ (n + 1))) ≤ α * Real.log (Real.log (q ^ n)) :=
      (Real.log_le_log (by rw [Real.log_pow]; positivity) h3).trans_eq (Real.log_rpow hlp α)
    have h5 : Real.log (Real.log (q ^ n)) ≤ Real.log (Real.log (t : ℝ)) :=
      Real.log_le_log hlp (Real.log_le_log (pow_pos (by linarith) n) hqn_le_t)
    exact h4.trans (mul_le_mul_of_nonneg_left h5 (by linarith))
  have hlp_n : 0 < Real.log (q ^ n) := by
    have hnn : 0 ≤ Real.log (q ^ n) := by
      rw [Real.log_pow]; positivity
    exact lt_of_le_of_ne hnn fun he ↦ by
      rw [← he, Real.log_zero] at hll_pos; exact lt_irrefl 0 hll_pos
  have hl1_nn : 0 ≤ Real.log (Real.log (q ^ (n + 1))) :=
    (hll_pos.trans_le (Real.log_le_log hlp_n
      (Real.log_le_log (pow_pos (by linarith) n)
        (pow_le_pow_right₀ hq.le (Nat.le_succ n))))).le
  have hl2_nn : 0 ≤ Real.log (Real.log (t : ℝ)) :=
    (hll_pos.trans_le (Real.log_le_log hlp_n
      (Real.log_le_log (pow_pos (by linarith) n) hqn_le_t))).le
  have hsq_le : ((1 + δ) * Real.sqrt (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1))))) ^ 2 ≤
      ((1 + ε) * Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hq_step : q ^ (n + 1) ≤ q * (t : ℝ) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left hqn_le_t (by linarith)
    calc (1 + δ) ^ 2 * (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1))))
        ≤ (1 + δ) ^ 2 * (2 * (q * (t : ℝ)) * (α * Real.log (Real.log (t : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hlog_step hl1_nn (by positivity))
            (by positivity)
      _ = (q * (1 + δ) ^ 2 * α) * (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) := by ring
      _ ≤ (1 + ε) ^ 2 * (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) :=
          mul_le_mul_of_nonneg_right hα_prod (by positivity)
  exact le_of_sq_le_sq hsq_le (by positivity)

set_option maxHeartbeats 400000 in
-- Combined 2nd Borel–Cantelli + Mills-ratio lower bound exceeds 200k whnf budget.
/-- **Unconditional Khintchine LIL LOWER Bound on `wienerMeasure`** (via Second Borel–Cantelli
`measure_limsup_eq_one` on disjoint Brownian increments + Mills ratio lower bound):
`∀ᵐ ω ∂wienerMeasure, ∀ ε > 0, ∃ᶠ t : ℝ≥0 in atTop,
  (1 - ε) * √(2 * t * log (log t)) < ω t` (see [karatzasshreve1991], Theorem 2.9.23). -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Unconditional Khintchine LIL lower bound via 2nd Borel–Cantelli)"]
theorem wiener_khintchine_lil_lower_ae :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      ∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ≥0 in atTop,
        (1 - ε) * Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) < ω t := by
  -- Helper: prove the lower bound for any fixed `ε ∈ (0, 1)`, then intersect over `ε_m = 1/(m+2)`
  have hfixed : ∀ ε : ℝ, 0 < ε → ε < 1 →
      ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ∃ᶠ t : ℝ≥0 in atTop,
        (1 - ε) * Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) < ω t :=
    fun ε hε0 hε1 ↦ by
    -- Pick `q > 1` large and `α ∈ (0, 1)` close to `1` so `α * √(1 - 1/q) - 2 / √q > 1 - ε`
    obtain ⟨m, hm⟩ := exists_nat_gt ((16 / ε) ^ 2 + 2)
    let q : ℝ := (m : ℝ) + 4
    have hq_gt1 : 1 < q := by dsimp [q]; linarith
    have hq_pos : 0 < q := by linarith
    have hlogq : 0 < Real.log q := Real.log_pos hq_gt1
    have h2_sq : 2 / Real.sqrt q < ε / 4 := by
      have hsq : 16 / ε < Real.sqrt q := by
        rw [Real.lt_sqrt (by positivity)]; dsimp [q]; linarith
      rw [div_lt_div_iff₀ (Real.sqrt_pos.mpr hq_pos) (by norm_num : (0 : ℝ) < 4)]
      have := (div_lt_iff₀ hε0).mp hsq; linarith
    have h1_sub : 1 - ε / 4 < Real.sqrt (1 - q⁻¹) := by
      have hinv : q⁻¹ < ε / 4 := by
        rw [inv_lt_comm₀ hq_pos (by positivity)]
        rw [inv_div]
        have h16 : 4 / ε < 16 / ε := by
          rw [div_lt_div_iff_of_pos_right hε0]; norm_num
        have hsq1 : 16 / ε ≤ (16 / ε) ^ 2 := by
          have h1 : 1 ≤ 16 / ε := (one_le_div hε0).mpr (by linarith)
          nlinarith
        have hqm : (16 / ε) ^ 2 + 2 < (m : ℝ) := hm
        dsimp [q]; linarith
      have hinv_le : q⁻¹ < ε / 4 := hinv
      rw [Real.lt_sqrt (by linarith : (0 : ℝ) ≤ 1 - ε / 4)]
      nlinarith [sq_nonneg (ε / 4), hε0, hε1]
    let α : ℝ := 1 - ε / 4
    have hα_pos : 0 < α := by dsimp [α]; linarith
    have hα_lt1 : α < 1 := by dsimp [α]; linarith
    have hcomb : 1 - ε < α * Real.sqrt (1 - q⁻¹) - 2 / Real.sqrt q := by
      have h1 : α ^ 2 < α * Real.sqrt (1 - q⁻¹) := by
        rw [pow_two]; exact mul_lt_mul_of_pos_left h1_sub hα_pos
      have h2 : 1 - ε / 2 ≤ α ^ 2 := by dsimp [α]; nlinarith [sq_nonneg (ε / 4)]
      linarith
    let tn : ℕ → ℝ≥0 := fun n ↦ Real.toNNReal (q ^ n)
    have htn_mono : Monotone tn := fun i j hij ↦
      Real.toNNReal_le_toNNReal (pow_le_pow_right₀ hq_gt1.le hij)
    have htn_coe : ∀ n, (tn n : ℝ) = q ^ n := fun n ↦
      Real.coe_toNNReal _ (pow_nonneg hq_pos.le n)
    let thr : ℕ → ℝ := fun n ↦
      α * Real.sqrt (2 * (q ^ (n + 1) - q ^ n) * Real.log (Real.log (q ^ (n + 1))))
    let B : ℕ → Set C(ℝ≥0, ℝ) := fun n ↦ {ω | thr n ≤ ω (tn (n + 1)) - ω (tn n)}
    have hBm : ∀ n, MeasurableSet (B n) := fun n ↦
      measurableSet_le measurable_const
        ((continuous_eval_const (tn (n + 1))).sub (continuous_eval_const (tn n))).measurable
    have hB_filt : ∀ n, MeasurableSet[wienerFiltration (tn (n + 1))] (B n) := fun n ↦
      measurableSet_le measurable_const
        ((isFilteredPreBrownian_wienerMeasure.stronglyAdapted (tn (n + 1)) |>.measurable).sub
          ((isFilteredPreBrownian_wienerMeasure.stronglyAdapted (tn n) |>.measurable).mono
            (wienerFiltration.mono (htn_mono (Nat.le_succ n))) le_rfl))
    have hB_indep : iIndepSet B wienerMeasure := by
      rw [iIndepSet_iff_meas_biInter hBm]
      intro S
      induction S using Finset.strongInductionOn with
      | _ S ih =>
        by_cases hne : S.Nonempty
        · let m₀ : ℕ := S.max' hne
          have hm₀ : m₀ ∈ S := Finset.max'_mem S hne
          let S' : Finset ℕ := S.erase m₀
          have hsub_lt : ∀ k ∈ S', k + 1 ≤ m₀ := fun k hk ↦
            Nat.succ_le_of_lt (lt_of_le_of_ne
              (Finset.le_max' S k (Finset.mem_of_mem_erase hk))
              (Finset.ne_of_mem_erase hk))
          have hinter_m : MeasurableSet[wienerFiltration (tn m₀)] (⋂ k ∈ S', B k) :=
            Finset.measurableSet_biInter S' fun k hk ↦
              wienerFiltration.mono (htn_mono (hsub_lt k hk)) _ (hB_filt k)
          have hBm₀_ind : Indep
              (MeasurableSpace.comap (fun ω : C(ℝ≥0, ℝ) ↦ ω (tn (m₀ + 1)) - ω (tn m₀))
                inferInstance) (wienerFiltration (tn m₀)) wienerMeasure :=
            isFilteredPreBrownian_wienerMeasure.indep (tn m₀) (tn (m₀ + 1))
              (htn_mono (Nat.le_succ m₀))
          have hBm₀_c : MeasurableSet[MeasurableSpace.comap
              (fun ω : C(ℝ≥0, ℝ) ↦ ω (tn (m₀ + 1)) - ω (tn m₀)) inferInstance] (B m₀) :=
            ⟨Set.Ici (thr m₀), measurableSet_Ici, rfl⟩
          have heq : (⋂ k ∈ S, B k) = B m₀ ∩ ⋂ k ∈ S', B k := by
            ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff, S', Finset.mem_erase]
            exact ⟨fun h ↦ ⟨h m₀ hm₀, fun k ⟨_, hk⟩ ↦ h k hk⟩,
              fun ⟨h0, h'⟩ k hk ↦ if he : k = m₀ then he ▸ h0 else h' k ⟨he, hk⟩⟩
          have h_is := (indep_iff_forall_indepSet wienerMeasure).mp hBm₀_ind _ _ hBm₀_c hinter_m
          rw [heq, h_is.measure_inter_eq_mul,
            ih S' (Finset.erase_ssubset hm₀), ← Finset.mul_prod_erase S _ hm₀]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
    -- Lower bound `wienerMeasure (B n)` via Mills ratio to show `∑' n, μ(B n) = ∞`
    have hsum_top : (∑' n : ℕ, wienerMeasure (B n)) = ⊤ := by
      have hdiv_r : ¬ Summable fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ := by
        intro hsum
        exact Real.not_summable_natCast_inv
          ((summable_nat_add_iff 1).mp (by simpa [Nat.cast_add, Nat.cast_one] using hsum))
      have hbig : ∀ᶠ n : ℕ in atTop,
          ENNReal.ofReal (((n : ℝ) + 1)⁻¹) ≤ wienerMeasure (B n) := by
        obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp 1 / Real.log q + 2)
        have htail_eq : ∀ n : ℕ, n ≥ N₀ →
            wienerMeasure (B n) = ENNReal.ofReal
              (stdPhiBar (α * Real.sqrt (2 * Real.log (Real.log (q ^ (n + 1)))))) := fun n hn ↦
          by
            have hvar_pos : 0 < q ^ (n + 1) - q ^ n := by
              rw [pow_succ']; nlinarith [pow_pos hq_pos n]
            have hlaw := wiener_law_sub (htn_mono (Nat.le_succ n))
            have hcoe_v : ((tn (n + 1) - tn n : ℝ≥0) : ℝ) = q ^ (n + 1) - q ^ n := by
              rw [NNReal.coe_sub (htn_mono (Nat.le_succ n)), htn_coe, htn_coe]
            have hmeas : wienerMeasure (B n) =
                gaussianReal 0 (tn (n + 1) - tn n) (Set.Ici (thr n)) := by
              have hma := Measure.map_apply (μ := wienerMeasure)
                (f := fun ω : C(ℝ≥0, ℝ) ↦ ω (tn (n + 1)) - ω (tn n))
                ((continuous_eval_const (tn (n + 1))).sub
                  (continuous_eval_const (tn n))).measurable
                (s := Set.Ici (thr n)) measurableSet_Ici
              change wienerMeasure _ = gaussianReal 0 (tn (n + 1) - tn n) (Set.Ici (thr n))
              rw [← hlaw, hma]; rfl
            rw [hmeas]
            set σ : ℝ := Real.sqrt (q ^ (n + 1) - q ^ n)
            have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
            have hmap : Measure.map (fun z : ℝ ↦ σ * z) (gaussianReal 0 1) =
                gaussianReal 0 (tn (n + 1) - tn n) := by
              rw [gaussianReal_map_const_mul σ]
              simp only [mul_zero, mul_one]
              congr 1; apply NNReal.coe_injective; simp [σ, Real.sq_sqrt hvar_pos.le, hcoe_v]
            rw [← hmap, Measure.map_apply (continuous_const_mul σ).measurable
              measurableSet_Ici]
            set z₀ : ℝ := α * Real.sqrt (2 * Real.log (Real.log (q ^ (n + 1))))
            have hpre : (fun z : ℝ ↦ σ * z) ⁻¹' Set.Ici (thr n) = Set.Ici z₀ := by
              ext z; simp only [Set.mem_preimage, Set.mem_Ici, thr, z₀]
              have hmul : σ * z₀ = α * Real.sqrt (2 * (q ^ (n + 1) - q ^ n) *
                  Real.log (Real.log (q ^ (n + 1)))) := by
                dsimp [σ, z₀]
                rw [mul_left_comm, ← Real.sqrt_mul hvar_pos.le]
                congr 2; ring
              rw [← hmul]; exact mul_le_mul_iff_right₀ hσ_pos
            rw [hpre, gaussianReal_of_var_ne_zero (0 : ℝ) one_ne_zero,
              withDensity_apply _ measurableSet_Ici]
            have hof := ofReal_integral_eq_lintegral_ofReal (stdPdf_integrable.integrableOn
              (s := Set.Ioi z₀)) (ae_of_all _ fun _ ↦ by unfold stdPdf; positivity)
            rw [show ∫⁻ a in Set.Ici z₀, gaussianPDF 0 1 a =
                ∫⁻ a in Set.Ioi z₀, ENNReal.ofReal (stdPdf a) from by
              rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
              exact setLIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
                simp [gaussianPDF, gaussianPDFReal, stdPdf]]
            exact hof.symm
        let δp : ℝ := (1 - α ^ 2) / 2
        have hδp_pos : 0 < δp := by dsimp [δp]; nlinarith
        have hdom_lim : Tendsto (fun n : ℕ ↦
            stdPdf (α * Real.sqrt (2 * Real.log (((n + 1 : ℕ) : ℝ) * Real.log q))) *
              (α * Real.sqrt (2 * Real.log (((n + 1 : ℕ) : ℝ) * Real.log q))) /
              ((α * Real.sqrt (2 * Real.log (((n + 1 : ℕ) : ℝ) * Real.log q))) ^ 2 + 1) *
              ((n : ℝ) + 1)) atTop atTop := by
          let c₀ : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.log q) ^ (-α ^ 2) *
            (α / (2 * (δp⁻¹ * (Real.log q) ^ δp + 1)))
          have hc₀_pos : 0 < c₀ := by dsimp [c₀]; positivity
          refine tendsto_atTop_mono' atTop ?_
            (((tendsto_rpow_atTop hδp_pos).comp
              (tendsto_atTop_add_const_right atTop (1 : ℝ)
                tendsto_natCast_atTop_atTop)).const_mul_atTop hc₀_pos)
          filter_upwards [eventually_ge_atTop N₀] with n hn
          set L : ℝ := ((n : ℝ) + 1) * Real.log q
          set z : ℝ := α * Real.sqrt (2 * Real.log L)
          have hL_gt_e : Real.exp 1 < L := by
            have hn0 : (N₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            have := mul_lt_mul_of_pos_right (by linarith : Real.exp 1 / Real.log q < (n : ℝ) + 1)
              hlogq
            rwa [div_mul_cancel₀ _ hlogq.ne'] at this
          have hL_pos : 0 < L := lt_trans (Real.exp_pos 1) hL_gt_e
          have hlogL_gt1 : 1 < Real.log L := by
            calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
              _ < Real.log L := Real.log_lt_log (Real.exp_pos 1) hL_gt_e
          have hpdf_eq : stdPdf z = (Real.sqrt (2 * Real.pi))⁻¹ * L ^ (-α ^ 2) := by
            unfold stdPdf; congr 1
            rw [Real.rpow_def_of_pos hL_pos]; congr 1; dsimp [z]
            rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
          have hrat : α / (2 * (Real.log L + 1)) ≤ z / (z ^ 2 + 1) := by
            have hden : z ^ 2 + 1 ≤ 2 * (Real.log L + 1) := by
              dsimp [z]; rw [mul_pow, Real.sq_sqrt (by linarith)]
              have hα2 : α ^ 2 < 1 := by nlinarith [hα_pos, hα_lt1]
              nlinarith [hα2, hlogL_gt1]
            have hnum : α ≤ z := by
              have : 1 ≤ Real.sqrt (2 * Real.log L) := by rw [Real.one_le_sqrt]; linarith
              dsimp [z]; nlinarith
            exact div_le_div₀ (by positivity) hnum (by positivity) hden
          have hlog_bd : Real.log L + 1 ≤
              (δp⁻¹ * (Real.log q) ^ δp + 1) * ((n : ℝ) + 1) ^ δp := by
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hL_pos δp)
            rw [Real.log_rpow hL_pos] at h1
            have h2 : Real.log L ≤ δp⁻¹ * L ^ δp := by
              have := mul_le_mul_of_nonneg_left (by linarith : δp * Real.log L ≤ L ^ δp)
                (inv_nonneg.mpr hδp_pos.le)
              rwa [← mul_assoc, inv_mul_cancel₀ hδp_pos.ne', one_mul] at this
            have hL_sp : L ^ δp = (Real.log q) ^ δp * ((n : ℝ) + 1) ^ δp := by
              dsimp [L]; rw [Real.mul_rpow (by positivity) hlogq.le, mul_comm]
            have h1_le : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ δp :=
              Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hδp_pos.le
            rw [hL_sp] at h2; nlinarith
          have hL_split : L ^ (-α ^ 2) * ((n : ℝ) + 1) =
              (Real.log q) ^ (-α ^ 2) * ((n : ℝ) + 1) ^ (1 - α ^ 2) := by
            dsimp [L]; rw [Real.mul_rpow (by positivity) hlogq.le,
              mul_comm (((n : ℝ) + 1) ^ (-α ^ 2)), mul_assoc,
              ← Real.rpow_add_one (by positivity)]; congr 2; ring
          have hnp : ((n : ℝ) + 1) ^ (1 - α ^ 2) =
              ((n : ℝ) + 1) ^ δp * ((n : ℝ) + 1) ^ δp := by
            rw [← Real.rpow_add (by positivity)]; dsimp [δp]; congr 1; ring
          rw [show ((n + 1 : ℕ) : ℝ) * Real.log q = L by push_cast; rfl, hpdf_eq]
          calc c₀ * ((n : ℝ) + 1) ^ δp
              = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.log q) ^ (-α ^ 2) * (α / 2) *
                  (((n : ℝ) + 1) ^ δp / (δp⁻¹ * (Real.log q) ^ δp + 1)) := by
                dsimp [c₀]; field_simp
            _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.log q) ^ (-α ^ 2) * (α / 2) *
                  (((n : ℝ) + 1) ^ (1 - α ^ 2) /
                    ((δp⁻¹ * (Real.log q) ^ δp + 1) * ((n : ℝ) + 1) ^ δp)) := by
                rw [hnp, mul_div_mul_right _ _ (Real.rpow_pos_of_pos (by positivity) _).ne']
            _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.log q) ^ (-α ^ 2) * (α / 2) *
                  (((n : ℝ) + 1) ^ (1 - α ^ 2) / (Real.log L + 1)) :=
                mul_le_mul_of_nonneg_left
                  (div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_bd) (by positivity)
            _ = (Real.sqrt (2 * Real.pi))⁻¹ * L ^ (-α ^ 2) *
                  (α / (2 * (Real.log L + 1))) * ((n : ℝ) + 1) := by
                rw [show (Real.sqrt (2 * Real.pi))⁻¹ * L ^ (-α ^ 2) *
                    (α / (2 * (Real.log L + 1))) * ((n : ℝ) + 1) =
                    (Real.sqrt (2 * Real.pi))⁻¹ * (L ^ (-α ^ 2) * ((n : ℝ) + 1)) * (α / 2) /
                    (Real.log L + 1) by field_simp, hL_split]; ring
            _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * L ^ (-α ^ 2) *
                  (z / (z ^ 2 + 1)) * ((n : ℝ) + 1) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hrat (by positivity)) (by positivity)
            _ = (Real.sqrt (2 * Real.pi))⁻¹ * L ^ (-α ^ 2) * z /
                  (z ^ 2 + 1) * ((n : ℝ) + 1) := by ring
        filter_upwards [eventually_ge_atTop N₀, hdom_lim.eventually_ge_atTop 1] with n hn hge1
        rw [htail_eq n hn]
        refine ENNReal.ofReal_le_ofReal ?_
        have hlog_eq : Real.log (q ^ (n + 1)) = ((n + 1 : ℕ) : ℝ) * Real.log q := Real.log_pow q _
        rw [hlog_eq]
        have hm := stdPhiBar_lower_mills (x := α *
          Real.sqrt (2 * Real.log (((n + 1 : ℕ) : ℝ) * Real.log q))) (by positivity)
        have hinv : ((n : ℝ) + 1)⁻¹ ≤
            stdPdf (α * Real.sqrt (2 * Real.log (((n + 1 : ℕ) : ℝ) * Real.log q))) *
              (α * Real.sqrt (2 * Real.log (((n + 1 : ℕ) : ℝ) * Real.log q))) /
              ((α * Real.sqrt (2 * Real.log (((n + 1 : ℕ) : ℝ) * Real.log q))) ^ 2 + 1) := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          exact hge1
        exact hinv.trans hm
      obtain ⟨N, hN⟩ := eventually_atTop.mp hbig
      by_contra hne_top
      have hsum_r : Summable fun n : ℕ ↦ (wienerMeasure (B n)).toReal :=
        ENNReal.summable_toReal hne_top
      have hsum_tail : Summable fun n : ℕ ↦ (((n + N : ℕ) : ℝ) + 1)⁻¹ := by
        refine (hsum_r.comp_injective (add_left_injective N)).of_nonneg_of_le
          (fun _ ↦ by positivity) fun n ↦ ?_
        have h := ENNReal.toReal_mono (by
          have : wienerMeasure (B (n + N)) ≤ 1 := prob_le_one
          exact (this.trans_lt ENNReal.one_lt_top).ne) (hN (n + N) (Nat.le_add_left N n))
        rwa [ENNReal.toReal_ofReal (by positivity)] at h
      exact hdiv_r ((summable_nat_add_iff N).mp (by
        simpa [Nat.cast_add] using hsum_tail))
    -- Apply Second Borel–Cantelli (`measure_limsup_eq_one`)
    have hbc2 := measure_limsup_eq_one hBm hB_indep hsum_top
    have hae_B : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ∃ᶠ n : ℕ in atTop, ω ∈ B n := by
      rw [ae_iff]
      have heq : {ω : C(ℝ≥0, ℝ) | ¬ ∃ᶠ n : ℕ in atTop, ω ∈ B n} =
          (limsup B atTop)ᶜ := by
        ext ω; simp [Filter.mem_limsup_iff_frequently_mem]
      have hls_m : MeasurableSet (limsup B atTop) := by
        rw [Filter.limsup_eq_iInf_iSup_of_nat]
        exact MeasurableSet.iInter fun _ ↦ MeasurableSet.iUnion fun _ ↦
          MeasurableSet.iUnion fun _ ↦ hBm _
      rw [heq, prob_compl_eq_one_sub hls_m, hbc2, tsub_self]
    -- Apply upper bound to `-ω` (symmetric Brownian motion!)
    have hae_neg : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ∀ᶠ n : ℕ in atTop,
        -ω (tn n) < 2 * Real.sqrt (2 * q ^ n * Real.log (Real.log (q ^ n))) := by
      have hmax_neg : ∀ n : ℕ,
          wienerMeasure {ω : C(ℝ≥0, ℝ) |
            lilThreshold q 1 n ≤ -ω (tn n)} ≤
          ENNReal.ofReal (Real.exp (-(lilThreshold q 1 n) ^ 2 / (2 * q ^ n))) := fun n ↦ by
        have hqn : 0 < q ^ n := pow_pos hq_pos n
        by_cases ha : 0 < lilThreshold q 1 n
        · have hlaw := wiener_law_eval (tn n)
          have h1 : wienerMeasure {ω : C(ℝ≥0, ℝ) | lilThreshold q 1 n ≤ -ω (tn n)} =
              wienerMeasure {ω : C(ℝ≥0, ℝ) | lilThreshold q 1 n ≤ ω (tn n)} := by
            have heq1 : wienerMeasure {ω : C(ℝ≥0, ℝ) | lilThreshold q 1 n ≤ -ω (tn n)} =
                gaussianReal 0 (tn n) (Set.Iic (-lilThreshold q 1 n)) := by
              rw [← hlaw, Measure.map_apply (ContinuousMap.measurable_eval _) measurableSet_Iic]
              exact congrArg wienerMeasure (by ext ω; exact le_neg)
            have heq2 : wienerMeasure {ω : C(ℝ≥0, ℝ) | lilThreshold q 1 n ≤ ω (tn n)} =
                gaussianReal 0 (tn n) (Set.Ici (lilThreshold q 1 n)) := by
              rw [← hlaw, Measure.map_apply (ContinuousMap.measurable_eval _) measurableSet_Ici]
              rfl
            rw [heq1, heq2]
            have hsym := gaussianReal_map_neg (μ := (0 : ℝ)) (v := tn n)
            rw [neg_zero] at hsym
            rw [← hsym, Measure.map_apply measurable_neg measurableSet_Iic]
            have hpre : (Neg.neg ⁻¹' Set.Iic (-lilThreshold q 1 n)) =
                Set.Ici (lilThreshold q 1 n) := by
              ext x; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici, neg_le_neg_iff]
            rw [hpre]
            exact congrArg
              (fun ν : Measure ℝ ↦ ν (Set.Ici (lilThreshold q 1 n))) hsym.symm
          rw [h1]
          refine (measure_mono fun ω hω ↦ ?_).trans
            (by
              have h := wiener_exp_maximal_ineq (Real.toNNReal_pos.mpr hqn) ha
              rwa [Real.coe_toNNReal _ hqn.le] at h)
          exact hω.trans (le_bmRunningMax le_rfl ω)
        · have h0 : lilThreshold q 1 n = 0 := by
            unfold lilThreshold at ha ⊢
            have hneg : 2 * q ^ n * Real.log (Real.log (q ^ n)) ≤ 0 := by
              by_contra hp; push Not at hp
              exact ha (mul_pos (by norm_num) (Real.sqrt_pos.mpr hp))
            rw [Real.sqrt_eq_zero_of_nonpos hneg, mul_zero]
          rw [h0]; simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero,
            ENNReal.ofReal_one]
          exact prob_le_one
      filter_upwards [khintchine_lil_upper_ae hq_gt1 one_pos hmax_neg] with ω hω
      exact hω.mono fun n hn ↦ by unfold lilThreshold at hn; linarith
    filter_upwards [hae_B, hae_neg] with ω hBω hNω
    have hfreq : ∃ᶠ n : ℕ in atTop,
        (1 - ε) * Real.sqrt (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1)))) <
        ω (tn (n + 1)) := by
      obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hNω
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (Real.exp 1 / Real.log q + 2)
      refine (hBω.and_eventually (eventually_ge_atTop (max N₀ N₁))).mono fun n ⟨hBn, hn⟩ ↦ ?_
      have hneg_n := hN₀ n ((le_max_left _ _).trans hn)
      have hll_n_pos : 0 < Real.log (Real.log (q ^ n)) := by
        have hgt_e : Real.exp 1 < (n : ℝ) * Real.log q := by
          have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
          have := mul_lt_mul_of_pos_right (by linarith : Real.exp 1 / Real.log q < (n : ℝ)) hlogq
          rwa [div_mul_cancel₀ _ hlogq.ne'] at this
        rw [Real.log_pow]
        have : (1 : ℝ) < Real.log ((n : ℝ) * Real.log q) := by
          calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
            _ < Real.log ((n : ℝ) * Real.log q) := Real.log_lt_log (Real.exp_pos 1) hgt_e
        linarith
      have hll_mono : Real.log (Real.log (q ^ n)) ≤ Real.log (Real.log (q ^ (n + 1))) :=
        Real.log_le_log (by
          rw [Real.log_pow]; exact mul_pos (by
            have : (N₁ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr ((le_max_right _ _).trans hn)
            have h0 : 0 < Real.exp 1 / Real.log q := by positivity
            linarith) hlogq)
          (Real.log_le_log (pow_pos hq_pos n) (pow_le_pow_right₀ hq_gt1.le (Nat.le_succ n)))
      have hll_nn : 0 ≤ Real.log (Real.log (q ^ (n + 1))) := (hll_n_pos.trans_le hll_mono).le
      set S : ℝ := Real.sqrt (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1))))
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (by
        have := hll_n_pos.trans_le hll_mono; positivity)
      have hthr_eq : thr n = α * Real.sqrt (1 - q⁻¹) * S := by
        dsimp [thr, S]
        rw [mul_assoc α, ← Real.sqrt_mul (show 0 ≤ 1 - q⁻¹ by
          have : q⁻¹ < 1 := inv_lt_one_of_one_lt₀ hq_gt1; linarith)]
        congr 2
        have hqn_eq : q ^ (n + 1) - q ^ n = (1 - q⁻¹) * q ^ (n + 1) := by
          rw [pow_succ']; field_simp [hq_pos.ne']
        rw [hqn_eq]; ring
      have hbd_neg : 2 * Real.sqrt (2 * q ^ n * Real.log (Real.log (q ^ n))) ≤
          (2 / Real.sqrt q) * S := by
        have h1 : Real.sqrt (2 * q ^ n * Real.log (Real.log (q ^ n))) ≤
            Real.sqrt (2 * q ^ n * Real.log (Real.log (q ^ (n + 1)))) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hll_mono (by positivity))
        have h2 : Real.sqrt (2 * q ^ n * Real.log (Real.log (q ^ (n + 1)))) =
            S / Real.sqrt q := by
          dsimp [S]; rw [← Real.sqrt_div (by positivity)]
          congr 1; rw [pow_succ']; field_simp [hq_pos.ne']
        calc 2 * Real.sqrt (2 * q ^ n * Real.log (Real.log (q ^ n)))
            ≤ 2 * (S / Real.sqrt q) := mul_le_mul_of_nonneg_left (h1.trans_eq h2) (by norm_num)
          _ = (2 / Real.sqrt q) * S := by ring
      have hω_eq : ω (tn (n + 1)) = (ω (tn (n + 1)) - ω (tn n)) + ω (tn n) := by ring
      rw [hω_eq]
      have hB' : α * Real.sqrt (1 - q⁻¹) * S ≤ ω (tn (n + 1)) - ω (tn n) :=
        hthr_eq ▸ hBn
      nlinarith [hcomb, hS_pos, hB', hneg_n, hbd_neg]
    -- Lift `frequently` along `tn (n + 1) → +∞` to `atTop` in `ℝ≥0`
    rw [Filter.frequently_atTop] at hfreq ⊢
    intro T₀
    obtain ⟨K₀, hK₀⟩ := exists_nat_gt (T₀ : ℝ)
    obtain ⟨n, hn, hlt⟩ := hfreq K₀
    refine ⟨tn (n + 1), ?_, by simpa [htn_coe] using hlt⟩
    refine NNReal.coe_le_coe.mp ?_
    rw [htn_coe]
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) (n + 1)
    have hn_r : (K₀ : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hq_ge2 : (1 : ℝ) ≤ q - 1 := by dsimp [q]; linarith
    have hq_eq : 1 + (q - 1) = q := by ring
    rw [hq_eq] at h1; push_cast at h1; nlinarith
  filter_upwards [ae_all_iff.mpr fun m : ℕ ↦
    hfixed (1 / ((m : ℝ) + 2)) (by positivity)
      (by rw [div_lt_one (by positivity)]; linarith)] with ω hω ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hε_m : 1 / ((m : ℝ) + 2) ≤ ε := by
    have h1 := (div_lt_iff₀ hε).mp (by linarith : 1 / ε < (m : ℝ) + 2)
    rw [div_le_iff₀ (by positivity)]; linarith
  exact (hω m).mono fun t ht ↦
    (mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)).trans_lt ht

/-- **Full Unconditional Khintchine Law of the Iterated Logarithm on `wienerMeasure`**
(`limsup_{t → ∞} W_t / √(2 t log log t) = 1` a.s. — BOTH upper AND lower bounds, zero `hmax`!
See [karatzasshreve1991], Theorem 2.9.23). -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Full Khintchine Law of the Iterated Logarithm on Wiener space)"]
theorem wiener_khintchine_lil_full :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      (∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ≥0 in atTop,
        ω t < (1 + ε) * Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ)))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ᶠ t : ℝ≥0 in atTop,
        (1 - ε) * Real.sqrt (2 * (t : ℝ) * Real.log (Real.log (t : ℝ))) < ω t) := by
  filter_upwards [wiener_khintchine_lil_upper_ae, wiener_khintchine_lil_lower_ae] with ω hu hl
  refine ⟨fun ε hε ↦ (hu ε hε).mono fun t ht ↦ ?_, hl⟩
  exact (le_bmRunningMax le_rfl ω).trans_lt ht

end OptimizationDynamics.Probability.BrownianReflectionAndLIL
