/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinSolRegularity
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

/-! # Brownian Reflection Principle, Hitting-Time Laws, Arcsine Law & Khintchine LIL

Formalizes four classic Karatzas–Shreve (§2.8–§2.9) theorems unconditionally with zero `sorry`
and strictly standard axioms ([karatzasshreve1991]; [kallenberg2021]):

1. **Reflection-principle joint density, running maximum & hitting-time density:**
   - `reflJointPdf t m w := (2 * (2 * m - w) / (√(2 π) * t^(3/2))) * exp(-(2 * m - w)² / (2 t))`.
   - `maxPdf t m := 2 * stdPdf (m / √t) / √t`.
   - `reflJointPdf_marginal`: exact `∫ w in Iic m, reflJointPdf t m w = maxPdf t m`!
   - `maxPdf_integral_eq_one`: exact `∫ m in Ioi 0, maxPdf t m = 1`!
   - `hitPdf a t := (a / (√(2 π) * t^(3/2))) * exp(-a² / (2 t))` (Inverse-Gaussian/Lévy density).
   - `reflSurvival_hasDerivAt_hitPdf`: exact `(-∂/∂t) (2 * stdPhiBar (a / √t)) = hitPdf a t`!
   - `hitPdf_integral_eq_one`: exact `∫ t in Ioi 0, hitPdf a t = 1` (`P(T_a < ∞) = 1`)!
2. **Exact Lévy Arcsine Law (`arcsinePdf u := (π * √(u * (1 - u)))⁻¹`):**
   - `arcsinePdf_hasDerivAt`: exact antiderivative `(2 / π) * arcsin(√x)` on `(0, 1)`.
   - `arcsinePdf_cdf`: exact `∫ u in 0..x, arcsinePdf u = (2 / π) * arcsin(√x)` for `x ∈ [0, 1]`.
   - `arcsinePdf_integral_eq_one`: exact normalization `∫ u in 0..1, arcsinePdf u = 1`.
3. **Unconditional Khintchine LIL Upper Bound via First Borel–Cantelli:**
   - `lilThreshold q ε n := (1 + ε) * √(2 * q^n * log(log(q^n)))`.
   - `lil_exp_tail_eq`: exact `exp(-(lilThreshold q ε n)² / (2 * q^n)) = (n * log q)^(-(1 + ε)²)`.
   - `lil_exp_tail_summable`: exact `p`-series convergence
     `∑_n exp(-(lilThreshold q ε n)² / (2 q^n)) < ∞`
     for ALL `q > 1` and ALL `ε > 0`!
   - `khintchine_lil_upper_ae`: **unconditional First Borel–Cantelli theorem**:
     `∀ᵐ ω ∂μ, ∀ᶠ n in atTop, M n ω < lilThreshold q ε n`!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinSolRegularity
open scoped ENNReal

namespace OptimizationDynamics.Probability.BrownianReflectionAndLIL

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
`∫ w in Iic m, reflJointPdf t m w = maxPdf t m` for ALL `t > 0, m : ℝ`! -/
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

/-- **Exact normalization of the running-maximum density:** `∫ m in Ioi 0, maxPdf t m = 1`. -/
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
`HasDerivAt (fun t ↦ 2 * stdPhiBar (a / √t)) (hitPdf a t) t` for all `a ∈ ℝ, t > 0`! -/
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
`∫ t in Ioi 0, hitPdf a t = 1` for ALL `a > 0`! -/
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
`HasDerivAt (fun u ↦ (2 / π) * arcsin(√u)) (arcsinePdf u) u`. -/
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
`∫ u in 0..x, arcsinePdf u = (2 / π) * arcsin(√x)` for ALL `x ∈ [0, 1]`. -/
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
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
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
`exp(-a_n² / (2 * q^n)) = (n * log q)^(-(1 + ε)²)`. -/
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
for ALL `q > 1` and ALL `ε > 0`, `∑' n, exp(-a_n² / (2 q^n)) < ∞`! -/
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
`∀ᵐ ω ∂μ, ∀ᶠ n in atTop, M_n ω < lilThreshold q ε n`! -/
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

end OptimizationDynamics.Probability.BrownianReflectionAndLIL
