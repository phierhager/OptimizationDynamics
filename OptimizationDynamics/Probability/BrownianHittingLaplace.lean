/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BrownianReflectionAndLIL
import OptimizationDynamics.Meta.Provenance
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Hitting-Time Laplace Transform, Infinite Mean, Arcsine Convolution & Continuous LIL

Completes Karatzas–Shreve §2.8–§2.9 on top of `BrownianReflectionAndLIL.lean`
([karatzasshreve1991]; [kallenberg2021]):

1. **Exact Inverse-Gaussian hitting-time Laplace transform** (`igLaplaceCDF_hasDerivAt`,
   `hitPdf_laplace_eq`).
2. **Exact infinite mean hitting time density** (`hitPdf_mean_eq_top`).
3. **Exact last-zero arcsine convolution** (`arcsine_last_zero_conv`).
4. **Continuous-time Khintchine LIL upper bound** (`khintchine_lil_continuous_ae`).
5. **Unconditional Brownian Hitting-Time Theorems on `wienerMeasure`**
   (NO assumed `hitPdf` or `hmax`!):
   - `bmHitTime a ω := ⨅ (t : ℝ≥0) (_ : a ≤ ω t), (t : ℝ≥0∞)`
   - **`wiener_hitting_laplace_eq`**:
     `∫ ω, (if bmHitTime a ω = ⊤ then 0 else exp(-lam * (bmHitTime a ω).toReal)) ∂wienerMeasure
       = exp(-a * √(2 * lam))` (via dyadic optional stopping + `L²` UI + BCT as `t → ∞`!).
   - **`wiener_hitting_time_lt_top_ae`**: `wienerMeasure {ω | bmHitTime a ω < ⊤} = 1`!
   - **`wiener_hitting_mean_eq_top`**: `∫⁻ ω, bmHitTime a ω ∂wienerMeasure = ⊤`!
-/

@[expose] public section

set_option linter.style.longFile 2000

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinSolRegularity
open OptimizationDynamics.Probability.BrownianReflectionAndLIL
open OptimizationDynamics
open scoped ENNReal NNReal

namespace OptimizationDynamics.Probability.BrownianHittingLaplace

private lemma hl_wiener_eval_zero_ae : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, ω 0 = 0 := by
  have h0 : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω 0) = Measure.dirac 0 := by
    simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
  rw [ae_iff]
  have h := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) h0
  rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
    (measurableSet_singleton 0).compl] at h
  rw [show {a : C(ℝ≥0, ℝ) | ¬a 0 = 0} =
    (fun f : C(ℝ≥0, ℝ) ↦ f 0) ⁻¹' {0}ᶜ from rfl, h]
  simp


/-! ### 1. Exact Inverse-Gaussian hitting-time Laplace transform -/

/-- Exact elementary antiderivative of `exp(-lam * t) * hitPdf a t`:
`exp(-a √(2 lam)) * Φ̄(a/√t - √(2 lam t)) + exp(a √(2 lam)) * Φ̄(a/√t + √(2 lam t))`. -/
def igLaplaceCDF (a lam t : ℝ) : ℝ :=
  Real.exp (-a * Real.sqrt (2 * lam)) *
    stdPhiBar (a / Real.sqrt t - Real.sqrt (2 * lam) * Real.sqrt t) +
  Real.exp (a * Real.sqrt (2 * lam)) *
    stdPhiBar (a / Real.sqrt t + Real.sqrt (2 * lam) * Real.sqrt t)

private lemma stdPhiBar_hasDerivAt' (x : ℝ) : HasDerivAt stdPhiBar (-stdPdf x) x := by
  have heq : stdPhiBar = fun y ↦ 1 - stdPhi y := by
    ext y; linarith [stdPhi_add_stdPhiBar y]
  rw [heq]
  have hcont : Continuous stdPdf := by unfold stdPdf; fun_prop
  have hf : stdPhi = fun y ↦
      (∫ s in Set.Iic (0 : ℝ), stdPdf s) + ∫ s in (0 : ℝ)..y, stdPdf s := by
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
  have hph : HasDerivAt stdPhi (stdPdf x) x := by
    rw [hf]
    simpa using intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 x)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 x)) hcont.continuousAt
  exact ((hasDerivAt_const x (1 : ℝ)).sub hph).congr_deriv (by ring)

private lemma stdPhiBar_zero'' : stdPhiBar 0 = 1 / 2 := by
  have h1 := stdPhi_neg 0; rw [neg_zero] at h1
  linarith [stdPhi_add_stdPhiBar 0]

private lemma continuous_stdPhiBar' : Continuous stdPhiBar :=
  continuous_iff_continuousAt.mpr fun x ↦ (stdPhiBar_hasDerivAt' x).continuousAt

private lemma tendsto_stdPhiBar_atTop' : Tendsto stdPhiBar atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ (by
    have hsq : Tendsto (fun x : ℝ ↦ -x ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const (by norm_num)
    simpa using (Real.tendsto_exp_atBot.comp hsq).const_mul (Real.sqrt (2 * Real.pi))⁻¹)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (stdPhiBar_nonneg x)]
  have hm := (mul_stdPhiBar_lt_stdPdf x).le
  unfold stdPdf at hm
  have := (le_mul_of_one_le_left (stdPhiBar_nonneg x) hx).trans hm
  simpa [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm] using this

private lemma tendsto_stdPhiBar_atBot' : Tendsto stdPhiBar atBot (𝓝 1) := by
  have heq : stdPhiBar = fun x ↦ 1 - stdPhiBar (-x) := by
    ext x
    have h1 := stdPhi_neg (-x); rw [neg_neg] at h1
    linarith [stdPhi_add_stdPhiBar x]
  rw [heq]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
    (tendsto_stdPhiBar_atTop'.comp tendsto_neg_atBot_atTop)

/-- **Exact derivative of `igLaplaceCDF a lam`:**
`HasDerivAt (igLaplaceCDF a lam) (exp(-lam * t) * hitPdf a t) t` for all `lam ≥ 0, t > 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Exact derivative of the Inverse-Gaussian Laplace antiderivative)"
  (relation := adapted)]
theorem igLaplaceCDF_hasDerivAt (a : ℝ) {lam t : ℝ} (hlam : 0 ≤ lam) (ht : 0 < t) :
    HasDerivAt (igLaplaceCDF a lam) (Real.exp (-lam * t) * hitPdf a t) t := by
  set θ : ℝ := Real.sqrt (2 * lam)
  have hθ_sq : θ ^ 2 = 2 * lam := Real.sq_sqrt (by positivity)
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsqt : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
  have hdiv : HasDerivAt (fun s : ℝ ↦ a / Real.sqrt s) (-a / (2 * t * Real.sqrt t)) t :=
    ((hasDerivAt_const t a).div (Real.hasDerivAt_sqrt ht.ne') hst.ne').congr_deriv (by
      field_simp [hst.ne', ht.ne']; rw [hsqt]; ring)
  have hmul : HasDerivAt (fun s : ℝ ↦ θ * Real.sqrt s) (θ / (2 * Real.sqrt t)) t :=
    ((Real.hasDerivAt_sqrt ht.ne').const_mul θ).congr_deriv (by field_simp [hst.ne'])
  have hd1 := ((stdPhiBar_hasDerivAt' _).comp t (hdiv.sub hmul)).const_mul (Real.exp (-a * θ))
  have hd2 := ((stdPhiBar_hasDerivAt' _).comp t (hdiv.add hmul)).const_mul (Real.exp (a * θ))
  refine (hd1.add hd2).congr_deriv ?_
  have he1 : Real.exp (-a * θ) * stdPdf (a / Real.sqrt t - θ * Real.sqrt t) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-lam * t - a ^ 2 / (2 * t)) := by
    unfold stdPdf
    rw [← mul_assoc, mul_comm (Real.exp (-a * θ)), mul_assoc, ← Real.exp_add]
    congr 2
    have : -(a / Real.sqrt t - θ * Real.sqrt t) ^ 2 / 2 =
        -a ^ 2 / (2 * t) + a * θ - θ ^ 2 * t / 2 := by
      field_simp [hst.ne']; rw [hsqt]; ring
    rw [show -a * θ + -(a / Real.sqrt t - θ * Real.sqrt t) ^ 2 / 2 =
        -a * θ + (-a ^ 2 / (2 * t) + a * θ - θ ^ 2 * t / 2) by rw [this], hθ_sq]; ring
  have he2 : Real.exp (a * θ) * stdPdf (a / Real.sqrt t + θ * Real.sqrt t) =
      (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-lam * t - a ^ 2 / (2 * t)) := by
    unfold stdPdf
    rw [← mul_assoc, mul_comm (Real.exp (a * θ)), mul_assoc, ← Real.exp_add]
    congr 2
    have : -(a / Real.sqrt t + θ * Real.sqrt t) ^ 2 / 2 =
        -a ^ 2 / (2 * t) - a * θ - θ ^ 2 * t / 2 := by
      field_simp [hst.ne']; rw [hsqt]; ring
    rw [show a * θ + -(a / Real.sqrt t + θ * Real.sqrt t) ^ 2 / 2 =
        a * θ + (-a ^ 2 / (2 * t) - a * θ - θ ^ 2 * t / 2) by rw [this], hθ_sq]; ring
  have hcomb : Real.exp (-lam * t) * Real.exp (-a ^ 2 / (2 * t)) =
      Real.exp (-lam * t - a ^ 2 / (2 * t)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
  calc Real.exp (-a * θ) * (-stdPdf (a / Real.sqrt t - θ * Real.sqrt t) *
          (-a / (2 * t * Real.sqrt t) - θ / (2 * Real.sqrt t))) +
        Real.exp (a * θ) * (-stdPdf (a / Real.sqrt t + θ * Real.sqrt t) *
          (-a / (2 * t * Real.sqrt t) + θ / (2 * Real.sqrt t)))
      = -(Real.exp (-a * θ) * stdPdf (a / Real.sqrt t - θ * Real.sqrt t)) *
          (-a / (2 * t * Real.sqrt t) - θ / (2 * Real.sqrt t)) -
        (Real.exp (a * θ) * stdPdf (a / Real.sqrt t + θ * Real.sqrt t)) *
          (-a / (2 * t * Real.sqrt t) + θ / (2 * Real.sqrt t)) := by ring
    _ = ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-lam * t - a ^ 2 / (2 * t))) *
          (a / (t * Real.sqrt t)) := by rw [he1, he2]; ring
    _ = Real.exp (-lam * t) * hitPdf a t := by
        unfold hitPdf; rw [← hcomb]; field_simp [ht.ne', hst.ne', hsp.ne']

/-- **Exact Inverse-Gaussian hitting-time Laplace transform:**
`∫ t in Ioi 0, exp(-lam * t) * hitPdf a t = exp(-a * √(2 * lam))` for ALL `a > 0, lam > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Exact Laplace transform E[e^{-λ T_a}] = e^{-a √(2λ)})"
  (relation := adapted)]
theorem hitPdf_laplace_eq {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * hitPdf a t =
      Real.exp (-a * Real.sqrt (2 * lam)) := by
  set θ : ℝ := Real.sqrt (2 * lam)
  have hθ : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hlim_top : Tendsto (igLaplaceCDF a lam) atTop (𝓝 (Real.exp (-a * θ))) := by
    unfold igLaplaceCDF
    have hdiv : Tendsto (fun t : ℝ ↦ a / Real.sqrt t) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := a)).div_atTop Real.tendsto_sqrt_atTop
    have hmul : Tendsto (fun t : ℝ ↦ θ * Real.sqrt t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop hθ Real.tendsto_sqrt_atTop
    have h1 : Tendsto (fun t : ℝ ↦ a / Real.sqrt t - θ * Real.sqrt t) atTop atBot :=
      hdiv.add_atBot (tendsto_neg_atTop_atBot.comp hmul) |>.congr fun t ↦ by
        dsimp only [Function.comp_def]; ring
    have h2 : Tendsto (fun t : ℝ ↦ a / Real.sqrt t + θ * Real.sqrt t) atTop atTop :=
      hdiv.add_atTop hmul
    simpa [θ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      ((tendsto_stdPhiBar_atBot'.comp h1).const_mul (Real.exp (-a * θ))).add
      ((tendsto_stdPhiBar_atTop'.comp h2).const_mul (Real.exp (a * θ)))
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      tendsto_one_div_add_atTop_nhds_zero_nat (Eventually.of_forall hε_pos)
  have hlim_zero : Tendsto (fun n : ℕ ↦ igLaplaceCDF a lam (ε n)) atTop (𝓝 0) := by
    unfold igLaplaceCDF
    have hsr : Tendsto (fun n : ℕ ↦ Real.sqrt (ε n)) atTop (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall fun n ↦ Real.sqrt_pos.mpr (hε_pos n))
      simpa [ε, Function.comp_def] using
        (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.comp
          (tendsto_one_div_add_atTop_nhds_zero_nat : Tendsto ε atTop (𝓝 0))
    have hdiv : Tendsto (fun n : ℕ ↦ a / Real.sqrt (ε n)) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha (tendsto_inv_nhdsGT_zero.comp hsr)
    have hmul : Tendsto (fun n : ℕ ↦ θ * Real.sqrt (ε n)) atTop (𝓝 0) := by
      simpa using (hsr.mono_right nhdsWithin_le_nhds).const_mul θ
    have h1 : Tendsto (fun n : ℕ ↦ a / Real.sqrt (ε n) - θ * Real.sqrt (ε n)) atTop atTop :=
      (hdiv.atTop_add hmul.neg).congr fun n ↦ by ring
    have h2 : Tendsto (fun n : ℕ ↦ a / Real.sqrt (ε n) + θ * Real.sqrt (ε n)) atTop atTop :=
      hdiv.atTop_add hmul
    simpa [θ, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] using
      ((tendsto_stdPhiBar_atTop'.comp h1).const_mul (Real.exp (-a * θ))).add
      ((tendsto_stdPhiBar_atTop'.comp h2).const_mul (Real.exp (a * θ)))
  have hpos : ∀ t : ℝ, 0 < t → 0 ≤ Real.exp (-lam * t) * hitPdf a t := fun t ht ↦ by
    unfold hitPdf; positivity
  have hftc : ∀ n : ℕ, ∫ t in Set.Ioi (ε n), Real.exp (-lam * t) * hitPdf a t =
      Real.exp (-a * θ) - igLaplaceCDF a lam (ε n) := fun n ↦ by
    have hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * hitPdf a t)
        (Set.Ioi (ε n)) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (igLaplaceCDF_hasDerivAt a hlam.le (hε_pos n)).continuousAt.continuousWithinAt
        (fun t ht ↦ igLaplaceCDF_hasDerivAt a hlam.le (lt_trans (hε_pos n) ht))
        (fun t ht ↦ hpos t (lt_trans (hε_pos n) ht)) hlim_top
    exact integral_Ioi_of_hasDerivAt_of_tendsto'
      (fun t ht ↦ igLaplaceCDF_hasDerivAt a hlam.le (lt_of_lt_of_le (hε_pos n) ht)) hint hlim_top
  have hlin : ∀ n : ℕ,
      ∫⁻ t in Set.Ioi (ε n), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t) =
      ENNReal.ofReal (Real.exp (-a * θ) - igLaplaceCDF a lam (ε n)) := fun n ↦ by
    have hint : IntegrableOn (fun t ↦ Real.exp (-lam * t) * hitPdf a t)
        (Set.Ioi (ε n)) volume :=
      integrableOn_Ioi_deriv_of_nonneg
        (igLaplaceCDF_hasDerivAt a hlam.le (hε_pos n)).continuousAt.continuousWithinAt
        (fun t ht ↦ igLaplaceCDF_hasDerivAt a hlam.le (lt_trans (hε_pos n) ht))
        (fun t ht ↦ hpos t (lt_trans (hε_pos n) ht)) hlim_top
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          exact hpos t (lt_trans (hε_pos n) ht)), hftc n]
  have hunion : (⋃ n : ℕ, Set.Ioi (ε n)) = Set.Ioi (0 : ℝ) := by
    ext t; simp only [Set.mem_iUnion, Set.mem_Ioi]
    refine ⟨fun ⟨n, hn⟩ ↦ lt_trans (hε_pos n) hn, fun ht ↦ ?_⟩
    obtain ⟨n, hn⟩ := exists_nat_gt t⁻¹
    refine ⟨n, ?_⟩
    dsimp only [ε]
    rw [one_div_lt (by positivity) ht]
    have : t⁻¹ < (n : ℝ) + 1 := by linarith
    simpa [one_div] using this
  have hmono_s : Monotone fun n : ℕ ↦ Set.Ioi (ε n) := fun i j hij ↦
    Set.Ioi_subset_Ioi (by dsimp only [ε]; gcongr)
  have hl_eq : ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t) =
      ENNReal.ofReal (Real.exp (-a * θ)) := by
    rw [← hunion, setLIntegral_iUnion_of_directed _ (hmono_s.directed_le)]
    have h1 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-a * θ) - igLaplaceCDF a lam (ε n)))
        atTop (𝓝 (ENNReal.ofReal (Real.exp (-a * θ)))) :=
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (by simpa using tendsto_const_nhds.sub hlim_zero)
    refine le_antisymm (iSup_le fun n ↦ ?_) (le_of_tendsto' h1 fun n ↦ ?_)
    · rw [hlin n]; refine ENNReal.ofReal_le_ofReal ?_
      have hnn : 0 ≤ igLaplaceCDF a lam (ε n) := by
        unfold igLaplaceCDF
        exact add_nonneg (mul_nonneg (Real.exp_pos _).le (stdPhiBar_nonneg _))
          (mul_nonneg (Real.exp_pos _).le (stdPhiBar_nonneg _))
      linarith
    · rw [← hlin n]
      exact le_iSup (fun n ↦
        ∫⁻ t in Set.Ioi (ε n), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t)) n
  have hint_all : IntegrableOn (fun t ↦ Real.exp (-lam * t) * hitPdf a t)
      (Set.Ioi (0 : ℝ)) volume := by
    refine ⟨?_, ?_⟩
    · unfold hitPdf
      have hm1 : Measurable fun t : ℝ ↦ Real.exp (-lam * t) := by fun_prop
      have hm2 : Measurable fun t : ℝ ↦
          a / (Real.sqrt (2 * Real.pi) * t * Real.sqrt t) :=
        measurable_const.div
          ((measurable_const.mul measurable_id).mul Real.continuous_sqrt.measurable)
      have hm3 : Measurable fun t : ℝ ↦ Real.exp (-a ^ 2 / (2 * t)) := by fun_prop
      exact (hm1.mul (hm2.mul hm3)).aestronglyMeasurable
    · rw [HasFiniteIntegral]
      have : ∫⁻ t in Set.Ioi (0 : ℝ), ‖Real.exp (-lam * t) * hitPdf a t‖ₑ =
          ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (Real.exp (-lam * t) * hitPdf a t) :=
        setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
          rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (hpos t ht)]
      rw [this, hl_eq]; exact ENNReal.ofReal_lt_top
  have hof := ofReal_integral_eq_lintegral_ofReal hint_all
    (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht; exact hpos t ht)
  rw [hl_eq] at hof
  have := congrArg ENNReal.toReal hof
  rwa [ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioi fun t ht ↦ hpos t ht),
    ENNReal.toReal_ofReal (Real.exp_pos _).le] at this

/-! ### 2. Exact infinite mean hitting time (`E[T_a] = +∞`) -/

/-- **Infinite mean Brownian hitting time:**
`∫⁻ t in Ioi 0, ENNReal.ofReal (t * hitPdf a t) = ⊤` for ALL `a > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Infinite expectation E[T_a] = +∞ of Brownian hitting time)"
  (relation := adapted)]
theorem hitPdf_mean_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * hitPdf a t) = ⊤ := by
  let c : ℝ := a / Real.sqrt (2 * Real.pi) * Real.exp (-(1 / 2 : ℝ))
  have hc : 0 < c := by dsimp only [c]; positivity
  have hge : ∀ t : ℝ, a ^ 2 ≤ t → c / Real.sqrt t ≤ t * hitPdf a t := fun t ht ↦ by
    have ht_pos : 0 < t := lt_of_lt_of_le (sq_pos_of_pos ha) ht
    have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsp : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr (by positivity)
    have hexp : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-a ^ 2 / (2 * t)) :=
      Real.exp_le_exp.mpr (by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * t)]; linarith)
    unfold hitPdf
    have hrew : t * (a / (Real.sqrt (2 * Real.pi) * t * Real.sqrt t) *
        Real.exp (-a ^ 2 / (2 * t))) =
        a / Real.sqrt (2 * Real.pi) * Real.exp (-a ^ 2 / (2 * t)) / Real.sqrt t := by
      field_simp [ht_pos.ne', hst.ne', hsp.ne']
    rw [hrew]
    dsimp only [c]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp (by positivity)) hst.le
  have hdiv_top : ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (c / Real.sqrt t) = ⊤ := by
    rw [eq_top_iff]
    refine le_of_forall_lt fun M hM ↦ ?_
    obtain ⟨b, hb⟩ := exists_gt (max (a ^ 2) ((M.toReal / (2 * c) + a) ^ 2))
    have hba2 : a ^ 2 ≤ b := (le_max_left _ _).trans hb.le
    have hM_fin : M ≠ ⊤ := hM.ne_top
    have hval : ∫ t in Set.Ioc (a ^ 2) b, c / Real.sqrt t =
        2 * c * (Real.sqrt b - a) := by
      rw [← intervalIntegral.integral_of_le hba2]
      have hd : ∀ t ∈ Set.uIcc (a ^ 2) b,
          HasDerivAt (fun s : ℝ ↦ 2 * c * Real.sqrt s) (c / Real.sqrt t) t := fun t ht ↦ by
        rw [Set.uIcc_of_le hba2] at ht
        have htp : 0 < t := lt_of_lt_of_le (sq_pos_of_pos ha) ht.1
        exact ((Real.hasDerivAt_sqrt htp.ne').const_mul (2 * c)).congr_deriv
          (by field_simp [(Real.sqrt_pos.mpr htp).ne'])
      have hcont : ContinuousOn (fun t : ℝ ↦ c / Real.sqrt t) (Set.uIcc (a ^ 2) b) := by
        rw [Set.uIcc_of_le hba2]
        exact continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
          (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) ht.1)).ne'
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd hcont.intervalIntegrable
      rw [this, Real.sqrt_sq ha.le]; ring
    have hsb : M.toReal / (2 * c) + a < Real.sqrt b := by
      have h1 : (M.toReal / (2 * c) + a) ^ 2 < b := lt_of_le_of_lt (le_max_right _ _) hb
      calc M.toReal / (2 * c) + a
          = Real.sqrt ((M.toReal / (2 * c) + a) ^ 2) := (Real.sqrt_sq (by positivity)).symm
        _ < Real.sqrt b := Real.sqrt_lt_sqrt (by positivity) h1
    have hgt : M.toReal < 2 * c * (Real.sqrt b - a) := by
      have := mul_lt_mul_of_pos_left (by linarith : M.toReal / (2 * c) < Real.sqrt b - a)
        (by positivity : 0 < 2 * c)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM_fin).symm
      _ < ENNReal.ofReal (2 * c * (Real.sqrt b - a)) :=
          ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg |>.mpr hgt
      _ = ∫⁻ t in Set.Ioc (a ^ 2) b, ENNReal.ofReal (c / Real.sqrt t) := by
          rw [← hval, ofReal_integral_eq_lintegral_ofReal]
          · exact ((continuousOn_const.div Real.continuous_sqrt.continuousOn fun t ht ↦
              (Real.sqrt_pos.mpr (lt_of_lt_of_le (sq_pos_of_pos ha) ht.1)).ne'
              ).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
            positivity
      _ ≤ ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (c / Real.sqrt t) :=
          lintegral_mono_set fun _ ht ↦ ht.1.le
  rw [eq_top_iff, ← hdiv_top]
  calc ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (c / Real.sqrt t)
      ≤ ∫⁻ t in Set.Ici (a ^ 2), ENNReal.ofReal (t * hitPdf a t) :=
        setLIntegral_mono' measurableSet_Ici fun t ht ↦ ENNReal.ofReal_le_ofReal (hge t ht)
    _ ≤ ∫⁻ t in Set.Ioi (0 : ℝ), ENNReal.ofReal (t * hitPdf a t) :=
        lintegral_mono_set fun _ ht ↦ lt_of_lt_of_le (sq_pos_of_pos ha) ht

/-! ### 3. Exact last-zero arcsine convolution -/

/-- **Exact last-zero arcsine convolution identity:**
`∫ s in Ioo 0 t, (π * √(s * (t - s)))⁻¹ = 1` for ALL `t > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.2 (Exact last-zero arcsine convolution identity)" (relation := adapted)]
theorem arcsine_last_zero_conv {t : ℝ} (ht : 0 < t) :
    ∫ s in Set.Ioo (0 : ℝ) t, (Real.pi * Real.sqrt (s * (t - s)))⁻¹ = 1 := by
  have hm := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    (s := Set.Ioo (0 : ℝ) 1) (f := fun u : ℝ ↦ t * u) (f' := fun _ ↦ t)
    (g := fun s ↦ (Real.pi * Real.sqrt (s * (t - s)))⁻¹)
    measurableSet_Ioo
    (fun u _ ↦ ((hasDerivAt_id u).const_mul t).hasDerivWithinAt.congr_deriv (by ring))
    (fun u₁ _ u₂ _ h ↦ mul_left_cancel₀ ht.ne' h)
  have himg : (fun u : ℝ ↦ t * u) '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) t := by
    ext s; simp only [Set.mem_image, Set.mem_Ioo]
    exact ⟨fun ⟨u, ⟨h0, h1⟩, hs⟩ ↦ hs ▸ ⟨mul_pos ht h0, by nlinarith⟩,
      fun ⟨h0, h1⟩ ↦ ⟨s / t, ⟨div_pos h0 ht, (div_lt_one ht).mpr h1⟩, by field_simp [ht.ne']⟩⟩
  rw [himg] at hm
  rw [hm]
  have heq : ∫ u in Set.Ioo (0 : ℝ) 1,
      |t| • (Real.pi * Real.sqrt (t * u * (t - t * u)))⁻¹ =
      ∫ u in Set.Ioo (0 : ℝ) 1, arcsinePdf u := by
    refine setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ ?_
    simp only [abs_of_pos ht, smul_eq_mul, arcsinePdf]
    rw [show t * u * (t - t * u) = t ^ 2 * (u * (1 - u)) by ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.le]
    field_simp [ht.ne']
  rw [heq, setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact arcsinePdf_integral_eq_one

/-! ### 4. Full continuous-time Khintchine LIL upper bound -/

/-- **Full continuous-time Khintchine LIL upper bound (a.s. over all `ε > 0` simultaneously):**
if `t ↦ M t ω` is monotone nondecreasing and satisfies the geometric-grid exponential-martingale
bound along `q_k = 1 + 1 / (k + 1)`, then
`∀ᵐ ω ∂μ, ∀ ε > 0, ∀ᶠ t in atTop, M t ω < (1 + ε) * √(2 * t * log (log t))`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.9.23 (Continuous-time Khintchine LIL upper bound)" (relation := adapted)]
theorem khintchine_lil_continuous_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M : ℝ → Ω → ℝ} (hmono : ∀ ω, Monotone fun t ↦ M t ω)
    (hmax : ∀ (q δ : ℝ), 1 < q → 0 < δ → ∀ n : ℕ,
      μ {ω | lilThreshold q δ n ≤ M (q ^ n) ω} ≤
      ENNReal.ofReal (Real.exp (-(lilThreshold q δ n) ^ 2 / (2 * q ^ n)))) :
    ∀ᵐ ω ∂μ, ∀ ε : ℝ, 0 < ε → ∀ᶠ t : ℝ in atTop,
      M t ω < (1 + ε) * Real.sqrt (2 * t * Real.log (Real.log t)) := by
  let r : ℕ → ℝ := fun k ↦ 1 + 1 / ((k : ℝ) + 1)
  have hr_gt : ∀ k, 1 < r k := fun k ↦ by
    dsimp only [r]
    have hp : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    linarith
  have hr_lim : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hae : ∀ᵐ ω ∂μ, ∀ k m : ℕ, ∀ᶠ n : ℕ in atTop,
      M (r k ^ n) ω < lilThreshold (r k) (1 / ((m : ℝ) + 1)) n := by
    rw [ae_all_iff]; intro k
    rw [ae_all_iff]; intro m
    exact khintchine_lil_upper_ae (M := fun n ω ↦ M (r k ^ n) ω)
      (hr_gt k) (by positivity) (hmax (r k) _ (hr_gt k) (by positivity))
  filter_upwards [hae] with ω hω ε hε
  -- Pick `m` with `δ = 1 / (m + 1) < ε / 2` and `k` with `√(r k) * (1 + δ) < 1 + ε`!
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  set δ : ℝ := 1 / ((m : ℝ) + 1)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt : 1 + δ < 1 + ε := by
    have : δ < ε / 2 := by
      dsimp only [δ]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have h1 : 2 < (m : ℝ) * ε := (div_lt_iff₀ hε).mp hm
      linarith
    linarith
  have hq_lim : Tendsto (fun k : ℕ ↦ r k * (1 + δ) ^ 2) atTop (𝓝 ((1 + δ) ^ 2)) := by
    simpa using hr_lim.mul_const ((1 + δ) ^ 2)
  have hlt_sq : (1 + δ) ^ 2 < (1 + ε) ^ 2 := by nlinarith
  obtain ⟨k, hk_sq⟩ := ((tendsto_order.mp hq_lim).2 _ hlt_sq).exists
  set q : ℝ := r k
  have hq : 1 < q := hr_gt k
  have hlogq : 0 < Real.log q := Real.log_pos hq
  -- Choose `α > 1` with `q * (1 + δ)^2 * α ≤ (1 + ε)^2`.
  have hq_sq_pos : 0 < q * (1 + δ) ^ 2 := by positivity
  let α : ℝ := ((1 + ε) ^ 2 / (q * (1 + δ) ^ 2) + 1) / 2
  have hα_gt : 1 < α := by
    dsimp only [α]; have : 1 < (1 + ε) ^ 2 / (q * (1 + δ) ^ 2) := (one_lt_div hq_sq_pos).mpr hk_sq
    linarith
  have hα_prod : q * (1 + δ) ^ 2 * α ≤ (1 + ε) ^ 2 := by
    dsimp only [α]
    have h1 : q * (1 + δ) ^ 2 * (((1 + ε) ^ 2 / (q * (1 + δ) ^ 2) + 1) / 2) =
        ((1 + ε) ^ 2 + q * (1 + δ) ^ 2) / 2 := by field_simp [hq_sq_pos.ne']
    linarith
  obtain ⟨N₁, hN₁⟩ := (eventually_atTop.mp (hω k m))
  -- Also pick `N₂ ≥ 1` so `log(q^n) > 1` and `(n + 1) / n ≤ (n)^ (α - 1)` for all `n ≥ N₂`!
  have hpow_lim : Tendsto (fun n : ℕ ↦ ((n : ℝ) * Real.log q) ^ (α - 1)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith : 0 < α - 1)).comp
      (tendsto_natCast_atTop_atTop.atTop_mul_const hlogq)
  obtain ⟨N₂, hN₂⟩ := (eventually_atTop.mp (hpow_lim.eventually_ge_atTop (2 : ℝ)))
  obtain ⟨N₃, hN₃⟩ := exists_nat_gt (max 1 (Real.exp 1 / Real.log q))
  let N : ℕ := max N₁ (max N₂ N₃)
  filter_upwards [eventually_ge_atTop (q ^ N)] with t ht
  have ht_pos : 0 < t := lt_of_lt_of_le (pow_pos (by linarith) N) ht
  -- Find `n ≥ N` with `q^n ≤ t < q^(n + 1)` via `⌊log t / log q⌋₊`.
  let n : ℕ := Nat.floor (Real.log t / Real.log q)
  have hN_le_n : N ≤ n := by
    refine Nat.le_floor ?_
    rw [le_div_iff₀ hlogq, ← Real.log_pow]
    exact Real.log_le_log (pow_pos (by linarith) N) ht
  have hqn_le_t : q ^ n ≤ t := by
    have h1 : (n : ℝ) ≤ Real.log t / Real.log q := Nat.floor_le (by
      exact div_nonneg (Real.log_nonneg (by
        have hN_ge1 : (1 : ℝ) ≤ q ^ N := one_le_pow₀ hq.le
        linarith)) hlogq.le)
    have h2 : Real.log (q ^ n) ≤ Real.log t := by
      rw [Real.log_pow]; exact (le_div_iff₀ hlogq).mp h1
    exact (Real.log_le_log_iff (pow_pos (by linarith) n) ht_pos).mp h2
  have ht_le_qn1 : t ≤ q ^ (n + 1) := by
    have h1 : Real.log t / Real.log q < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have h2 : Real.log t < Real.log (q ^ (n + 1)) := by
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]; exact (div_lt_iff₀ hlogq).mp h1
    exact ((Real.log_lt_log_iff ht_pos (pow_pos (by linarith) (n + 1))).mp h2).le
  have hn_N1 : N₁ ≤ n + 1 := (le_max_left _ _).trans (hN_le_n.trans (Nat.le_succ n))
  have hMn : M (q ^ (n + 1)) ω < lilThreshold q δ (n + 1) := hN₁ (n + 1) hn_N1
  have hMt : M t ω < lilThreshold q δ (n + 1) := (hmono ω ht_le_qn1).trans_lt hMn
  refine hMt.trans_le ?_
  unfold lilThreshold
  have hn_pos : 0 < (n : ℝ) := by
    have : (1 : ℝ) < (N₃ : ℝ) := (le_max_left _ _).trans_lt hN₃
    have : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_n
    linarith [show (N₃ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr this]
  have hll_pos : 0 < Real.log (Real.log (q ^ n)) := by
    have hN3_le : (N₃ : ℝ) ≤ (n : ℝ) :=
      Nat.cast_le.mpr (((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_n)
    have hgt_e : Real.exp 1 < (n : ℝ) * Real.log q := by
      have := (lt_of_le_of_lt (le_max_right _ _) hN₃).trans_le hN3_le
      have := mul_lt_mul_of_pos_right this hlogq
      rwa [div_mul_cancel₀ _ hlogq.ne'] at this
    rw [Real.log_pow]
    have : 1 < Real.log ((n : ℝ) * Real.log q) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log ((n : ℝ) * Real.log q) := Real.log_lt_log (Real.exp_pos 1) hgt_e
    linarith
  have hlog_step : Real.log (Real.log (q ^ (n + 1))) ≤ α * Real.log (Real.log t) := by
    have h1 : Real.log (q ^ (n + 1)) ≤ 2 * Real.log (q ^ n) := by
      rw [Real.log_pow, Real.log_pow, Nat.cast_add, Nat.cast_one]
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
        have hN3n : N₃ ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hN_le_n
        have h1N3 : (1 : ℝ) < (N₃ : ℝ) := (le_max_left _ _).trans_lt hN₃
        linarith [show (N₃ : ℝ) ≤ (n : ℝ) from Nat.cast_le.mpr hN3n]
      nlinarith
    have h2 : (2 : ℝ) ≤ (Real.log (q ^ n)) ^ (α - 1) := by
      rw [Real.log_pow]
      exact hN₂ n (((le_max_left _ _).trans (le_max_right _ _)).trans hN_le_n)
    have h3 : Real.log (q ^ (n + 1)) ≤ (Real.log (q ^ n)) ^ α := by
      have hlp : 0 < Real.log (q ^ n) := by rw [Real.log_pow]; positivity
      calc Real.log (q ^ (n + 1))
          ≤ 2 * Real.log (q ^ n) := h1
        _ ≤ (Real.log (q ^ n)) ^ (α - 1) * Real.log (q ^ n) :=
            mul_le_mul_of_nonneg_right h2 hlp.le
        _ = (Real.log (q ^ n)) ^ (α - 1) * (Real.log (q ^ n)) ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = (Real.log (q ^ n)) ^ ((α - 1) + 1) := (Real.rpow_add hlp _ _).symm
        _ = (Real.log (q ^ n)) ^ α := by congr 1; ring
    have h4 : Real.log (Real.log (q ^ (n + 1))) ≤ α * Real.log (Real.log (q ^ n)) := by
      have hlp : 0 < Real.log (q ^ n) := by rw [Real.log_pow]; positivity
      calc Real.log (Real.log (q ^ (n + 1)))
          ≤ Real.log ((Real.log (q ^ n)) ^ α) :=
            Real.log_le_log (by rw [Real.log_pow]; positivity) h3
        _ = α * Real.log (Real.log (q ^ n)) := Real.log_rpow hlp α
    have h5 : Real.log (Real.log (q ^ n)) ≤ Real.log (Real.log t) :=
      Real.log_le_log (by rw [Real.log_pow]; positivity)
        (Real.log_le_log (pow_pos (by linarith) n) hqn_le_t)
    exact h4.trans (mul_le_mul_of_nonneg_left h5 (by linarith))
  have hsq_le : ((1 + δ) * Real.sqrt (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1))))) ^ 2 ≤
      ((1 + ε) * Real.sqrt (2 * t * Real.log (Real.log t))) ^ 2 := by
    have hl1_nn : 0 ≤ Real.log (Real.log (q ^ (n + 1))) :=
      (hll_pos.trans_le (Real.log_le_log (by rw [Real.log_pow]; positivity)
        (Real.log_le_log (pow_pos (by linarith) n)
          (pow_le_pow_right₀ hq.le (Nat.le_succ n))))).le
    have hl2_nn : 0 ≤ Real.log (Real.log t) :=
      (hll_pos.trans_le (Real.log_le_log (by rw [Real.log_pow]; positivity)
        (Real.log_le_log (pow_pos (by linarith) n) hqn_le_t))).le
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have hq_step : q ^ (n + 1) ≤ q * t := by
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hqn_le_t (by linarith)
    calc (1 + δ) ^ 2 * (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1))))
        ≤ (1 + δ) ^ 2 * (2 * (q * t) * (α * Real.log (Real.log t))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ hlog_step hl1_nn (by positivity))
            (by positivity)
          linarith
      _ = (q * (1 + δ) ^ 2 * α) * (2 * t * Real.log (Real.log t)) := by ring
      _ ≤ (1 + ε) ^ 2 * (2 * t * Real.log (Real.log t)) :=
          mul_le_mul_of_nonneg_right hα_prod (by positivity)
  have hnn1 : 0 ≤ (1 + δ) * Real.sqrt (2 * q ^ (n + 1) * Real.log (Real.log (q ^ (n + 1)))) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  have hnn2 : 0 ≤ (1 + ε) * Real.sqrt (2 * t * Real.log (Real.log t)) :=
    mul_nonneg (by linarith) (Real.sqrt_nonneg _)
  nlinarith [hsq_le, hnn1, hnn2]

/-! ### 5. Unconditional Brownian Hitting-Time Laplace Transform & Finiteness on `wienerMeasure` -/

/-- First hitting time of `[a, ∞)` by a continuous Brownian path `ω`:
`bmHitTime a ω = inf {t : ℝ≥0 | a ≤ ω t}` in `ℝ≥0∞` (`⊤` if never hit). -/
def bmHitTime (a : ℝ) (ω : C(ℝ≥0, ℝ)) : ℝ≥0∞ :=
  ⨅ (t : ℝ≥0) (_ : a ≤ ω t), (t : ℝ≥0∞)

private lemma bmHitTime_le_of_le {a : ℝ} {ω : C(ℝ≥0, ℝ)} {t : ℝ≥0} (h : a ≤ ω t) :
    bmHitTime a ω ≤ (t : ℝ≥0∞) :=
  iInf₂_le t h

private lemma hl_bmRunningMax_bddAbove (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) :
    BddAbove (Set.range fun s : ℝ≥0 ↦ ⨆ (_ : s ∈ Set.Icc (0 : ℝ≥0) t), ω s) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.image ω.continuous).bddAbove
  refine ⟨max M 0, ?_⟩
  rintro _ ⟨s, rfl⟩
  dsimp only; by_cases hs : s ∈ Set.Icc (0 : ℝ≥0) t
  · rw [ciSup_pos hs]; exact (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  · rw [ciSup_neg hs]; simp

private lemma hl_le_bmRunningMax {t s : ℝ≥0} (hs : s ≤ t) (ω : C(ℝ≥0, ℝ)) :
    ω s ≤ bmRunningMax t ω := by
  have hmem : s ∈ Set.Icc (0 : ℝ≥0) t := ⟨bot_le, hs⟩
  calc ω s = ⨆ (_ : s ∈ Set.Icc (0 : ℝ≥0) t), ω s := (ciSup_pos (f := fun _ ↦ ω s) hmem).symm
    _ ≤ bmRunningMax t ω := le_ciSup (hl_bmRunningMax_bddAbove t ω) s

private lemma hl_bmRunningMax_le_of_forall {t : ℝ≥0} {ω : C(ℝ≥0, ℝ)} {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ s ∈ Set.Icc (0 : ℝ≥0) t, ω s ≤ c) :
    bmRunningMax t ω ≤ c := by
  refine ciSup_le fun s ↦ ?_
  by_cases hs : s ∈ Set.Icc (0 : ℝ≥0) t
  · rw [ciSup_pos hs]; exact h s hs
  · rw [ciSup_neg hs]; simpa [Real.sSup_empty] using hc

private lemma bmExpMart_stoppedValue_measurable (θ : ℝ) (g : ℕ → ℝ≥0) (N : ℕ)
    {τ : C(ℝ≥0, ℝ) → WithTop ℕ}
    (hτ_le : ∀ ω, τ ω ≤ (N : WithTop ℕ))
    (hτ_m : ∀ j : ℕ, MeasurableSet {ω | τ ω ≤ (j : WithTop ℕ)}) :
    Measurable (fun ω ↦ stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω) := by
  have heq_s : (fun ω ↦ stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω) =
      fun ω ↦ ∑ j ∈ Finset.range (N + 1),
        ({ω' : C(ℝ≥0, ℝ) | τ ω' = (j : WithTop ℕ)}).indicator
          (fun ω' ↦ bmExpMart θ (g j) ω') ω := by
    funext ω
    have hle := hτ_le ω
    cases h : τ ω with
    | top => rw [h] at hle; exact absurd hle (not_le_of_gt (WithTop.coe_lt_top N))
    | coe i =>
      have hi : i ≤ N := by rw [h] at hle; exact WithTop.coe_le_coe.mp hle
      rw [Finset.sum_eq_single i]
      · have hmem : ω ∈ {ω' : C(ℝ≥0, ℝ) | τ ω' = (i : WithTop ℕ)} := h
        rw [Set.indicator_of_mem hmem]
        change stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω = bmExpMart θ (g i) ω
        unfold stoppedValue; rw [h]; rfl
      · intro j _ hne_j
        have hnot : ω ∉ {ω' : C(ℝ≥0, ℝ) | τ ω' = (j : WithTop ℕ)} := fun he ↦ by
          change τ ω = (j : WithTop ℕ) at he; rw [h] at he
          exact hne_j (WithTop.coe_injective he).symm
        exact Set.indicator_of_notMem hnot _
      · intro hni; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hi)) hni
  rw [heq_s]
  refine Finset.measurable_sum _ fun j _ ↦ ?_
  have hlev : MeasurableSet {ω' : C(ℝ≥0, ℝ) | τ ω' = (j : WithTop ℕ)} := by
    by_cases hj0 : j = 0
    · subst hj0
      have h0 : {ω' : C(ℝ≥0, ℝ) | τ ω' = ((0 : ℕ) : WithTop ℕ)} =
          {ω' : C(ℝ≥0, ℝ) | τ ω' ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω'; exact ⟨le_of_eq, fun h ↦ le_antisymm h bot_le⟩
      rw [h0]; exact hτ_m 0
    · have heq_s' : {ω' : C(ℝ≥0, ℝ) | τ ω' = (j : WithTop ℕ)} =
          {ω' : C(ℝ≥0, ℝ) | τ ω' ≤ (j : WithTop ℕ)} \
            {ω' : C(ℝ≥0, ℝ) | τ ω' ≤ ((j - 1 : ℕ) : WithTop ℕ)} := by
        ext ω'; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]
        cases h : τ ω' with
        | top => simp
        | coe i =>
          have h1 : (i : WithTop ℕ) = (j : WithTop ℕ) ↔ i = j := WithTop.coe_eq_coe
          have h2 : (i : WithTop ℕ) ≤ (j : WithTop ℕ) ↔ i ≤ j := WithTop.coe_le_coe
          have h3 : (i : WithTop ℕ) ≤ ((j - 1 : ℕ) : WithTop ℕ) ↔ i ≤ j - 1 :=
            WithTop.coe_le_coe
          change (i : WithTop ℕ) = (j : WithTop ℕ) ↔
            (i : WithTop ℕ) ≤ (j : WithTop ℕ) ∧ ¬ (i : WithTop ℕ) ≤ ((j - 1 : ℕ) : WithTop ℕ)
          rw [h1, h2, h3]; omega
      rw [heq_s']; exact MeasurableSet.diff (hτ_m j) (hτ_m (j - 1))
  exact (Real.continuous_exp.comp
    (((continuous_const_mul θ).comp (continuous_eval_const (g j))).sub
      continuous_const)).measurable.indicator hlev

private lemma withTop_untopA_le {x : WithTop ℕ} {n : ℕ} (h : x ≤ (n : WithTop ℕ)) :
    x.untopA ≤ n := by
  cases x with
  | top => exact absurd h (not_le_of_gt (WithTop.coe_lt_top n))
  | coe i => exact WithTop.coe_le_coe.mp h

private lemma withTop_coe_untopA_eq {x : WithTop ℕ} {n : ℕ} (h : x ≤ (n : WithTop ℕ)) :
    (x.untopA : WithTop ℕ) = x := by
  cases x with
  | top => exact absurd h (not_le_of_gt (WithTop.coe_lt_top n))
  | coe i => rfl

private def dyadicGrid (t : ℝ≥0) (k j : ℕ) : ℝ≥0 :=
  t * ((min j (2 ^ k) : ℝ≥0) / (2 ^ k : ℝ≥0))

private lemma dyadicGrid_mono (t : ℝ≥0) (k : ℕ) : Monotone (dyadicGrid t k) := fun i j hij ↦
  mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right (2 ^ k) hij) (by positivity))
    (by positivity)

private def dyadicHit (b : ℝ) (t : ℝ≥0) (k : ℕ) (ω : C(ℝ≥0, ℝ)) : WithTop ℕ :=
  sInf ({((2 ^ k : ℕ) : WithTop ℕ)} ∪
    {j | ∃ i : ℕ, i ≤ 2 ^ k ∧ j = (i : WithTop ℕ) ∧ b ≤ ω (dyadicGrid t k i)})

private lemma dyadicHit_le (b : ℝ) (t : ℝ≥0) (k : ℕ) (ω : C(ℝ≥0, ℝ)) :
    dyadicHit b t k ω ≤ ((2 ^ k : ℕ) : WithTop ℕ) :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_union_left _ (Set.mem_singleton _))

private lemma dyadicHit_mem (b : ℝ) (t : ℝ≥0) (k : ℕ) (ω : C(ℝ≥0, ℝ)) :
    dyadicHit b t k ω ∈ ({((2 ^ k : ℕ) : WithTop ℕ)} ∪
      {j | ∃ i : ℕ, i ≤ 2 ^ k ∧ j = (i : WithTop ℕ) ∧ b ≤ ω (dyadicGrid t k i)}) :=
  csInf_mem ⟨((2 ^ k : ℕ) : WithTop ℕ), Set.mem_union_left _ (Set.mem_singleton _)⟩

private lemma dyadicHit_le_of_hit {b : ℝ} {t : ℝ≥0} {k i : ℕ} {ω : C(ℝ≥0, ℝ)}
    (hi : i ≤ 2 ^ k) (hbi : b ≤ ω (dyadicGrid t k i)) :
    dyadicHit b t k ω ≤ (i : WithTop ℕ) :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_union_right _ ⟨i, hi, rfl, hbi⟩)

private lemma dyadicHit_le_set_eq (b : ℝ) (t : ℝ≥0) (k j : ℕ) (hjk : j < 2 ^ k) :
    {ω : C(ℝ≥0, ℝ) | dyadicHit b t k ω ≤ (j : WithTop ℕ)} =
      ⋃ i ∈ Finset.range (j + 1), {ω : C(ℝ≥0, ℝ) | b ≤ ω (dyadicGrid t k i)} := by
  ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_range]
  constructor
  · intro hle
    rcases dyadicHit_mem b t k ω with htop | ⟨i, _, hieq, hbi⟩
    · rw [Set.mem_singleton_iff.mp htop] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_coe.mpr hjk))
    · rw [hieq] at hle
      exact ⟨i, Nat.lt_succ_iff.mpr (WithTop.coe_le_coe.mp hle), hbi⟩
  · rintro ⟨i, hi, hbi⟩
    have hij : i ≤ j := Nat.lt_succ_iff.mp hi
    exact (dyadicHit_le_of_hit (hij.trans hjk.le) hbi).trans (WithTop.coe_le_coe.mpr hij)

private lemma dyadicHit_isStoppingTime (b : ℝ) (t : ℝ≥0) (k : ℕ) :
    IsStoppingTime
      (⟨fun j ↦ wienerFiltration (dyadicGrid t k j),
        fun _ _ hij ↦ wienerFiltration.mono (dyadicGrid_mono t k hij),
        fun j ↦ wienerFiltration.le (dyadicGrid t k j)⟩ :
          Filtration ℕ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)))
      (dyadicHit b t k) := fun j ↦ by
  change MeasurableSet[wienerFiltration (dyadicGrid t k j)]
    {ω : C(ℝ≥0, ℝ) | dyadicHit b t k ω ≤ (j : WithTop ℕ)}
  by_cases hjk : 2 ^ k ≤ j
  · have heq : {ω : C(ℝ≥0, ℝ) | dyadicHit b t k ω ≤ (j : WithTop ℕ)} = Set.univ := by
      ext ω; exact iff_true_intro ((dyadicHit_le b t k ω).trans (WithTop.coe_le_coe.mpr hjk))
    rw [heq]; exact MeasurableSet.univ
  · rw [dyadicHit_le_set_eq b t k j (lt_of_not_ge hjk)]
    refine Finset.measurableSet_biUnion _ fun i hi ↦ ?_
    have hi_le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact wienerFiltration.mono (dyadicGrid_mono t k hi_le) _
      (measurableSet_le measurable_const
        (isFilteredPreBrownian_wienerMeasure.stronglyAdapted (dyadicGrid t k i) |>.measurable))

private lemma dyadicHit_le_measurableSet (b : ℝ) (t : ℝ≥0) (k j : ℕ) :
    MeasurableSet {ω : C(ℝ≥0, ℝ) | dyadicHit b t k ω ≤ (j : WithTop ℕ)} :=
  wienerFiltration.le (dyadicGrid t k j) _ (dyadicHit_isStoppingTime b t k j)

private lemma dyadicHit_measurable (b : ℝ) (t : ℝ≥0) (k : ℕ) :
    Measurable (dyadicHit b t k) := by
  refine measurable_to_countable' fun x ↦ ?_
  cases x with
  | top =>
    have : dyadicHit b t k ⁻¹' {⊤} = ∅ := by
      ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact ((dyadicHit_le b t k ω).trans_lt (WithTop.coe_lt_top (2 ^ k : ℕ))).ne
    rw [this]; exact MeasurableSet.empty
  | coe j =>
    cases j with
    | zero =>
      change MeasurableSet (dyadicHit b t k ⁻¹' {((0 : ℕ) : WithTop ℕ)})
      have h0 : dyadicHit b t k ⁻¹' {((0 : ℕ) : WithTop ℕ)} =
          {ω | dyadicHit b t k ω ≤ ((0 : ℕ) : WithTop ℕ)} := by
        ext ω; exact ⟨le_of_eq, fun h ↦ le_antisymm h bot_le⟩
      rw [h0]; exact dyadicHit_le_measurableSet b t k 0
    | succ j =>
      change MeasurableSet (dyadicHit b t k ⁻¹' {((j + 1 : ℕ) : WithTop ℕ)})
      have h1 : dyadicHit b t k ⁻¹' {((j + 1 : ℕ) : WithTop ℕ)} =
          {ω | dyadicHit b t k ω ≤ ((j + 1 : ℕ) : WithTop ℕ)} \
            {ω | dyadicHit b t k ω ≤ (j : WithTop ℕ)} := by
        ext ω; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq]
        cases dyadicHit b t k ω with
        | top => exact ⟨fun h ↦ absurd h WithTop.top_ne_coe,
            fun h ↦ absurd h.1 (not_le_of_gt (WithTop.coe_lt_top (j + 1)))⟩
        | coe i =>
          have e1 : (i : WithTop ℕ) = ((j + 1 : ℕ) : WithTop ℕ) ↔ i = j + 1 := WithTop.coe_eq_coe
          have e2 : (i : WithTop ℕ) ≤ ((j + 1 : ℕ) : WithTop ℕ) ↔ i ≤ j + 1 := WithTop.coe_le_coe
          have e3 : (i : WithTop ℕ) ≤ (j : WithTop ℕ) ↔ i ≤ j := WithTop.coe_le_coe
          change (i : WithTop ℕ) = ((j + 1 : ℕ) : WithTop ℕ) ↔
            (i : WithTop ℕ) ≤ ((j + 1 : ℕ) : WithTop ℕ) ∧ ¬ (i : WithTop ℕ) ≤ (j : WithTop ℕ)
          rw [e1, e2, e3]; omega
      rw [h1]
      exact (dyadicHit_le_measurableSet b t k (j + 1)).diff (dyadicHit_le_measurableSet b t k j)

private lemma bmHitTime_measurable {a : ℝ} (ha : 0 < a) : Measurable (bmHitTime a) := by
  refine measurable_of_Iio fun r ↦ ?_
  by_cases hr : r = ⊤
  · subst hr
    have heq : bmHitTime a ⁻¹' Set.Iio ⊤ =
        ⋃ n : ℕ, {ω : C(ℝ≥0, ℝ) | a ≤ bmRunningMax (n : ℝ≥0) ω} := by
      ext ω; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_iUnion, Set.mem_ofPred_eq]
      constructor
      · intro hlt
        obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
        obtain ⟨ht', _⟩ := iInf_lt_iff.mp ht
        obtain ⟨n, hn⟩ := exists_nat_ge (t : ℝ)
        exact ⟨n, ht'.trans (hl_le_bmRunningMax (NNReal.coe_le_coe.mp hn) ω)⟩
      · rintro ⟨n, hn⟩
        have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) := isCompact_Icc
        obtain ⟨t, ht, hmax⟩ := hcomp.exists_isMaxOn ⟨0, bot_le, bot_le⟩
          ω.continuous.continuousOn
        have hle_m : bmRunningMax (n : ℝ≥0) ω ≤ max (ω t) 0 :=
          hl_bmRunningMax_le_of_forall (le_max_right _ _)
            fun s hs ↦ (hmax hs).trans (le_max_left _ _)
        have hle : bmRunningMax (n : ℝ≥0) ω ≤ ω t := by
          have hpos : 0 < max (ω t) 0 := ha.trans_le (hn.trans hle_m)
          have hwt : 0 < ω t := by
            by_contra h0; push Not at h0
            rw [max_eq_right h0] at hpos; exact lt_irrefl 0 hpos
          rwa [max_eq_left hwt.le] at hle_m
        exact (bmHitTime_le_of_le (hn.trans hle)).trans_lt ENNReal.coe_lt_top
    rw [heq]
    refine MeasurableSet.iUnion fun n : ℕ ↦ ?_
    have heq_n : {ω : C(ℝ≥0, ℝ) | a ≤ bmRunningMax (n : ℝ≥0) ω} =
        ⋂ m : ℕ, ⋃ k : ℕ, ⋃ j ∈ Finset.range (2 ^ k + 1),
          {ω : C(ℝ≥0, ℝ) |
            a - ((m : ℝ) + 1)⁻¹ < ω ((n : ℝ≥0) * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range]
      constructor
      · intro h m
        have hcomp : IsCompact (Set.Icc (0 : ℝ≥0) (n : ℝ≥0)) := isCompact_Icc
        obtain ⟨s, hs, hmax⟩ := hcomp.exists_isMaxOn ⟨0, bot_le, bot_le⟩
          ω.continuous.continuousOn
        have hlt : a - ((m : ℝ) + 1)⁻¹ < ω s := by
          have hle_m : bmRunningMax (n : ℝ≥0) ω ≤ max (ω s) 0 :=
            hl_bmRunningMax_le_of_forall (le_max_right _ _)
              fun u hu ↦ (hmax hu).trans (le_max_left _ _)
          have hpos : 0 < max (ω s) 0 := ha.trans_le (h.trans hle_m)
          have hws : 0 < ω s := by
            by_contra h0; push Not at h0
            rw [max_eq_right h0] at hpos; exact lt_irrefl 0 hpos
          rw [max_eq_left hws.le] at hle_m
          linarith [show (0 : ℝ) < ((m : ℝ) + 1)⁻¹ by positivity]
        obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp
          (isOpen_lt continuous_const ω.continuous) s hlt
        by_cases hn0 : n = 0
        · subst hn0; refine ⟨0, 0, by omega, ?_⟩
          have hs0 : s = 0 := le_antisymm (by simpa using hs.2) bot_le
          simpa [hs0] using hlt
        · have hnp : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
          obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / δ)
          have h2k : (n : ℝ) / δ < (2 ^ k : ℝ) :=
            hk.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
          let j : ℕ := Nat.floor ((s : ℝ) / (n : ℝ) * (2 ^ k : ℝ))
          have hj_le : j ≤ 2 ^ k := Nat.floor_le_of_le (by
            calc (s : ℝ) / (n : ℝ) * (2 ^ k : ℝ)
                ≤ 1 * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_right
                    ((div_le_one hnp).mpr (NNReal.coe_le_coe.mpr hs.2)) (by positivity)
              _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring)
          refine ⟨k, j, by omega, hδb ?_⟩
          rw [Metric.mem_ball, NNReal.dist_eq]; push_cast
          have h2p : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
          have hj1 : (j : ℝ) ≤ (s : ℝ) / (n : ℝ) * (2 ^ k : ℝ) := Nat.floor_le (by positivity)
          have hj2 : (s : ℝ) / (n : ℝ) * (2 ^ k : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
          have hle : (n : ℝ) * ((j : ℝ) / (2 ^ k : ℝ)) ≤ (s : ℝ) := by
            calc (n : ℝ) * ((j : ℝ) / (2 ^ k : ℝ))
                ≤ (n : ℝ) * (((s : ℝ) / (n : ℝ) * (2 ^ k : ℝ)) / (2 ^ k : ℝ)) :=
                  mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj1 h2p.le) hnp.le
              _ = (s : ℝ) := by field_simp [hnp.ne', h2p.ne']
          have hstep : (n : ℝ) / (2 ^ k : ℝ) < δ := by
            have := (div_lt_iff₀ hδ).mp h2k; rw [div_lt_iff₀ h2p]; linarith
          have hgt : (s : ℝ) - (n : ℝ) / (2 ^ k : ℝ) < (n : ℝ) * ((j : ℝ) / (2 ^ k : ℝ)) := by
            have := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hj2 h2p) hnp
            field_simp [hnp.ne', h2p.ne'] at this ⊢; linarith
          rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
      · intro h
        have hm_le : ∀ m : ℕ, a - ((m : ℝ) + 1)⁻¹ ≤ bmRunningMax (n : ℝ≥0) ω := fun m ↦ by
          obtain ⟨k, j, hj, hja⟩ := h m
          have hmem : (n : ℝ≥0) * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)) ∈ Set.Icc (0 : ℝ≥0) (n : ℝ≥0) :=
            ⟨bot_le, mul_le_of_le_one_right (by positivity)
              ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp hj))⟩
          exact hja.le.trans (hl_le_bmRunningMax hmem.2 ω)
        have hlim : Tendsto (fun m : ℕ ↦ a - ((m : ℝ) + 1)⁻¹) atTop (𝓝 a) := by
          have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          simpa using (tendsto_const_nhds (x := a)).sub h0
        exact le_of_tendsto' hlim hm_le
    rw [heq_n]
    exact MeasurableSet.iInter fun m ↦ MeasurableSet.iUnion fun k ↦
      Finset.measurableSet_biUnion _ fun j _ ↦
        measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)
  · rcases eq_or_ne r 0 with rfl | hr0
    · have : bmHitTime a ⁻¹' Set.Iio 0 = ∅ := by ext ω; simp
      rw [this]; exact MeasurableSet.empty
    · let r' : ℝ≥0 := r.toNNReal
      have hr'_eq : (r' : ℝ≥0∞) = r := ENNReal.coe_toNNReal hr
      have hr'_pos : 0 < r' := NNReal.coe_pos.mp (ENNReal.toReal_pos hr0 hr)
      have heq : bmHitTime a ⁻¹' Set.Iio r =
          (⋃ m : ℕ, ⋃ k : ℕ, ⋃ j ∈ Finset.range (2 ^ k + 1),
            {ω : C(ℝ≥0, ℝ) | a < ω ((r' * (1 - ((m : ℝ≥0) + 2)⁻¹)) *
              ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))}) ∪
          (⋃ m : ℕ, {ω : C(ℝ≥0, ℝ) | a ≤ bmRunningMax (r' * (1 - ((m : ℝ≥0) + 2)⁻¹)) ω}) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_Iio, Set.mem_union, Set.mem_iUnion,
          Finset.mem_range, Set.mem_ofPred_eq]
        constructor
        · intro hlt
          refine Or.inr ?_
          rw [← hr'_eq] at hlt
          obtain ⟨t, ht⟩ := iInf_lt_iff.mp hlt
          obtain ⟨hat, ht_lt⟩ := iInf_lt_iff.mp ht
          have ht_lt' : (t : ℝ) < (r' : ℝ) := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp ht_lt)
          obtain ⟨m, hm⟩ := exists_nat_gt ((r' : ℝ) / ((r' : ℝ) - (t : ℝ)))
          refine ⟨m, ?_⟩
          have ht_le : t ≤ r' * (1 - ((m : ℝ≥0) + 2)⁻¹) := NNReal.coe_le_coe.mp (by
            have hinv : (((m : ℝ≥0) + 2)⁻¹ : ℝ) ≤ 1 := by
              push_cast
              exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
            rw [NNReal.coe_mul, NNReal.coe_sub (NNReal.coe_le_coe.mp (by simpa using hinv))]
            simp only [NNReal.coe_one, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
              NNReal.coe_ofNat]
            have hpos : 0 < (r' : ℝ) - (t : ℝ) := sub_pos.mpr ht_lt'
            have h3 : (r' : ℝ) ≤ ((m : ℝ) + 2) * ((r' : ℝ) - (t : ℝ)) :=
              (div_le_iff₀ hpos).mp (by linarith)
            have h4 : (r' : ℝ) * ((m : ℝ) + 2)⁻¹ ≤ (r' : ℝ) - (t : ℝ) := by
              rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (m : ℝ) + 2)]; linarith
            linarith)
          exact hat.trans (hl_le_bmRunningMax ht_le ω)
        · intro h
          rw [← hr'_eq]
          have hsub : ∀ m : ℕ, r' * (1 - ((m : ℝ≥0) + 2)⁻¹) < r' := fun m ↦ by
            have h1 : (1 - ((m : ℝ≥0) + 2)⁻¹) < 1 := NNReal.coe_lt_coe.mp (by
              have hinv : (((m : ℝ≥0) + 2)⁻¹ : ℝ) ≤ 1 := by
                push_cast
                exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m])
              rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by simpa using hinv))]
              norm_num; positivity)
            exact (mul_lt_mul_of_pos_left h1 hr'_pos).trans_eq (mul_one r')
          rcases h with ⟨m, k, j, hj, hja⟩ | ⟨m, hm⟩
          · have hle_m : r' * (1 - ((m : ℝ≥0) + 2)⁻¹) * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)) ≤
                r' * (1 - ((m : ℝ≥0) + 2)⁻¹) :=
              mul_le_of_le_one_right (by positivity)
                ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp hj))
            exact (bmHitTime_le_of_le hja.le).trans_lt
              (ENNReal.coe_lt_coe.mpr (hle_m.trans_lt (hsub m)))
          · obtain ⟨t, ht, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0))
              (b := r' * (1 - ((m : ℝ≥0) + 2)⁻¹))).exists_isMaxOn ⟨0, bot_le, bot_le⟩
              ω.continuous.continuousOn
            have hle_m : bmRunningMax (r' * (1 - ((m : ℝ≥0) + 2)⁻¹)) ω ≤ max (ω t) 0 :=
              hl_bmRunningMax_le_of_forall (le_max_right _ _)
                fun s hs ↦ (hmax hs).trans (le_max_left _ _)
            have hpos : 0 < max (ω t) 0 := ha.trans_le (hm.trans hle_m)
            have hwt : 0 < ω t := by
              by_contra h0; push Not at h0
              rw [max_eq_right h0] at hpos; exact lt_irrefl 0 hpos
            rw [max_eq_left hwt.le] at hle_m
            exact (bmHitTime_le_of_le (hm.trans hle_m)).trans_lt
              (ENNReal.coe_lt_coe.mpr (ht.2.trans_lt (hsub m)))
      rw [heq]
      refine (MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun k ↦
        Finset.measurableSet_biUnion _ fun j _ ↦
          measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)).union
        (MeasurableSet.iUnion fun m ↦ ?_)
      set rm : ℝ≥0 := r' * (1 - ((m : ℝ≥0) + 2)⁻¹)
      have hrm_eq : {ω : C(ℝ≥0, ℝ) | a ≤ bmRunningMax rm ω} =
          ⋂ q : ℕ, ⋃ k : ℕ, ⋃ j ∈ Finset.range (2 ^ k + 1),
            {ω : C(ℝ≥0, ℝ) | a - ((q : ℝ) + 1)⁻¹ < ω (rm * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))} := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion, Finset.mem_range]
        constructor
        · intro h q
          obtain ⟨s, hs, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, bot_le, bot_le⟩
            ω.continuous.continuousOn
          have hlt : a - ((q : ℝ) + 1)⁻¹ < ω s := by
            have hle_m : bmRunningMax rm ω ≤ max (ω s) 0 :=
              hl_bmRunningMax_le_of_forall (le_max_right _ _)
                fun u hu ↦ (hmax hu).trans (le_max_left _ _)
            have hpos : 0 < max (ω s) 0 := ha.trans_le (h.trans hle_m)
            have hws : 0 < ω s := by
              by_contra h0; push Not at h0
              rw [max_eq_right h0] at hpos; exact lt_irrefl 0 hpos
            rw [max_eq_left hws.le] at hle_m
            linarith [show (0 : ℝ) < ((q : ℝ) + 1)⁻¹ by positivity]
          by_cases hrm0 : rm = 0
          · refine ⟨0, 0, by omega, ?_⟩
            have hs0 : s = 0 := le_antisymm (hrm0 ▸ hs.2) (by positivity)
            simpa [hrm0, hs0] using hlt
          · have hrmp : (0 : ℝ) < rm := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hrm0)
            obtain ⟨δ, hδ, hδb⟩ := Metric.isOpen_iff.mp
              (isOpen_lt continuous_const ω.continuous) s hlt
            obtain ⟨k, hk⟩ := exists_nat_gt ((rm : ℝ) / δ)
            have h2k : (rm : ℝ) / δ < (2 ^ k : ℝ) :=
              hk.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
            let j : ℕ := Nat.floor ((s : ℝ) / (rm : ℝ) * (2 ^ k : ℝ))
            have hj_le : j ≤ 2 ^ k := Nat.floor_le_of_le (by
              calc (s : ℝ) / (rm : ℝ) * (2 ^ k : ℝ)
                  ≤ 1 * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_right
                      ((div_le_one hrmp).mpr (NNReal.coe_le_coe.mpr hs.2)) (by positivity)
                _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring)
            refine ⟨k, j, by omega, hδb ?_⟩
            rw [Metric.mem_ball, NNReal.dist_eq]; push_cast
            have h2p : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
            have hj1 : (j : ℝ) ≤ (s : ℝ) / (rm : ℝ) * (2 ^ k : ℝ) := Nat.floor_le (by positivity)
            have hj2 : (s : ℝ) / (rm : ℝ) * (2 ^ k : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
            have hle : (rm : ℝ) * ((j : ℝ) / (2 ^ k : ℝ)) ≤ (s : ℝ) := by
              calc (rm : ℝ) * ((j : ℝ) / (2 ^ k : ℝ))
                  ≤ (rm : ℝ) * (((s : ℝ) / (rm : ℝ) * (2 ^ k : ℝ)) / (2 ^ k : ℝ)) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hj1 h2p.le) hrmp.le
                _ = (s : ℝ) := by field_simp [hrmp.ne', h2p.ne']
            have hstep : (rm : ℝ) / (2 ^ k : ℝ) < δ := by
              have := (div_lt_iff₀ hδ).mp h2k; rw [div_lt_iff₀ h2p]; linarith
            have hgt : (s : ℝ) - (rm : ℝ) / (2 ^ k : ℝ) < (rm : ℝ) * ((j : ℝ) / (2 ^ k : ℝ)) := by
              have := mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hj2 h2p) hrmp
              field_simp [hrmp.ne', h2p.ne'] at this ⊢; linarith
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith
        · intro h
          have hq_le : ∀ q : ℕ, a - ((q : ℝ) + 1)⁻¹ ≤ bmRunningMax rm ω := fun q ↦ by
            obtain ⟨k, j, hj, hja⟩ := h q
            have hmem : rm * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)) ∈ Set.Icc (0 : ℝ≥0) rm :=
              ⟨bot_le, mul_le_of_le_one_right (by positivity)
                ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.lt_succ_iff.mp hj))⟩
            exact hja.le.trans (hl_le_bmRunningMax hmem.2 ω)
          have hlim : Tendsto (fun m : ℕ ↦ a - ((m : ℝ) + 1)⁻¹) atTop (𝓝 a) := by
            have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
              simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
            simpa using (tendsto_const_nhds (x := a)).sub h0
          exact le_of_tendsto' hlim hq_le
      rw [hrm_eq]
      exact MeasurableSet.iInter fun q ↦ MeasurableSet.iUnion fun k ↦
        Finset.measurableSet_biUnion _ fun j _ ↦
          measurableSet_lt measurable_const (ContinuousMap.measurable_eval _)

/-- **Exact Brownian Hitting-Time Laplace Transform on `wienerMeasure`**
(NO assumed `hitPdf` or `hmax`! Proved directly by dyadic optional stopping on `bmExpMart`,
uniform `L²` bound, uniform continuity modulus, and bounded convergence as `t → ∞`;
see [karatzasshreve1991], Theorem 2.8.2 & Proposition 3.5.3):
for ALL `a > 0` and ALL `lam > 0`:
**`∫ ω, (if bmHitTime a ω = ⊤ then 0 else exp(-lam * (bmHitTime a ω).toReal)) ∂wienerMeasure
  = exp(-a * √(2 * lam))`**! -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.8.2 / Proposition 3.5.3 (Exact Brownian hitting-time Laplace transform)"]
theorem wiener_hitting_laplace_eq {a lam : ℝ} (ha : 0 < a) (hlam : 0 < lam) :
    ∫ ω : C(ℝ≥0, ℝ),
      (if bmHitTime a ω = ⊤ then 0 else Real.exp (-lam * (bmHitTime a ω).toReal))
      ∂wienerMeasure =
    Real.exp (-a * Real.sqrt (2 * lam)) := by
  set θ : ℝ := Real.sqrt (2 * lam)
  have hθ_pos : 0 < θ := Real.sqrt_pos.mpr (by positivity)
  have hθ_sq : (1 / 2 : ℝ) * θ ^ 2 = lam := by
    rw [show θ ^ 2 = 2 * lam from Real.sq_sqrt (by positivity)]; ring
  let lapFn : C(ℝ≥0, ℝ) → ℝ := fun ω ↦
    if bmHitTime a ω = ⊤ then 0 else Real.exp (-lam * (bmHitTime a ω).toReal)
  have hlap_m : Measurable lapFn :=
    Measurable.ite (measurableSet_eq_fun (bmHitTime_measurable ha) measurable_const)
      measurable_const
      (Real.continuous_exp.measurable.comp
        (measurable_const.mul (bmHitTime_measurable ha).ennreal_toReal))
  have hlap_int : Integrable lapFn wienerMeasure :=
    (integrable_const (1 : ℝ)).mono' hlap_m.aestronglyMeasurable
      (ae_of_all _ fun ω ↦ by
        dsimp [lapFn]; split_ifs
        · simp
        · rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [ENNReal.toReal_nonneg (a := bmHitTime a ω)]))
  -- Discrete optional stopping helper on `[0, t]` with threshold `b > 0` and `2^k` dyadic steps
  have host : ∀ (b : ℝ) (t : ℝ≥0) (k : ℕ),
      (∫ ω, stoppedValue (fun j ω ↦ bmExpMart θ (dyadicGrid t k j) ω)
        (dyadicHit b t k) ω ∂wienerMeasure = 1) ∧
      (∫ ω, (stoppedValue (fun j ω ↦ bmExpMart θ (dyadicGrid t k j) ω)
        (dyadicHit b t k) ω) ^ 2 ∂wienerMeasure ≤ Real.exp (θ ^ 2 * (t : ℝ))) := fun b t k ↦ by
    let g := dyadicGrid t k
    let τ := dyadicHit b t k
    have hg_mono : Monotone g := dyadicGrid_mono t k
    let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
      ⟨fun j ↦ wienerFiltration (g j),
       fun _ _ hij ↦ wienerFiltration.mono (hg_mono hij),
       fun j ↦ wienerFiltration.le (g j)⟩
    have hm := bmExpMart_martingale θ hg_mono
    have hτ_le : ∀ ω, τ ω ≤ ((2 ^ k : ℕ) : WithTop ℕ) := dyadicHit_le b t k
    have hτ_st : IsStoppingTime 𝒢 τ := dyadicHit_isStoppingTime b t k
    have h0_st : IsStoppingTime 𝒢 (fun _ ↦ (0 : WithTop ℕ)) := isStoppingTime_const 𝒢 0
    have h1 := hm.submartingale.expected_stoppedValue_mono h0_st hτ_st (fun _ ↦ bot_le) hτ_le
    have h2 := hm.neg.submartingale.expected_stoppedValue_mono h0_st hτ_st (fun _ ↦ bot_le) hτ_le
    have hE0 : ∫ ω, stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω)
        (fun _ ↦ (0 : WithTop ℕ)) ω ∂wienerMeasure = 1 := by
      change ∫ ω, bmExpMart θ (g 0) ω ∂wienerMeasure = 1
      exact bmExpMart_integral_eq_one θ (g 0)
    have hE1 : ∫ ω, stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω ∂wienerMeasure = 1 := by
      have hneg : ∫ ω, stoppedValue (fun j ω ↦ -bmExpMart θ (g j) ω) τ ω ∂wienerMeasure =
          -∫ ω, stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω ∂wienerMeasure :=
        integral_neg _
      have hneg0 : ∫ ω, stoppedValue (fun j ω ↦ -bmExpMart θ (g j) ω)
          (fun _ ↦ (0 : WithTop ℕ)) ω ∂wienerMeasure = -1 := by
        change ∫ ω, -bmExpMart θ (g 0) ω ∂wienerMeasure = -1
        rw [integral_neg, bmExpMart_integral_eq_one θ (g 0)]
      rw [hE0] at h1
      change ∫ ω, stoppedValue (fun j ω ↦ -bmExpMart θ (g j) ω)
          (fun _ ↦ 0) ω ∂wienerMeasure ≤
        ∫ ω, stoppedValue (fun j ω ↦ -bmExpMart θ (g j) ω) τ ω ∂wienerMeasure at h2
      rw [hneg0, hneg] at h2; linarith
    have hm2 := bmExpMart_martingale (2 * θ) hg_mono
    have hE2 := hm2.submartingale.expected_stoppedValue_mono hτ_st
      (isStoppingTime_const 𝒢 (2 ^ k)) hτ_le (fun _ ↦ le_rfl)
    have hsq_le : ∀ ω, (stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω) ^ 2 ≤
        Real.exp (θ ^ 2 * (t : ℝ)) *
          stoppedValue (fun j ω ↦ bmExpMart (2 * θ) (g j) ω) τ ω := fun ω ↦ by
      unfold stoppedValue bmExpMart
      have hgle : (g (τ ω).untopA : ℝ) ≤ (t : ℝ) := by
        dsimp [g, dyadicGrid]; push_cast
        exact mul_le_of_le_one_right (NNReal.coe_nonneg t)
          ((div_le_one (by positivity)).mpr (by exact_mod_cast min_le_right _ _))
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      push_cast; nlinarith [sq_nonneg θ, hgle]
    have hi_dom : Integrable (fun ω ↦ Real.exp (θ ^ 2 * (t : ℝ)) *
        stoppedValue (fun j ω ↦ bmExpMart (2 * θ) (g j) ω) τ ω) wienerMeasure := by
      have hdom_sum : Integrable (fun ω ↦ ∑ j ∈ Finset.range (2 ^ k + 1),
          bmExpMart (2 * θ) (g j) ω) wienerMeasure :=
        integrable_finsetSum _ fun j _ ↦ bmExpMart_integrable (2 * θ) (g j)
      refine (hdom_sum.const_mul (Real.exp (θ ^ 2 * (t : ℝ)))).mono'
        (((bmExpMart_stoppedValue_measurable (2 * θ) g (2 ^ k) hτ_le
          (dyadicHit_le_measurableSet b t k)).const_mul _).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by
          unfold stoppedValue bmExpMart
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
          exact Finset.single_le_sum (f := fun j ↦ bmExpMart (2 * θ) (g j) ω)
            (fun _ _ ↦ (Real.exp_pos _).le)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (withTop_untopA_le (hτ_le ω)))))
    have hst_int_sq : Integrable (fun ω ↦
        (stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω) ^ 2) wienerMeasure :=
      hi_dom.mono'
        ((bmExpMart_stoppedValue_measurable θ g (2 ^ k) hτ_le
          (dyadicHit_le_measurableSet b t k)).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hsq_le ω)
    have hE2_bd : ∫ ω, (stoppedValue (fun j ω ↦ bmExpMart θ (g j) ω) τ ω) ^ 2 ∂wienerMeasure ≤
        Real.exp (θ ^ 2 * (t : ℝ)) := by
      calc _ ≤ ∫ ω, Real.exp (θ ^ 2 * (t : ℝ)) *
              stoppedValue (fun j ω ↦ bmExpMart (2 * θ) (g j) ω) τ ω ∂wienerMeasure :=
            integral_mono hst_int_sq hi_dom hsq_le
        _ = Real.exp (θ ^ 2 * (t : ℝ)) *
              ∫ ω, stoppedValue (fun j ω ↦ bmExpMart (2 * θ) (g j) ω) τ ω ∂wienerMeasure :=
            integral_const_mul _ _
        _ ≤ Real.exp (θ ^ 2 * (t : ℝ)) *
              ∫ ω, stoppedValue (fun j ω ↦ bmExpMart (2 * θ) (g j) ω)
                (fun _ ↦ ((2 ^ k : ℕ) : WithTop ℕ)) ω ∂wienerMeasure :=
            mul_le_mul_of_nonneg_left hE2 (Real.exp_pos _).le
        _ = Real.exp (θ ^ 2 * (t : ℝ)) := by
            have h1' : ∫ ω, stoppedValue (fun j ω ↦ bmExpMart (2 * θ) (g j) ω)
                (fun _ ↦ ((2 ^ k : ℕ) : WithTop ℕ)) ω ∂wienerMeasure = 1 := by
              change ∫ ω, bmExpMart (2 * θ) (g (2 ^ k)) ω ∂wienerMeasure = 1
              exact bmExpMart_integral_eq_one (2 * θ) (g (2 ^ k))
            rw [h1', mul_one]
    exact ⟨hE1, hE2_bd⟩
  -- Part A (Upper bound): `∫ lapFn ≤ exp(-a * θ)` via Fatou on `k → ∞`, then `a' ↑ a`, `t → ∞`
  have hupper : ∫ ω, lapFn ω ∂wienerMeasure ≤ Real.exp (-a * θ) := by
    have hstep : ∀ (b : ℝ) (t : ℝ≥0), 0 < b → b < a → 0 < t →
        ∫ ω in {ω : C(ℝ≥0, ℝ) | bmHitTime a ω < (t : ℝ≥0∞)},
          Real.exp (-lam * (bmHitTime a ω).toReal) ∂wienerMeasure ≤ Real.exp (-b * θ) :=
      by
        intro b t hb hba ht
        let g : ℕ → ℕ → ℝ≥0 := dyadicGrid t
        let τ : ℕ → C(ℝ≥0, ℝ) → WithTop ℕ := dyadicHit b t
        let f : ℕ → C(ℝ≥0, ℝ) → ℝ≥0∞ := fun k ω ↦
          if bmHitTime a ω < (t : ℝ≥0∞) ∧ τ k ω < ((2 ^ k : ℕ) : WithTop ℕ)
          then ENNReal.ofReal (Real.exp (θ * b - lam * (g k (τ k ω).untopA : ℝ))) else 0
        have hfatou : ∫⁻ ω in {ω | bmHitTime a ω < (t : ℝ≥0∞)},
            ENNReal.ofReal (Real.exp (θ * b - lam * (bmHitTime a ω).toReal)) ∂wienerMeasure ≤
            liminf (fun k ↦ ∫⁻ ω, f k ω ∂wienerMeasure) atTop := by
          have hpt' : ∀ ω, bmHitTime a ω < (t : ℝ≥0∞) →
              ENNReal.ofReal (Real.exp (θ * b - lam * (bmHitTime a ω).toReal)) ≤
              liminf (fun k ↦ f k ω) atTop := by
            intro ω hlt
            have hfin : bmHitTime a ω ≠ ⊤ := hlt.ne_top
            have hbound_e : ∀ ε : ℝ, 0 < ε →
                ENNReal.ofReal (Real.exp (θ * b - lam * ((bmHitTime a ω).toReal + ε))) ≤
                liminf (fun k ↦ f k ω) atTop := by
              intro ε hε
              have hlt_s : bmHitTime a ω < ENNReal.ofReal ((bmHitTime a ω).toReal + ε / 2) := by
                conv_lhs => rw [← ENNReal.ofReal_toReal hfin]
                refine (ENNReal.ofReal_lt_ofReal_iff
                  (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg (half_pos hε))).mpr ?_
                exact lt_add_of_pos_right (bmHitTime a ω).toReal (half_pos hε)
              obtain ⟨s, hs⟩ := iInf_lt_iff.mp (lt_min hlt hlt_s)
              obtain ⟨has, hs_lt⟩ := iInf_lt_iff.mp hs
              have hst : (s : ℝ) < (t : ℝ) :=
                NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp (hs_lt.trans_le (min_le_left _ _)))
              have hs_le : (s : ℝ) ≤ (bmHitTime a ω).toReal + ε / 2 := by
                have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top
                  (hs_lt.le.trans (min_le_right _ _))
                rw [ENNReal.toReal_ofReal (by
                  linarith [hε, ENNReal.toReal_nonneg (a := bmHitTime a ω)])] at h1
                exact h1
              obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.mp
                (isOpen_lt continuous_const ω.continuous) s (hba.trans_le has)
              let η : ℝ := min r (min (ε / 2) ((t : ℝ) - (s : ℝ)))
              have hη_pos : 0 < η := lt_min hr (lt_min (half_pos hε) (sub_pos.mpr hst))
              obtain ⟨K, hK⟩ := exists_nat_gt ((t : ℝ) / η)
              refine le_liminf_of_le (by isBoundedDefault) (eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩)
              have ht_pos : 0 < (t : ℝ) := NNReal.coe_pos.mpr ht
              have h2p : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
              have h2k : (t : ℝ) / η < (2 ^ k : ℝ) := hK.trans_le (by
                have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
                exact le_trans this (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le))
              have hstep_lt : (t : ℝ) / (2 ^ k : ℝ) < η := by
                have := (div_lt_iff₀ hη_pos).mp h2k; rw [div_lt_iff₀ h2p]; linarith
              let i : ℕ := Nat.ceil ((s : ℝ) / (t : ℝ) * (2 ^ k : ℝ))
              have hi_lt : i < 2 ^ k := by
                have h1 : (i : ℝ) < (s : ℝ) / (t : ℝ) * (2 ^ k : ℝ) + 1 :=
                  Nat.ceil_lt_add_one (by positivity)
                have h2 : (t : ℝ) / (2 ^ k : ℝ) < (t : ℝ) - (s : ℝ) :=
                  hstep_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
                have := (div_lt_iff₀ h2p).mp h2
                exact_mod_cast (by nlinarith [div_mul_cancel₀ (s : ℝ) ht_pos.ne'] :
                  (i : ℝ) < (2 ^ k : ℝ))
              have hgi_ge : (s : ℝ) ≤ (g k i : ℝ) := by
                dsimp [g, dyadicGrid]; rw [min_eq_left (by exact_mod_cast hi_lt.le)]; push_cast
                calc (s : ℝ) = (t : ℝ) * (((s : ℝ) / (t : ℝ) * (2 ^ k : ℝ)) / (2 ^ k : ℝ)) := by
                      field_simp [ht_pos.ne', h2p.ne']
                  _ ≤ (t : ℝ) * ((i : ℝ) / (2 ^ k : ℝ)) :=
                      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Nat.le_ceil _) h2p.le)
                        ht_pos.le
              have hgi_lt : (g k i : ℝ) < (s : ℝ) + η := by
                dsimp [g, dyadicGrid]; rw [min_eq_left (by exact_mod_cast hi_lt.le)]; push_cast
                calc (t : ℝ) * ((i : ℝ) / (2 ^ k : ℝ))
                    < (t : ℝ) * (((s : ℝ) / (t : ℝ) * (2 ^ k : ℝ) + 1) / (2 ^ k : ℝ)) :=
                      mul_lt_mul_of_pos_left
                        (div_lt_div_of_pos_right (Nat.ceil_lt_add_one (by positivity)) h2p) ht_pos
                  _ = (s : ℝ) + (t : ℝ) / (2 ^ k : ℝ) := by field_simp [ht_pos.ne', h2p.ne']
                  _ < (s : ℝ) + η := by linarith
              have hbi : b ≤ ω (g k i) := (hrb (by
                rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hgi_ge)]
                exact (by linarith : (g k i : ℝ) - (s : ℝ) < η).trans_le (min_le_left _ _))).le
              have hτ_le_i : τ k ω ≤ (i : WithTop ℕ) := dyadicHit_le_of_hit hi_lt.le hbi
              have hτ_lt : τ k ω < ((2 ^ k : ℕ) : WithTop ℕ) :=
                hτ_le_i.trans_lt (by exact_mod_cast hi_lt)
              have hg_le_e : (g k (τ k ω).untopA : ℝ) ≤ (bmHitTime a ω).toReal + ε := by
                have hidx : (τ k ω).untopA ≤ i := withTop_untopA_le hτ_le_i
                have h1 : (g k (τ k ω).untopA : ℝ) ≤ (g k i : ℝ) :=
                  NNReal.coe_le_coe.mpr (mul_le_mul_of_nonneg_left
                    (div_le_div_of_nonneg_right (by exact_mod_cast min_le_min_right (2 ^ k) hidx)
                      (by positivity)) (by positivity))
                have hη_le : η ≤ ε / 2 :=
                  (min_le_right r (min (ε / 2) ((t : ℝ) - (s : ℝ)))).trans (min_le_left _ _)
                linarith
              simp only [f, hlt, hτ_lt, and_self, ↓reduceIte]
              exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith))
            have hlim : Tendsto (fun m : ℕ ↦ ENNReal.ofReal
                (Real.exp (θ * b - lam * ((bmHitTime a ω).toReal + ((m : ℝ) + 1)⁻¹)))) atTop
                (𝓝 (ENNReal.ofReal (Real.exp (θ * b - lam * (bmHitTime a ω).toReal)))) :=
              ENNReal.continuous_ofReal.continuousAt.tendsto.comp
                (Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.sub
                  (tendsto_const_nhds.mul (by
                    simpa [one_div] using (tendsto_const_nhds (x := (bmHitTime a ω).toReal)).add
                      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))))))
            exact le_of_tendsto' hlim fun m ↦ hbound_e _ (by positivity)
          rw [← lintegral_indicator (measurableSet_lt (bmHitTime_measurable ha) measurable_const)]
          have hf_m : ∀ k : ℕ, Measurable (f k) := fun k ↦ by
            have hτ_m : Measurable (τ k) := dyadicHit_measurable b t k
            have hg_m : Measurable (fun ω ↦ (g k (τ k ω).untopA : ℝ)) :=
              (measurable_of_countable (fun j : WithTop ℕ ↦ (g k j.untopA : ℝ))).comp hτ_m
            have hcond : MeasurableSet {ω | bmHitTime a ω < (t : ℝ≥0∞) ∧
                τ k ω < ((2 ^ k : ℕ) : WithTop ℕ)} :=
              (measurableSet_lt (bmHitTime_measurable ha) measurable_const).inter
                (measurableSet_lt hτ_m measurable_const)
            exact Measurable.ite hcond
              (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                (measurable_const.sub (measurable_const.mul hg_m))))
              measurable_const
          refine (lintegral_mono fun ω ↦ ?_).trans (lintegral_liminf_le' fun k ↦
            (hf_m k).aemeasurable)
          by_cases h : bmHitTime a ω < (t : ℝ≥0∞)
          · rw [Set.indicator_of_mem (show ω ∈ {ω | bmHitTime a ω < (t : ℝ≥0∞)} from h)]
            exact hpt' ω h
          · rw [Set.indicator_of_notMem (show ω ∉ {ω | bmHitTime a ω < (t : ℝ≥0∞)} from h)]
            exact bot_le
        have hle1 : ∀ k : ℕ, ∫⁻ ω, f k ω ∂wienerMeasure ≤ 1 := fun k ↦ by
          have hpt_le : ∀ ω, f k ω ≤
              ENNReal.ofReal (stoppedValue (fun j ω ↦ bmExpMart θ (g k j) ω) (τ k) ω) :=
            fun ω ↦ by
              dsimp [f]; split_ifs with h
              · refine ENNReal.ofReal_le_ofReal ?_
                unfold stoppedValue bmExpMart
                have hbi : b ≤ ω (g k (τ k ω).untopA) := by
                  rcases dyadicHit_mem b t k ω with htop | ⟨i, _, hieq, hbi⟩
                  · dsimp only [τ] at h; rw [Set.mem_singleton_iff.mp htop] at h
                    exact absurd h.2 (lt_irrefl _)
                  · dsimp only [τ, g]; rw [hieq]; exact hbi
                rw [hθ_sq]; exact Real.exp_le_exp.mpr (by nlinarith)
              · exact bot_le
          refine (lintegral_mono hpt_le).trans ?_
          have hint_st : Integrable (stoppedValue (fun j ω ↦ bmExpMart θ (g k j) ω) (τ k))
              wienerMeasure :=
            (integrable_finsetSum (Finset.range (2 ^ k + 1)) fun j _ ↦
              bmExpMart_integrable θ (g k j)).mono'
              (bmExpMart_stoppedValue_measurable θ (g k) (2 ^ k) (dyadicHit_le b t k)
                (dyadicHit_le_measurableSet b t k)).aestronglyMeasurable
              (ae_of_all _ fun ω ↦ by
                unfold stoppedValue bmExpMart
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                exact Finset.single_le_sum (f := fun j ↦ bmExpMart θ (g k j) ω)
                  (fun _ _ ↦ (Real.exp_pos _).le)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le
                    (withTop_untopA_le (dyadicHit_le b t k ω)))))
          rw [← ofReal_integral_eq_lintegral_ofReal hint_st
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), (host b t k).1, ENNReal.ofReal_one]
        have htot : ∫⁻ ω in {ω | bmHitTime a ω < (t : ℝ≥0∞)},
            ENNReal.ofReal (Real.exp (θ * b - lam * (bmHitTime a ω).toReal)) ∂wienerMeasure ≤ 1 :=
          hfatou.trans (liminf_le_of_le (by isBoundedDefault) fun _ h ↦
            let ⟨k, hk⟩ := h.exists; hk.trans (hle1 k))
        have hfac : ∀ ω, Real.exp (θ * b - lam * (bmHitTime a ω).toReal) =
            Real.exp (θ * b) * Real.exp (-lam * (bmHitTime a ω).toReal) := fun ω ↦ by
          rw [← Real.exp_add]; congr 1; ring
        have hreal : Real.exp (θ * b) * ∫ ω in {ω | bmHitTime a ω < (t : ℝ≥0∞)},
            Real.exp (-lam * (bmHitTime a ω).toReal) ∂wienerMeasure ≤ 1 := by
          have hi : IntegrableOn (fun ω ↦ Real.exp (-lam * (bmHitTime a ω).toReal))
              {ω | bmHitTime a ω < (t : ℝ≥0∞)} wienerMeasure :=
            (integrable_const (1 : ℝ)).restrict.mono'
              (Real.continuous_exp.measurable.comp
                (measurable_const.mul
              (bmHitTime_measurable ha).ennreal_toReal)).aestronglyMeasurable
              (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                exact Real.exp_le_one_iff.mpr
                  (by nlinarith [ENNReal.toReal_nonneg (a := bmHitTime a ω)]))
          rw [← integral_const_mul]
          have hof := ofReal_integral_eq_lintegral_ofReal (hi.const_mul (Real.exp (θ * b)))
            (ae_of_all _ fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
          rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one, hof]
          simpa [hfac] using htot
        calc _ ≤ (Real.exp (θ * b))⁻¹ * 1 :=
              (le_inv_mul_iff₀ (Real.exp_pos _)).mpr (by simpa using hreal)
          _ = Real.exp (-b * θ) := by rw [mul_one, ← Real.exp_neg]; congr 1; ring
    have hlim_t : ∀ n : ℕ, ∫ ω in {ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)},
        Real.exp (-lam * (bmHitTime a ω).toReal) ∂wienerMeasure ≤ Real.exp (-a * θ) := fun n ↦ by
      have hseq : ∀ m : ℕ, ∫ ω in {ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)},
          Real.exp (-lam * (bmHitTime a ω).toReal) ∂wienerMeasure ≤
          Real.exp (-(a * (1 - ((m : ℝ) + 2)⁻¹)) * θ) := fun m ↦ by
        by_cases hn0 : n = 0
        · subst hn0; simp [(Real.exp_pos _).le]
        · exact hstep (a * (1 - ((m : ℝ) + 2)⁻¹)) (n : ℝ≥0)
            (mul_pos ha (by
              have := inv_lt_one_of_one_lt₀ (by linarith : (1 : ℝ) < (m : ℝ) + 2); linarith))
            (by nlinarith [show (0 : ℝ) < ((m : ℝ) + 2)⁻¹ by positivity])
            (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
      have h0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun m ↦ by simp [one_div]; ring_nf
      have hlim : Tendsto (fun m : ℕ ↦ Real.exp (-(a * (1 - ((m : ℝ) + 2)⁻¹)) * θ))
          atTop (𝓝 (Real.exp (-a * θ))) := by
        have h1 : Tendsto (fun m : ℕ ↦ -(a * (1 - ((m : ℝ) + 2)⁻¹)) * θ)
            atTop (𝓝 (-a * θ)) := by
          simpa using ((((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul a).neg).mul_const θ
        exact Real.continuous_exp.continuousAt.tendsto.comp h1
      exact ge_of_tendsto' hlim hseq
    have hconv : Tendsto (fun n : ℕ ↦ ∫ ω in {ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)},
        Real.exp (-lam * (bmHitTime a ω).toReal) ∂wienerMeasure) atTop
        (𝓝 (∫ ω, lapFn ω ∂wienerMeasure)) := by
      have hrew : ∀ n : ℕ, ∫ ω in {ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)},
          Real.exp (-lam * (bmHitTime a ω).toReal) ∂wienerMeasure =
          ∫ ω, ({ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)}).indicator
            (fun ω ↦ Real.exp (-lam * (bmHitTime a ω).toReal)) ω ∂wienerMeasure := fun n ↦
        (integral_indicator (measurableSet_lt (bmHitTime_measurable ha) measurable_const)).symm
      simp_rw [hrew]
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
        (fun n ↦ (Real.continuous_exp.measurable.comp
          (measurable_const.mul (bmHitTime_measurable ha).ennreal_toReal)).indicator
          (measurableSet_lt (bmHitTime_measurable ha) measurable_const) |>.aestronglyMeasurable)
        (integrable_const 1)
        (fun n ↦ ae_of_all _ fun ω ↦ by
          by_cases h : bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)
          · rw [Set.indicator_of_mem (show ω ∈ {ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)} from h),
              Real.norm_of_nonneg (Real.exp_pos _).le]
            exact Real.exp_le_one_iff.mpr
              (by nlinarith [ENNReal.toReal_nonneg (a := bmHitTime a ω)])
          · rw [Set.indicator_of_notMem
              (show ω ∉ {ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)} from h)]
            simp)
        (ae_of_all _ fun ω ↦ by
          dsimp [lapFn]
          by_cases htop : bmHitTime a ω = ⊤
          · simp [htop]
          · obtain ⟨N, hN⟩ := exists_nat_gt (bmHitTime a ω).toReal
            refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
            have hlt : bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞) := by
              rw [← ENNReal.ofReal_toReal htop]
              calc ENNReal.ofReal (bmHitTime a ω).toReal
                  < ENNReal.ofReal (n : ℝ) := (ENNReal.ofReal_lt_ofReal_iff
                      (lt_of_le_of_lt ENNReal.toReal_nonneg
                        (hN.trans_le (by exact_mod_cast hn)))).mpr
                    (hN.trans_le (by exact_mod_cast hn))
                _ = ((n : ℝ≥0) : ℝ≥0∞) := by simp [ENNReal.ofReal_natCast]
            simp only [htop, ↓reduceIte]
            exact Set.indicator_of_mem
              (show ω ∈ {ω | bmHitTime a ω < ((n : ℝ≥0) : ℝ≥0∞)} from hlt) _)
    exact le_of_tendsto' hconv hlim_t
  -- Part B (Lower bound): `exp(-a * θ) ≤ ∫ lapFn` via `L²` bound + countable osc + `t → ∞`
  have hlower : Real.exp (-a * θ) ≤ ∫ ω, lapFn ω ∂wienerMeasure := by
    have hstep_t : ∀ (t : ℝ≥0), 0 < t →
        1 ≤ Real.exp (θ * a) * ∫ ω, lapFn ω ∂wienerMeasure + Real.exp (θ * a - lam * (t : ℝ)) :=
      by
        intro t ht
        let g : ℕ → ℕ → ℝ≥0 := dyadicGrid t
        let τ : ℕ → C(ℝ≥0, ℝ) → WithTop ℕ := dyadicHit a t
        -- Countable rational oscillation modulus on `[0, t]` (automatically measurable & antitone!)
        let osc : ℕ → C(ℝ≥0, ℝ) → ℝ := fun k ω ↦
          ⨆ p : ℚ≥0 × ℚ≥0,
            if (p.1 : ℝ≥0) ≤ t ∧ (p.2 : ℝ≥0) ≤ t ∧
                dist (p.1 : ℝ≥0) (p.2 : ℝ≥0) ≤ ((t : ℝ) + 1) / (2 ^ k : ℝ)
            then |ω (p.1 : ℝ≥0) - ω (p.2 : ℝ≥0)| else 0
        have : Countable ℚ≥0 :=
          Function.Injective.countable (f := fun q : ℚ≥0 ↦ (q : ℚ)) NNRat.coe_injective
        have hosc_meas : ∀ k, Measurable (osc k) := fun k ↦
          Measurable.iSup fun p ↦ by
            by_cases hp : (p.1 : ℝ≥0) ≤ t ∧ (p.2 : ℝ≥0) ≤ t ∧
                dist (p.1 : ℝ≥0) (p.2 : ℝ≥0) ≤ ((t : ℝ) + 1) / (2 ^ k : ℝ)
            · have hm : Measurable fun ω : C(ℝ≥0, ℝ) ↦ |ω (p.1 : ℝ≥0) - ω (p.2 : ℝ≥0)| :=
                (continuous_abs.comp ((continuous_eval_const (p.1 : ℝ≥0)).sub
                  (continuous_eval_const (p.2 : ℝ≥0)))).measurable
              simpa only [hp, and_self, ↓reduceIte] using hm
            · simpa only [hp, ↓reduceIte] using
                (measurable_const : Measurable fun _ : C(ℝ≥0, ℝ) ↦ (0 : ℝ))
        have hosc_bdd : ∀ k (ω : C(ℝ≥0, ℝ)), BddAbove (Set.range fun p : ℚ≥0 × ℚ≥0 ↦
            if (p.1 : ℝ≥0) ≤ t ∧ (p.2 : ℝ≥0) ≤ t ∧
                dist (p.1 : ℝ≥0) (p.2 : ℝ≥0) ≤ ((t : ℝ) + 1) / (2 ^ k : ℝ)
            then |ω (p.1 : ℝ≥0) - ω (p.2 : ℝ≥0)| else 0) := fun k ω ↦ by
          obtain ⟨M, _, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
            ⟨0, bot_le, bot_le⟩ ω.continuous.abs.continuousOn
          refine ⟨2 * |ω M|, ?_⟩
          rintro _ ⟨p, rfl⟩
          dsimp only; split_ifs with hp
          · exact (abs_sub _ _).trans (by
              have h1 : |ω (p.1 : ℝ≥0)| ≤ |ω M| := hM ⟨bot_le, hp.1⟩
              have h2 : |ω (p.2 : ℝ≥0)| ≤ |ω M| := hM ⟨bot_le, hp.2.1⟩
              linarith)
          · positivity
        have hosc_nn : ∀ k ω, 0 ≤ osc k ω := fun k ω ↦
          le_ciSup_of_le (hosc_bdd k ω) (0, 0) (by simp)
        have hosc_ge_pts : ∀ k (ω : C(ℝ≥0, ℝ)) (u v : ℝ≥0),
            u ∈ Set.Icc 0 t → v ∈ Set.Icc 0 t → dist u v ≤ (t : ℝ) / (2 ^ k : ℝ) →
            |ω u - ω v| ≤ osc k ω := by
          intro k ω u v hu hv hduv
          have happrox : ∀ m : ℕ, |ω u - ω v| - 2 * ((m : ℝ) + 1)⁻¹ ≤ osc k ω := by
            intro m
            have huc := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
                ω.continuous.continuousOn
            obtain ⟨η, hη, hηb⟩ := Metric.uniformContinuousOn_iff.mp huc
              ((m : ℝ) + 1)⁻¹ (by positivity)
            let δ : ℝ := min η (((2 ^ k : ℝ))⁻¹ / 4)
            have hδ : 0 < δ := lt_min hη (by positivity)
            have hex_q : ∀ w ∈ Set.Icc (0 : ℝ≥0) t, ∃ q : ℚ≥0,
                (q : ℝ≥0) ≤ t ∧ dist (q : ℝ≥0) w < δ := fun w hw ↦ by
              by_cases hw0 : w = 0
              · subst hw0; exact ⟨0, by simp, by simpa⟩
              · obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
                  (show max 0 ((w : ℝ) - δ) < (w : ℝ) from max_lt (NNReal.coe_pos.mpr
                    (pos_iff_ne_zero.mpr hw0)) (by linarith))
                have hqnn : (0 : ℚ) ≤ q := by
                  exact_mod_cast (le_max_left (0 : ℝ) ((w : ℝ) - δ)).trans hq1.le
                let qr : ℚ≥0 := ⟨q, hqnn⟩
                have hqr_coe : ((qr : ℝ≥0) : ℝ) = (q : ℝ) := by
                  have h1 : (qr : ℚ) = (qr.num : ℚ) / (qr.den : ℚ) := NNRat.cast_def qr
                  have h2 : (q : ℝ) = ((qr : ℚ) : ℝ) := rfl
                  rw [h2, h1, NNRat.cast_def]; push_cast; rfl
                refine ⟨qr, NNReal.coe_le_coe.mp (hqr_coe.trans_le
                  (hq2.le.trans (NNReal.coe_le_coe.mpr hw.2))), ?_⟩
                rw [NNReal.dist_eq, hqr_coe]
                have hq_gt : (w : ℝ) - δ < (q : ℝ) := (le_max_right _ _).trans_lt hq1
                rw [abs_of_nonpos (sub_nonpos.mpr hq2.le)]; linarith
            obtain ⟨q₁, hq₁t, hq₁d⟩ := hex_q u hu
            obtain ⟨q₂, hq₂t, hq₂d⟩ := hex_q v hv
            have hdist_q : dist (q₁ : ℝ≥0) (q₂ : ℝ≥0) ≤ ((t : ℝ) + 1) / (2 ^ k : ℝ) := by
              have htri : dist (q₁ : ℝ≥0) (q₂ : ℝ≥0) ≤
                  dist (q₁ : ℝ≥0) u + dist u v + dist (q₂ : ℝ≥0) v := by
                calc dist (q₁ : ℝ≥0) (q₂ : ℝ≥0)
                    ≤ dist (q₁ : ℝ≥0) u + dist u (q₂ : ℝ≥0) := dist_triangle _ _ _
                  _ ≤ dist (q₁ : ℝ≥0) u + (dist u v + dist v (q₂ : ℝ≥0)) := by
                      gcongr; exact dist_triangle _ _ _
                  _ = _ := by rw [dist_comm v (q₂ : ℝ≥0)]; ring
              have h1 : dist (q₁ : ℝ≥0) u < ((2 ^ k : ℝ))⁻¹ / 4 := hq₁d.trans_le (min_le_right _ _)
              have h2 : dist (q₂ : ℝ≥0) v < ((2 ^ k : ℝ))⁻¹ / 4 := hq₂d.trans_le (min_le_right _ _)
              have hsp : ((t : ℝ) + 1) / (2 ^ k : ℝ) =
                  (t : ℝ) / (2 ^ k : ℝ) + ((2 ^ k : ℝ))⁻¹ :=
                by ring
              linarith [show (0 : ℝ) < ((2 ^ k : ℝ))⁻¹ by positivity]
            have hosc_q : |ω (q₁ : ℝ≥0) - ω (q₂ : ℝ≥0)| ≤ osc k ω :=
              le_ciSup_of_le (hosc_bdd k ω) (q₁, q₂) (by simp [hq₁t, hq₂t, hdist_q])
            have he1 : |ω u - ω (q₁ : ℝ≥0)| < ((m : ℝ) + 1)⁻¹ := by
              simpa [Real.dist_eq, abs_sub_comm] using
                hηb (q₁ : ℝ≥0) ⟨bot_le, hq₁t⟩ u hu (hq₁d.trans_le (min_le_left _ _))
            have he2 : |ω v - ω (q₂ : ℝ≥0)| < ((m : ℝ) + 1)⁻¹ := by
              simpa [Real.dist_eq, abs_sub_comm] using
                hηb (q₂ : ℝ≥0) ⟨bot_le, hq₂t⟩ v hv (hq₂d.trans_le (min_le_left _ _))
            have htri_ω : |ω u - ω v| ≤
                |ω u - ω (q₁ : ℝ≥0)| + |ω (q₁ : ℝ≥0) - ω (q₂ : ℝ≥0)| + |ω (q₂ : ℝ≥0) - ω v| := by
              linarith [abs_sub_le (ω u) (ω (q₁ : ℝ≥0)) (ω v),
                abs_sub_le (ω (q₁ : ℝ≥0)) (ω (q₂ : ℝ≥0)) (ω v)]
            rw [abs_sub_comm (ω (q₂ : ℝ≥0)) (ω v)] at htri_ω; linarith
          exact le_of_tendsto' (by
            simpa [one_div] using (tendsto_const_nhds (x := |ω u - ω v|)).sub
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2)) happrox
        have hosc_bd : ∀ k (ω : C(ℝ≥0, ℝ)), ω 0 = 0 →
            stoppedValue (fun j ω ↦ bmExpMart θ (g k j) ω) (τ k) ω ≤
            (if bmHitTime a ω ≤ (t : ℝ≥0∞) then Real.exp (θ * (a + osc k ω)) * lapFn ω
             else Real.exp (θ * a - lam * (t : ℝ))) := fun k ω hω0 ↦ by
          by_cases hhit : ∃ i : ℕ, i ≤ 2 ^ k ∧ a ≤ ω (g k i)
          · have hmem := dyadicHit_mem a t k ω
            obtain ⟨i₀, hi₀, hai₀⟩ := hhit
            have hτ_le_i₀ : τ k ω ≤ (i₀ : WithTop ℕ) := dyadicHit_le_of_hit hi₀ hai₀
            have hres : ∃ i : ℕ, i ≤ 2 ^ k ∧ τ k ω = (i : WithTop ℕ) ∧ a ≤ ω (g k i) := by
              rcases hmem with htop | h
              · dsimp only [τ] at hτ_le_i₀ ⊢; rw [Set.mem_singleton_iff.mp htop] at hτ_le_i₀
                have h2eq : i₀ = 2 ^ k := le_antisymm hi₀ (WithTop.coe_le_coe.mp hτ_le_i₀)
                exact ⟨2 ^ k, le_rfl, Set.mem_singleton_iff.mp htop, h2eq ▸ hai₀⟩
              · exact h
            obtain ⟨i, hi_le, hieq, hai⟩ := hres
            have hgi_le_t : g k i ≤ t := mul_le_of_le_one_right (by positivity)
              ((div_le_one (by positivity)).mpr (by exact_mod_cast min_le_right i (2 ^ k)))
            have hT_le_gi : bmHitTime a ω ≤ (g k i : ℝ≥0∞) := bmHitTime_le_of_le hai
            have hT_le_t : bmHitTime a ω ≤ (t : ℝ≥0∞) :=
              hT_le_gi.trans (ENNReal.coe_le_coe.mpr hgi_le_t)
            have hT_ne : bmHitTime a ω ≠ ⊤ := (hT_le_t.trans_lt ENNReal.coe_lt_top).ne
            have hT_real : (bmHitTime a ω).toReal ≤ (g k i : ℝ) := by
              simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hT_le_gi
            have hω_le : ω (g k i) ≤ a + osc k ω := by
              by_cases hi0 : i = 0
              · subst hi0; simp [g, dyadicGrid, hω0] at hai; linarith
              · have hprev_lt : ω (g k (i - 1)) < a := by
                  by_contra hge; push Not at hge
                  have hle_prev : τ k ω ≤ ((i - 1 : ℕ) : WithTop ℕ) :=
                    dyadicHit_le_of_hit ((Nat.sub_le i 1).trans hi_le) hge
                  rw [hieq] at hle_prev
                  have : i ≤ i - 1 := WithTop.coe_le_coe.mp hle_prev
                  omega
                have hdist : dist (g k i) (g k (i - 1)) ≤ (t : ℝ) / (2 ^ k : ℝ) := by
                  rw [NNReal.dist_eq]; dsimp [g, dyadicGrid]
                  rw [min_eq_left (by exact_mod_cast hi_le),
                    min_eq_left (by exact_mod_cast (Nat.sub_le i 1).trans hi_le)]; push_cast
                  rw [NNReal.coe_sub (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hi0)]
                  push_cast
                  rw [show (t : ℝ) * ((i : ℝ) / (2 ^ k : ℝ)) -
                      (t : ℝ) * (((i : ℝ) - 1) / (2 ^ k : ℝ)) =
                      (t : ℝ) / (2 ^ k : ℝ) by ring,
                    abs_of_nonneg (by positivity)]
                have hosc_ge := hosc_ge_pts k ω (g k i) (g k (i - 1))
                  ⟨bot_le, hgi_le_t⟩
                  ⟨bot_le, mul_le_of_le_one_right (by positivity)
                    ((div_le_one (by positivity)).mpr
                      (by exact_mod_cast min_le_right (i - 1) (2 ^ k)))⟩ hdist
                linarith [le_abs_self (ω (g k i) - ω (g k (i - 1))), hosc_ge, hprev_lt]
            simp only [hT_le_t, ↓reduceIte, lapFn, hT_ne]
            unfold stoppedValue bmExpMart
            rw [hieq, hθ_sq, ← Real.exp_add]
            change Real.exp (θ * ω (g k i) - lam * (g k i : ℝ)) ≤
              Real.exp (θ * (a + osc k ω) + -lam * (bmHitTime a ω).toReal)
            exact Real.exp_le_exp.mpr (by nlinarith)
          · push Not at hhit
            have hτ_eq : τ k ω = ((2 ^ k : ℕ) : WithTop ℕ) :=
              le_antisymm (dyadicHit_le a t k ω)
                (le_csInf ⟨((2 ^ k : ℕ) : WithTop ℕ), Set.mem_union_left _ (Set.mem_singleton _)⟩
                  fun j hj ↦ by
                    rcases hj with htop | ⟨i, hi, _, hai⟩
                    · rw [Set.mem_singleton_iff.mp htop]
                    · exact absurd hai (not_le_of_gt (hhit i hi)))
            have hg2 : g k (2 ^ k) = t := by
              dsimp [g, dyadicGrid]
              rw [show ((2 ^ k : ℕ) : ℝ≥0) = (2 ^ k : ℝ≥0) by push_cast; rfl,
                min_self, div_self (by positivity : (2 ^ k : ℝ≥0) ≠ 0), mul_one]
            have hgt : g k (τ k ω).untopA = t := by
              rw [hτ_eq]; exact hg2
            have hωt_lt : ω t < a := by
              have hlt' := hhit (2 ^ k) le_rfl
              rwa [hg2] at hlt'
            split_ifs with hT
            · have hT_ne : bmHitTime a ω ≠ ⊤ := (hT.trans_lt ENNReal.coe_lt_top).ne
              have hT_le_t : (bmHitTime a ω).toReal ≤ (t : ℝ) := by
                simpa using ENNReal.toReal_mono ENNReal.coe_ne_top hT
              dsimp only [stoppedValue, bmExpMart]; rw [hgt, hθ_sq]
              simp only [lapFn, hT_ne, ↓reduceIte, ← Real.exp_add]
              exact Real.exp_le_exp.mpr (by nlinarith [hosc_nn k ω, hωt_lt])
            · dsimp only [stoppedValue, bmExpMart]; rw [hgt, hθ_sq]
              exact Real.exp_le_exp.mpr (by nlinarith [hωt_lt])
        have hδ_bound : ∀ δ > 0,
            1 ≤ Real.exp (θ * (a + δ)) * ∫ ω, lapFn ω ∂wienerMeasure +
              Real.exp (θ * a - lam * (t : ℝ)) := by
          intro δ hδ
          have hlim_osc : Tendsto (fun k : ℕ ↦ wienerMeasure {ω | δ < osc k ω}) atTop (𝓝 0) := by
            have hsub_u : ∀ ω : C(ℝ≥0, ℝ), ∀ᶠ k in atTop, osc k ω ≤ δ := by
              intro ω
              have huc :=
                (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
                ω.continuous.continuousOn
              obtain ⟨η, hη, hηb⟩ := Metric.uniformContinuousOn_iff.mp huc δ hδ
              obtain ⟨K, hK⟩ := exists_nat_gt (((t : ℝ) + 1) / η)
              filter_upwards [eventually_ge_atTop K] with k hk
              have hstep_lt : ((t : ℝ) + 1) / (2 ^ k : ℝ) < η := by
                have h2k : ((t : ℝ) + 1) / η < (2 ^ k : ℝ) := hK.trans_le (by
                  have : (K : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
                  exact le_trans this (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le))
                have := (div_lt_iff₀ hη).mp h2k
                rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (2 ^ k : ℝ))]; linarith
              refine ciSup_le fun p ↦ ?_
              split_ifs with hp
              · have h := hηb (p.1 : ℝ≥0) ⟨bot_le, hp.1⟩ (p.2 : ℝ≥0) ⟨bot_le, hp.2.1⟩
                  (hp.2.2.trans_lt hstep_lt)
                rw [Real.dist_eq] at h; exact h.le
              · exact hδ.le
            have hanti : Antitone fun k : ℕ ↦ {ω : C(ℝ≥0, ℝ) | δ < osc k ω} :=
              fun k₁ k₂ hk ω hω ↦ by
                change δ < osc k₂ ω at hω
                change δ < osc k₁ ω
                refine hω.trans_le (ciSup_le fun p ↦ ?_)
                split_ifs with hp
                · have hle : ((t : ℝ) + 1) / (2 ^ k₂ : ℝ) ≤ ((t : ℝ) + 1) / (2 ^ k₁ : ℝ) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity)
                      (pow_le_pow_right₀ (by norm_num) hk)
                  exact le_ciSup_of_le (hosc_bdd k₁ ω) p
                    (by simp only [hp.1, hp.2.1, hp.2.2.trans hle, and_self, ↓reduceIte]; rfl)
                · exact hosc_nn k₁ ω
            have hemp : (⋂ k : ℕ, {ω : C(ℝ≥0, ℝ) | δ < osc k ω}) = ∅ := by
              ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
                iff_false, not_forall, not_lt]
              exact (hsub_u ω).exists
            have hlim := tendsto_measure_iInter_atTop
              (fun k ↦ (measurableSet_lt measurable_const (hosc_meas k)).nullMeasurableSet)
              hanti ⟨0, measure_ne_top wienerMeasure _⟩
            rw [hemp, measure_empty] at hlim; exact hlim
          have htail_k : ∀ k : ℕ, 1 ≤ Real.exp (θ * (a + δ)) * ∫ ω, lapFn ω ∂wienerMeasure +
              Real.exp (θ * a - lam * (t : ℝ)) +
              Real.sqrt (Real.exp (θ ^ 2 * (t : ℝ))) *
                Real.sqrt (wienerMeasure {ω | δ < osc k ω}).toReal := fun k ↦ by
            have ⟨hE1, hE2⟩ := host a t k
            let M := stoppedValue (fun j ω ↦ bmExpMart θ (g k j) ω) (τ k)
            let Bset : Set C(ℝ≥0, ℝ) := {ω | δ < osc k ω}
            have hBm : MeasurableSet Bset := measurableSet_lt measurable_const (hosc_meas k)
            have hM_sm : AEStronglyMeasurable M wienerMeasure :=
              (bmExpMart_stoppedValue_measurable θ (g k) (2 ^ k) (dyadicHit_le a t k)
                (dyadicHit_le_measurableSet a t k)).aestronglyMeasurable
            have hM_int : Integrable M wienerMeasure :=
              (integrable_finsetSum (Finset.range (2 ^ k + 1)) fun j _ ↦
                bmExpMart_integrable θ (g k j)).mono' hM_sm (ae_of_all _ fun ω ↦ by
                  dsimp only [M, stoppedValue, bmExpMart]
                  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
                  exact Finset.single_le_sum (f := fun j ↦ bmExpMart θ (g k j) ω)
                    (fun _ _ ↦ (Real.exp_pos _).le)
                    (Finset.mem_range.mpr (Nat.lt_succ_of_le
                      (withTop_untopA_le (dyadicHit_le a t k ω)))))
            have hM_sq_int : Integrable (fun ω ↦ M ω ^ 2) wienerMeasure := by
              have hdom := (integrable_finsetSum (Finset.range (2 ^ k + 1)) fun j _ ↦
                bmExpMart_integrable (2 * θ) (g k j)).const_mul (Real.exp (θ ^ 2 * (t : ℝ)))
              refine hdom.mono' (hM_sm.pow 2) (ae_of_all _ fun ω ↦ ?_)
              rw [Real.norm_of_nonneg (sq_nonneg _)]
              have hgle : (g k (τ k ω).untopA : ℝ) ≤ (t : ℝ) := by
                dsimp [g, dyadicGrid]; push_cast
                exact mul_le_of_le_one_right (NNReal.coe_nonneg t)
                  ((div_le_one (by positivity)).mpr (by exact_mod_cast min_le_right _ _))
              have hsq : M ω ^ 2 ≤ Real.exp (θ ^ 2 * (t : ℝ)) *
                  bmExpMart (2 * θ) (g k (τ k ω).untopA) ω := by
                dsimp [M, stoppedValue, bmExpMart]; rw [← Real.exp_nat_mul, ← Real.exp_add]
                refine Real.exp_le_exp.mpr ?_; push_cast; nlinarith [sq_nonneg θ, hgle]
              exact hsq.trans (mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (f := fun j ↦ bmExpMart (2 * θ) (g k j) ω)
                  (fun _ _ ↦ (Real.exp_pos _).le)
                  (Finset.mem_range.mpr (Nat.lt_succ_of_le
                    (withTop_untopA_le (dyadicHit_le a t k ω))))) (Real.exp_pos _).le)
            have hgood : ∫ ω in Bsetᶜ, M ω ∂wienerMeasure ≤
                Real.exp (θ * (a + δ)) * ∫ ω, lapFn ω ∂wienerMeasure +
                Real.exp (θ * a - lam * (t : ℝ)) := by
              have hpt : ∀ᵐ ω ∂(wienerMeasure.restrict Bsetᶜ),
                  M ω ≤ Real.exp (θ * (a + δ)) * lapFn ω +
                    Real.exp (θ * a - lam * (t : ℝ)) := by
                filter_upwards [ae_restrict_of_ae hl_wiener_eval_zero_ae,
                  ae_restrict_mem hBm.compl] with ω hω0 hωc
                have hle_δ : osc k ω ≤ δ := not_lt.mp hωc
                have h := hosc_bd k ω hω0
                split_ifs at h with hT
                · exact h.trans (le_add_of_le_of_nonneg
                    (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith))
                      (by dsimp [lapFn]; split_ifs <;> positivity)) (Real.exp_pos _).le)
                · exact h.trans (le_add_of_nonneg_left
                    (mul_nonneg (Real.exp_pos _).le
                      (by dsimp [lapFn]; split_ifs <;> positivity)))
              refine (integral_mono_ae hM_int.restrict
                ((hlap_int.const_mul _).add (integrable_const _)).restrict hpt).trans ?_
              exact setIntegral_le_integral
                ((hlap_int.const_mul _).add (integrable_const _))
                (ae_of_all _ fun _ ↦ add_nonneg
                  (mul_nonneg (Real.exp_pos _).le
                    (by dsimp [lapFn]; split_ifs <;> positivity)) (Real.exp_pos _).le)
                |>.trans_eq (by
                  change ∫ ω, Real.exp (θ * (a + δ)) * lapFn ω +
                    Real.exp (θ * a - lam * (t : ℝ)) ∂wienerMeasure = _
                  rw [integral_add (hlap_int.const_mul _) (integrable_const _),
                    integral_const_mul, integral_const]; simp)
            have hbad : ∫ ω in Bset, M ω ∂wienerMeasure ≤
                Real.sqrt (Real.exp (θ ^ 2 * (t : ℝ))) *
                  Real.sqrt (wienerMeasure Bset).toReal := by
              have hconj : Real.HolderConjugate (2 : ℝ) 2 :=
                Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩
              have hM_lp : MemLp M (ENNReal.ofReal 2) wienerMeasure := by
                rw [ENNReal.ofReal_ofNat]; exact (memLp_two_iff_integrable_sq hM_sm).mpr hM_sq_int
              have hI_lp : MemLp (Bset.indicator fun _ ↦ (1 : ℝ)) (ENNReal.ofReal 2)
                  wienerMeasure := by
                rw [ENNReal.ofReal_ofNat]
                refine (memLp_two_iff_integrable_sq
                  (aestronglyMeasurable_const.indicator hBm)).mpr ?_
                exact (integrable_const (1 : ℝ)).mono'
                  ((aestronglyMeasurable_const.indicator hBm).pow 2)
                  (ae_of_all _ fun ω ↦ by
                    by_cases h : ω ∈ Bset <;> simp [Set.indicator, h])
              have hcs := integral_mul_le_Lp_mul_Lq_of_nonneg hconj
                (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
                (ae_of_all _ fun ω ↦ by by_cases h : ω ∈ Bset <;> simp [Set.indicator, h])
                hM_lp hI_lp
              have hlhs : ∫ ω, M ω * Bset.indicator (fun _ ↦ (1 : ℝ)) ω ∂wienerMeasure =
                  ∫ ω in Bset, M ω ∂wienerMeasure := by
                rw [← integral_indicator hBm]; congr 1; funext ω
                by_cases h : ω ∈ Bset <;> simp [Set.indicator, h]
              have hrhs2 : ∫ ω, (Bset.indicator (fun _ ↦ (1 : ℝ)) ω) ^ (2 : ℝ) ∂wienerMeasure =
                  (wienerMeasure Bset).toReal := by
                have heq : (fun ω ↦ (Bset.indicator (fun _ ↦ (1 : ℝ)) ω) ^ (2 : ℝ)) =
                    Bset.indicator (fun _ ↦ (1 : ℝ)) := funext fun ω ↦ by
                  by_cases h : ω ∈ Bset <;> simp [Set.indicator, h]
                rw [heq, integral_indicator hBm, setIntegral_const, smul_eq_mul, mul_one,
                  Measure.real]
              change ∫ ω, M ω * Bset.indicator (fun _ ↦ (1 : ℝ)) ω ∂wienerMeasure ≤
                (∫ ω, M ω ^ (2 : ℝ) ∂wienerMeasure) ^ (1 / (2 : ℝ)) *
                (∫ ω, Bset.indicator (fun _ ↦ (1 : ℝ)) ω ^ (2 : ℝ) ∂wienerMeasure) ^ (1 / (2 : ℝ))
                at hcs
              rw [hlhs, hrhs2] at hcs
              have hm1 : (∫ ω, M ω ^ (2 : ℝ) ∂wienerMeasure) ^ (1 / 2 : ℝ) ≤
                  Real.sqrt (Real.exp (θ ^ 2 * (t : ℝ))) := by
                rw [← Real.sqrt_eq_rpow]
                refine Real.sqrt_le_sqrt ?_
                have : (fun ω ↦ M ω ^ (2 : ℝ)) = fun ω ↦ M ω ^ 2 :=
                  funext fun ω ↦ by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
                rw [this]; exact hE2
              simp_rw [← Real.sqrt_eq_rpow] at hcs
              have hm1' : Real.sqrt (∫ ω, M ω ^ (2 : ℝ) ∂wienerMeasure) ≤
                  Real.sqrt (Real.exp (θ ^ 2 * (t : ℝ))) := by
                rwa [Real.sqrt_eq_rpow]
              exact hcs.trans (mul_le_mul_of_nonneg_right hm1' (Real.sqrt_nonneg _))
            have hsplit : ∫ ω, M ω ∂wienerMeasure =
                (∫ ω in Bset, M ω ∂wienerMeasure) + ∫ ω in Bsetᶜ, M ω ∂wienerMeasure :=
              (integral_add_compl hBm hM_int).symm
            linarith [hE1, hsplit, hgood, hbad]
          have hlim_rhs : Tendsto (fun k : ℕ ↦
              Real.exp (θ * (a + δ)) * ∫ ω, lapFn ω ∂wienerMeasure +
              Real.exp (θ * a - lam * (t : ℝ)) +
              Real.sqrt (Real.exp (θ ^ 2 * (t : ℝ))) *
                Real.sqrt (wienerMeasure {ω | δ < osc k ω}).toReal) atTop
              (𝓝 (Real.exp (θ * (a + δ)) * ∫ ω, lapFn ω ∂wienerMeasure +
                Real.exp (θ * a - lam * (t : ℝ)))) := by
            have ht0 : Tendsto (fun k : ℕ ↦ (wienerMeasure {ω | δ < osc k ω}).toReal) atTop
                (𝓝 0) := by
              have ht := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hlim_osc
              simpa only [Function.comp_def, ENNReal.toReal_zero] using ht
            simpa using tendsto_const_nhds.add
              ((ht0.sqrt).const_mul (Real.sqrt (Real.exp (θ ^ 2 * (t : ℝ)))))
          exact ge_of_tendsto' hlim_rhs htail_k
        have hlim_δ : Tendsto (fun m : ℕ ↦
            Real.exp (θ * (a + ((m : ℝ) + 1)⁻¹)) * ∫ ω, lapFn ω ∂wienerMeasure +
            Real.exp (θ * a - lam * (t : ℝ))) atTop
            (𝓝 (Real.exp (θ * a) * ∫ ω, lapFn ω ∂wienerMeasure +
              Real.exp (θ * a - lam * (t : ℝ)))) := by
          have hδ0 : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h1 : Tendsto (fun m : ℕ ↦ Real.exp (θ * (a + ((m : ℝ) + 1)⁻¹)))
              atTop (𝓝 (Real.exp (θ * a))) := by
            have ha0 : Tendsto (fun m : ℕ ↦ θ * (a + ((m : ℝ) + 1)⁻¹)) atTop (𝓝 (θ * a)) := by
              simpa using ((tendsto_const_nhds (x := a)).add hδ0).const_mul θ
            exact Real.continuous_exp.continuousAt.tendsto.comp ha0
          exact (h1.mul_const _).add tendsto_const_nhds
        exact ge_of_tendsto' hlim_δ fun m ↦ hδ_bound ((m : ℝ) + 1)⁻¹ (by positivity)
    have hlim_t : Tendsto (fun n : ℕ ↦
        Real.exp (θ * a) * ∫ ω, lapFn ω ∂wienerMeasure +
        Real.exp (θ * a - lam * ((n : ℝ) + 1))) atTop
        (𝓝 (Real.exp (θ * a) * ∫ ω, lapFn ω ∂wienerMeasure)) := by
      have hdiv : Tendsto (fun n : ℕ ↦ θ * a - lam * ((n : ℝ) + 1)) atTop atBot := by
        have h1 : Tendsto (fun n : ℕ ↦ θ * a + -(lam * ((n : ℝ) + 1))) atTop atBot :=
          tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp
            ((tendsto_atTop_add_const_right atTop (1 : ℝ)
              tendsto_natCast_atTop_atTop).const_mul_atTop hlam))
        exact h1.congr fun n ↦ by ring
      simpa using tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp hdiv)
    have hge1 : 1 ≤ Real.exp (θ * a) * ∫ ω, lapFn ω ∂wienerMeasure :=
      ge_of_tendsto' hlim_t fun n ↦ by
        simpa [Nat.cast_add, Nat.cast_one] using hstep_t ((n : ℝ≥0) + 1) (by positivity)
    calc Real.exp (-a * θ) = (Real.exp (θ * a))⁻¹ * 1 := by
          rw [mul_one, ← Real.exp_neg]; congr 1; ring
      _ ≤ ∫ ω, lapFn ω ∂wienerMeasure := (inv_mul_le_iff₀ (Real.exp_pos _)).mpr hge1
  exact le_antisymm hupper hlower

/-- **Almost-sure finiteness of Brownian hitting time on `wienerMeasure` (`P(T_a < ∞) = 1`):**
proved by letting `lam = 1 / (n + 1) ↓ 0` in `wiener_hitting_laplace_eq` via DCT
(see [karatzasshreve1991], Theorem 2.8.2). -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.8.2 (Almost-sure finiteness of Brownian hitting time on Wiener space)"]
theorem wiener_hitting_time_lt_top_ae {a : ℝ} (ha : 0 < a) :
    wienerMeasure {ω : C(ℝ≥0, ℝ) | bmHitTime a ω < ⊤} = 1 := by
  let f : ℕ → C(ℝ≥0, ℝ) → ℝ := fun n ω ↦
    if bmHitTime a ω = ⊤ then 0
    else Real.exp (-((n : ℝ) + 1)⁻¹ * (bmHitTime a ω).toReal)
  have hlim_int : Tendsto (fun n : ℕ ↦ ∫ ω, f n ω ∂wienerMeasure) atTop
      (𝓝 (∫ ω, ({ω : C(ℝ≥0, ℝ) | bmHitTime a ω < ⊤}).indicator (fun _ ↦ (1 : ℝ)) ω
        ∂wienerMeasure)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun n ↦ (Measurable.ite (measurableSet_eq_fun (bmHitTime_measurable ha) measurable_const)
        measurable_const (Real.continuous_exp.measurable.comp
          (measurable_const.mul (bmHitTime_measurable ha).ennreal_toReal))).aestronglyMeasurable)
      (integrable_const 1)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        dsimp [f]; split_ifs
        · simp
        · rw [abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr
            (by nlinarith [ENNReal.toReal_nonneg (a := bmHitTime a ω),
              show (0 : ℝ) ≤ ((n : ℝ) + 1)⁻¹ by positivity]))
      (ae_of_all _ fun ω ↦ by
        by_cases htop : bmHitTime a ω = ⊤
        · simp [f, htop]
        · have hlt : bmHitTime a ω < ⊤ := lt_top_iff_ne_top.mpr htop
          simp only [f, htop, ↓reduceIte]
          have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
            simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have ht := Real.continuous_exp.continuousAt.tendsto.comp
            (h0.neg.mul_const (bmHitTime a ω).toReal)
          rw [Set.indicator_of_mem (show ω ∈ {ω | bmHitTime a ω < ⊤} from hlt)]
          simpa only [Function.comp_def, neg_zero, zero_mul, Real.exp_zero] using ht)
  have hlim_val : Tendsto (fun n : ℕ ↦ ∫ ω, f n ω ∂wienerMeasure) atTop (𝓝 1) := by
    have heq : ∀ n : ℕ, ∫ ω, f n ω ∂wienerMeasure =
        Real.exp (-a * Real.sqrt (2 * ((n : ℝ) + 1)⁻¹)) := fun n ↦
      wiener_hitting_laplace_eq ha (by positivity)
    simp_rw [heq]
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have ht := Real.continuous_exp.continuousAt.tendsto.comp
      ((Real.continuous_sqrt.continuousAt.tendsto.comp (h0.const_mul 2)).const_mul (-a))
    simpa only [Function.comp_def, mul_zero, Real.sqrt_zero, Real.exp_zero] using ht
  have hI : ∫ ω, ({ω : C(ℝ≥0, ℝ) | bmHitTime a ω < ⊤}).indicator (fun _ ↦ (1 : ℝ)) ω
      ∂wienerMeasure = 1 := tendsto_nhds_unique hlim_int hlim_val
  rw [integral_indicator (measurableSet_lt (bmHitTime_measurable ha) measurable_const),
    setIntegral_const, smul_eq_mul, mul_one, Measure.real] at hI
  exact (ENNReal.toReal_eq_one_iff _).mp hI

/-- **Infinite mean Brownian hitting time on `wienerMeasure` (`E[T_a] = ∞`):**
proved directly from `wiener_hitting_laplace_eq` via `1 - e^{-x} ≤ x` and
`lim_{λ ↓ 0} (1 - e^{-a √(2 λ)}) / √λ = a √2 > 0`
(see [karatzasshreve1991], Section 2.8). -/
@[main_result, cite karatzasshreve1991
  "Section 2.8 (Infinite mean Brownian hitting time E[T_a] = ∞ on Wiener space)"]
theorem wiener_hitting_mean_eq_top {a : ℝ} (ha : 0 < a) :
    ∫⁻ ω : C(ℝ≥0, ℝ), bmHitTime a ω ∂wienerMeasure = ⊤ := by
  by_contra hne
  have hlt_top : ∫⁻ ω, bmHitTime a ω ∂wienerMeasure < ⊤ := lt_top_iff_ne_top.mpr hne
  set E : ℝ := (∫⁻ ω, bmHitTime a ω ∂wienerMeasure).toReal
  have hae_fin : ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure, bmHitTime a ω < ⊤ := by
    rw [ae_iff]
    have heq : {ω : C(ℝ≥0, ℝ) | ¬ bmHitTime a ω < ⊤} = {ω | bmHitTime a ω < ⊤}ᶜ := rfl
    rw [heq, prob_compl_eq_one_sub (measurableSet_lt (bmHitTime_measurable ha) measurable_const),
      wiener_hitting_time_lt_top_ae ha, tsub_self]
  have hbound : ∀ lam : ℝ, 0 < lam →
      (1 - Real.exp (-a * Real.sqrt (2 * lam))) / Real.sqrt lam ≤ Real.sqrt lam * E :=
    fun lam hlam ↦ by
      have hlap := wiener_hitting_laplace_eq ha hlam
      have hlap_int : Integrable (fun ω : C(ℝ≥0, ℝ) ↦
          if bmHitTime a ω = ⊤ then (0 : ℝ)
            else Real.exp (-lam * (bmHitTime a ω).toReal)) wienerMeasure :=
        (integrable_const (1 : ℝ)).mono'
          (Measurable.ite (measurableSet_eq_fun (bmHitTime_measurable ha) measurable_const)
            measurable_const (Real.continuous_exp.measurable.comp
              (measurable_const.mul
                (bmHitTime_measurable ha).ennreal_toReal))).aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by
            split_ifs
            · simp
            · rw [Real.norm_of_nonneg (Real.exp_pos _).le]
              exact Real.exp_le_one_iff.mpr
                (by nlinarith [ENNReal.toReal_nonneg (a := bmHitTime a ω)]))
      have h1 : 1 - Real.exp (-a * Real.sqrt (2 * lam)) =
          ∫ ω, (1 - (if bmHitTime a ω = ⊤ then 0
            else Real.exp (-lam * (bmHitTime a ω).toReal))) ∂wienerMeasure := by
        rw [integral_sub (integrable_const 1) hlap_int, integral_const, hlap]
        simp
      have h2 : ∫ ω, (1 - (if bmHitTime a ω = ⊤ then 0
            else Real.exp (-lam * (bmHitTime a ω).toReal))) ∂wienerMeasure ≤ lam * E := by
        have hpt : ∀ᵐ ω ∂wienerMeasure,
            1 - (if bmHitTime a ω = ⊤ then 0
              else Real.exp (-lam * (bmHitTime a ω).toReal)) ≤
            lam * (bmHitTime a ω).toReal := hae_fin.mono fun ω hω ↦ by
          simp only [hω.ne, ↓reduceIte]
          linarith [Real.add_one_le_exp (-lam * (bmHitTime a ω).toReal)]
        have hi_R : Integrable (fun ω ↦ (bmHitTime a ω).toReal) wienerMeasure := by
          refine ⟨(bmHitTime_measurable ha).ennreal_toReal.aestronglyMeasurable, ?_⟩
          have heq : ∫⁻ ω, ‖(bmHitTime a ω).toReal‖ₑ ∂wienerMeasure =
              ∫⁻ ω, bmHitTime a ω ∂wienerMeasure :=
            lintegral_congr_ae (hae_fin.mono fun ω hω ↦ by
              dsimp only; rw [Real.enorm_eq_ofReal ENNReal.toReal_nonneg,
                ENNReal.ofReal_toReal hω.ne])
          rw [HasFiniteIntegral, heq]; exact hlt_top
        have hle := integral_mono_ae ((integrable_const 1).sub hlap_int)
          (hi_R.const_mul lam) hpt
        have hE_eq : ∫ ω, (bmHitTime a ω).toReal ∂wienerMeasure = E := by
          have hof := ofReal_integral_eq_lintegral_ofReal hi_R
            (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg)
          have hl : ∫⁻ ω, ENNReal.ofReal (bmHitTime a ω).toReal ∂wienerMeasure =
              ∫⁻ ω, bmHitTime a ω ∂wienerMeasure :=
            lintegral_congr_ae (hae_fin.mono fun ω hω ↦ ENNReal.ofReal_toReal hω.ne)
          rw [hl] at hof
          have := congrArg ENNReal.toReal hof
          rwa [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ ENNReal.toReal_nonneg)] at this
        rwa [integral_const_mul, hE_eq] at hle
      have hsr_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam
      rw [div_le_iff₀ hsr_pos]
      calc 1 - Real.exp (-a * Real.sqrt (2 * lam)) ≤ lam * E := h1 ▸ h2
        _ = Real.sqrt lam ^ 2 * E := by rw [Real.sq_sqrt hlam.le]
        _ = Real.sqrt lam * E * Real.sqrt lam := by ring
  have hlim_L : Tendsto (fun n : ℕ ↦
      (1 - Real.exp (-a * Real.sqrt (2 * ((n : ℝ) + 1)⁻¹))) / Real.sqrt ((n : ℝ) + 1)⁻¹)
      atTop (𝓝 (a * Real.sqrt 2)) := by
    let u : ℕ → ℝ := fun n ↦ a * Real.sqrt (2 * ((n : ℝ) + 1)⁻¹)
    have hu_pos : ∀ n, 0 < u n := fun n ↦ by dsimp [u]; positivity
    have hu_lim : Tendsto u atTop (𝓝 0) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
        simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [u] using (Real.continuous_sqrt.continuousAt.tendsto.comp (h0.const_mul 2)).const_mul a
    have hderiv : HasDerivAt (fun x : ℝ ↦ 1 - Real.exp (-x)) 1 0 := by
      have := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub ((hasDerivAt_neg (0 : ℝ)).exp)
      exact this.congr_deriv (by simp)
    have hslope : Tendsto (fun n : ℕ ↦ (1 - Real.exp (-(u n))) / u n) atTop (𝓝 1) := by
      have h := (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within u hu_lim
          (Eventually.of_forall fun n ↦ (hu_pos n).ne'))
      exact h.congr fun n ↦ by simp [smul_eq_mul, div_eq_inv_mul]
    have hmul : Tendsto (fun n : ℕ ↦ (a * Real.sqrt 2) * ((1 - Real.exp (-(u n))) / u n))
        atTop (𝓝 (a * Real.sqrt 2)) := by simpa using hslope.const_mul (a * Real.sqrt 2)
    refine hmul.congr fun n ↦ ?_
    have heq_u : u n = (a * Real.sqrt 2) * Real.sqrt ((n : ℝ) + 1)⁻¹ := by
      dsimp [u]; rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    rw [heq_u]
    have hsr_ne : Real.sqrt ((n : ℝ) + 1)⁻¹ ≠ 0 := by positivity
    have hc_ne : a * Real.sqrt 2 ≠ 0 := by positivity
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [hsr_ne, hc_ne]
  have hlim_R : Tendsto (fun n : ℕ ↦ Real.sqrt ((n : ℝ) + 1)⁻¹ * E) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa using (Real.continuous_sqrt.continuousAt.tendsto.comp h0).mul_const E
  have hle0 : a * Real.sqrt 2 ≤ 0 :=
    le_of_tendsto_of_tendsto' hlim_L hlim_R fun n ↦ hbound ((n : ℝ) + 1)⁻¹ (by positivity)
  linarith [mul_pos ha (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]

end OptimizationDynamics.Probability.BrownianHittingLaplace
