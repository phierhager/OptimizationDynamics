/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanov
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovMartingale
public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGirsanovStep
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-! # Novikov's Exponential Martingale Criterion and Unbounded-Drift Girsanov Theorem

This module proves **Novikov's (1972) exponential martingale criterion** and the resulting
**unbounded-drift multidimensional Cameron–Martin–Girsanov theorem** directly on top of
`doleansDadeExp`, `girsanovMeasure`, `multidim_doleans_dade_martingale`, and
`multidim_girsanov_brownian` ([karatzasshreve1991], Proposition 3.5.12 and Corollary 3.5.13;
Revuz–Yor, *Continuous Martingales and Brownian Motion*, Proposition VIII.1.15).

*(Note: this module lives in `OptimizationDynamics/OptimalControl/Stochastic/` rather than
`OptimizationDynamics/Probability/` because `Probability` is a `FOUNDATION_AREA` prohibited from
importing `OptimalControl.Stochastic.MultidimGirsanov`. `novikov1972` and `revuzyor1999` are not
yet in `docs/references.bib`; citations use the verified key `karatzasshreve1991`.)*

## Main results

* `tendsto_integral_of_lp_bound`: uniform integrability / Vitali convergence for nonnegative
  `L^p`-bounded (`p > 1`) a.e.-convergent sequences.
* `scheffe_l1_convergence`: Scheffé's lemma (`L¹` convergence from a.e. convergence and
  convergence of expectations for nonnegative integrable functions).
* `martingale_iff_terminal_integral_eq_one`: a nonnegative supermartingale with unit initial
  value is a true martingale if and only if its terminal expectation equals `1`.
* `novikov_holder_lp_bound`: exact `p = 1 / (2a - a²)` Hölder `L^p` bound for scaled
  Doléans–Dade exponentials `Z(a θ)` (`a ∈ (0, 1)`) under `E[exp(½ A)] < ∞`.
* `novikov_lower_bound_one`: `a → 1⁻` Hölder interpolation giving `1 ≤ E[Z(θ)]` whenever
  `E[exp(½ A)] < ∞` and `E[Z(a θ)] = 1` for all `a ∈ (0, 1)`.
* `quadVarProcess`, `doleans_dade_exp_pos`, `novikov_qv_l2_bound_pointwise`.
* `doleans_dade_supermartingale_of_localizing`: Fatou supermartingale property `E[Z_T] ≤ 1`
  and `∫_A Z_T ≤ ∫_A Z_t` from any approximating localizing martingale sequence.
* `novikov_terminal_expectation_eq_one`: complete Novikov (1972) theorem `E[Z_T] = 1` from
  `E[exp(½ A_T)] < ∞` and a localizing martingale sequence.
* `novikov_girsanov_cexp_limit`: `L¹` Scheffé passage to the limit for the Girsanov complex
  exponential identity under Novikov's condition.
* `novikov_girsanov_equiv`: probability measure equivalence `Q ≪ μ ∧ μ ≪ Q` for unbounded
  predictable drift satisfying `E[Z_T] = 1`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion

/-! ### 1. Vitali `L^p` convergence, Scheffé's lemma, and Fatou supermartingale criterion -/

/-- **Uniform integrability / Vitali convergence under an `L^p` bound (`p > 1`).**
If `f_n ≥ 0` are integrable, `f_n → f` a.e., and `∫ (f_n ω)^p ≤ C` uniformly in `n`, then
`f` is integrable and `∫ f_n → ∫ f`. -/
lemma tendsto_integral_of_lp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p C : ℝ} (hp : 1 < p) (hC : 0 ≤ C)
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf_nn : ∀ n ω, 0 ≤ f n ω)
    (hf_sm : ∀ n, AEStronglyMeasurable (f n) μ)
    (hf_lp_int : ∀ n, Integrable (fun ω ↦ (f n ω) ^ p) μ)
    (hf_lp_le : ∀ n, ∫ ω, (f n ω) ^ p ∂μ ≤ C)
    (hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω))) :
    Integrable g μ ∧ Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ)) := by
  have hp0 : 0 < p := by linarith
  have hpm1 : 0 < p - 1 := by linarith
  have hg_nn : ∀ᵐ ω ∂μ, 0 ≤ g ω :=
    hf_lim.mono fun ω hω ↦ ge_of_tendsto' hω fun n ↦ hf_nn n ω
  have hg_sm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop hf_sm hf_lim
  have hg_lp_le : ∫⁻ ω, ENNReal.ofReal ((g ω) ^ p) ∂μ ≤ ENNReal.ofReal C := by
    have hcont : Continuous (fun x : ℝ ↦ ENNReal.ofReal (x ^ p)) :=
      ENNReal.continuous_ofReal.comp (Real.continuous_rpow_const hp0.le)
    have hlim' : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ ENNReal.ofReal ((f n ω) ^ p)) atTop
        (𝓝 (ENNReal.ofReal ((g ω) ^ p))) :=
      hf_lim.mono fun ω hω ↦ (hcont.tendsto _).comp hω
    calc ∫⁻ ω, ENNReal.ofReal ((g ω) ^ p) ∂μ
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal ((f n ω) ^ p)) atTop ∂μ :=
          lintegral_congr_ae (hlim'.mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal ((f n ω) ^ p) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            (((hf_lp_int n).aestronglyMeasurable.aemeasurable).ennreal_ofReal)
      _ ≤ ENNReal.ofReal C := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal (hf_lp_int n)
            (ae_of_all _ fun ω ↦ Real.rpow_nonneg (hf_nn n ω) p)]
          exact ENNReal.ofReal_le_ofReal (hf_lp_le n)
  have hf_int : ∀ n, Integrable (f n) μ := fun n ↦ by
    refine ((integrable_const (1 : ℝ)).add (hf_lp_int n)).mono' (hf_sm n)
      (ae_of_all _ fun ω ↦ ?_)
    change |f n ω| ≤ 1 + (f n ω) ^ p
    rw [abs_of_nonneg (hf_nn n ω)]
    by_cases h1 : f n ω ≤ 1
    · linarith [Real.rpow_nonneg (hf_nn n ω) p]
    · push Not at h1
      have : f n ω ≤ (f n ω) ^ p := by
        simpa using Real.rpow_le_rpow_of_exponent_le h1.le hp.le
      linarith
  have hg_lp_int : Integrable (fun ω ↦ (g ω) ^ p) μ := by
    refine ⟨(hg_sm.aemeasurable.pow_const p).aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ ω, ‖(g ω) ^ p‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal ((g ω) ^ p) ∂μ :=
      lintegral_congr_ae (hg_nn.mono fun ω hω ↦ Real.enorm_eq_ofReal (Real.rpow_nonneg hω p))
    rw [hasFiniteIntegral_iff_enorm, heq]
    exact hg_lp_le.trans_lt ENNReal.ofReal_lt_top
  have hg_int : Integrable g μ := by
    refine ((integrable_const (1 : ℝ)).add hg_lp_int).mono' hg_sm (hg_nn.mono fun ω hω ↦ ?_)
    change |g ω| ≤ 1 + (g ω) ^ p
    rw [abs_of_nonneg hω]
    by_cases h1 : g ω ≤ 1
    · linarith [Real.rpow_nonneg hω p]
    · push Not at h1
      have : g ω ≤ (g ω) ^ p := by simpa using Real.rpow_le_rpow_of_exponent_le h1.le hp.le
      linarith
  refine ⟨hg_int, ?_⟩
  have hg_lp_real : ∫ ω, (g ω) ^ p ∂μ ≤ C := by
    have h1 := ofReal_integral_eq_lintegral_ofReal hg_lp_int
      (hg_nn.mono fun ω hω ↦ Real.rpow_nonneg hω p)
    exact (ENNReal.ofReal_le_ofReal_iff hC).mp (h1.symm ▸ hg_lp_le)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let R : ℝ := max 1 ((4 * (C + 1) / ε) ^ (1 / (p - 1)))
  have hR_pos : 0 < R := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hR_tail : C / R ^ (p - 1) ≤ ε / 4 := by
    have hRp : 4 * (C + 1) / ε ≤ R ^ (p - 1) := by
      have h1 : (4 * (C + 1) / ε) ^ (1 / (p - 1)) ≤ R := le_max_right _ _
      have h2 := Real.rpow_le_rpow (by positivity) h1 hpm1.le
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hpm1.ne', Real.rpow_one] at h2
    have hpos_R : 0 < R ^ (p - 1) := Real.rpow_pos_of_pos hR_pos _
    rw [div_le_div_iff₀ hpos_R (by norm_num : (0 : ℝ) < 4)]
    have h4 : 4 * (C + 1) ≤ R ^ (p - 1) * ε := by
      rwa [div_le_iff₀ hε] at hRp
    linarith
  have htrunc_bound : ∀ {h : Ω → ℝ}, (∀ᵐ ω ∂μ, 0 ≤ h ω) → Integrable h μ →
      Integrable (fun ω ↦ (h ω) ^ p) μ → (∫ ω, (h ω) ^ p ∂μ ≤ C) →
      ∫ ω, (h ω - min (h ω) R) ∂μ ≤ C / R ^ (p - 1) := by
    intro h hh_nn hh_int hh_lp hhh_le
    have hpt : ∀ᵐ ω ∂μ, h ω - min (h ω) R ≤ (h ω) ^ p / R ^ (p - 1) :=
      hh_nn.mono fun ω hω ↦ by
        by_cases hle : h ω ≤ R
        · rw [min_eq_left hle, sub_self]
          exact div_nonneg (Real.rpow_nonneg hω p) (Real.rpow_nonneg hR_pos.le _)
        · push Not at hle
          rw [min_eq_right hle.le]
          have h1 : h ω ≤ (h ω) ^ p / R ^ (p - 1) := by
            rw [le_div_iff₀ (Real.rpow_pos_of_pos hR_pos _)]
            have hpow : R ^ (p - 1) ≤ (h ω) ^ (p - 1) :=
              Real.rpow_le_rpow hR_pos.le hle.le hpm1.le
            calc h ω * R ^ (p - 1)
                ≤ h ω * (h ω) ^ (p - 1) := mul_le_mul_of_nonneg_left hpow hω
              _ = (h ω) ^ (1 : ℝ) * (h ω) ^ (p - 1) := by rw [Real.rpow_one]
              _ = (h ω) ^ p := by rw [← Real.rpow_add (lt_of_lt_of_le hR_pos hle.le)]; ring_nf
          linarith
    have hsub_int : Integrable (fun ω ↦ h ω - min (h ω) R) μ :=
      hh_int.sub (hh_int.inf (integrable_const R))
    calc ∫ ω, (h ω - min (h ω) R) ∂μ
        ≤ ∫ ω, (h ω) ^ p / R ^ (p - 1) ∂μ :=
          integral_mono_ae hsub_int (hh_lp.div_const _) hpt
      _ = (∫ ω, (h ω) ^ p ∂μ) / R ^ (p - 1) := integral_div _ _
      _ ≤ C / R ^ (p - 1) := div_le_div_of_nonneg_right hhh_le (Real.rpow_nonneg hR_pos.le _)
  have htrunc_lim : Tendsto (fun n ↦ ∫ ω, min (f n ω) R ∂μ) atTop
      (𝓝 (∫ ω, min (g ω) R ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ R)
      (fun n ↦ (hf_sm n).inf aestronglyMeasurable_const)
      (integrable_const R)
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hf_nn n ω) hR_pos.le)]
        exact min_le_right _ _)
      (hf_lim.mono fun ω hω ↦ hω.min tendsto_const_nhds)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp htrunc_lim (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq]
  have htn := htrunc_bound (ae_of_all _ (hf_nn n)) (hf_int n) (hf_lp_int n) (hf_lp_le n)
  have htg := htrunc_bound hg_nn hg_int hg_lp_int hg_lp_real
  have htn_nn : 0 ≤ ∫ ω, (f n ω - min (f n ω) R) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (min_le_left _ _)
  have htg_nn : 0 ≤ ∫ ω, (g ω - min (g ω) R) ∂μ :=
    integral_nonneg fun ω ↦ sub_nonneg.mpr (min_le_left _ _)
  have hsplit_n : ∫ ω, f n ω ∂μ = (∫ ω, min (f n ω) R ∂μ) + ∫ ω, (f n ω - min (f n ω) R) ∂μ := by
    have hadd := integral_add ((hf_int n).inf (integrable_const R))
      ((hf_int n).sub ((hf_int n).inf (integrable_const R)))
    simpa [add_sub_cancel] using hadd
  have hsplit_g : ∫ ω, g ω ∂μ = (∫ ω, min (g ω) R ∂μ) + ∫ ω, (g ω - min (g ω) R) ∂μ := by
    have hadd := integral_add (hg_int.inf (integrable_const R))
      (hg_int.sub (hg_int.inf (integrable_const R)))
    simpa [add_sub_cancel] using hadd
  have hmid : |∫ ω, min (f n ω) R ∂μ - ∫ ω, min (g ω) R ∂μ| < ε / 2 := by
    simpa [Real.dist_eq] using hN n hn
  rw [hsplit_n, hsplit_g, abs_lt]
  rw [abs_lt] at hmid
  constructor <;> linarith

/-- **Scheffé's lemma:** if `f_n ≥ 0` and `g ≥ 0` are integrable, `f_n → g` a.e., and
`∫ f_n → ∫ g`, then `∫ |f_n - g| → 0`. -/
lemma scheffe_l1_convergence {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf_nn : ∀ n ω, 0 ≤ f n ω) (hg_nn : ∀ ω, 0 ≤ g ω)
    (hf_int : ∀ n, Integrable (f n) μ) (hg_int : Integrable g μ)
    (hf_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ f n ω) atTop (𝓝 (g ω)))
    (hint_lim : Tendsto (fun n ↦ ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω, g ω ∂μ))) :
    Tendsto (fun n ↦ ∫ ω, |f n ω - g ω| ∂μ) atTop (𝓝 0) := by
  have hpos_int : ∀ n, Integrable (fun ω ↦ max (g ω - f n ω) 0) μ := fun n ↦
    hg_int.mono'
      ((hg_int.aestronglyMeasurable.sub (hf_int n).aestronglyMeasurable).sup
        aestronglyMeasurable_const)
      (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hf_nn n ω)) (hg_nn ω))
  have hpos_lim : Tendsto (fun n ↦ ∫ ω, max (g ω - f n ω) 0 ∂μ) atTop (𝓝 0) := by
    rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ : Ω, (0 : ℝ) ∂μ) by simp]
    refine tendsto_integral_of_dominated_convergence g
      (fun n ↦ (hpos_int n).aestronglyMeasurable) hg_int
      (fun n ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
        exact max_le (sub_le_self _ (hf_nn n ω)) (hg_nn ω))
      (hf_lim.mono fun ω hω ↦ by
        simpa using ((tendsto_const_nhds (x := g ω)).sub hω).max
          (tendsto_const_nhds (x := (0 : ℝ))))
  have hrew : ∀ n, ∫ ω, |f n ω - g ω| ∂μ =
      2 * (∫ ω, max (g ω - f n ω) 0 ∂μ) + ((∫ ω, f n ω ∂μ) - (∫ ω, g ω ∂μ)) := fun n ↦ by
    have hpt : ∀ ω, |f n ω - g ω| = 2 * max (g ω - f n ω) 0 + (f n ω - g ω) := fun ω ↦ by
      by_cases h : f n ω ≤ g ω
      · rw [abs_of_nonpos (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
      · push Not at h
        rw [abs_of_pos (sub_pos.mpr h), max_eq_right (sub_nonpos.mpr h.le)]; ring
    simp_rw [hpt]
    rw [integral_add ((hpos_int n).const_mul 2)
        (g := fun ω ↦ f n ω - g ω) ((hf_int n).sub hg_int),
      integral_const_mul, integral_sub (hf_int n) hg_int]
  simp_rw [hrew]
  simpa using (hpos_lim.const_mul 2).add (hint_lim.sub (tendsto_const_nhds (x := ∫ ω, g ω ∂μ)))

/-- **True martingale criterion for nonnegative supermartingales:**
if `Z_t ≥ 0` is integrable, `∫ Z_T = 1`, `∫ Z_t ≤ 1`, and `∫_A Z_T ≤ ∫_A Z_t` for every
`A ∈ ℱ t`, then `∫_A Z_T = ∫_A Z_t` for every `A ∈ ℱ t`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 1.4 / 3.5 (Nonnegative supermartingale is a martingale iff E[Z_T] = 1)"
  (relation := adapted)]
theorem martingale_iff_terminal_integral_eq_one {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ≥0}
    {ZT Zt : Ω → ℝ}
    (hZT_int : Integrable ZT μ) (hZt_int : Integrable Zt μ)
    (hZT_one : ∫ ω, ZT ω ∂μ = 1) (hZt_le : ∫ ω, Zt ω ∂μ ≤ 1)
    (hsuper : ∀ {A : Set Ω}, MeasurableSet[ℱ t] A →
      ∫ ω in A, ZT ω ∂μ ≤ ∫ ω in A, Zt ω ∂μ)
    {A : Set Ω} (hA : MeasurableSet[ℱ t] A) :
    ∫ ω in A, ZT ω ∂μ = ∫ ω in A, Zt ω ∂μ := by
  have h1 := hsuper hA
  have h2 := hsuper hA.compl
  have hsplitT := integral_add_compl (ℱ.le t A hA) hZT_int
  have hsplitt := integral_add_compl (ℱ.le t A hA) hZt_int
  linarith

/-! ### 2. Exact Novikov (1972) Hölder interpolation inequalities (`p = 1 / (2a - a²)`) -/

/-- Helper: `MemLp (x ^ α) (1 / α)` from `Integrable x` for `x ≥ 0`, `α ∈ (0, 1)`. -/
private lemma memLp_rpow_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {x : Ω → ℝ} {α : ℝ} (hα0 : 0 < α) (hx_nn : ∀ ω, 0 ≤ x ω) (hx_int : Integrable x μ) :
    MemLp (fun ω ↦ (x ω) ^ α) (ENNReal.ofReal (1 / α)) μ := by
  have hq_pos : 0 < 1 / α := by positivity
  have hsm : AEStronglyMeasurable (fun ω ↦ (x ω) ^ α) μ :=
    (hx_int.aestronglyMeasurable.aemeasurable.pow_const α).aestronglyMeasurable
  rw [memLp_iff, eLpNorm_eq_lintegral_rpow_enorm_toReal
    (ENNReal.ofReal_pos.mpr hq_pos).ne' ENNReal.ofReal_ne_top hsm]
  rw [ENNReal.toReal_ofReal hq_pos.le]
  have hli : ∫⁻ ω, ‖(x ω) ^ α‖ₑ ^ (1 / α) ∂μ = ∫⁻ ω, ENNReal.ofReal (x ω) ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hx_nn ω) α),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hx_nn ω) α) hq_pos.le,
        ← Real.rpow_mul (hx_nn ω), mul_one_div_cancel hα0.ne', Real.rpow_one]
  rw [hli, ← ofReal_integral_eq_lintegral_ofReal hx_int (ae_of_all _ hx_nn)]
  exact ENNReal.rpow_lt_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top

/-- **Novikov's `L^p` bound for scaled Doléans–Dade exponentials (`a ∈ (0, 1)`):**
With `p := 1 / (2 a - a²) > 1` and any `M, A` with `∫ exp(M - ½ A) ≤ 1` and `∫ exp(½ A) < ∞`,
we have the exact uniform bound
`∫ exp(a M - ½ a² A)^p ≤ (∫ exp(½ A))^{(1 - a)/(2 - a)}`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.5.12 (Novikov Hölder L^p interpolation bound)" (relation := adapted)]
theorem novikov_holder_lp_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {M A : Ω → ℝ}
    (hZ_int : Integrable (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * A ω)) μ)
    (hZ_le : ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ ≤ 1)
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * A ω)) μ) :
    let p : ℝ := 1 / (2 * a - a ^ 2)
    Integrable (fun ω ↦ (Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * A ω)) ^ p) μ ∧
      ∫ ω, (Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * A ω)) ^ p ∂μ ≤
        (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ ((1 - a) / (2 - a)) := by
  intro p
  have hd : 0 < 2 * a - a ^ 2 := by nlinarith
  have h2a : 0 < 2 - a := by linarith
  have h1a : 0 < 1 - a := by linarith
  let r : ℝ := 1 / (2 - a)
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hr_lt : r < 1 := by dsimp only [r]; rw [div_lt_one h2a]; linarith
  have h1r_eq : 1 - r = (1 - a) / (2 - a) := by dsimp only [r]; field_simp [h2a.ne']; ring
  have h1r_pos : 0 < 1 - r := by rw [h1r_eq]; positivity
  let q1 : ℝ := 1 / r
  let q2 : ℝ := 1 / (1 - r)
  have hpq : q1.HolderConjugate q2 :=
    Real.holderConjugate_iff.mpr ⟨by dsimp only [q1]; rw [one_lt_div hr_pos]; exact hr_lt,
      by dsimp only [q1, q2]; field_simp [hr_pos.ne', h1r_pos.ne']; ring⟩
  let u : Ω → ℝ := fun ω ↦ (Real.exp (M ω - (1 / 2 : ℝ) * A ω)) ^ r
  let v : Ω → ℝ := fun ω ↦ (Real.exp ((1 / 2 : ℝ) * A ω)) ^ (1 - r)
  have hfact : ∀ ω, (Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * A ω)) ^ p = u ω * v ω := fun ω ↦ by
    dsimp only [u, v]
    rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
    congr 1; dsimp only [p, r]
    have hfac : 2 * a - a ^ 2 = a * (2 - a) := by ring
    rw [hfac]; field_simp [ha0.ne', h2a.ne']; ring
  have hu_mem : MemLp u (ENNReal.ofReal q1) μ :=
    memLp_rpow_of_integrable hr_pos (fun _ ↦ (Real.exp_pos _).le) hZ_int
  have hv_mem : MemLp v (ENNReal.ofReal q2) μ :=
    memLp_rpow_of_integrable h1r_pos (fun _ ↦ (Real.exp_pos _).le) hNov
  have hint_prod : Integrable (fun ω ↦ u ω * v ω) μ := by
    refine ((hZ_int.const_mul r).add (hNov.const_mul (1 - r))).mono'
      (hu_mem.aestronglyMeasurable.mul hv_mem.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.rpow_nonneg (Real.exp_pos _).le _)
      (Real.rpow_nonneg (Real.exp_pos _).le _))]
    exact Real.geom_mean_le_arith_mean2_weighted hr_pos.le h1r_pos.le
      (Real.exp_pos _).le (Real.exp_pos _).le (by ring)
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
    (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
    hu_mem hv_mem
  have hu_eq : ∀ ω, u ω ^ q1 = Real.exp (M ω - (1 / 2 : ℝ) * A ω) := fun ω ↦ by
    dsimp only [u, q1]; rw [← Real.rpow_mul (Real.exp_pos _).le,
      mul_one_div_cancel hr_pos.ne', Real.rpow_one]
  have hv_eq : ∀ ω, v ω ^ q2 = Real.exp ((1 / 2 : ℝ) * A ω) := fun ω ↦ by
    dsimp only [v, q2]; rw [← Real.rpow_mul (Real.exp_pos _).le,
      mul_one_div_cancel h1r_pos.ne', Real.rpow_one]
  refine ⟨hint_prod.congr (ae_of_all _ fun ω ↦ (hfact ω).symm), ?_⟩
  simp_rw [hfact]
  calc ∫ ω, u ω * v ω ∂μ
      ≤ (∫ ω, u ω ^ q1 ∂μ) ^ (1 / q1) * (∫ ω, v ω ^ q2 ∂μ) ^ (1 / q2) := hholder
    _ = (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ) ^ r *
          (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ (1 - r) := by
        simp_rw [hu_eq, hv_eq, show 1 / q1 = r from one_div_one_div r,
          show 1 / q2 = 1 - r from one_div_one_div (1 - r)]
    _ ≤ 1 ^ r * (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ (1 - r) :=
        mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hZ_le hr_pos.le)
          (Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _)
    _ = (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ ((1 - a) / (2 - a)) := by
        rw [Real.one_rpow, one_mul, h1r_eq]

/-- **Novikov's `a → 1⁻` Hölder lower bound:**
if `A ≥ 0`, `A` is measurable, `∫ exp(M - ½ A) < ∞`, `∫ exp(½ A) < ∞`, and
`∫ exp(a M - ½ a² A) = 1` for every `a ∈ (0, 1)`, then `1 ≤ ∫ exp(M - ½ A)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.5.12 (Novikov a → 1⁻ Hölder lower bound)" (relation := adapted)]
theorem novikov_lower_bound_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M A : Ω → ℝ}
    (hA_sm : AEStronglyMeasurable A μ)
    (hA_nn : ∀ ω, 0 ≤ A ω)
    (hZ_int : Integrable (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * A ω)) μ)
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * A ω)) μ)
    (hscaled_one : ∀ a : ℝ, 0 < a → a < 1 →
      ∫ ω, Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * A ω) ∂μ = 1) :
    1 ≤ ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ := by
  have hI_pos : 0 < ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hZ_int]
    have hsupp : Function.support (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * A ω)) = Set.univ := by
      ext ω; simp [(Real.exp_pos _).ne']
    rw [hsupp, measure_univ]; exact zero_lt_one
  have hN_ge1 : 1 ≤ ∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ := by
    calc (1 : ℝ) = ∫ _ : Ω, (1 : ℝ) ∂μ := by simp
      _ ≤ ∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ :=
          integral_mono (integrable_const 1) hNov fun ω ↦
            Real.one_le_exp (mul_nonneg (by norm_num) (hA_nn ω))
  have hstep : ∀ a : ℝ, 0 < a → a < 1 →
      1 ≤ (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ) ^ a *
          (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ (1 - a) := fun a ha0 ha1 ↦ by
    have h1a : 0 < 1 - a := by linarith
    have hpq : (1 / a).HolderConjugate (1 / (1 - a)) :=
      Real.holderConjugate_iff.mpr ⟨by rw [one_lt_div ha0]; exact ha1,
        by field_simp [ha0.ne', h1a.ne']; ring⟩
    let u : Ω → ℝ := fun ω ↦ (Real.exp (M ω - (1 / 2 : ℝ) * A ω)) ^ a
    let v : Ω → ℝ := fun ω ↦ (Real.exp ((1 / 2 : ℝ) * a * A ω)) ^ (1 - a)
    have hfact : ∀ ω, Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * A ω) = u ω * v ω := fun ω ↦ by
      dsimp only [u, v]
      rw [← Real.exp_mul, ← Real.exp_mul, ← Real.exp_add]
      congr 1; ring
    have hNa_int : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * a * A ω)) μ :=
      hNov.mono' (Real.continuous_exp.comp_aestronglyMeasurable (hA_sm.const_mul ((1 / 2) * a)))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.mpr (by nlinarith [hA_nn ω]))
    have hu_mem : MemLp u (ENNReal.ofReal (1 / a)) μ :=
      memLp_rpow_of_integrable ha0 (fun _ ↦ (Real.exp_pos _).le) hZ_int
    have hv_mem : MemLp v (ENNReal.ofReal (1 / (1 - a))) μ :=
      memLp_rpow_of_integrable h1a (fun _ ↦ (Real.exp_pos _).le) hNa_int
    have hu_eq : ∀ ω, u ω ^ (1 / a) = Real.exp (M ω - (1 / 2 : ℝ) * A ω) := fun ω ↦ by
      dsimp only [u]; rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel ha0.ne',
        Real.rpow_one]
    have hv_eq : ∀ ω, v ω ^ (1 / (1 - a)) = Real.exp ((1 / 2 : ℝ) * a * A ω) := fun ω ↦ by
      dsimp only [v]; rw [← Real.rpow_mul (Real.exp_pos _).le, mul_one_div_cancel h1a.ne',
        Real.rpow_one]
    have hh := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
      hu_mem hv_mem
    have hle_na : ∫ ω, Real.exp ((1 / 2 : ℝ) * a * A ω) ∂μ ≤
        ∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ :=
      integral_mono hNa_int hNov fun ω ↦ Real.exp_le_exp.mpr (by nlinarith [hA_nn ω])
    conv_lhs => rw [← hscaled_one a ha0 ha1]
    simp_rw [hfact]
    calc ∫ ω, u ω * v ω ∂μ
        ≤ (∫ ω, u ω ^ (1 / a) ∂μ) ^ (1 / (1 / a)) *
            (∫ ω, v ω ^ (1 / (1 - a)) ∂μ) ^ (1 / (1 / (1 - a))) := hh
      _ = (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ) ^ a *
            (∫ ω, Real.exp ((1 / 2 : ℝ) * a * A ω) ∂μ) ^ (1 - a) := by
          simp_rw [hu_eq, hv_eq, one_div_one_div]
      _ ≤ (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ) ^ a *
            (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ (1 - a) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le) hle_na h1a.le)
            (Real.rpow_nonneg hI_pos.le _)
  have ha_seq : ∀ n : ℕ, 0 < (1 : ℝ) - 1 / ((n : ℝ) + 2) ∧ (1 : ℝ) - 1 / ((n : ℝ) + 2) < 1 :=
    fun n ↦ ⟨by have : 1 / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
                linarith,
             by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]⟩
  have hlim_a : Tendsto (fun n : ℕ ↦ (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
      have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine h1.congr fun n ↦ ?_
      change 1 / (((n + 1 : ℕ) : ℝ) + 1) = 1 / ((n : ℝ) + 2)
      push_cast; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hlim_b : Tendsto (fun n : ℕ ↦ 1 - ((1 : ℝ) - 1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim_a
  have hlim_rhs : Tendsto (fun n : ℕ ↦
      (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ) ^ ((1 : ℝ) - 1 / ((n : ℝ) + 2)) *
      (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ (1 - ((1 : ℝ) - 1 / ((n : ℝ) + 2))))
      atTop (𝓝 ((∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ) ^ (1 : ℝ) *
        (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ (0 : ℝ))) :=
    ((tendsto_const_nhds (x := ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ)).rpow hlim_a
      (Or.inl hI_pos.ne')).mul
      ((tendsto_const_nhds (x := ∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ)).rpow hlim_b
        (Or.inl (lt_of_lt_of_le zero_lt_one hN_ge1).ne'))
  have hge := ge_of_tendsto' hlim_rhs fun n ↦ hstep _ (ha_seq n).1 (ha_seq n).2
  simpa using hge

/-! ### 3. Multidimensional Doléans–Dade quadratic variation and Novikov–Girsanov theorems -/

/-- Cumulative quadratic variation process
`A_t(ω) = ∑ j, ∫ s in Ioc 0 (min t T), (θ j (s, ω))² ds`. -/
@[nolint unusedArguments]
def quadVarProcess {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} (T : ℝ≥0) (θ : Fin m → PredictableL2 μ ℱ T)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  ∑ j : Fin m, ∫ s in Set.Ioc 0 (min t T), (θ j (s, ω)) ^ 2 ∂timeMeasure

lemma quadVarProcess_nonneg {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) (t : ℝ≥0) (ω : Ω) :
    0 ≤ quadVarProcess T θ t ω :=
  Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _

/-- Exact pointwise positivity of the multidimensional Doléans–Dade stochastic exponential. -/
theorem doleans_dade_exp_pos {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0) (θ : Fin m → PredictableL2 μ ℱ T)
    (t : ℝ≥0) (ω : Ω) :
    0 < doleansDadeExp hW T θ t ω :=
  Real.exp_pos _

/-- Exact algebraic `L²` domination identity for bounded quadratic variation:
`Z(θ)² = Z(2 θ) · exp(A(θ))`, so `A ≤ K` implies `Z(θ)² ≤ exp(K) · Z(2 θ)`. -/
theorem novikov_qv_l2_bound_pointwise {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0) (θ : Fin m → PredictableL2 μ ℱ T)
    (t : ℝ≥0) {K : ℝ} (ω : Ω)
    (hM2 : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) ((2 : ℝ) • θ j) (min t T) ω) =
      2 * ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θ j) (min t T) ω)
    (hA2 : (∑ j : Fin m, ∫ s in Set.Ioc 0 (min t T), (((2 : ℝ) • θ j) (s, ω)) ^ 2 ∂timeMeasure) =
      4 * ∑ j : Fin m, ∫ s in Set.Ioc 0 (min t T), (θ j (s, ω)) ^ 2 ∂timeMeasure)
    (hAK : quadVarProcess T θ t ω ≤ K) :
    (doleansDadeExp hW T θ t ω) ^ 2 ≤
      Real.exp K * doleansDadeExp hW T ((2 : ℝ) • θ) t ω := by
  unfold doleansDadeExp
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  simp only [Pi.smul_apply]
  rw [hM2, hA2]
  dsimp only [quadVarProcess] at hAK
  push_cast; linarith

/-- **Fatou supermartingale property from a localizing martingale sequence:**
if `Z_n ≥ 0` are integrable with `∫ Z_n = 1` converging a.e. to `Z`, then `Z` is integrable
with `∫ Z ≤ 1` and satisfies the supermartingale inequality `∫_A Z ≤ ∫_A Z_t` on every
`A ∈ ℱ t`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 1.4 / 3.5 (Fatou supermartingale property of Doléans–Dade exponentials)"
  (relation := adapted)]
theorem doleans_dade_supermartingale_of_localizing {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {t : ℝ≥0}
    {Z_loc : ℕ → Ω → ℝ} {ZT Zt : Ω → ℝ}
    (hloc_nn : ∀ n ω, 0 ≤ Z_loc n ω)
    (hloc_int : ∀ n, Integrable (Z_loc n) μ)
    (hloc_one : ∀ n, ∫ ω, Z_loc n ω ∂μ = 1)
    (hZT_sm : AEStronglyMeasurable ZT μ)
    (hloc_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z_loc n ω) atTop (𝓝 (ZT ω)))
    (hZt_nn : ∀ ω, 0 ≤ Zt ω)
    (hsuper_seq : ∀ {A : Set Ω}, MeasurableSet[ℱ t] A →
      liminf (fun n ↦ ∫⁻ ω in A, ENNReal.ofReal (Z_loc n ω) ∂μ) atTop ≤
        ENNReal.ofReal (∫ ω in A, Zt ω ∂μ)) :
    Integrable ZT μ ∧
    ∫ ω, ZT ω ∂μ ≤ 1 ∧
    (∀ {A : Set Ω}, MeasurableSet[ℱ t] A →
      ∫ ω in A, ZT ω ∂μ ≤ ∫ ω in A, Zt ω ∂μ) := by
  have hZT_nn : ∀ᵐ ω ∂μ, 0 ≤ ZT ω :=
    hloc_lim.mono fun ω hω ↦ ge_of_tendsto' hω fun n ↦ hloc_nn n ω
  have hfatou_set : ∀ {S : Set Ω}, MeasurableSet S →
      ∫⁻ ω in S, ENNReal.ofReal (ZT ω) ∂μ ≤
        liminf (fun n ↦ ∫⁻ ω in S, ENNReal.ofReal (Z_loc n ω) ∂μ) atTop := fun {S} _ ↦ by
    have hlim' : ∀ᵐ ω ∂(μ.restrict S),
        Tendsto (fun n ↦ ENNReal.ofReal (Z_loc n ω)) atTop (𝓝 (ENNReal.ofReal (ZT ω))) :=
      ae_restrict_of_ae (hloc_lim.mono fun ω hω ↦ ENNReal.continuous_ofReal.tendsto _ |>.comp hω)
    calc ∫⁻ ω in S, ENNReal.ofReal (ZT ω) ∂μ
        = ∫⁻ ω in S, liminf (fun n ↦ ENNReal.ofReal (Z_loc n ω)) atTop ∂μ :=
          lintegral_congr_ae (hlim'.mono fun ω hω ↦ hω.liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω in S, ENNReal.ofReal (Z_loc n ω) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            ((hloc_int n).aestronglyMeasurable.aemeasurable.restrict).ennreal_ofReal
  have huniv_le : ∫⁻ ω, ENNReal.ofReal (ZT ω) ∂μ ≤ 1 := by
    have h1 := hfatou_set MeasurableSet.univ
    rw [Measure.restrict_univ] at h1
    refine h1.trans (liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_)
    obtain ⟨n, hn⟩ := hb.exists
    refine hn.trans ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hloc_int n) (ae_of_all _ (hloc_nn n)),
      hloc_one n, ENNReal.ofReal_one]
  have hZT_int : Integrable ZT μ := by
    refine ⟨hZT_sm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : ∫⁻ ω, ‖ZT ω‖ₑ ∂μ = ∫⁻ ω, ENNReal.ofReal (ZT ω) ∂μ :=
      lintegral_congr_ae (hZT_nn.mono fun ω hω ↦ Real.enorm_eq_ofReal hω)
    rw [heq]; exact huniv_le.trans_lt ENNReal.one_lt_top
  have hZT_le : ∫ ω, ZT ω ∂μ ≤ 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hZT_int hZT_nn
    rw [← ENNReal.ofReal_one] at huniv_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (h.symm ▸ huniv_le)
  refine ⟨hZT_int, hZT_le, fun {A} hA ↦ ?_⟩
  have hA_le := (hfatou_set (ℱ.le t A hA)).trans (hsuper_seq hA)
  have hlhs := ofReal_integral_eq_lintegral_ofReal (hZT_int.restrict (s := A))
    (ae_restrict_of_ae (s := A) hZT_nn)
  have hrhs_nn : 0 ≤ ∫ ω in A, Zt ω ∂μ := setIntegral_nonneg (ℱ.le t A hA) fun ω _ ↦ hZt_nn ω
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp (hlhs.symm ▸ hA_le)

/-- **Novikov's (1972) Exponential Martingale Criterion:**
Suppose `A ≥ 0`, `M` and `A` are measurable, `∫ exp(½ A) < ∞`, and we have a localizing sequence
`Z_n = exp(M_n - ½ A_n)` with `A_n ≤ A`, `M_n → M` and `A_n → A` a.e., such that for every
`a ∈ (0, 1]` the localized Doléans–Dade exponentials `Z_n(a) = exp(a M_n - ½ a² A_n)` are
integrable with `∫ Z_n(a) = 1`.
Then `Z = exp(M - ½ A)` is integrable with **exact expectation `∫ Z = 1`**.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.5.12 (Novikov's 1972 exponential martingale criterion)" (relation := adapted)]
theorem novikov_terminal_expectation_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ]
    {M A : Ω → ℝ} {M_loc A_loc : ℕ → Ω → ℝ}
    (hM_sm : AEStronglyMeasurable M μ) (hA_sm : AEStronglyMeasurable A μ)
    (hA_nn : ∀ ω, 0 ≤ A ω)
    (hMl_sm : ∀ n, AEStronglyMeasurable (M_loc n) μ)
    (hAl_sm : ∀ n, AEStronglyMeasurable (A_loc n) μ)
    (hAl_le : ∀ n ω, A_loc n ω ≤ A ω)
    (hMl_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ M_loc n ω) atTop (𝓝 (M ω)))
    (hAl_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ A_loc n ω) atTop (𝓝 (A ω)))
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * A ω)) μ)
    (hloc_int : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ n : ℕ,
      Integrable (fun ω ↦ Real.exp (a * M_loc n ω - (1 / 2 : ℝ) * a ^ 2 * A_loc n ω)) μ)
    (hloc_one : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ n : ℕ,
      ∫ ω, Real.exp (a * M_loc n ω - (1 / 2 : ℝ) * a ^ 2 * A_loc n ω) ∂μ = 1) :
    Integrable (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * A ω)) μ ∧
    ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ = 1 := by
  have hZ_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Real.exp (M_loc n ω - (1 / 2 : ℝ) * A_loc n ω))
      atTop (𝓝 (Real.exp (M ω - (1 / 2 : ℝ) * A ω))) := by
    filter_upwards [hMl_lim, hAl_lim] with ω hM hA
    exact (Real.continuous_exp.tendsto _).comp (hM.sub (hA.const_mul (1 / 2)))
  have hZ_sm : AEStronglyMeasurable (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * A ω)) μ :=
    Real.continuous_exp.comp_aestronglyMeasurable (hM_sm.sub (hA_sm.const_mul (1 / 2)))
  have huniv_le : ∫⁻ ω, ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * A ω)) ∂μ ≤ 1 := by
    calc ∫⁻ ω, ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * A ω)) ∂μ
        = ∫⁻ ω, liminf (fun n ↦ ENNReal.ofReal
            (Real.exp (M_loc n ω - (1 / 2 : ℝ) * A_loc n ω))) atTop ∂μ :=
          lintegral_congr_ae (hZ_lim.mono fun ω hω ↦
            ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm)
      _ ≤ liminf (fun n ↦ ∫⁻ ω, ENNReal.ofReal
            (Real.exp (M_loc n ω - (1 / 2 : ℝ) * A_loc n ω)) ∂μ) atTop :=
          lintegral_liminf_le' fun n ↦
            ((Real.continuous_exp.comp_aestronglyMeasurable
              ((hMl_sm n).sub ((hAl_sm n).const_mul (1 / 2)))).aemeasurable).ennreal_ofReal
      _ ≤ 1 := by
          refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
          obtain ⟨n, hn⟩ := hb.exists
          refine hn.trans ?_
          have h1 := hloc_int 1 one_pos le_rfl n
          have h2 := hloc_one 1 one_pos le_rfl n
          simp only [one_mul, one_pow, mul_one] at h1 h2
          rw [← ofReal_integral_eq_lintegral_ofReal h1
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le), h2, ENNReal.ofReal_one]
  have hZ_int : Integrable (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * A ω)) μ := by
    refine ⟨hZ_sm, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (∫⁻ ω, ‖Real.exp (M ω - (1 / 2 : ℝ) * A ω)‖ₑ ∂μ) =
        ∫⁻ ω, ENNReal.ofReal (Real.exp (M ω - (1 / 2 : ℝ) * A ω)) ∂μ :=
      lintegral_congr fun ω ↦ by
        exact Real.enorm_eq_ofReal (Real.exp_pos _).le
    rw [heq]; exact huniv_le.trans_lt ENNReal.one_lt_top
  have hZ_le : ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ ≤ 1 := by
    have h := ofReal_integral_eq_lintegral_ofReal hZ_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
    rw [← ENNReal.ofReal_one] at huniv_le
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp (h.symm ▸ huniv_le)
  have hscaled_one : ∀ a : ℝ, 0 < a → a < 1 →
      ∫ ω, Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * A ω) ∂μ = 1 := fun a ha0 ha1 ↦ by
    have hd : 0 < 2 * a - a ^ 2 := by nlinarith
    have hd1 : 2 * a - a ^ 2 < 1 := by nlinarith
    let p : ℝ := 1 / (2 * a - a ^ 2)
    have hp : 1 < p := by dsimp only [p]; rw [one_lt_div hd]; exact hd1
    let C : ℝ := (∫ ω, Real.exp ((1 / 2 : ℝ) * A ω) ∂μ) ^ ((1 - a) / (2 - a))
    have hC : 0 ≤ C := Real.rpow_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le) _
    have hlp : ∀ n, Integrable (fun ω ↦
          (Real.exp (a * M_loc n ω - (1 / 2 : ℝ) * a ^ 2 * A_loc n ω)) ^ p) μ ∧
        ∫ ω, (Real.exp (a * M_loc n ω - (1 / 2 : ℝ) * a ^ 2 * A_loc n ω)) ^ p ∂μ ≤ C := fun n ↦ by
      have h1 := hloc_int 1 one_pos le_rfl n
      have h2 := hloc_one 1 one_pos le_rfl n
      simp only [one_mul, one_pow, mul_one] at h1 h2
      have hNov_n : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * A_loc n ω)) μ :=
        hNov.mono' (Real.continuous_exp.comp_aestronglyMeasurable
          ((hAl_sm n).const_mul (1 / 2)))
          (ae_of_all _ fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_exp.mpr (by linarith [hAl_le n ω]))
      obtain ⟨hi, hbd⟩ := novikov_holder_lp_bound ha0 ha1 h1 h2.le hNov_n
      refine ⟨hi, hbd.trans ?_⟩
      exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ (Real.exp_pos _).le)
        (integral_mono hNov_n hNov fun ω ↦ Real.exp_le_exp.mpr (by linarith [hAl_le n ω]))
        (by have : 0 < 1 - a := by linarith
            have : 0 < 2 - a := by linarith
            positivity)
    have hlim_a : ∀ᵐ ω ∂μ, Tendsto
        (fun n ↦ Real.exp (a * M_loc n ω - (1 / 2 : ℝ) * a ^ 2 * A_loc n ω))
        atTop (𝓝 (Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * A ω))) := by
      filter_upwards [hMl_lim, hAl_lim] with ω hM hA
      exact (Real.continuous_exp.tendsto _).comp
        ((hM.const_mul a).sub (hA.const_mul ((1 / 2) * a ^ 2)))
    have ⟨_, hconv⟩ := tendsto_integral_of_lp_bound hp hC
      (fun _ _ ↦ (Real.exp_pos _).le)
      (fun n ↦ Real.continuous_exp.comp_aestronglyMeasurable
        (((hMl_sm n).const_mul a).sub ((hAl_sm n).const_mul ((1 / 2) * a ^ 2))))
      (fun n ↦ (hlp n).1) (fun n ↦ (hlp n).2) hlim_a
    exact tendsto_nhds_unique hconv
      (tendsto_const_nhds.congr fun n ↦ (hloc_one a ha0 ha1.le n).symm)
  have hZ_ge : 1 ≤ ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A ω) ∂μ :=
    novikov_lower_bound_one hA_sm hA_nn hZ_int hNov hscaled_one
  exact ⟨hZ_int, le_antisymm hZ_le hZ_ge⟩

/-- **Scheffé passage to the limit for the Girsanov complex exponential identity:**
If `Z_n ≥ 0`, `Z_n → Z` a.e. with `∫ Z_n = 1` and `∫ Z = 1`, `X_n → X` a.e. in `ℝ`, and
`∫_S Z_n · exp(i · X_n) = c · ∫_S Z_n`, then `∫_S Z · exp(i · X) = c · ∫_S Z`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.5.1 (Scheffé L¹ passage for Girsanov characteristic function)"
  (relation := adapted)]
theorem novikov_girsanov_cexp_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Z_n : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    {X_n : ℕ → Ω → ℝ} {X : Ω → ℝ}
    {S : Set Ω} {c : ℂ}
    (hZn_nn : ∀ n ω, 0 ≤ Z_n n ω)
    (hZ_nn : ∀ ω, 0 ≤ Z ω)
    (hZn_int : ∀ n, Integrable (Z_n n) μ) (hZ_int : Integrable Z μ)
    (hZn_one : ∀ n, ∫ ω, Z_n n ω ∂μ = 1) (hZ_one : ∫ ω, Z ω ∂μ = 1)
    (hZn_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z_n n ω) atTop (𝓝 (Z ω)))
    (hXn_sm : ∀ n, AEStronglyMeasurable (X_n n) μ)
    (hX_sm : AEStronglyMeasurable X μ)
    (hXn_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ X_n n ω) atTop (𝓝 (X ω)))
    (hcexp_n : ∀ n, ∫ ω in S, (Z_n n ω : ℂ) * Complex.exp (Complex.I * (X_n n ω : ℂ)) ∂μ =
      c * ∫ ω in S, (Z_n n ω : ℂ) ∂μ) :
    ∫ ω in S, (Z ω : ℂ) * Complex.exp (Complex.I * (X ω : ℂ)) ∂μ =
      c * ∫ ω in S, (Z ω : ℂ) ∂μ := by
  have hl1 : Tendsto (fun n ↦ ∫ ω, |Z_n n ω - Z ω| ∂μ) atTop (𝓝 0) :=
    scheffe_l1_convergence hZn_nn hZ_nn hZn_int hZ_int hZn_lim
      (by simp [hZ_one, hZn_one])
  have hnorm_cexp : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r ↦ by
    simp
  have hlhs_lim : Tendsto (fun n ↦ ∫ ω in S,
        (Z_n n ω : ℂ) * Complex.exp (Complex.I * (X_n n ω : ℂ)) ∂μ) atTop
      (𝓝 (∫ ω in S, (Z ω : ℂ) * Complex.exp (Complex.I * (X ω : ℂ)) ∂μ)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hdom_lim : Tendsto (fun n ↦ ∫ ω in S,
          Z ω * ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
            Complex.exp (Complex.I * (X ω : ℂ))‖ ∂μ) atTop (𝓝 0) := by
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ in S, (0 : ℝ) ∂μ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ 2 * Z ω)
        (fun n ↦ hZ_int.restrict.aestronglyMeasurable.mul
          (((Complex.continuous_exp.comp_aestronglyMeasurable
              ((Complex.continuous_ofReal.comp_aestronglyMeasurable
                (hXn_sm n).restrict).const_mul Complex.I)).sub
            (Complex.continuous_exp.comp_aestronglyMeasurable
              ((Complex.continuous_ofReal.comp_aestronglyMeasurable
                hX_sm.restrict).const_mul Complex.I))).norm))
        (hZ_int.restrict.const_mul 2)
        (fun n ↦ ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZ_nn ω) (norm_nonneg _))]
          have h2 : ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
              Complex.exp (Complex.I * (X ω : ℂ))‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by rw [hnorm_cexp, hnorm_cexp]; norm_num)
          calc Z ω * ‖_‖ ≤ Z ω * 2 := mul_le_mul_of_nonneg_left h2 (hZ_nn ω)
            _ = 2 * Z ω := mul_comm _ _)
        (ae_restrict_of_ae (hXn_lim.mono fun ω hω ↦ by
          have hc : Tendsto (fun n ↦ Complex.exp (Complex.I * (X_n n ω : ℂ))) atTop
              (𝓝 (Complex.exp (Complex.I * (X ω : ℂ)))) :=
            (Complex.continuous_exp.tendsto _).comp
              (((Complex.continuous_ofReal.tendsto _).comp hω).const_mul Complex.I)
          simpa using (tendsto_const_nhds (x := Z ω)).mul
            ((hc.sub (tendsto_const_nhds (x := Complex.exp (Complex.I * (X ω : ℂ))))).norm)))
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hl1 (ε / 2) (half_pos hε)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hdom_lim (ε / 2) (half_pos hε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hi_n : IntegrableOn (fun ω ↦ (Z_n n ω : ℂ) * Complex.exp (Complex.I * (X_n n ω : ℂ)))
        S μ :=
      (hZn_int n).restrict.mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          (hZn_int n).restrict.aestronglyMeasurable).mul
          (Complex.continuous_exp.comp_aestronglyMeasurable
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable
              (hXn_sm n).restrict).const_mul Complex.I)))
        (ae_of_all _ fun ω ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hZn_nn n ω),
            hnorm_cexp, mul_one])
    have hi_0 : IntegrableOn (fun ω ↦ (Z ω : ℂ) * Complex.exp (Complex.I * (X ω : ℂ))) S μ :=
      hZ_int.restrict.mono'
        ((Complex.continuous_ofReal.comp_aestronglyMeasurable
          hZ_int.restrict.aestronglyMeasurable).mul
          (Complex.continuous_exp.comp_aestronglyMeasurable
            ((Complex.continuous_ofReal.comp_aestronglyMeasurable
              hX_sm.restrict).const_mul Complex.I)))
        (ae_of_all _ fun ω ↦ by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω),
            hnorm_cexp, mul_one])
    have hpt : ∀ ω, ‖(Z_n n ω : ℂ) * Complex.exp (Complex.I * (X_n n ω : ℂ)) -
          (Z ω : ℂ) * Complex.exp (Complex.I * (X ω : ℂ))‖ ≤
        |Z_n n ω - Z ω| +
          Z ω * ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
            Complex.exp (Complex.I * (X ω : ℂ))‖ := fun ω ↦ by
      have hsplit : (Z_n n ω : ℂ) * Complex.exp (Complex.I * (X_n n ω : ℂ)) -
            (Z ω : ℂ) * Complex.exp (Complex.I * (X ω : ℂ)) =
          ((Z_n n ω - Z ω : ℝ) : ℂ) * Complex.exp (Complex.I * (X_n n ω : ℂ)) +
          (Z ω : ℂ) * (Complex.exp (Complex.I * (X_n n ω : ℂ)) -
            Complex.exp (Complex.I * (X ω : ℂ))) := by push_cast; ring
      rw [hsplit]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_of_nonneg (hZ_nn ω), hnorm_cexp, mul_one]
    have hbd1 : ∫ ω in S, |Z_n n ω - Z ω| ∂μ < ε / 2 :=
      (setIntegral_le_integral ((hZn_int n).sub hZ_int).abs
        (ae_of_all _ fun _ ↦ abs_nonneg _)).trans_lt
        (by simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using
          hN₁ n (le_trans (le_max_left _ _) hn))
    have hbd2 : ∫ ω in S, Z ω * ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
          Complex.exp (Complex.I * (X ω : ℂ))‖ ∂μ < ε / 2 := by
      simpa [Real.dist_eq,
        abs_of_nonneg (integral_nonneg fun ω ↦ mul_nonneg (hZ_nn ω) (norm_nonneg _))] using
        hN₂ n (le_trans (le_max_right _ _) hn)
    have hint_d2 : IntegrableOn (fun ω ↦ Z ω * ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
          Complex.exp (Complex.I * (X ω : ℂ))‖) S μ :=
      (hZ_int.restrict.const_mul 2).mono'
        (hZ_int.restrict.aestronglyMeasurable.mul
          (((Complex.continuous_exp.comp_aestronglyMeasurable
              ((Complex.continuous_ofReal.comp_aestronglyMeasurable
                (hXn_sm n).restrict).const_mul Complex.I)).sub
            (Complex.continuous_exp.comp_aestronglyMeasurable
              ((Complex.continuous_ofReal.comp_aestronglyMeasurable
                hX_sm.restrict).const_mul Complex.I))).norm))
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hZ_nn ω) (norm_nonneg _))]
          have h2 : ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
              Complex.exp (Complex.I * (X ω : ℂ))‖ ≤ 2 :=
            (norm_sub_le _ _).trans (by rw [hnorm_cexp, hnorm_cexp]; norm_num)
          calc Z ω * ‖_‖ ≤ Z ω * 2 := mul_le_mul_of_nonneg_left h2 (hZ_nn ω)
            _ = 2 * Z ω := mul_comm _ _)
    rw [← integral_sub hi_n hi_0]
    calc ‖∫ ω in S, _ ∂μ‖
        ≤ ∫ ω in S, ‖(Z_n n ω : ℂ) * Complex.exp (Complex.I * (X_n n ω : ℂ)) -
            (Z ω : ℂ) * Complex.exp (Complex.I * (X ω : ℂ))‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω in S, (|Z_n n ω - Z ω| +
            Z ω * ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
              Complex.exp (Complex.I * (X ω : ℂ))‖) ∂μ :=
          integral_mono (hi_n.sub hi_0).norm
            (((hZn_int n).sub hZ_int).abs.restrict.add hint_d2) hpt
      _ = (∫ ω in S, |Z_n n ω - Z ω| ∂μ) +
            ∫ ω in S, Z ω * ‖Complex.exp (Complex.I * (X_n n ω : ℂ)) -
              Complex.exp (Complex.I * (X ω : ℂ))‖ ∂μ :=
          integral_add ((hZn_int n).sub hZ_int).abs.restrict hint_d2
      _ < ε := by linarith
  have hrhs_lim : Tendsto (fun n ↦ c * ∫ ω in S, (Z_n n ω : ℂ) ∂μ) atTop
      (𝓝 (c * ∫ ω in S, (Z ω : ℂ) ∂μ)) := by
    refine tendsto_const_nhds.mul ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hl1 ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hci_n : IntegrableOn (fun ω ↦ (Z_n n ω : ℂ)) S μ :=
      Complex.ofRealCLM.integrable_comp (hZn_int n).restrict
    have hci_0 : IntegrableOn (fun ω ↦ (Z ω : ℂ)) S μ :=
      Complex.ofRealCLM.integrable_comp hZ_int.restrict
    rw [← integral_sub hci_n hci_0]
    calc ‖∫ ω in S, ((Z_n n ω : ℂ) - (Z ω : ℂ)) ∂μ‖
        ≤ ∫ ω in S, ‖(Z_n n ω : ℂ) - (Z ω : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
      _ = ∫ ω in S, |Z_n n ω - Z ω| ∂μ :=
          integral_congr_ae (ae_of_all _ fun ω ↦ by
            dsimp only
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs])
      _ ≤ ∫ ω, |Z_n n ω - Z ω| ∂μ :=
          setIntegral_le_integral ((hZn_int n).sub hZ_int).abs (ae_of_all _ fun _ ↦ abs_nonneg _)
      _ < ε := by
          simpa [Real.dist_eq, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)] using hN n hn
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun n ↦ (hcexp_n n).symm)

/-- **Unbounded-drift Cameron–Martin–Girsanov equivalence under Novikov's condition:**
Given any `θ : Fin m → PredictableL2 μ ℱ T` whose Doléans–Dade exponential satisfies
`Integrable (doleansDadeExp hW T θ T) μ` and `∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1`
(in particular whenever `novikov_terminal_expectation_eq_one` holds), the tilted measure
`girsanovMeasure hW T θ` is a probability measure **mutually absolutely continuous** with `μ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.5.1 / Corollary 3.5.13 (Probability measure equivalence under Novikov's condition)"
  (relation := adapted)]
theorem novikov_girsanov_equiv {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0) (θ : Fin m → PredictableL2 μ ℱ T)
    (hZ_int : Integrable (doleansDadeExp hW T θ T) μ)
    (hZ_one : ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1) :
    IsProbabilityMeasure (girsanovMeasure hW T θ) ∧
    girsanovMeasure hW T θ ≪ μ ∧
    μ ≪ girsanovMeasure hW T θ := by
  have hQ_prob : IsProbabilityMeasure (girsanovMeasure hW T θ) := by
    refine ⟨?_⟩
    rw [girsanovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hZ_int
        (ae_of_all _ fun ω ↦ (doleans_dade_exp_pos hW T θ T ω).le),
      hZ_one, ENNReal.ofReal_one]
  refine ⟨hQ_prob, withDensity_absolutelyContinuous _ _, ?_⟩
  refine Measure.AbsolutelyContinuous.mk fun s hs hQs ↦ ?_
  rw [girsanovMeasure, withDensity_apply _ hs] at hQs
  have hae : ∀ᵐ ω ∂(μ.restrict s), ENNReal.ofReal (doleansDadeExp hW T θ T ω) = 0 :=
    (lintegral_eq_zero_iff'
      ((hZ_int.aestronglyMeasurable.aemeasurable.restrict).ennreal_ofReal)).mp hQs
  have hbot : ∀ᵐ ω ∂(μ.restrict s), False :=
    hae.mono fun ω hω ↦ (ENNReal.ofReal_pos.mpr (doleans_dade_exp_pos hW T θ T ω)).ne' hω
  rw [ae_iff] at hbot
  simpa [Measure.restrict_apply_univ] using hbot

end OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
