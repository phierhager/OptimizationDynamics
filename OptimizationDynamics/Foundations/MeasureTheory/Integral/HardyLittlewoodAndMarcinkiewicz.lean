/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
public import Mathlib.Topology.MetricSpace.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Marcinkiewicz Interpolation and Hardy–Littlewood Maximal Theorem

Formalizes two foundational pillars of real and harmonic analysis at maximal Mathlib generality:

1. **Extended-real layer-cake formula (`lintegral_rpow_eq_lintegral_meas_lt`)**:
   for any `[MeasurableSpace α]`, any measure `μ : Measure α` (no `σ`-finiteness required), any
   `AEMeasurable f : α → ℝ≥0∞`, and any `p > 0`:
   `∫⁻ ω, f ω ^ p ∂μ = ∫⁻ t in Ioi 0, ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | ofReal t < f ω}`.
2. **Unconditional Marcinkiewicz Interpolation (`marcinkiewicz_interpolation_top`,
   `marcinkiewicz_interpolation`, plus `eLpNorm` corollaries)**:
   for arbitrary measurable spaces `(α, μ)` and `(β, ν)` (no `σ`-finiteness required), arbitrary
   normed spaces `E, F`, and any a.e.-subadditive operator `T`:
   - Endpoint `p₁ = ∞` (`0 < p₀ < p < ∞`): exact constant
     `2 * (p / (p - p₀)) ^ (1 / p) * C₀ ^ (p₀ / p) * C₁ ^ (1 - p₀ / p)`.
   - Finite endpoints (`0 < p₀ < p < p₁ < ∞`): exact constant
     `2 * (p / (p - p₀) + p / (p₁ - p)) ^ (1 / p) * C₀ ^ (1 - θ) * C₁ ^ θ`
     where `1 / p = (1 - θ) / p₀ + θ / p₁`.
3. **Hardy–Littlewood Maximal Theorem on Arbitrary Doubling Metric Measure Spaces (`hlMax`)**:
   - `isOpen_hlMax_gt` & `measurable_hlMax`: unconditional lower semicontinuity and measurability
     on every `PseudoMetricSpace` with `OpensMeasurableSpace` (no doubling, no `σ`-finiteness, no
     measurability assumed on `f`).
   - `vitali_three_finset`: exact `τ = 3` finite Vitali covering lemma by greedy selection.
   - `hlMax_weak_one_one`: `t * μ {x | t < hlMax μ f x} ≤ D * ∫⁻ y, ‖f y‖ₑ ∂μ` for every
     second-countable `PseudoMetricSpace` with a `3`-doubling measure `μ`.
   - `hlMax_strong_top`: `hlMax μ f x ≤ eLpNormEssSup f μ`.
   - `hlMax_strong_lp`: strong `(p, p)` bound for all `1 < p < ∞` with explicit constant
     `2 * (p / (p - 1)) ^ (1 / p) * D ^ (1 / p)`.
   - `addHaar_doubling_three`, `hlMax_weak_one_one_addHaar`, `hlMax_strong_lp_addHaar`:
     immediate specializations with exact doubling constant `D = 3 ^ Module.finrank ℝ E` for every
     additive Haar measure on every finite-dimensional real normed space `E`.

Background references: [evans2010] and [brezis2011].
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology ENNReal NNReal BigOperators

namespace OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz

section LayerCakeAndRpow

private lemma lintegral_rpow_Ioo {q a : ℝ} (hq : 0 < q) (ha : 0 ≤ a) :
    ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (t ^ (q - 1)) = ENNReal.ofReal (a ^ q / q) := by
  have hint_ii : IntervalIntegrable (fun t : ℝ ↦ t ^ (q - 1)) volume 0 a :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint_ioo : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioo 0 a) volume :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mp hint_ii).mono_set Ioo_subset_Ioc_self
  rw [← ofReal_integral_eq_lintegral_ofReal hint_ioo
    ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht ↦
      Real.rpow_nonneg ht.1.le _))]
  have heq : ∫ t in Ioo (0 : ℝ) a, t ^ (q - 1) = ∫ t in (0 : ℝ)..a, t ^ (q - 1) := by
    rw [intervalIntegral.integral_of_le ha, integral_Ioc_eq_integral_Ioo]
  rw [heq, integral_rpow (Or.inl (by linarith)), show q - 1 + 1 = q by ring,
    Real.zero_rpow hq.ne', sub_zero]

private lemma lintegral_rpow_Ioi {q a : ℝ} (hq : q < 0) (ha : 0 < a) :
    ∫⁻ t in Ioi a, ENNReal.ofReal (t ^ (q - 1)) = ENNReal.ofReal (a ^ q / (-q)) := by
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (q - 1)) (Ioi a) volume :=
    integrableOn_Ioi_rpow_of_lt (by linarith) ha
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
      Real.rpow_nonneg (ha.trans ht).le _))]
  have hval : ∫ t in Ioi a, t ^ (q - 1) = a ^ q / (-q) := by
    have hlim : Tendsto (fun t : ℝ ↦ t ^ q / q) atTop (𝓝 0) := by
      simpa using (tendsto_rpow_neg_atTop (neg_pos.mpr hq)).div_const q
    have hd : ∀ t ∈ Ici a, HasDerivAt (fun s : ℝ ↦ s ^ q / q) (t ^ (q - 1)) t := fun t ht ↦ by
      have ht_pos : 0 < t := lt_of_lt_of_le ha ht
      have h0 := (Real.hasDerivAt_rpow_const (p := q) (Or.inl ht_pos.ne')).div_const q
      exact h0.congr_deriv (mul_div_cancel_left₀ _ hq.ne)
    have hi := integral_Ioi_of_hasDerivAt_of_tendsto' hd hint hlim
    rw [hi]; ring
  rw [hval]

private lemma lintegral_rpow_Ioi_zero_eq_top {p : ℝ} (hp : 0 < p) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) = ⊤ := by
  rw [eq_top_iff]
  refine le_of_forall_lt fun c hc ↦ ?_
  lift c to ℝ≥0 using hc.ne
  let a : ℝ := ((c : ℝ) + 1) ^ (1 / p)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos (by positivity) _
  have hap : a ^ p = (c : ℝ) + 1 := by
    dsimp [a]; rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hp.ne', Real.rpow_one]
  have hstep : ENNReal.ofReal (a ^ p) =
      ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (p * t ^ (p - 1)) := by
    rw [show (fun t : ℝ ↦ ENNReal.ofReal (p * t ^ (p - 1))) =
      fun t ↦ ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - 1)) from
      funext fun t ↦ ENNReal.ofReal_mul hp.le,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_rpow_Ioo hp ha_pos.le,
      ← ENNReal.ofReal_mul hp.le, mul_div_cancel₀ _ hp.ne']
  calc (c : ℝ≥0∞) < ENNReal.ofReal ((c : ℝ) + 1) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
    _ = ∫⁻ t in Ioo (0 : ℝ) a, ENNReal.ofReal (p * t ^ (p - 1)) := by rw [← hap, hstep]
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) :=
        lintegral_mono_set Ioo_subset_Ioi_self

/-- **Extended-real layer-cake formula (Cavalieri's principle)** with no `σ`-finiteness or
finiteness hypothesis on `f`: for every `AEMeasurable f : α → ℝ≥0∞` and every `p > 0`,
`∫⁻ ω, f ω ^ p ∂μ = ∫⁻ t in Ioi 0, ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | ofReal t < f ω}`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Section 4.3, Layer cake representation" (relation := adapted)]
theorem lintegral_rpow_eq_lintegral_meas_lt {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {p : ℝ} (hp : 0 < p) :
    ∫⁻ ω, f ω ^ p ∂μ =
      ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | ENNReal.ofReal t < f ω} := by
  by_cases htop : μ {ω | f ω = ⊤} = 0
  · have hae_ne : ∀ᵐ ω ∂μ, f ω ≠ ⊤ := by
      rw [ae_iff]; simpa only [not_not, ne_eq] using htop
    let fr : α → ℝ := fun ω ↦ (f ω).toReal
    have hfr_nn : 0 ≤ᵐ[μ] fr := Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg
    have hfr_m : AEMeasurable fr μ := hf.ennreal_toReal
    have hg_ii : ∀ t > (0 : ℝ), IntervalIntegrable (fun s : ℝ ↦ p * s ^ (p - 1)) volume 0 t :=
      fun t _ ↦ (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul p
    have hg_nn : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), 0 ≤ p * t ^ (p - 1) :=
      (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht ↦
        mul_nonneg hp.le (Real.rpow_nonneg ht.le _))
    have hlc := lintegral_comp_eq_lintegral_meas_lt_mul μ hfr_nn hfr_m hg_ii hg_nn
    have hL : ∫⁻ ω, f ω ^ p ∂μ =
        ∫⁻ ω, ENNReal.ofReal (∫ t in (0 : ℝ)..fr ω, p * t ^ (p - 1)) ∂μ := by
      refine lintegral_congr_ae (hae_ne.mono fun ω hω ↦ ?_)
      dsimp only
      have hval : ∫ t in (0 : ℝ)..fr ω, p * t ^ (p - 1) = (fr ω) ^ p := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          show p - 1 + 1 = p by ring, Real.zero_rpow hp.ne', sub_zero]
        field_simp [hp.ne']
      rw [hval, ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le,
        ENNReal.ofReal_toReal hω]
    have hR : ∫⁻ t in Ioi (0 : ℝ),
          μ {a : α | t < fr a} * ENNReal.ofReal (p * t ^ (p - 1)) =
        ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | ENNReal.ofReal t < f ω} := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [mul_comm]; congr 1
      have hset : ({a : α | t < fr a} : Set α) =ᵐ[μ] {ω : α | ENNReal.ofReal t < f ω} := by
        filter_upwards [hae_ne] with ω hω
        exact propext (by dsimp [fr]; rw [ENNReal.ofReal_lt_iff_lt_toReal ht.le hω])
      exact measure_congr hset
    exact hL.trans (hlc.trans hR)
  · have hφ_eq : hf.mk f =ᵐ[μ] f := hf.ae_eq_mk.symm
    have hL : ∫⁻ ω, f ω ^ p ∂μ = ⊤ := by
      rw [eq_top_iff]
      let Tset : Set α := {ω | hf.mk f ω = ⊤}
      have hTm : MeasurableSet Tset := hf.measurable_mk (measurableSet_singleton ⊤)
      have hμT : μ Tset ≠ 0 := by
        have hseq : Tset =ᵐ[μ] {ω | f ω = ⊤} := by
          filter_upwards [hφ_eq] with ω hω; exact propext (by simp [Tset, hω])
        rwa [measure_congr hseq]
      have hsub : ⊤ * μ Tset ≤ ∫⁻ ω, (hf.mk f ω) ^ p ∂μ := by
        calc ⊤ * μ Tset = ∫⁻ _ in Tset, (⊤ : ℝ≥0∞) ∂μ := (setLIntegral_const _ _).symm
          _ = ∫⁻ ω in Tset, (hf.mk f ω) ^ p ∂μ :=
              setLIntegral_congr_fun hTm fun ω hω ↦ by rw [hω, ENNReal.top_rpow_of_pos hp]
          _ ≤ ∫⁻ ω, (hf.mk f ω) ^ p ∂μ := setLIntegral_le_lintegral _ _
      have heq_i : ∫⁻ ω, (hf.mk f ω) ^ p ∂μ = ∫⁻ ω, f ω ^ p ∂μ :=
        lintegral_congr_ae (hφ_eq.mono fun ω hω ↦ by dsimp only; rw [hω])
      rwa [heq_i, ENNReal.top_mul hμT] at hsub
    have hR : ∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | ENNReal.ofReal t < f ω} = ⊤ := by
      rw [eq_top_iff]
      calc (⊤ : ℝ≥0∞) = ⊤ * μ {ω | f ω = ⊤} := (ENNReal.top_mul htop).symm
        _ = (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1))) * μ {ω | f ω = ⊤} := by
            rw [lintegral_rpow_Ioi_zero_eq_top hp]
        _ = ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | f ω = ⊤} :=
            (lintegral_mul_const _ (ENNReal.measurable_ofReal.comp
              (measurable_const.mul (measurable_id.pow_const _)))).symm
        _ ≤ ∫⁻ t in Ioi (0 : ℝ),
              ENNReal.ofReal (p * t ^ (p - 1)) * μ {ω | ENNReal.ofReal t < f ω} :=
            setLIntegral_mono' measurableSet_Ioi fun t _ ↦
              mul_le_mul' le_rfl (measure_mono fun ω (hω : f ω = ⊤) ↦
                show ENNReal.ofReal t < f ω by rw [hω]; exact ENNReal.ofReal_lt_top)
    rw [hL, hR]

end LayerCakeAndRpow

section MarcinkiewiczInterpolation

/-- Replace an `AEMeasurable` finite `ℝ≥0∞`-valued function by a genuinely `Measurable`
finite `ℝ≥0∞`-valued representative agreeing `μ`-a.e. -/
private lemma exists_measurable_finite_rep {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : AEStronglyMeasurable f μ) :
    ∃ φ : α → ℝ≥0∞, Measurable φ ∧ (∀ x, φ x ≠ ⊤) ∧ φ =ᵐ[μ] fun x ↦ ‖f x‖ₑ := by
  let ψ : α → ℝ≥0∞ := hf.enorm.mk (fun x ↦ ‖f x‖ₑ)
  have hψm : Measurable ψ := hf.enorm.measurable_mk
  let φ : α → ℝ≥0∞ := fun x ↦ if ψ x = ⊤ then 0 else ψ x
  refine ⟨φ, Measurable.ite (hψm (measurableSet_singleton ⊤)) measurable_const hψm,
    fun x ↦ by dsimp [φ]; split_ifs with h <;> simp [h], ?_⟩
  filter_upwards [hf.enorm.ae_eq_mk.symm] with x hx
  have hx' : ψ x = ‖f x‖ₑ := hx
  have hne : ψ x ≠ ⊤ := hx'.symm ▸ enorm_ne_top
  simp [φ, hx']

private lemma sigmaFinite_restrict_support_meas {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {φ : α → ℝ≥0∞} (hφ : Measurable φ) (hφ_fin : ∀ x, φ x ≠ ⊤)
    {p : ℝ} (_hp : 0 < p) (hfin : ∫⁻ x, φ x ^ p ∂μ ≠ ⊤) :
    SigmaFinite (μ.restrict {x | φ x ≠ 0}) := by
  let g := fun x ↦ φ x ^ p
  have hg : Measurable g := hφ.pow_const p
  let A : ℕ → Set α := fun n ↦ {x | ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ < g x}
  let S : Set α := {x | φ x ≠ 0}
  have hSm : MeasurableSet S := (hφ (measurableSet_singleton 0)).compl
  refine ⟨⟨⟨fun n ↦ A n ∪ Sᶜ, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [Measure.restrict_apply' hSm]
    have hsub : (A n ∪ Sᶜ) ∩ S = A n ∩ S := by ext x; simp [or_and_right]
    rw [hsub]
    calc μ (A n ∩ S) ≤ μ (A n) := measure_mono inter_subset_left
      _ < ⊤ := by
          have hpos : (0 : ℝ≥0∞) < ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
            ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
          have hmk : ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ (A n) ≤ ∫⁻ x, g x ∂μ := by
            calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * μ (A n)
                = ∫⁻ _ in A n, ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ∂μ := (setLIntegral_const _ _).symm
              _ ≤ ∫⁻ x in A n, g x ∂μ :=
                  setLIntegral_mono' (measurableSet_lt measurable_const hg)
                    fun _ hx ↦ le_of_lt hx
              _ ≤ ∫⁻ x, g x ∂μ := setLIntegral_le_lintegral _ _
          exact lt_top_iff_ne_top.mpr fun hμ ↦ by
            rw [hμ, ENNReal.mul_top hpos.ne'] at hmk
            exact hfin (top_unique hmk)
  · ext x; simp only [mem_iUnion, mem_union, mem_compl_iff, S, mem_ofPred_eq, not_not, mem_univ,
      iff_true]
    by_cases hx : φ x = 0
    · exact ⟨0, Or.inr hx⟩
    · have hgp : 0 < g x := ENNReal.rpow_pos (pos_iff_ne_zero.mpr hx) (hφ_fin x)
      obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt hgp.ne'
      refine ⟨n, Or.inl ?_⟩
      calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ (n : ℝ≥0∞)⁻¹ := by
            cases n with
            | zero => simp
            | succ m => exact ENNReal.inv_le_inv.mpr (by exact_mod_cast Nat.le_succ (m + 1))
        _ < g x := hn

private lemma marcinkiewicz_high_part {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {φ : α → ℝ≥0∞} (hφ : Measurable φ) (hφ_fin : ∀ x, φ x ≠ ⊤)
    {p₀ p c : ℝ} (hp₀ : 0 < p₀) (hp : p₀ < p) (hc : 0 < c)
    (hfin : ∫⁻ x, φ x ^ p ∂μ ≠ ⊤) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₀ - 1)) *
        ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ =
      ENNReal.ofReal ((p / (p - p₀)) * c ^ (-(p - p₀))) * ∫⁻ x, φ x ^ p ∂μ := by
  have hp_pos : 0 < p := hp₀.trans hp
  have hq : 0 < p - p₀ := sub_pos.mpr hp
  let S : Set α := {x | φ x ≠ 0}
  have hSm : MeasurableSet S := (hφ (measurableSet_singleton 0)).compl
  have : SigmaFinite (μ.restrict S) := sigmaFinite_restrict_support_meas hφ hφ_fin hp_pos hfin
  let K : ℝ → α → ℝ≥0∞ := fun t x ↦
    if ENNReal.ofReal (c * t) < φ x then
      ENNReal.ofReal (p * t ^ (p - p₀ - 1)) * φ x ^ p₀
    else 0
  have hstep1 : ∀ t : ℝ,
      ENNReal.ofReal (p * t ^ (p - p₀ - 1)) *
        ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ =
      ∫⁻ x in S, K t x ∂μ := fun t ↦ by
    have h1 : (fun x : α ↦ if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) =
        S.indicator fun x ↦ if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0 := by
      funext x
      by_cases hx : ENNReal.ofReal (c * t) < φ x
      · have hxS : x ∈ S := pos_iff_ne_zero.mp (lt_of_le_of_lt (zero_le) hx)
        simp [Set.indicator_of_mem hxS, hx]
      · by_cases hxS : x ∈ S <;> simp [hxS, hx]
    rw [h1, lintegral_indicator hSm,
      ← lintegral_const_mul _ (Measurable.ite (measurableSet_lt measurable_const hφ)
        (hφ.pow_const p₀) measurable_const)]
    refine setLIntegral_congr_fun hSm fun x _ ↦ by dsimp only [K]; split_ifs <;> simp
  simp_rw [hstep1]
  have hKm : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst))
        (hφ.comp measurable_snd))
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_fst.pow_const (p - p₀ - 1)))).mul
        ((hφ.comp measurable_snd).pow_const p₀))
      measurable_const
  rw [lintegral_lintegral_swap hKm.aemeasurable]
  have hinner : ∀ x : α,
      ∫⁻ t in Ioi (0 : ℝ), K t x =
        ENNReal.ofReal ((p / (p - p₀)) * c ^ (-(p - p₀))) * φ x ^ p := fun x ↦ by
    by_cases hx : φ x = 0
    · simp [K, hx, ENNReal.zero_rpow_of_pos hp_pos]
    · have ha_pos : 0 < (φ x).toReal / c := div_pos (ENNReal.toReal_pos hx (hφ_fin x)) hc
      have hset : ∀ t ∈ Ioi (0 : ℝ),
          K t x = (Ioo (0 : ℝ) ((φ x).toReal / c)).indicator
            (fun s ↦ ENNReal.ofReal (p * s ^ (p - p₀ - 1)) * φ x ^ p₀) t := fun t ht ↦ by
        have hiff : ENNReal.ofReal (c * t) < φ x ↔ t < (φ x).toReal / c := by
          rw [ENNReal.ofReal_lt_iff_lt_toReal (mul_nonneg hc.le ht.le) (hφ_fin x),
            lt_div_iff₀ hc, mul_comm]
        dsimp only [K]
        by_cases hct : ENNReal.ofReal (c * t) < φ x
        · have hmem : t ∈ Ioo (0 : ℝ) ((φ x).toReal / c) := ⟨ht, hiff.mp hct⟩
          simp only [hct, ↓reduceIte, Set.indicator_of_mem hmem]
        · have hnmem : t ∉ Ioo (0 : ℝ) ((φ x).toReal / c) := fun hm ↦ hct (hiff.mpr hm.2)
          simp only [hct, ↓reduceIte, Set.indicator_of_notMem hnmem]
      rw [setLIntegral_congr_fun measurableSet_Ioi hset, lintegral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo,
        inter_eq_self_of_subset_left Ioo_subset_Ioi_self]
      have hm_rpow : Measurable (fun t : ℝ ↦ ENNReal.ofReal (p * t ^ (p - p₀ - 1))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
      rw [lintegral_mul_const (φ x ^ p₀) hm_rpow]
      have h1d : ∫⁻ t in Ioo (0 : ℝ) ((φ x).toReal / c), ENNReal.ofReal (p * t ^ (p - p₀ - 1)) =
          ENNReal.ofReal (p * (((φ x).toReal / c) ^ (p - p₀) / (p - p₀))) := by
        rw [show (fun t : ℝ ↦ ENNReal.ofReal (p * t ^ (p - p₀ - 1))) =
          fun t ↦ ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - p₀ - 1)) from
          funext fun t ↦ ENNReal.ofReal_mul hp_pos.le,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_rpow_Ioo hq ha_pos.le, ← ENNReal.ofReal_mul hp_pos.le]
      rw [h1d]
      have hf_eq : φ x ^ p₀ = ENNReal.ofReal ((φ x).toReal ^ p₀) := by
        have := ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp₀.le (x := (φ x).toReal)
        rw [ENNReal.ofReal_toReal (hφ_fin x)] at this; exact this
      have hfp_eq : φ x ^ p = ENNReal.ofReal ((φ x).toReal ^ p) := by
        have := ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp_pos.le (x := (φ x).toReal)
        rw [ENNReal.ofReal_toReal (hφ_fin x)] at this; exact this
      rw [hf_eq, hfp_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hdiv : ((φ x).toReal / c) ^ (p - p₀) = (φ x).toReal ^ (p - p₀) * c ^ (-(p - p₀)) := by
        rw [Real.div_rpow ENNReal.toReal_nonneg hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le]
      have hadd : (φ x).toReal ^ (p - p₀) * (φ x).toReal ^ p₀ = (φ x).toReal ^ p := by
        rw [← Real.rpow_add (ENNReal.toReal_pos hx (hφ_fin x)), sub_add_cancel]
      calc p * (((φ x).toReal / c) ^ (p - p₀) / (p - p₀)) * (φ x).toReal ^ p₀
          = (p / (p - p₀)) * c ^ (-(p - p₀)) *
              ((φ x).toReal ^ (p - p₀) * (φ x).toReal ^ p₀) := by rw [hdiv]; ring
        _ = (p / (p - p₀)) * c ^ (-(p - p₀)) * (φ x).toReal ^ p := by rw [hadd]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (hφ.pow_const p)]
  congr 1
  rw [← lintegral_indicator hSm]
  refine lintegral_congr fun x ↦ by
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · have h0 : φ x = 0 := not_not.mp hx
      simp [Set.indicator_of_notMem hx, h0, ENNReal.zero_rpow_of_pos hp_pos]

private lemma marcinkiewicz_low_part {α : Type*} [MeasurableSpace α]
    (μ : Measure α) {φ : α → ℝ≥0∞} (hφ : Measurable φ) (hφ_fin : ∀ x, φ x ≠ ⊤)
    {p p₁ c : ℝ} (hp : 0 < p) (hp₁ : p < p₁) (hc : 0 < c)
    (hfin : ∫⁻ x, φ x ^ p ∂μ ≠ ⊤) :
    ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₁ - 1)) *
        ∫⁻ x, (if φ x ≤ ENNReal.ofReal (c * t) then φ x ^ p₁ else 0) ∂μ =
      ENNReal.ofReal ((p / (p₁ - p)) * c ^ (p₁ - p)) * ∫⁻ x, φ x ^ p ∂μ := by
  have hp₁_pos : 0 < p₁ := hp.trans hp₁
  have hq : p - p₁ < 0 := sub_neg.mpr hp₁
  let S : Set α := {x | φ x ≠ 0}
  have hSm : MeasurableSet S := (hφ (measurableSet_singleton 0)).compl
  have : SigmaFinite (μ.restrict S) := sigmaFinite_restrict_support_meas hφ hφ_fin hp hfin
  let K : ℝ → α → ℝ≥0∞ := fun t x ↦
    if φ x ≤ ENNReal.ofReal (c * t) then
      ENNReal.ofReal (p * t ^ (p - p₁ - 1)) * φ x ^ p₁
    else 0
  have hstep1 : ∀ t : ℝ,
      ENNReal.ofReal (p * t ^ (p - p₁ - 1)) *
        ∫⁻ x, (if φ x ≤ ENNReal.ofReal (c * t) then φ x ^ p₁ else 0) ∂μ =
      ∫⁻ x in S, K t x ∂μ := fun t ↦ by
    have h1 : (fun x : α ↦ if φ x ≤ ENNReal.ofReal (c * t) then φ x ^ p₁ else 0) =
        S.indicator fun x ↦ if φ x ≤ ENNReal.ofReal (c * t) then φ x ^ p₁ else 0 := by
      funext x
      by_cases hxS : x ∈ S
      · simp [Set.indicator_of_mem hxS]
      · have h0 : φ x = 0 := not_not.mp hxS
        simp [Set.indicator_of_notMem hxS, h0, ENNReal.zero_rpow_of_pos hp₁_pos]
    rw [h1, lintegral_indicator hSm,
      ← lintegral_const_mul _ (Measurable.ite (measurableSet_le hφ measurable_const)
        (hφ.pow_const p₁) measurable_const)]
    refine setLIntegral_congr_fun hSm fun x _ ↦ by dsimp only [K]; split_ifs <;> simp
  simp_rw [hstep1]
  have hKm : Measurable (Function.uncurry K) :=
    Measurable.ite
      (measurableSet_le (hφ.comp measurable_snd)
        (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst)))
      ((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_fst.pow_const (p - p₁ - 1)))).mul
        ((hφ.comp measurable_snd).pow_const p₁))
      measurable_const
  rw [lintegral_lintegral_swap hKm.aemeasurable]
  have hinner : ∀ x : α,
      ∫⁻ t in Ioi (0 : ℝ), K t x =
        ENNReal.ofReal ((p / (p₁ - p)) * c ^ (p₁ - p)) * φ x ^ p := fun x ↦ by
    by_cases hx : φ x = 0
    · simp [K, hx, ENNReal.zero_rpow_of_pos hp₁_pos, ENNReal.zero_rpow_of_pos hp]
    · have ha_pos : 0 < (φ x).toReal / c := div_pos (ENNReal.toReal_pos hx (hφ_fin x)) hc
      have hset : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
          K t x = (Ioi ((φ x).toReal / c)).indicator
            (fun s ↦ ENNReal.ofReal (p * s ^ (p - p₁ - 1)) * φ x ^ p₁) t := by
        have hne : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ≠ (φ x).toReal / c := by
          rw [ae_iff]
          have hsub : {t : ℝ | ¬t ≠ (φ x).toReal / c} = {(φ x).toReal / c} := by ext; simp
          rw [hsub]
          exact le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (by simp)) (zero_le)
        filter_upwards [ae_restrict_mem measurableSet_Ioi, hne] with t ht htne
        have hiff : φ x ≤ ENNReal.ofReal (c * t) ↔ (φ x).toReal / c ≤ t := by
          have h0 : φ x ≤ ENNReal.ofReal (c * t) ↔ (φ x).toReal ≤ c * t := by
            rw [← ENNReal.ofReal_toReal (hφ_fin x),
              ENNReal.ofReal_le_ofReal_iff (mul_nonneg hc.le ht.le),
              ENNReal.toReal_ofReal ENNReal.toReal_nonneg]
          rw [h0, div_le_iff₀ hc, mul_comm]
        dsimp only [K]
        by_cases hct : φ x ≤ ENNReal.ofReal (c * t)
        · have hmem : t ∈ Ioi ((φ x).toReal / c) := lt_of_le_of_ne (hiff.mp hct) htne.symm
          simp only [hct, ↓reduceIte, Set.indicator_of_mem hmem]
        · have hnmem : t ∉ Ioi ((φ x).toReal / c) := fun hm ↦ hct (hiff.mpr (le_of_lt hm))
          simp only [hct, ↓reduceIte, Set.indicator_of_notMem hnmem]
      rw [lintegral_congr_ae hset, lintegral_indicator measurableSet_Ioi,
        Measure.restrict_restrict measurableSet_Ioi,
        inter_eq_self_of_subset_left (Ioi_subset_Ioi ha_pos.le)]
      have hm_rpow : Measurable (fun t : ℝ ↦ ENNReal.ofReal (p * t ^ (p - p₁ - 1))) :=
        ENNReal.measurable_ofReal.comp (measurable_const.mul (measurable_id.pow_const _))
      rw [lintegral_mul_const (φ x ^ p₁) hm_rpow]
      have h1d : ∫⁻ t in Ioi ((φ x).toReal / c), ENNReal.ofReal (p * t ^ (p - p₁ - 1)) =
          ENNReal.ofReal (p * (((φ x).toReal / c) ^ (p - p₁) / (p₁ - p))) := by
        rw [show (fun t : ℝ ↦ ENNReal.ofReal (p * t ^ (p - p₁ - 1))) =
          fun t ↦ ENNReal.ofReal p * ENNReal.ofReal (t ^ (p - p₁ - 1)) from
          funext fun t ↦ ENNReal.ofReal_mul hp.le,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_rpow_Ioi hq ha_pos, ← ENNReal.ofReal_mul hp.le,
          show -(p - p₁) = p₁ - p by ring]
      rw [h1d]
      have hf_eq : φ x ^ p₁ = ENNReal.ofReal ((φ x).toReal ^ p₁) := by
        have := ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp₁_pos.le (x := (φ x).toReal)
        rw [ENNReal.ofReal_toReal (hφ_fin x)] at this; exact this
      have hfp_eq : φ x ^ p = ENNReal.ofReal ((φ x).toReal ^ p) := by
        have := ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hp.le (x := (φ x).toReal)
        rw [ENNReal.ofReal_toReal (hφ_fin x)] at this; exact this
      rw [hf_eq, hfp_eq, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hdiv : ((φ x).toReal / c) ^ (p - p₁) = (φ x).toReal ^ (p - p₁) * c ^ (p₁ - p) := by
        rw [Real.div_rpow ENNReal.toReal_nonneg hc.le, div_eq_mul_inv, ← Real.rpow_neg hc.le,
          show -(p - p₁) = p₁ - p by ring]
      have hadd : (φ x).toReal ^ (p - p₁) * (φ x).toReal ^ p₁ = (φ x).toReal ^ p := by
        rw [← Real.rpow_add (ENNReal.toReal_pos hx (hφ_fin x)), sub_add_cancel]
      calc p * (((φ x).toReal / c) ^ (p - p₁) / (p₁ - p)) * (φ x).toReal ^ p₁
          = (p / (p₁ - p)) * c ^ (p₁ - p) *
              ((φ x).toReal ^ (p - p₁) * (φ x).toReal ^ p₁) := by rw [hdiv]; ring
        _ = (p / (p₁ - p)) * c ^ (p₁ - p) * (φ x).toReal ^ p := by rw [hadd]
  simp_rw [hinner]
  rw [lintegral_const_mul _ (hφ.pow_const p)]
  congr 1
  rw [← lintegral_indicator hSm]
  refine lintegral_congr fun x ↦ by
    by_cases hx : x ∈ S
    · simp [Set.indicator_of_mem hx]
    · have h0 : φ x = 0 := not_not.mp hx
      simp [Set.indicator_of_notMem hx, h0, ENNReal.zero_rpow_of_pos hp]

private lemma weak_tail_zero {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    {T : (α → E) → (β → ℝ≥0∞)} {q p : ℝ} (hq : 0 < q) (hp : 0 < p)
    {f : α → E} (hTm : AEMeasurable (T f) ν)
    (hT0 : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ q) * ν {y | ENNReal.ofReal t < T f y} ≤
        ENNReal.ofReal ((0 : ℝ) ^ q) * ∫⁻ x, ‖f x‖ₑ ^ q ∂μ) :
    (∫⁻ y, T f y ^ p ∂ν) ^ (1 / p) = 0 := by
  have htail : ∀ t : ℝ, 0 < t → ν {y | ENNReal.ofReal t < T f y} = 0 := fun t ht ↦ by
    have h0 := hT0 t ht
    rw [Real.zero_rpow hq.ne', ENNReal.ofReal_zero, zero_mul, nonpos_iff_eq_zero,
      mul_eq_zero] at h0
    exact h0.resolve_left (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos ht _)).ne'
  have hz : ∫⁻ y, T f y ^ p ∂ν = 0 := by
    rw [lintegral_rpow_eq_lintegral_meas_lt ν hTm hp,
      setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [htail t ht, mul_zero]]
    simp
  rw [hz, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp)]

private lemma inv_weak_bound {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] {μ : Measure α} {ν : Measure β}
    {T : (α → E) → (β → ℝ≥0∞)} {q C t : ℝ} {g : α → E}
    (hC : 0 < C) (ht : 0 < t)
    (hwk : ENNReal.ofReal ((t / 2) ^ q) * ν {y | ENNReal.ofReal (t / 2) < T g y} ≤
      ENNReal.ofReal (C ^ q) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ) :
    ν {y | ENNReal.ofReal (t / 2) < T g y} ≤
      ENNReal.ofReal ((2 * C) ^ q * t ^ (-q)) * ∫⁻ x, ‖g x‖ₑ ^ q ∂μ := by
  have hpos_t2 : (0 : ℝ) < (t / 2) ^ q := Real.rpow_pos_of_pos (by linarith) q
  have hm := mul_le_mul' (le_refl (ENNReal.ofReal ((t / 2) ^ q))⁻¹) hwk
  rw [← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hpos_t2).ne'
    ENNReal.ofReal_ne_top, one_mul, ← mul_assoc] at hm
  have hcoef : (ENNReal.ofReal ((t / 2) ^ q))⁻¹ * ENNReal.ofReal (C ^ q) =
      ENNReal.ofReal ((2 * C) ^ q * t ^ (-q)) := by
    rw [← ENNReal.ofReal_inv_of_pos hpos_t2, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Real.div_rpow ht.le (by norm_num : (0 : ℝ) ≤ 2), inv_div, div_mul_eq_mul_div,
      div_eq_mul_inv, ← Real.rpow_neg ht.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC.le]
  rwa [hcoef] at hm

/-- **Marcinkiewicz Interpolation Theorem — `p₁ = ∞` endpoint** (arbitrary measurable spaces
`(α, μ)` and `(β, ν)`, no `σ`-finiteness, arbitrary normed domain `E`, arbitrary `0 < p₀ < p < ∞`,
and any a.e.-subadditive operator `T : (α → E) → (β → ℝ≥0∞)`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
theorem marcinkiewicz_interpolation_top {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β}
    {T : (α → E) → (β → ℝ≥0∞)}
    {p₀ p C₀ C₁ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ < p) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hT_meas : ∀ f, AEStronglyMeasurable f μ → AEMeasurable (T f) ν)
    (hT_sub : ∀ f g, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      ∀ᵐ y ∂ν, T (f + g) y ≤ T f y + T g y)
    (hT0 : ∀ f, AEStronglyMeasurable f μ → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ p₀) * ν {y | ENNReal.ofReal t < T f y} ≤
        ENNReal.ofReal (C₀ ^ p₀) * ∫⁻ x, ‖f x‖ₑ ^ p₀ ∂μ)
    (hT1 : ∀ f, AEStronglyMeasurable f μ → ∀ᵐ y ∂ν, T f y ≤ ENNReal.ofReal C₁ * eLpNormEssSup f μ)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ y, T f y ^ p ∂ν) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (p / (p - p₀)) ^ (1 / p) * C₀ ^ (p₀ / p) * C₁ ^ (1 - p₀ / p)) *
        (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := hp₀.trans hp
  rcases hC₁.eq_or_lt with rfl | hC₁_pos
  · have hz : T f =ᵐ[ν] 0 := (hT1 f hf).mono fun y hy ↦ by simpa using hy
    have h0 : ∫⁻ y, T f y ^ p ∂ν = 0 := by
      have hc : (fun y ↦ T f y ^ p) =ᵐ[ν] fun _ ↦ (0 : ℝ≥0∞) ^ p :=
        hz.mono fun y hy ↦ congrArg (· ^ p) hy
      rw [lintegral_congr_ae hc, ENNReal.zero_rpow_of_pos hp_pos, lintegral_zero]
    rw [h0, ENNReal.zero_rpow_of_pos (one_div_pos.mpr hp_pos)]
    exact zero_le
  rcases hC₀.eq_or_lt with rfl | hC₀_pos
  · rw [weak_tail_zero hp₀ hp_pos (hT_meas f hf) (hT0 f hf)]; exact zero_le
  by_cases hfin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ⊤
  · have hq : 0 < p - p₀ := sub_pos.mpr hp
    have hpos_c : 0 < 2 * (p / (p - p₀)) ^ (1 / p) * C₀ ^ (p₀ / p) * C₁ ^ (1 - p₀ / p) := by
      positivity
    rw [hfin, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_c).ne']
    exact le_top
  obtain ⟨φ, hφ, hφ_fin, hφ_ae⟩ := exists_measurable_finite_rep hf
  have hφ_p_eq : ∫⁻ x, φ x ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
    lintegral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hφ_fin_int : ∫⁻ x, φ x ^ p ∂μ ≠ ⊤ := hφ_p_eq.symm ▸ hfin
  let c : ℝ := (2 * C₁)⁻¹
  have hc_pos : 0 < c := by positivity
  have htail_le : ∀ t : ℝ, 0 < t →
      ν {y | ENNReal.ofReal t < T f y} ≤
        ENNReal.ofReal ((2 * C₀) ^ p₀ * t ^ (-p₀)) *
          ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ := fun t ht ↦ by
    let S₁ : Set α := {x | ENNReal.ofReal (c * t) < φ x}
    have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_const hφ
    let f₁ : α → E := S₁.indicator f
    let f₂ : α → E := S₁ᶜ.indicator f
    have hf₁_m : AEStronglyMeasurable f₁ μ := hf.indicator hS₁
    have hf₂_m : AEStronglyMeasurable f₂ μ := hf.indicator hS₁.compl
    have hf_eq : f = f₁ + f₂ := funext fun x ↦ by by_cases hx : x ∈ S₁ <;> simp [f₁, f₂, hx]
    have hf₂_ess : eLpNormEssSup f₂ μ ≤ ENNReal.ofReal (c * t) :=
      essSup_le_of_ae_le _ (hφ_ae.mono fun x hx ↦ by
        by_cases hm : x ∈ S₁
        · simp [f₂, hm]
        · have hle : φ x ≤ ENNReal.ofReal (c * t) := not_lt.mp hm
          simpa [f₂, hm, hx] using hle)
    have hT2_le : ∀ᵐ y ∂ν, T f₂ y ≤ ENNReal.ofReal (t / 2) :=
      (hT1 f₂ hf₂_m).mono fun y hy ↦ by
        calc T f₂ y ≤ ENNReal.ofReal C₁ * ENNReal.ofReal (c * t) :=
              hy.trans (mul_le_mul' le_rfl hf₂_ess)
          _ = ENNReal.ofReal (C₁ * (c * t)) := (ENNReal.ofReal_mul hC₁_pos.le).symm
          _ = ENNReal.ofReal (t / 2) := by congr 1; dsimp [c]; field_simp [hC₁_pos.ne']
    have hmeas_sub : ν {y | ENNReal.ofReal t < T f y} ≤ ν {y | ENNReal.ofReal (t / 2) < T f₁ y} :=
      measure_mono_ae (by
        filter_upwards [hf_eq ▸ hT_sub f₁ f₂ hf₁_m hf₂_m, hT2_le] with y hsub h2 hy
        have hsum : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
        by_contra hnot
        exact not_lt_of_ge (hsub.trans ((add_le_add (not_lt.mp hnot) h2).trans_eq hsum)) hy)
    have hf₁_int_eq : ∫⁻ x, ‖f₁ x‖ₑ ^ p₀ ∂μ =
        ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ :=
      lintegral_congr_ae (hφ_ae.mono fun x hx ↦ by
        have hx' : φ x = ‖f x‖ₑ := hx
        dsimp only [f₁]
        by_cases hm : x ∈ S₁
        · have hlt : ENNReal.ofReal (c * t) < φ x := hm
          rw [Set.indicator_of_mem hm, ite_eq_left hlt, hx']
        · have hle : ¬ENNReal.ofReal (c * t) < φ x := hm
          rw [Set.indicator_of_notMem hm, ite_eq_right hle, enorm_zero,
            ENNReal.zero_rpow_of_pos hp₀])
    exact hmeas_sub.trans
      ((inv_weak_bound hC₀_pos ht (hT0 f₁ hf₁_m (t / 2) (by linarith))).trans_eq
        (by rw [hf₁_int_eq]))
  have hint_le : ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal ((2 * C₀) ^ p₀ * (p / (p - p₀)) * c ^ (-(p - p₀))) *
        ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    have hq : 0 < p - p₀ := sub_pos.mpr hp
    rw [lintegral_rpow_eq_lintegral_meas_lt ν (hT_meas f hf) hp_pos]
    calc ∫⁻ t in Ioi (0 : ℝ),
            ENNReal.ofReal (p * t ^ (p - 1)) * ν {y | ENNReal.ofReal t < T f y}
        ≤ ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal ((2 * C₀) ^ p₀) *
            (ENNReal.ofReal (p * t ^ (p - p₀ - 1)) *
              ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ) :=
          setLIntegral_mono' measurableSet_Ioi fun t ht ↦
            (mul_le_mul' le_rfl (htail_le t ht)).trans_eq (by
              rw [← mul_assoc, ← mul_assoc,
                ← ENNReal.ofReal_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _)),
                ← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
              congr 2; have ht_pow : t ^ (p - 1) * t ^ (-p₀) = t ^ (p - p₀ - 1) := by
                rw [← Real.rpow_add ht]; congr 1; ring
              calc p * t ^ (p - 1) * ((2 * C₀) ^ p₀ * t ^ (-p₀))
                  = (2 * C₀) ^ p₀ * (p * (t ^ (p - 1) * t ^ (-p₀))) := by ring
                _ = (2 * C₀) ^ p₀ * (p * t ^ (p - p₀ - 1)) := by rw [ht_pow])
      _ = ENNReal.ofReal ((2 * C₀) ^ p₀) *
            ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - p₀ - 1)) *
              ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal ((2 * C₀) ^ p₀ * (p / (p - p₀)) * c ^ (-(p - p₀))) *
            ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
          rw [marcinkiewicz_high_part μ hφ hφ_fin hp₀ hp hc_pos hφ_fin_int, hφ_p_eq,
            ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring
  have hconst_pow : ((2 * C₀) ^ p₀ * (p / (p - p₀)) * c ^ (-(p - p₀))) ^ (1 / p) =
      2 * (p / (p - p₀)) ^ (1 / p) * C₀ ^ (p₀ / p) * C₁ ^ (1 - p₀ / p) := by
    have hq : 0 < p - p₀ := sub_pos.mpr hp
    have hc_eq : c ^ (-(p - p₀)) = 2 ^ (p - p₀) * C₁ ^ (p - p₀) := by
      dsimp [c]; rw [Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity), neg_neg,
        Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC₁_pos.le]
    have hbase : (2 * C₀) ^ p₀ * (p / (p - p₀)) * c ^ (-(p - p₀)) =
        2 ^ p * (p / (p - p₀)) * C₀ ^ p₀ * C₁ ^ (p - p₀) := by
      rw [hc_eq, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC₀_pos.le]
      have h2 : (2 : ℝ) ^ p₀ * (2 : ℝ) ^ (p - p₀) = (2 : ℝ) ^ p := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_sub_cancel]
      calc 2 ^ p₀ * C₀ ^ p₀ * (p / (p - p₀)) * (2 ^ (p - p₀) * C₁ ^ (p - p₀))
          = (2 ^ p₀ * 2 ^ (p - p₀)) * (p / (p - p₀)) * C₀ ^ p₀ * C₁ ^ (p - p₀) := by ring
        _ = 2 ^ p * (p / (p - p₀)) * C₀ ^ p₀ * C₁ ^ (p - p₀) := by rw [h2]
    rw [hbase, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hC₀_pos.le, ← Real.rpow_mul hC₁_pos.le,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      show p₀ * (1 / p) = p₀ / p by ring,
      show (p - p₀) * (1 / p) = 1 - p₀ / p by field_simp [hp_pos.ne']]
  calc (∫⁻ y, T f y ^ p ∂ν) ^ (1 / p)
      ≤ (ENNReal.ofReal ((2 * C₀) ^ p₀ * (p / (p - p₀)) * c ^ (-(p - p₀))) *
          ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = ENNReal.ofReal (((2 * C₀) ^ p₀ * (p / (p - p₀)) * c ^ (-(p - p₀))) ^ (1 / p)) *
          (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ = _ := by rw [hconst_pow]

/-- `eLpNorm` corollary of `marcinkiewicz_interpolation_top` for normed-space-valued operators. -/
theorem marcinkiewicz_interpolation_top_eLpNorm {α β E F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} {T : (α → E) → (β → F)}
    {p₀ p C₀ C₁ : ℝ} (hp₀ : 0 < p₀) (hp : p₀ < p) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hT_meas : ∀ f, AEStronglyMeasurable f μ → AEStronglyMeasurable (T f) ν)
    (hT_sub : ∀ f g, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      ∀ᵐ y ∂ν, ‖T (f + g) y‖ₑ ≤ ‖T f y‖ₑ + ‖T g y‖ₑ)
    (hT0 : ∀ f, AEStronglyMeasurable f μ → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ p₀) * ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤
        ENNReal.ofReal (C₀ ^ p₀) * ∫⁻ x, ‖f x‖ₑ ^ p₀ ∂μ)
    (hT1 : ∀ f, AEStronglyMeasurable f μ →
      ∀ᵐ y ∂ν, ‖T f y‖ₑ ≤ ENNReal.ofReal C₁ * eLpNormEssSup f μ)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (2 * (p / (p - p₀)) ^ (1 / p) * C₀ ^ (p₀ / p) * C₁ ^ (1 - p₀ / p)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := hp₀.trans hp
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top (hT_meas f hf),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp_pos.le]
  exact marcinkiewicz_interpolation_top (T := fun g y ↦ ‖T g y‖ₑ)
    hp₀ hp hC₀ hC₁ (fun g hg ↦ (hT_meas g hg).enorm) hT_sub hT0 hT1 hf

/-- **Marcinkiewicz Interpolation Theorem — Finite Endpoints `0 < p₀ < p < p₁ < ∞`**
(arbitrary measurable spaces `(α, μ)` and `(β, ν)`, no `σ`-finiteness, arbitrary normed space `E`,
and any a.e.-subadditive operator `T : (α → E) → (β → ℝ≥0∞)`).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 4.13 (Riesz–Thorin / interpolation)" (relation := adapted)]
theorem marcinkiewicz_interpolation {α β E : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E]
    {μ : Measure α} {ν : Measure β} {T : (α → E) → (β → ℝ≥0∞)}
    {p₀ p p₁ C₀ C₁ : ℝ} (hp₀ : 0 < p₀) (hp_lo : p₀ < p) (hp_hi : p < p₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hT_meas : ∀ f, AEStronglyMeasurable f μ → AEMeasurable (T f) ν)
    (hT_sub : ∀ f g, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      ∀ᵐ y ∂ν, T (f + g) y ≤ T f y + T g y)
    (hT0 : ∀ f, AEStronglyMeasurable f μ → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ p₀) * ν {y | ENNReal.ofReal t < T f y} ≤
        ENNReal.ofReal (C₀ ^ p₀) * ∫⁻ x, ‖f x‖ₑ ^ p₀ ∂μ)
    (hT1 : ∀ f, AEStronglyMeasurable f μ → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ p₁) * ν {y | ENNReal.ofReal t < T f y} ≤
        ENNReal.ofReal (C₁ ^ p₁) * ∫⁻ x, ‖f x‖ₑ ^ p₁ ∂μ)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ y, T f y ^ p ∂ν) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (p / (p - p₀) + p / (p₁ - p)) ^ (1 / p) *
        C₀ ^ (p₀ * (p₁ - p) / (p * (p₁ - p₀))) *
        C₁ ^ (p₁ * (p - p₀) / (p * (p₁ - p₀)))) *
        (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  have hp_pos : 0 < p := hp₀.trans hp_lo
  have hp₁_pos : 0 < p₁ := hp_pos.trans hp_hi
  have hq0 : 0 < p - p₀ := sub_pos.mpr hp_lo
  have hq1 : 0 < p₁ - p := sub_pos.mpr hp_hi
  have hgap : 0 < p₁ - p₀ := by linarith
  rcases hC₀.eq_or_lt with rfl | hC₀_pos
  · rw [weak_tail_zero hp₀ hp_pos (hT_meas f hf) (hT0 f hf)]; exact zero_le
  rcases hC₁.eq_or_lt with rfl | hC₁_pos
  · rw [weak_tail_zero hp₁_pos hp_pos (hT_meas f hf) (hT1 f hf)]; exact zero_le
  by_cases hfin : ∫⁻ x, ‖f x‖ₑ ^ p ∂μ = ⊤
  · have hpos_c : 0 < 2 * (p / (p - p₀) + p / (p₁ - p)) ^ (1 / p) *
        C₀ ^ (p₀ * (p₁ - p) / (p * (p₁ - p₀))) *
        C₁ ^ (p₁ * (p - p₀) / (p * (p₁ - p₀))) := by positivity
    rw [hfin, ENNReal.top_rpow_of_pos (one_div_pos.mpr hp_pos),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos_c).ne']
    exact le_top
  obtain ⟨φ, hφ, hφ_fin, hφ_ae⟩ := exists_measurable_finite_rep hf
  have hφ_p_eq : ∫⁻ x, φ x ^ p ∂μ = ∫⁻ x, ‖f x‖ₑ ^ p ∂μ :=
    lintegral_congr_ae (hφ_ae.mono fun x hx ↦ by dsimp only; rw [hx])
  have hφ_fin_int : ∫⁻ x, φ x ^ p ∂μ ≠ ⊤ := hφ_p_eq.symm ▸ hfin
  let A₀ : ℝ := (2 * C₀) ^ p₀
  let A₁ : ℝ := (2 * C₁) ^ p₁
  have hA₀ : 0 < A₀ := Real.rpow_pos_of_pos (by positivity) p₀
  have hA₁ : 0 < A₁ := Real.rpow_pos_of_pos (by positivity) p₁
  let c : ℝ := (A₀ / A₁) ^ (1 / (p₁ - p₀))
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (div_pos hA₀ hA₁) _
  have htail_le : ∀ t : ℝ, 0 < t →
      ν {y | ENNReal.ofReal t < T f y} ≤
        ENNReal.ofReal (A₀ * t ^ (-p₀)) *
          ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ +
        ENNReal.ofReal (A₁ * t ^ (-p₁)) *
          ∫⁻ x, (if φ x ≤ ENNReal.ofReal (c * t) then φ x ^ p₁ else 0) ∂μ := fun t ht ↦ by
    let S₁ : Set α := {x | ENNReal.ofReal (c * t) < φ x}
    have hS₁ : MeasurableSet S₁ := measurableSet_lt measurable_const hφ
    let f₁ : α → E := S₁.indicator f
    let f₂ : α → E := S₁ᶜ.indicator f
    have hf₁_m : AEStronglyMeasurable f₁ μ := hf.indicator hS₁
    have hf₂_m : AEStronglyMeasurable f₂ μ := hf.indicator hS₁.compl
    have hf_eq : f = f₁ + f₂ := funext fun x ↦ by by_cases hx : x ∈ S₁ <;> simp [f₁, f₂, hx]
    have hsub_u : ν {y | ENNReal.ofReal t < T f y} ≤
        ν {y | ENNReal.ofReal (t / 2) < T f₁ y} + ν {y | ENNReal.ofReal (t / 2) < T f₂ y} := by
      refine (measure_mono_ae ?_).trans (measure_union_le _ _)
      filter_upwards [hf_eq ▸ hT_sub f₁ f₂ hf₁_m hf₂_m] with y hsub hy
      by_contra hnot
      simp only [mem_union, mem_ofPred_eq, not_or, not_lt] at hnot
      have hsum : ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) = ENNReal.ofReal t := by
        rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; congr 1; ring
      exact not_lt_of_ge (hsub.trans ((add_le_add hnot.1 hnot.2).trans_eq hsum)) hy
    have hf₁_eq : ∫⁻ x, ‖f₁ x‖ₑ ^ p₀ ∂μ =
        ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ :=
      lintegral_congr_ae (hφ_ae.mono fun x hx ↦ by
        have hx' : φ x = ‖f x‖ₑ := hx
        dsimp only [f₁]
        by_cases hm : x ∈ S₁
        · have hlt : ENNReal.ofReal (c * t) < φ x := hm
          rw [Set.indicator_of_mem hm, ite_eq_left hlt, hx']
        · have hle : ¬ENNReal.ofReal (c * t) < φ x := hm
          rw [Set.indicator_of_notMem hm, ite_eq_right hle, enorm_zero,
            ENNReal.zero_rpow_of_pos hp₀])
    have hf₂_eq : ∫⁻ x, ‖f₂ x‖ₑ ^ p₁ ∂μ =
        ∫⁻ x, (if φ x ≤ ENNReal.ofReal (c * t) then φ x ^ p₁ else 0) ∂μ :=
      lintegral_congr_ae (hφ_ae.mono fun x hx ↦ by
        have hx' : φ x = ‖f x‖ₑ := hx
        dsimp only [f₂]
        by_cases hm : x ∈ S₁
        · have hle : ¬φ x ≤ ENNReal.ofReal (c * t) := not_le.mpr hm
          have hnc : x ∉ S₁ᶜ := fun h ↦ h hm
          rw [Set.indicator_of_notMem hnc, ite_eq_right hle, enorm_zero,
            ENNReal.zero_rpow_of_pos hp₁_pos]
        · have hle : φ x ≤ ENNReal.ofReal (c * t) := not_lt.mp hm
          have hc : x ∈ S₁ᶜ := hm
          rw [Set.indicator_of_mem hc, ite_eq_left hle, hx'])
    have hb1 := (inv_weak_bound hC₀_pos ht (hT0 f₁ hf₁_m (t / 2) (by linarith))).trans_eq
      (by rw [hf₁_eq])
    have hb2 := (inv_weak_bound hC₁_pos ht (hT1 f₂ hf₂_m (t / 2) (by linarith))).trans_eq
      (by rw [hf₂_eq])
    exact hsub_u.trans (add_le_add hb1 hb2)
  have hint_le : ∫⁻ y, T f y ^ p ∂ν ≤
      ENNReal.ofReal (A₀ * (p / (p - p₀)) * c ^ (-(p - p₀)) +
        A₁ * (p / (p₁ - p)) * c ^ (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
    rw [lintegral_rpow_eq_lintegral_meas_lt ν (hT_meas f hf) hp_pos]
    let g1 : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal A₀ * (ENNReal.ofReal (p * t ^ (p - p₀ - 1)) *
      ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ)
    let g2 : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal A₁ * (ENNReal.ofReal (p * t ^ (p - p₁ - 1)) *
      ∫⁻ x, (if φ x ≤ ENNReal.ofReal (c * t) then φ x ^ p₁ else 0) ∂μ)
    have hpt_add : ∀ t ∈ Ioi (0 : ℝ),
        ENNReal.ofReal (p * t ^ (p - 1)) * ν {y | ENNReal.ofReal t < T f y} ≤ g1 t + g2 t :=
      fun t ht ↦ (mul_le_mul' le_rfl (htail_le t ht)).trans_eq (by
        rw [mul_add]; dsimp only [g1, g2]; congr 1
        · rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _)),
            ← ENNReal.ofReal_mul hA₀.le]
          congr 2; have ht_pow : t ^ (p - 1) * t ^ (-p₀) = t ^ (p - p₀ - 1) := by
            rw [← Real.rpow_add ht]; congr 1; ring
          calc p * t ^ (p - 1) * (A₀ * t ^ (-p₀)) = A₀ * (p * (t ^ (p - 1) * t ^ (-p₀))) := by ring
            _ = A₀ * (p * t ^ (p - p₀ - 1)) := by rw [ht_pow]
        · rw [← mul_assoc, ← mul_assoc,
            ← ENNReal.ofReal_mul (mul_nonneg hp_pos.le (Real.rpow_nonneg ht.le _)),
            ← ENNReal.ofReal_mul hA₁.le]
          congr 2; have ht_pow : t ^ (p - 1) * t ^ (-p₁) = t ^ (p - p₁ - 1) := by
            rw [← Real.rpow_add ht]; congr 1; ring
          calc p * t ^ (p - 1) * (A₁ * t ^ (-p₁)) = A₁ * (p * (t ^ (p - 1) * t ^ (-p₁))) := by ring
            _ = A₁ * (p * t ^ (p - p₁ - 1)) := by rw [ht_pow])
    have hm1 : AEMeasurable g1 (volume.restrict (Ioi (0 : ℝ))) := by
      let S : Set α := {x | φ x ≠ 0}
      have hSm : MeasurableSet S := (hφ (measurableSet_singleton 0)).compl
      have : SigmaFinite (μ.restrict S) := sigmaFinite_restrict_support_meas hφ hφ_fin hp_pos
        hφ_fin_int
      have hinner_m : Measurable (fun t : ℝ ↦
          ∫⁻ x in S, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ) :=
        (Measurable.ite
          (measurableSet_lt (ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_fst))
            (hφ.comp measurable_snd))
          ((hφ.comp measurable_snd).pow_const p₀) measurable_const).lintegral_prod_right'
      have hinner_eq : (fun t : ℝ ↦
          ∫⁻ x in S, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ) =
          fun t : ℝ ↦ ∫⁻ x, (if ENNReal.ofReal (c * t) < φ x then φ x ^ p₀ else 0) ∂μ :=
        funext fun t ↦ by
          rw [← lintegral_indicator hSm]
          refine lintegral_congr fun x ↦ by
            by_cases hx : ENNReal.ofReal (c * t) < φ x
            · have hxS : x ∈ S := pos_iff_ne_zero.mp (lt_of_le_of_lt (zero_le) hx)
              simp [Set.indicator_of_mem hxS, hx]
            · by_cases hxS : x ∈ S <;> simp [hxS, hx]
      rw [hinner_eq] at hinner_m
      exact (((ENNReal.measurable_ofReal.comp
        (measurable_const.mul (measurable_id.pow_const _))).mul hinner_m).const_mul _).aemeasurable
    calc ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (p * t ^ (p - 1)) * ν {y | ENNReal.ofReal t < T f y}
        ≤ ∫⁻ t in Ioi (0 : ℝ), (g1 t + g2 t) := setLIntegral_mono' measurableSet_Ioi hpt_add
      _ = (∫⁻ t in Ioi (0 : ℝ), g1 t) + (∫⁻ t in Ioi (0 : ℝ), g2 t) :=
          lintegral_add_left' hm1 _
      _ = ENNReal.ofReal (A₀ * (p / (p - p₀)) * c ^ (-(p - p₀)) +
            A₁ * (p / (p₁ - p)) * c ^ (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ := by
          dsimp only [g1, g2]
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            marcinkiewicz_high_part μ hφ hφ_fin hp₀ hp_lo hc_pos hφ_fin_int,
            marcinkiewicz_low_part μ hφ hφ_fin hp_pos hp_hi hc_pos hφ_fin_int, hφ_p_eq,
            ← mul_assoc, ← mul_assoc, ← add_mul,
            ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 2; ring
  have hbal0 : A₀ * c ^ (-(p - p₀)) =
      2 ^ p * C₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * C₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)) := by
    have hpow : c ^ (-(p - p₀)) = A₀ ^ (-(p - p₀) / (p₁ - p₀)) * A₁ ^ ((p - p₀) / (p₁ - p₀)) := by
      dsimp [c]; rw [← Real.rpow_mul (by positivity),
        Real.div_rpow hA₀.le hA₁.le, div_eq_mul_inv, ← Real.rpow_neg hA₁.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hA₀_comb : A₀ * A₀ ^ (-(p - p₀) / (p₁ - p₀)) = A₀ ^ ((p₁ - p) / (p₁ - p₀)) := by
      nth_rw 1 [← Real.rpow_one A₀]
      rw [← Real.rpow_add hA₀]; congr 1; field_simp [hgap.ne']; ring
    rw [hpow, ← mul_assoc, hA₀_comb]
    dsimp only [A₀, A₁]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC₀_pos.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC₁_pos.le]
    have h2 : (2 : ℝ) ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * (2 : ℝ) ^ (p₁ * ((p - p₀) / (p₁ - p₀))) =
        2 ^ p := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; field_simp [hgap.ne']; ring
    have he1 : p₀ * ((p₁ - p) / (p₁ - p₀)) = p₀ * (p₁ - p) / (p₁ - p₀) := by ring
    have he2 : p₁ * ((p - p₀) / (p₁ - p₀)) = p₁ * (p - p₀) / (p₁ - p₀) := by ring
    calc 2 ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * C₀ ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) *
          (2 ^ (p₁ * ((p - p₀) / (p₁ - p₀))) * C₁ ^ (p₁ * ((p - p₀) / (p₁ - p₀))))
        = (2 ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * 2 ^ (p₁ * ((p - p₀) / (p₁ - p₀)))) *
            C₀ ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * C₁ ^ (p₁ * ((p - p₀) / (p₁ - p₀))) := by ring
      _ = 2 ^ p * C₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * C₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)) := by
          rw [h2, he1, he2]
  have hbal1 : A₁ * c ^ (p₁ - p) =
      2 ^ p * C₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * C₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)) := by
    have hpow : c ^ (p₁ - p) = A₀ ^ ((p₁ - p) / (p₁ - p₀)) * A₁ ^ (-(p₁ - p) / (p₁ - p₀)) := by
      dsimp [c]; rw [← Real.rpow_mul (by positivity),
        Real.div_rpow hA₀.le hA₁.le, div_eq_mul_inv, ← Real.rpow_neg hA₁.le]
      congr 1 <;> [congr 1; congr 1] <;> ring
    have hA₁_comb : A₁ * A₁ ^ (-(p₁ - p) / (p₁ - p₀)) = A₁ ^ ((p - p₀) / (p₁ - p₀)) := by
      nth_rw 1 [← Real.rpow_one A₁]
      rw [← Real.rpow_add hA₁]; congr 1; field_simp [hgap.ne']; ring
    rw [hpow, mul_comm (A₀ ^ _), ← mul_assoc, hA₁_comb]
    dsimp only [A₀, A₁]
    rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul (by positivity),
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC₁_pos.le,
      Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hC₀_pos.le]
    have h2 : (2 : ℝ) ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * (2 : ℝ) ^ (p₁ * ((p - p₀) / (p₁ - p₀))) =
        2 ^ p := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; field_simp [hgap.ne']; ring
    have he1 : p₀ * ((p₁ - p) / (p₁ - p₀)) = p₀ * (p₁ - p) / (p₁ - p₀) := by ring
    have he2 : p₁ * ((p - p₀) / (p₁ - p₀)) = p₁ * (p - p₀) / (p₁ - p₀) := by ring
    calc 2 ^ (p₁ * ((p - p₀) / (p₁ - p₀))) * C₁ ^ (p₁ * ((p - p₀) / (p₁ - p₀))) *
          (2 ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * C₀ ^ (p₀ * ((p₁ - p) / (p₁ - p₀))))
        = (2 ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * 2 ^ (p₁ * ((p - p₀) / (p₁ - p₀)))) *
            C₀ ^ (p₀ * ((p₁ - p) / (p₁ - p₀))) * C₁ ^ (p₁ * ((p - p₀) / (p₁ - p₀))) := by ring
      _ = 2 ^ p * C₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * C₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)) := by
          rw [h2, he1, he2]
  have hconst : (A₀ * (p / (p - p₀)) * c ^ (-(p - p₀)) +
        A₁ * (p / (p₁ - p)) * c ^ (p₁ - p)) ^ (1 / p) =
      2 * (p / (p - p₀) + p / (p₁ - p)) ^ (1 / p) *
        C₀ ^ (p₀ * (p₁ - p) / (p * (p₁ - p₀))) *
        C₁ ^ (p₁ * (p - p₀) / (p * (p₁ - p₀))) := by
    have hsum : A₀ * (p / (p - p₀)) * c ^ (-(p - p₀)) + A₁ * (p / (p₁ - p)) * c ^ (p₁ - p) =
        2 ^ p * (p / (p - p₀) + p / (p₁ - p)) *
          C₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) * C₁ ^ (p₁ * (p - p₀) / (p₁ - p₀)) := by
      calc _ = (p / (p - p₀)) * (A₀ * c ^ (-(p - p₀))) + (p / (p₁ - p)) * (A₁ * c ^ (p₁ - p)) :=
            by ring
        _ = (p / (p - p₀) + p / (p₁ - p)) * (2 ^ p * C₀ ^ (p₀ * (p₁ - p) / (p₁ - p₀)) *
              C₁ ^ (p₁ * (p - p₀) / (p₁ - p₀))) := by rw [hbal0, hbal1]; ring
        _ = _ := by ring
    rw [hsum, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_mul hC₀_pos.le, ← Real.rpow_mul hC₁_pos.le,
      mul_one_div_cancel hp_pos.ne', Real.rpow_one,
      show p₀ * (p₁ - p) / (p₁ - p₀) * (1 / p) = p₀ * (p₁ - p) / (p * (p₁ - p₀)) by
        rw [mul_one_div, div_div, mul_comm (p₁ - p₀) p],
      show p₁ * (p - p₀) / (p₁ - p₀) * (1 / p) = p₁ * (p - p₀) / (p * (p₁ - p₀)) by
        rw [mul_one_div, div_div, mul_comm (p₁ - p₀) p]]
  calc (∫⁻ y, T f y ^ p ∂ν) ^ (1 / p)
      ≤ (ENNReal.ofReal (A₀ * (p / (p - p₀)) * c ^ (-(p - p₀)) +
          A₁ * (p / (p₁ - p)) * c ^ (p₁ - p)) * ∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) :=
        ENNReal.rpow_le_rpow hint_le (by positivity)
    _ = ENNReal.ofReal ((A₀ * (p / (p - p₀)) * c ^ (-(p - p₀)) +
          A₁ * (p / (p₁ - p)) * c ^ (p₁ - p)) ^ (1 / p)) * (∫⁻ x, ‖f x‖ₑ ^ p ∂μ) ^ (1 / p) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
    _ = _ := by rw [hconst]

/-- `eLpNorm` corollary of `marcinkiewicz_interpolation` for normed-space-valued operators. -/
theorem marcinkiewicz_interpolation_eLpNorm {α β E F : Type*}
    [MeasurableSpace α] [MeasurableSpace β] [NormedAddCommGroup E] [NormedAddCommGroup F]
    {μ : Measure α} {ν : Measure β} {T : (α → E) → (β → F)}
    {p₀ p p₁ C₀ C₁ : ℝ} (hp₀ : 0 < p₀) (hp_lo : p₀ < p) (hp_hi : p < p₁)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hT_meas : ∀ f, AEStronglyMeasurable f μ → AEStronglyMeasurable (T f) ν)
    (hT_sub : ∀ f g, AEStronglyMeasurable f μ → AEStronglyMeasurable g μ →
      ∀ᵐ y ∂ν, ‖T (f + g) y‖ₑ ≤ ‖T f y‖ₑ + ‖T g y‖ₑ)
    (hT0 : ∀ f, AEStronglyMeasurable f μ → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ p₀) * ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤
        ENNReal.ofReal (C₀ ^ p₀) * ∫⁻ x, ‖f x‖ₑ ^ p₀ ∂μ)
    (hT1 : ∀ f, AEStronglyMeasurable f μ → ∀ t : ℝ, 0 < t →
      ENNReal.ofReal (t ^ p₁) * ν {y | ENNReal.ofReal t < ‖T f y‖ₑ} ≤
        ENNReal.ofReal (C₁ ^ p₁) * ∫⁻ x, ‖f x‖ₑ ^ p₁ ∂μ)
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    eLpNorm (T f) (ENNReal.ofReal p) ν ≤
      ENNReal.ofReal (2 * (p / (p - p₀) + p / (p₁ - p)) ^ (1 / p) *
        C₀ ^ (p₀ * (p₁ - p) / (p * (p₁ - p₀))) *
        C₁ ^ (p₁ * (p - p₀) / (p * (p₁ - p₀)))) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := hp₀.trans hp_lo
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top (hT_meas f hf),
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp_pos.le]
  exact marcinkiewicz_interpolation (T := fun g y ↦ ‖T g y‖ₑ)
    hp₀ hp_lo hp_hi hC₀ hC₁ (fun g hg ↦ (hT_meas g hg).enorm) hT_sub hT0 hT1 hf

end MarcinkiewiczInterpolation

section HardyLittlewoodMaximal

/-- Centered open-ball Hardy–Littlewood maximal operator on an arbitrary pseudo-metric measure
space `(α, μ)`: `hlMax μ f x := ⨆ r > 0, (∫⁻ y in ball x r, ‖f y‖ₑ ∂μ) / μ (ball x r)`. -/
def hlMax {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α] [NormedAddCommGroup E]
    (μ : Measure α) (f : α → E) (x : α) : ℝ≥0∞ :=
  ⨆ (r : ℝ) (_ : 0 < r), (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ) / μ (Metric.ball x r)

/-- **Exact `τ = 3` Finite Vitali Covering Lemma** by greedy largest-radius selection on an
arbitrary `PseudoMetricSpace`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5.1, Theorem 1 (Vitali covering lemma)"
  (relation := adapted)]
theorem vitali_three_finset {α ι : Type*} [PseudoMetricSpace α]
    (s : Finset ι) (x : ι → α) (r : ι → ℝ) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ u ⊆ s,
      (u : Set ι).PairwiseDisjoint (fun i ↦ Metric.ball (x i) (r i)) ∧
        ∀ i ∈ s, ∃ j ∈ u, Metric.ball (x i) (r i) ⊆ Metric.ball (x j) (3 * r j) := by
  classical
  induction hn : s.card using Nat.strong_induction_on generalizing s with
  | h n ih =>
    rcases s.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    obtain ⟨j, hj_mem, hj_max⟩ := s.exists_max_image r hne
    let s' : Finset ι :=
      s.filter fun i ↦ Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))
    have hlt : s'.card < n := by
      rw [← hn]
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ s, fun heq ↦ ?_⟩)
      have hj' : j ∈ s' := heq.symm ▸ hj_mem
      have hdisj : Disjoint (Metric.ball (x j) (r j)) (Metric.ball (x j) (r j)) :=
        (Finset.mem_filter.mp hj').2
      exact (Set.disjoint_left.mp hdisj) (Metric.mem_ball_self (hr j hj_mem))
        (Metric.mem_ball_self (hr j hj_mem))
    obtain ⟨u', hu'_sub, hu'_disj, hu'_cov⟩ :=
      ih s'.card hlt s' (fun i hi ↦ hr i (Finset.mem_filter.mp hi).1) rfl
    refine ⟨insert j u', Finset.insert_subset hj_mem (hu'_sub.trans (Finset.filter_subset _ s)),
      ?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, mem_insert_iff] at ha hb
      rcases ha with rfl | ha'
      · rcases hb with rfl | hb'
        · exact absurd rfl hab
        · exact ((Finset.mem_filter.mp (hu'_sub hb')).2).symm
      · rcases hb with rfl | hb'
        · exact (Finset.mem_filter.mp (hu'_sub ha')).2
        · exact hu'_disj ha' hb' hab
    · intro i hi
      by_cases hdisj : Disjoint (Metric.ball (x i) (r i)) (Metric.ball (x j) (r j))
      · obtain ⟨k, hk, hsub⟩ := hu'_cov i (Finset.mem_filter.mpr ⟨hi, hdisj⟩)
        exact ⟨k, Finset.mem_insert_of_mem hk, hsub⟩
      · refine ⟨j, Finset.mem_insert_self j u', fun z hz ↦ ?_⟩
        obtain ⟨w, hwi, hwj⟩ := Set.not_disjoint_iff.mp hdisj
        rw [Metric.mem_ball] at hz hwi hwj ⊢
        have hrij : r i ≤ r j := hj_max i hi
        calc dist z (x j) ≤ dist z (x i) + dist (x i) w + dist w (x j) := by
              linarith [dist_triangle z (x i) (x j), dist_triangle (x i) w (x j)]
          _ < r i + r i + r j := by rw [dist_comm (x i) w]; linarith
          _ ≤ 3 * r j := by linarith

/-- **Unconditional lower semicontinuity of `hlMax`**: `{x | t < hlMax μ f x}` is open on every
`PseudoMetricSpace` with `OpensMeasurableSpace` (no doubling, no `σ`-finiteness, no measurability
assumed on `f`). -/
@[nolint unusedArguments]
theorem isOpen_hlMax_gt {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α) (f : α → E) (t : ℝ≥0∞) :
    IsOpen {x : α | t < hlMax μ f x} := by
  rw [Metric.isOpen_iff]
  intro x hx
  simp only [mem_ofPred_eq, hlMax, lt_iSup_iff] at hx
  obtain ⟨r, hr_pos, htr⟩ := hx
  set a : ℝ≥0∞ := ∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ
  set b : ℝ≥0∞ := μ (Metric.ball x r)
  have hb_ne_top : b ≠ ⊤ := fun hb ↦ by simp [hb] at htr
  have htb_lt : t * b < a := by
    have hb_ne0 : b ≠ 0 := fun hb ↦ by
      have ha0 : a = 0 := by
        dsimp [a]; rw [Measure.restrict_eq_zero.mpr hb, lintegral_zero_measure]
      simp [ha0, hb] at htr
    exact (ENNReal.lt_div_iff_mul_lt (Or.inl hb_ne0) (Or.inl hb_ne_top)).mp htr
  have hmono_iUnion : Metric.ball x r = ⋃ n : ℕ, Metric.ball x (r - r / ((n + 2 : ℕ) : ℝ)) := by
    ext z; simp only [Metric.mem_ball, mem_iUnion]
    constructor
    · intro hzx
      obtain ⟨n, hn⟩ := exists_nat_gt (r / (r - dist z x))
      refine ⟨n, ?_⟩
      have hd_pos : 0 < r - dist z x := sub_pos.mpr hzx
      have hdiv : r / ((n + 2 : ℕ) : ℝ) < r - dist z x := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n + 2 : ℕ))]
        have := (div_lt_iff₀ hd_pos).mp hn
        push_cast; nlinarith
      linarith
    · rintro ⟨n, hz⟩
      have : 0 < r / ((n + 2 : ℕ) : ℝ) := div_pos hr_pos (by positivity)
      linarith
  have hsup : a = ⨆ n : ℕ, ∫⁻ y in Metric.ball x (r - r / ((n + 2 : ℕ) : ℝ)), ‖f y‖ₑ ∂μ := by
    dsimp only [a]; rw [hmono_iUnion]
    exact setLIntegral_iUnion_of_directed _ fun i j ↦ ⟨max i j,
      fun z hz ↦ lt_of_lt_of_le hz (sub_le_sub_left
        (div_le_div_of_nonneg_left hr_pos.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_left i j) 2)) r),
      fun z hz ↦ lt_of_lt_of_le hz (sub_le_sub_left
        (div_le_div_of_nonneg_left hr_pos.le (by positivity)
          (by exact_mod_cast Nat.add_le_add_right (le_max_right i j) 2)) r)⟩
  rw [hsup, lt_iSup_iff] at htb_lt
  obtain ⟨n, hn⟩ := htb_lt
  let δ : ℝ := r / (2 * ((n + 2 : ℕ) : ℝ))
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hs_pos : 0 < r - δ := by
    have : δ < r := by
      dsimp [δ]; rw [div_lt_iff₀ (by positivity)]
      have : (2 : ℝ) ≤ ((n + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 n
      nlinarith
    linarith
  refine ⟨δ, hδ_pos, fun y hy ↦ ?_⟩
  simp only [mem_ofPred_eq, hlMax, lt_iSup_iff]
  refine ⟨r - δ, hs_pos, ?_⟩
  have hsub1 : Metric.ball x (r - r / ((n + 2 : ℕ) : ℝ)) ⊆ Metric.ball y (r - δ) := fun z hz ↦ by
    rw [Metric.mem_ball] at hz hy ⊢
    have h2δ : 2 * δ = r / ((n + 2 : ℕ) : ℝ) := by dsimp [δ]; ring
    calc dist z y ≤ dist z x + dist x y := dist_triangle z x y
      _ < (r - 2 * δ) + δ := by rw [dist_comm x y, h2δ]; linarith
      _ = r - δ := by ring
  have hsub2 : Metric.ball y (r - δ) ⊆ Metric.ball x r := fun z hz ↦ by
    rw [Metric.mem_ball] at hz hy ⊢
    calc dist z x ≤ dist z y + dist y x := dist_triangle z y x
      _ < (r - δ) + δ := add_lt_add hz hy
      _ = r := by ring
  have hnum := lintegral_mono_set (μ := μ) (f := fun z ↦ ‖f z‖ₑ) hsub1
  have hden : μ (Metric.ball y (r - δ)) ≤ b := measure_mono hsub2
  have hty : t * μ (Metric.ball y (r - δ)) < ∫⁻ z in Metric.ball y (r - δ), ‖f z‖ₑ ∂μ :=
    lt_of_le_of_lt (mul_le_mul' le_rfl hden) (lt_of_lt_of_le hn hnum)
  have hy_ne0 : μ (Metric.ball y (r - δ)) ≠ 0 := fun h0 ↦ by
    have ha0 : ∫⁻ z in Metric.ball y (r - δ), ‖f z‖ₑ ∂μ = 0 := by
      rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
    simp [ha0] at hty
  exact (ENNReal.lt_div_iff_mul_lt (Or.inl hy_ne0)
    (Or.inl (ne_top_of_le_ne_top hb_ne_top hden))).mpr hty

/-- `hlMax μ f` is unconditionally Borel-measurable (no measurability assumed on `f`). -/
theorem measurable_hlMax {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [NormedAddCommGroup E] (μ : Measure α) (f : α → E) :
    Measurable (hlMax μ f) :=
  measurable_of_Ioi fun t ↦ (isOpen_hlMax_gt μ f t).measurableSet

/-- Subadditivity of `hlMax` for `AEStronglyMeasurable` functions. -/
theorem hlMax_subadditive {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) {f g : α → E}
    (hf : AEStronglyMeasurable f μ) (_hg : AEStronglyMeasurable g μ) (x : α) :
    hlMax μ (f + g) x ≤ hlMax μ f x + hlMax μ g x := by
  refine iSup₂_le fun r hr ↦ ?_
  calc (∫⁻ y in Metric.ball x r, ‖(f + g) y‖ₑ ∂μ) / μ (Metric.ball x r)
      ≤ (∫⁻ y in Metric.ball x r, (‖f y‖ₑ + ‖g y‖ₑ) ∂μ) / μ (Metric.ball x r) :=
        ENNReal.div_le_div_right (lintegral_mono fun y ↦ enorm_add_le (f y) (g y)) _
    _ = ((∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ) + (∫⁻ y in Metric.ball x r, ‖g y‖ₑ ∂μ)) /
          μ (Metric.ball x r) := by
        rw [lintegral_add_left' hf.enorm.restrict]
    _ = (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ) / μ (Metric.ball x r) +
        (∫⁻ y in Metric.ball x r, ‖g y‖ₑ ∂μ) / μ (Metric.ball x r) :=
        ENNReal.add_div
    _ ≤ hlMax μ f x + hlMax μ g x :=
        add_le_add (le_iSup₂_of_le r hr le_rfl) (le_iSup₂_of_le r hr le_rfl)

/-- **Strong `(∞, ∞)` bound for `hlMax`** (unconditional, constant `1`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5.1, Maximal function" (relation := adapted)]
theorem hlMax_strong_top {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [NormedAddCommGroup E] (μ : Measure α) (f : α → E) (x : α) :
    hlMax μ f x ≤ eLpNormEssSup f μ := by
  refine iSup₂_le fun r _ ↦ ?_
  by_cases h0 : μ (Metric.ball x r) = 0
  · rw [Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]; simp
  by_cases htop : μ (Metric.ball x r) = ⊤
  · simp [htop]
  calc (∫⁻ y in Metric.ball x r, ‖f y‖ₑ ∂μ) / μ (Metric.ball x r)
      ≤ (∫⁻ _ in Metric.ball x r, eLpNormEssSup f μ ∂μ) / μ (Metric.ball x r) :=
        ENNReal.div_le_div_right (lintegral_mono_ae (ae_restrict_of_ae ae_le_eLpNormEssSup)) _
    _ = (eLpNormEssSup f μ * μ (Metric.ball x r)) / μ (Metric.ball x r) := by
        rw [setLIntegral_const]
    _ = eLpNormEssSup f μ := ENNReal.mul_div_cancel_right h0 htop

/-- **Weak `(1, 1)` Hardy–Littlewood Maximal Inequality on Arbitrary `3`-Doubling Metric Measure
Spaces**: no `σ`-finiteness, no local finiteness, and no measurability assumed on `f`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5.1, Maximal function" (relation := adapted)]
theorem hlMax_weak_one_one {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] [NormedAddCommGroup E]
    (μ : Measure α) {D : ℝ≥0∞}
    (hD : ∀ x : α, ∀ r : ℝ, 0 < r → μ (Metric.ball x (3 * r)) ≤ D * μ (Metric.ball x r))
    (f : α → E) (t : ℝ≥0∞) :
    t * μ {x : α | t < hlMax μ f x} ≤ D * ∫⁻ y, ‖f y‖ₑ ∂μ := by
  rcases eq_or_ne t 0 with rfl | ht0
  · simp
  let S : Set α := {x | t < hlMax μ f x}
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [show {x | t < hlMax μ f x} = ∅ from hSe]; simp
  have hpick : ∀ x : S, ∃ r : ℝ, 0 < r ∧
      t * μ (Metric.ball x.1 r) ≤ ∫⁻ y in Metric.ball x.1 r, ‖f y‖ₑ ∂μ := fun x ↦ by
    have hx : t < hlMax μ f x.1 := x.2
    simp only [hlMax, lt_iSup_iff] at hx
    obtain ⟨r, hr, htr⟩ := hx
    refine ⟨r, hr, ?_⟩
    by_cases h0 : μ (Metric.ball x.1 r) = 0
    · simp [h0]
    by_cases htop : μ (Metric.ball x.1 r) = ⊤
    · simp [htop] at htr
    exact ((ENNReal.lt_div_iff_mul_lt (Or.inl h0) (Or.inl htop)).mp htr).le
  choose rx hrx_pos hrx_le using hpick
  obtain ⟨I, hI_cnt, hI_cov⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : S ↦ Metric.ball x.1 (rx x))
      (fun _ ↦ Metric.isOpen_ball)
  have hI_ne : I.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hSne
    have hm : x₀ ∈ ⋃ x ∈ I, Metric.ball x.1 (rx x) := by
      rw [hI_cov]; exact mem_iUnion.mpr ⟨⟨x₀, hx₀⟩, Metric.mem_ball_self (hrx_pos ⟨x₀, hx₀⟩)⟩
    obtain ⟨z, hzI, _⟩ := mem_iUnion₂.mp hm
    exact ⟨z, hzI⟩
  obtain ⟨φ, hφ_surj⟩ := hI_cnt.exists_eq_range hI_ne
  let B : ℕ → Set α := fun n ↦ Metric.ball (φ n).1 (rx (φ n))
  let U : ℕ → Set α := fun N ↦ ⋃ n ∈ Finset.range N, B n
  have hS_sub : S ⊆ ⋃ N : ℕ, U N := fun y hy ↦ by
    have hm : y ∈ ⋃ x ∈ I, Metric.ball x.1 (rx x) := by
      rw [hI_cov]; exact mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hrx_pos ⟨y, hy⟩)⟩
    obtain ⟨z, hzI, hyz⟩ := mem_iUnion₂.mp hm
    rw [hφ_surj] at hzI
    obtain ⟨n, rfl⟩ := hzI
    exact mem_iUnion.mpr
      ⟨n + 1, mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), hyz⟩⟩
  have hU_mono : Monotone U := fun m n hmn y hy ↦ by
    obtain ⟨k, hk, hyk⟩ := mem_iUnion₂.mp hy
    exact mem_iUnion₂.mpr
      ⟨k, Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hmn), hyk⟩
  have hfin_bd : ∀ N : ℕ, t * μ (U N) ≤ D * ∫⁻ y, ‖f y‖ₑ ∂μ := fun N ↦ by
    obtain ⟨u, _, hu_disj, hu_cov⟩ :=
      vitali_three_finset (Finset.range N) (fun n ↦ (φ n).1) (fun n ↦ rx (φ n))
        (fun n _ ↦ hrx_pos (φ n))
    have hU_sub : U N ⊆ ⋃ j ∈ u, Metric.ball (φ j).1 (3 * rx (φ j)) := fun y hy ↦ by
      obtain ⟨i, hi, hyi⟩ := mem_iUnion₂.mp hy
      obtain ⟨j, hj, hij⟩ := hu_cov i hi
      exact mem_iUnion₂.mpr ⟨j, hj, hij hyi⟩
    calc t * μ (U N)
        ≤ t * μ (⋃ j ∈ u, Metric.ball (φ j).1 (3 * rx (φ j))) :=
          mul_le_mul' le_rfl (measure_mono hU_sub)
      _ ≤ t * ∑ j ∈ u, μ (Metric.ball (φ j).1 (3 * rx (φ j))) :=
          mul_le_mul' le_rfl (measure_biUnion_finset_le _ _)
      _ = ∑ j ∈ u, t * μ (Metric.ball (φ j).1 (3 * rx (φ j))) := Finset.mul_sum _ _ _
      _ ≤ ∑ j ∈ u, D * (t * μ (Metric.ball (φ j).1 (rx (φ j)))) :=
          Finset.sum_le_sum fun j _ ↦ by
            calc t * μ (Metric.ball (φ j).1 (3 * rx (φ j)))
                ≤ t * (D * μ (Metric.ball (φ j).1 (rx (φ j)))) :=
                  mul_le_mul' le_rfl (hD _ _ (hrx_pos (φ j)))
              _ = D * (t * μ (Metric.ball (φ j).1 (rx (φ j)))) := by ring
      _ ≤ ∑ j ∈ u, D * ∫⁻ y in Metric.ball (φ j).1 (rx (φ j)), ‖f y‖ₑ ∂μ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul' le_rfl (hrx_le (φ j))
      _ = D * ∑ j ∈ u, ∫⁻ y in Metric.ball (φ j).1 (rx (φ j)), ‖f y‖ₑ ∂μ :=
          (Finset.mul_sum _ _ _).symm
      _ = D * ∫⁻ y in ⋃ j ∈ u, Metric.ball (φ j).1 (rx (φ j)), ‖f y‖ₑ ∂μ := by
          rw [lintegral_biUnion_finset hu_disj (fun _ _ ↦ measurableSet_ball)]
      _ ≤ D * ∫⁻ y, ‖f y‖ₑ ∂μ :=
          mul_le_mul' le_rfl (setLIntegral_le_lintegral _ _)
  calc t * μ S ≤ t * μ (⋃ N : ℕ, U N) := mul_le_mul' le_rfl (measure_mono hS_sub)
    _ = t * ⨆ N : ℕ, μ (U N) := by rw [hU_mono.measure_iUnion]
    _ = ⨆ N : ℕ, t * μ (U N) := ENNReal.mul_iSup t (fun N ↦ μ (U N))
    _ ≤ D * ∫⁻ y, ‖f y‖ₑ ∂μ := iSup_le hfin_bd

/-- **Strong `(p, p)` Hardy–Littlewood Maximal Theorem (`∀ 1 < p < ∞`) on Arbitrary `3`-Doubling
Metric Measure Spaces** via `marcinkiewicz_interpolation_top`:
`(∫⁻ x, hlMax μ f x ^ p ∂μ) ^ (1 / p) ≤ 2 * (p / (p - 1)) ^ (1 / p) * D ^ (1 / p) * ‖f‖_{L^p}`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5.1, Maximal function" (relation := adapted)]
theorem hlMax_strong_lp {α E : Type*} [PseudoMetricSpace α] [MeasurableSpace α]
    [OpensMeasurableSpace α] [SecondCountableTopology α] [NormedAddCommGroup E]
    (μ : Measure α) {D p : ℝ} (hD_nn : 0 ≤ D) (hp : 1 < p)
    (hD : ∀ x : α, ∀ r : ℝ, 0 < r →
      μ (Metric.ball x (3 * r)) ≤ ENNReal.ofReal D * μ (Metric.ball x r))
    {f : α → E} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, hlMax μ f x ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (p / (p - 1)) ^ (1 / p) * D ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) μ := by
  have hp_pos : 0 < p := by linarith
  have h := marcinkiewicz_interpolation_top (T := hlMax μ)
    (p₀ := 1) (p := p) (C₀ := D) (C₁ := 1) one_pos hp hD_nn zero_le_one
    (fun g _ ↦ (measurable_hlMax μ g).aemeasurable)
    (fun g₁ g₂ hg₁ hg₂ ↦ Eventually.of_forall (hlMax_subadditive μ hg₁ hg₂))
    (fun g _ t _ ↦ by
      simpa [Real.rpow_one] using hlMax_weak_one_one μ hD g (ENNReal.ofReal t))
    (fun g _ ↦ Eventually.of_forall fun x ↦ by simpa using hlMax_strong_top μ g x)
    hf
  have hp_ne0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp_ne0 ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal hp_pos.le]
  simpa [Real.one_rpow, mul_one, one_div] using h

/-- **Exact `3`-doubling of every additive Haar measure on every finite-dimensional real normed
space `E`**, with sharp constant `D = 3 ^ Module.finrank ℝ E`. -/
theorem addHaar_doubling_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (x : E) {r : ℝ} (_hr : 0 < r) :
    μ (Metric.ball x (3 * r)) ≤
      ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) * μ (Metric.ball x r) := by
  rw [μ.addHaar_ball_mul_of_pos x (by norm_num : (0 : ℝ) < 3) r,
    μ.addHaar_ball_center x r]

/-- **Haar-measure weak `(1, 1)` Hardy–Littlewood Maximal Theorem** on any finite-dimensional real
normed space `E` with any additive Haar measure `μ` (constant `3 ^ finrank ℝ E`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5.1, Maximal function" (relation := adapted)]
theorem hlMax_weak_one_one_addHaar {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → F) (t : ℝ≥0∞) :
    t * μ {x : E | t < hlMax μ f x} ≤
      ENNReal.ofReal ((3 : ℝ) ^ Module.finrank ℝ E) * ∫⁻ y, ‖f y‖ₑ ∂μ :=
  hlMax_weak_one_one μ (fun x _ hr ↦ addHaar_doubling_three μ x hr) f t

/-- **Haar-measure strong `(p, p)` Hardy–Littlewood Maximal Theorem (`∀ 1 < p < ∞`)** on any
finite-dimensional real normed space `E` with any additive Haar measure `μ`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 1.5.1, Maximal function" (relation := adapted)]
theorem hlMax_strong_lp_addHaar {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    (μ : Measure E) [μ.IsAddHaarMeasure] {p : ℝ} (hp : 1 < p)
    {f : E → F} (hf : AEStronglyMeasurable f μ) :
    (∫⁻ x, hlMax μ f x ^ p ∂μ) ^ (1 / p) ≤
      ENNReal.ofReal (2 * (p / (p - 1)) ^ (1 / p) *
        ((3 : ℝ) ^ Module.finrank ℝ E) ^ (1 / p)) *
        eLpNorm f (ENNReal.ofReal p) μ :=
  hlMax_strong_lp μ (by positivity) hp (fun x _ hr ↦ addHaar_doubling_three μ x hr) hf

end HardyLittlewoodMaximal

end OptimizationDynamics.Foundations.MeasureTheory.Integral.HardyLittlewoodAndMarcinkiewicz
