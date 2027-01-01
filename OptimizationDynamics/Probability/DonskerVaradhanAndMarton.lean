/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.LogLikelihoodRatio
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Donsker–Varadhan Duality, General Pinsker, Bobkov–Götze & Marton KL Tensorization

Formalizes four fundamental entropy–information inequalities in full measure-theoretic generality
over arbitrary `[MeasurableSpace Ω]` using Mathlib's `InformationTheory.klDiv` and `Measure.tilted`
([kallenberg2021], Chapter 27):

1. **Donsker–Varadhan variational duality on any `[MeasurableSpace Ω]`:**
   - `donsker_varadhan_ineq_real` & `donsker_varadhan_ineq`:
     `∫ φ ∂ν - log (∫ exp φ ∂μ) ≤ klDiv ν μ` for ANY `Integrable φ ν` and `Integrable (exp ∘ φ) μ`
     (no boundedness, no topology, no `Fintype`!).
   - `donsker_varadhan_log_mgf_eq`: exact Gibbs free-energy attainment at `μ.tilted φ`.
   - `donsker_varadhan_kl_eq`: exact variational representation of `klDiv ν μ` as the supremum
     over ALL bounded measurable `φ : Ω → ℝ` (handling `¬ (ν ≪ μ)`, `Integrable (llr ν μ) ν`,
     AND `¬ Integrable (llr ν μ) ν`!).
2. **Sharp general Pinsker inequality on any `[MeasurableSpace Ω]`:**
   - `bernoulli_hoeffding_le`: `log (1 - p + p * exp t) - p * t ≤ t² / 8` for `p ∈ [0, 1], t ∈ ℝ`.
   - `pinsker_set_ineq`: sharp `2 * (ν.real A - μ.real A)² ≤ (klDiv ν μ).toReal` for all measurable
     sets `A` and probability measures `ν, μ`.
3. **Bobkov–Götze (1999) Thm. 1.3 equivalence (`T₁`-style transport-entropy ↔ sub-Gaussian):**
   - `bobkov_gotze_equiv`: for any probability measure `μ`, `c > 0`, and class `ℱ` of bounded
     measurable functions, `(∀ ν f ∈ ℱ, ∫ f ∂ν - ∫ f ∂μ ≤ √(2 c * klDiv ν μ)) ↔
     (∀ f ∈ ℱ, ∀ lam : ℝ, ∫ exp (lam * (f - ∫ f ∂μ)) ∂μ ≤ exp (c * lam² / 2))`.
   - `transport_entropy_of_subgaussian`: general (possibly unbounded) `⇐` direction.
4. **Product-measure KL superadditivity (Marton tensorization) on any `[Fintype ι]`:**
   - `klDiv_pi_superadditive`:
     `∑ i : ι, klDiv (ν.map (fun x ↦ x i)) (μ i) ≤ klDiv ν (Measure.pi μ)`
     for arbitrary measurable spaces `X i`, probability measures `μ i`, and joint law `ν`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamics.Probability.DonskerVaradhanAndMarton

/-! ### 1. General Donsker–Varadhan variational duality on `[MeasurableSpace Ω]` -/

/-- Bounded measurable real functions on `Ω` (the test class for Donsker–Varadhan duality). -/
abbrev BoundedMeas (Ω : Type*) [MeasurableSpace Ω] : Type _ :=
  {φ : Ω → ℝ // Measurable φ ∧ ∃ C : ℝ, ∀ x : Ω, |φ x| ≤ C}

private lemma boundedMeas_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (φ : BoundedMeas Ω) :
    Integrable φ.1 μ := by
  obtain ⟨hmeas, C, hC⟩ := φ.2
  exact (integrable_const C).mono' hmeas.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma boundedMeas_exp_integrable {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (φ : BoundedMeas Ω) :
    Integrable (fun x : Ω ↦ Real.exp (φ.1 x)) μ := by
  obtain ⟨hmeas, C, hC⟩ := φ.2
  exact (integrable_const (Real.exp C)).mono'
    (Real.continuous_exp.measurable.comp hmeas).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x)))

/-- **Real-valued Donsker–Varadhan inequality** on any `[MeasurableSpace Ω]`:
only `Integrable φ ν` and `Integrable (exp ∘ φ) μ` are required (no boundedness or topology!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Donsker–Varadhan inequality on general measurable spaces)"
  (relation := adapted)]
theorem donsker_varadhan_ineq_real {Ω : Type*} [MeasurableSpace Ω]
    {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {φ : Ω → ℝ} (hφν : Integrable φ ν) (hφμ : Integrable (fun x ↦ Real.exp (φ x)) μ)
    (hkl : klDiv ν μ ≠ ∞) :
    ∫ x, φ x ∂ν - Real.log (∫ x, Real.exp (φ x) ∂μ) ≤ (klDiv ν μ).toReal := by
  have ⟨h_ac, h_int⟩ := klDiv_ne_top_iff.mp hkl
  have : IsProbabilityMeasure (μ.tilted φ) := isProbabilityMeasure_tilted hφμ
  have h_ac_tilt : ν ≪ μ.tilted φ := h_ac.trans (absolutelyContinuous_tilted hφμ)
  have h_int_tilt : Integrable (llr ν (μ.tilted φ)) ν :=
    integrable_llr_tilted_right h_ac hφν h_int hφμ
  have hnn : 0 ≤ ∫ x, llr ν (μ.tilted φ) x ∂ν := by
    have := integral_llr_add_sub_measure_univ_nonneg h_ac_tilt h_int_tilt
    simp only [probReal_univ, add_sub_cancel_right] at this
    exact this
  have h_eq := integral_llr_tilted_right h_ac hφν hφμ h_int
  have hkl_eq : (klDiv ν μ).toReal = ∫ x, llr ν μ x ∂ν := by
    rw [toReal_klDiv_of_measure_eq h_ac (by simp)]
  linarith

/-- **`ENNReal` Donsker–Varadhan inequality** (unconditional: holds even when `klDiv ν μ = ∞`). -/
theorem donsker_varadhan_ineq {Ω : Type*} [MeasurableSpace Ω]
    {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {φ : Ω → ℝ} (hφν : Integrable φ ν) (hφμ : Integrable (fun x ↦ Real.exp (φ x)) μ) :
    ENNReal.ofReal (∫ x, φ x ∂ν - Real.log (∫ x, Real.exp (φ x) ∂μ)) ≤ klDiv ν μ := by
  by_cases hkl : klDiv ν μ = ∞
  · rw [hkl]; exact le_top
  · calc ENNReal.ofReal (∫ x, φ x ∂ν - Real.log (∫ x, Real.exp (φ x) ∂μ))
        ≤ ENNReal.ofReal (klDiv ν μ).toReal :=
          ENNReal.ofReal_le_ofReal (donsker_varadhan_ineq_real hφν hφμ hkl)
      _ = klDiv ν μ := ENNReal.ofReal_toReal hkl

/-- **Exact Gibbs free-energy attainment** for `μ.tilted φ`:
for any probability measure `μ` and any `φ` with `exp ∘ φ ∈ L¹(μ)` and `φ ∈ L¹(μ.tilted φ)`,
`klDiv (μ.tilted φ) μ = ofReal (∫ φ ∂(μ.tilted φ) - log (∫ exp φ ∂μ))` (hence finite!). -/
theorem klDiv_tilted_left_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {φ : Ω → ℝ}
    (hφm : AEMeasurable φ μ)
    (hφ_exp : Integrable (fun x ↦ Real.exp (φ x)) μ)
    (hφ_tilt : Integrable φ (μ.tilted φ)) :
    klDiv (μ.tilted φ) μ =
      ENNReal.ofReal (∫ x, φ x ∂(μ.tilted φ) - Real.log (∫ x, Real.exp (φ x) ∂μ)) := by
  have : IsProbabilityMeasure (μ.tilted φ) := isProbabilityMeasure_tilted hφ_exp
  have h_ac : μ.tilted φ ≪ μ := tilted_absolutelyContinuous μ φ
  have hllr' : llr (μ.tilted φ) μ =ᵐ[μ.tilted φ]
      fun x ↦ φ x - Real.log (∫ z, Real.exp (φ z) ∂μ) := by
    have h1 := (tilted_absolutelyContinuous μ φ).ae_le
      (llr_tilted_left (μ := μ) (ν := μ) (f := φ) Measure.AbsolutelyContinuous.rfl hφ_exp hφm)
    filter_upwards [h1, (tilted_absolutelyContinuous μ φ).ae_le (llr_self μ)] with x hx hs
    simp only [Pi.zero_apply] at hs
    linarith
  have h_int : Integrable (llr (μ.tilted φ) μ) (μ.tilted φ) :=
    (integrable_congr hllr').mpr (hφ_tilt.sub (integrable_const _))
  rw [klDiv_of_ac_of_integrable h_ac h_int]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_congr_ae hllr', integral_sub hφ_tilt (integrable_const _), integral_const]
  simp

/-- **Exact Donsker–Varadhan log-MGF variational identity** on any `[MeasurableSpace Ω]`:
for any bounded measurable `φ : Ω → ℝ`,
`log (∫ exp φ ∂μ) = ⨆ ν ∈ {ν | IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ∞}, (∫ φ ∂ν - klDiv ν μ)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Donsker–Varadhan log-MGF variational formula)" (relation := adapted)]
theorem donsker_varadhan_log_mgf_eq {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (φ : BoundedMeas Ω) :
    let Dom := {ν : Measure Ω // IsProbabilityMeasure ν ∧ klDiv ν μ ≠ ∞}
    Real.log (∫ x, Real.exp (φ.1 x) ∂μ) =
      ⨆ ν : Dom, (∫ x, φ.1 x ∂ν.1 - (klDiv ν.1 μ).toReal) := by
  intro Dom
  have hφ_exp : Integrable (fun x ↦ Real.exp (φ.1 x)) μ := boundedMeas_exp_integrable μ φ
  have : IsProbabilityMeasure (μ.tilted φ.1) := isProbabilityMeasure_tilted hφ_exp
  have hφ_tilt : Integrable φ.1 (μ.tilted φ.1) := boundedMeas_integrable (μ.tilted φ.1) φ
  have hkl_eq := klDiv_tilted_left_eq μ φ.2.1.aemeasurable hφ_exp hφ_tilt
  have hkl_ne_top : klDiv (μ.tilted φ.1) μ ≠ ∞ := hkl_eq ▸ ENNReal.ofReal_ne_top
  let νStar : Dom := ⟨μ.tilted φ.1, ⟨inferInstance, hkl_ne_top⟩⟩
  have hle : ∀ ν : Dom, ∫ x, φ.1 x ∂ν.1 - (klDiv ν.1 μ).toReal ≤
      Real.log (∫ x, Real.exp (φ.1 x) ∂μ) := fun ν ↦ by
    have : IsProbabilityMeasure ν.1 := ν.2.1
    have hdv := donsker_varadhan_ineq_real (boundedMeas_integrable ν.1 φ) hφ_exp ν.2.2
    linarith
  have hbdd : BddAbove (Set.range fun ν : Dom ↦ ∫ x, φ.1 x ∂ν.1 - (klDiv ν.1 μ).toReal) :=
    ⟨Real.log (∫ x, Real.exp (φ.1 x) ∂μ), by rintro _ ⟨ν, rfl⟩; exact hle ν⟩
  have hval : ∫ x, φ.1 x ∂νStar.1 - (klDiv νStar.1 μ).toReal =
      Real.log (∫ x, Real.exp (φ.1 x) ∂μ) := by
    dsimp only [νStar]
    rw [hkl_eq]
    have hnn : 0 ≤ ∫ x, φ.1 x ∂(μ.tilted φ.1) - Real.log (∫ x, Real.exp (φ.1 x) ∂μ) := by
      have h0 : 0 ≤ (klDiv (μ.tilted φ.1) μ).toReal := ENNReal.toReal_nonneg
      rw [hkl_eq] at h0
      have hle_tilt : ∫ x, φ.1 x ∂(μ.tilted φ.1) - Real.log (∫ x, Real.exp (φ.1 x) ∂μ) =
          ∫ x, llr (μ.tilted φ.1) μ x ∂(μ.tilted φ.1) := by
        have h1 := (tilted_absolutelyContinuous μ φ.1).ae_le
          (llr_tilted_left (μ := μ) (ν := μ) (f := φ.1)
            Measure.AbsolutelyContinuous.rfl hφ_exp φ.2.1.aemeasurable)
        have hllr' : llr (μ.tilted φ.1) μ =ᵐ[μ.tilted φ.1]
            fun x ↦ φ.1 x - Real.log (∫ z, Real.exp (φ.1 z) ∂μ) := by
          filter_upwards [h1, (tilted_absolutelyContinuous μ φ.1).ae_le (llr_self μ)]
            with x hx hs
          simp only [Pi.zero_apply] at hs; linarith
        rw [integral_congr_ae hllr', integral_sub hφ_tilt (integrable_const _), integral_const]
        simp
      rw [hle_tilt]
      have h_int : Integrable (llr (μ.tilted φ.1) μ) (μ.tilted φ.1) :=
        (klDiv_ne_top_iff.mp hkl_ne_top).2
      have := integral_llr_add_sub_measure_univ_nonneg (tilted_absolutelyContinuous μ φ.1) h_int
      simp only [probReal_univ, add_sub_cancel_right] at this
      exact this
    rw [ENNReal.toReal_ofReal hnn]; ring
  have : Nonempty Dom := ⟨νStar⟩
  exact le_antisymm (hval ▸ le_ciSup hbdd νStar) (ciSup_le hle)

/-- **Exact Donsker–Varadhan variational representation of `klDiv ν μ`** over ALL bounded
measurable functions on ANY `[MeasurableSpace Ω]` (covers `¬ (ν ≪ μ)`, finite KL, AND
`ν ≪ μ` with `¬ Integrable (llr ν μ) ν`!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Donsker–Varadhan variational formula for KL divergence)"
  (relation := adapted)]
theorem donsker_varadhan_kl_eq {Ω : Type*} [MeasurableSpace Ω]
    (ν μ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ] :
    klDiv ν μ =
      ⨆ φ : BoundedMeas Ω,
        ENNReal.ofReal (∫ x, φ.1 x ∂ν - Real.log (∫ x, Real.exp (φ.1 x) ∂μ)) := by
  refine le_antisymm ?_ (iSup_le fun φ ↦
    donsker_varadhan_ineq (boundedMeas_integrable ν φ) (boundedMeas_exp_integrable μ φ))
  by_cases h_ac : ν ≪ μ
  · by_cases h_int : Integrable (llr ν μ) ν
    · -- Case 2: `ν ≪ μ` and `llr ν μ ∈ L¹(ν)`. Truncate `llr` with `-n` on `{rnDeriv = 0}`.
      have hrm : Measurable fun x : Ω ↦ (ν.rnDeriv μ x).toReal :=
        ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv ν μ)
      let φseq : ℕ → BoundedMeas Ω := fun n ↦
        ⟨fun x ↦ if (ν.rnDeriv μ x).toReal = 0 then -(n : ℝ)
            else max (-(n : ℝ)) (min (n : ℝ) (llr ν μ x)),
          ⟨Measurable.ite (measurableSet_eq_fun hrm measurable_const) measurable_const
            (measurable_const.max (measurable_const.min
              (Real.measurable_log.comp hrm))),
           ⟨n, fun x ↦ by
             dsimp only; split_ifs
             · rw [abs_neg, abs_of_nonneg (Nat.cast_nonneg n)]
             · rw [abs_le]
               exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n])
                 (min_le_left _ _)⟩⟩⟩⟩
      have hnum : Tendsto (fun n : ℕ ↦ ∫ x, (φseq n).1 x ∂ν) atTop (𝓝 (∫ x, llr ν μ x ∂ν)) := by
        refine tendsto_integral_of_dominated_convergence (fun x ↦ |llr ν μ x|)
          (fun n ↦ (φseq n).2.1.aestronglyMeasurable) h_int.abs (fun n ↦ ?_) ?_
        · filter_upwards [Measure.rnDeriv_pos h_ac, h_ac.ae_le (Measure.rnDeriv_lt_top ν μ)]
            with x hpos hlt
          have hr_ne : (ν.rnDeriv μ x).toReal ≠ 0 :=
            (ENNReal.toReal_pos hpos.ne' hlt.ne).ne'
          dsimp only [φseq]; rw [ite_eq_right hr_ne, Real.norm_eq_abs, abs_le]
          constructor
          · exact (le_min (by linarith [abs_nonneg (llr ν μ x), Nat.cast_nonneg (α := ℝ) n])
              (neg_abs_le (llr ν μ x))).trans (le_max_right _ _)
          · exact max_le (by linarith [abs_nonneg (llr ν μ x), Nat.cast_nonneg (α := ℝ) n])
              ((min_le_right _ _).trans (le_abs_self _))
        · filter_upwards [Measure.rnDeriv_pos h_ac, h_ac.ae_le (Measure.rnDeriv_lt_top ν μ)]
            with x hpos hlt
          have hr_ne : (ν.rnDeriv μ x).toReal ≠ 0 :=
            (ENNReal.toReal_pos hpos.ne' hlt.ne).ne'
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨N, hN⟩ := exists_nat_ge |llr ν μ x|
          filter_upwards [eventually_ge_atTop N] with n hn
          have hle_n : |llr ν μ x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
          dsimp only [φseq]
          rw [ite_eq_right hr_ne, min_eq_right ((le_abs_self _).trans hle_n),
            max_eq_right (by linarith [neg_abs_le (llr ν μ x)])]
      have hden_int : Tendsto (fun n : ℕ ↦ ∫ x, Real.exp ((φseq n).1 x) ∂μ) atTop (𝓝 1) := by
        have hr_int : Integrable (fun x : Ω ↦ (ν.rnDeriv μ x).toReal) μ :=
          Measure.integrable_toReal_rnDeriv
        have hsum_r : ∫ x, (ν.rnDeriv μ x).toReal ∂μ = 1 := by
          rw [Measure.integral_toReal_rnDeriv h_ac]; simp
        rw [← hsum_r]
        refine tendsto_integral_of_dominated_convergence
          (fun x ↦ (1 : ℝ) + (ν.rnDeriv μ x).toReal)
          (fun n ↦ (Real.continuous_exp.measurable.comp (φseq n).2.1).aestronglyMeasurable)
          ((integrable_const 1).add hr_int) (fun n ↦ ?_) ?_
        · filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hlt
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          dsimp only [φseq]
          split_ifs with hr0
          · have : Real.exp (-(n : ℝ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
            linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv μ x)]
          · have hr_pos : 0 < (ν.rnDeriv μ x).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
            have hexp_le : Real.exp (max (-(n : ℝ)) (min (n : ℝ) (llr ν μ x))) ≤
                max 1 (ν.rnDeriv μ x).toReal := by
              rcases le_total (-(n : ℝ)) (min (n : ℝ) (llr ν μ x)) with hm | hm
              · rw [max_eq_right hm]
                refine (Real.exp_le_exp.mpr (min_le_right _ _)).trans ?_
                rw [llr_def, Real.exp_log hr_pos]; exact le_max_right _ _
              · rw [max_eq_left hm]
                exact (Real.exp_le_one_iff.mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
                  (le_max_left _ _)
            have hmax_le : max (1 : ℝ) (ν.rnDeriv μ x).toReal ≤ 1 + (ν.rnDeriv μ x).toReal :=
              max_le (by linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv μ x)]) (by linarith)
            exact hexp_le.trans hmax_le
        · filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hlt
          by_cases hr0 : (ν.rnDeriv μ x).toReal = 0
          · rw [hr0]
            have hlim : Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ))) atTop (𝓝 0) :=
              Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop)
            exact hlim.congr fun n ↦ by dsimp only [φseq]; rw [ite_eq_left hr0]
          · have hr_pos : 0 < (ν.rnDeriv μ x).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
            refine tendsto_const_nhds.congr' ?_
            obtain ⟨N, hN⟩ := exists_nat_ge |llr ν μ x|
            filter_upwards [eventually_ge_atTop N] with n hn
            have hle_n : |llr ν μ x| ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
            dsimp only [φseq]
            rw [ite_eq_right hr0, min_eq_right ((le_abs_self _).trans hle_n),
              max_eq_right (by linarith [neg_abs_le (llr ν μ x)]), llr_def, Real.exp_log hr_pos]
      have hlog : Tendsto (fun n : ℕ ↦ Real.log (∫ x, Real.exp ((φseq n).1 x) ∂μ))
          atTop (𝓝 0) := by
        simpa [Real.log_one, Function.comp_def] using
          (Real.continuousAt_log one_ne_zero).tendsto.comp hden_int
      have hlim : Tendsto (fun n : ℕ ↦
          ENNReal.ofReal (∫ x, (φseq n).1 x ∂ν -
            Real.log (∫ x, Real.exp ((φseq n).1 x) ∂μ)))
          atTop (𝓝 (ENNReal.ofReal (∫ x, llr ν μ x ∂ν))) := by
        simpa [Function.comp_def] using
          ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hnum.sub hlog)
      rw [klDiv_of_ac_of_integrable h_ac h_int]
      simp only [probReal_univ, add_sub_cancel_right]
      exact le_of_tendsto' hlim fun n ↦ le_iSup
        (fun φ : BoundedMeas Ω ↦
          ENNReal.ofReal (∫ x, φ.1 x ∂ν - Real.log (∫ x, Real.exp (φ.1 x) ∂μ))) (φseq n)
    · -- Case 3: `ν ≪ μ` and `¬ Integrable (llr ν μ) ν`. Show `⨆ = ⊤` via MCT on `llr⁺`.
      rw [klDiv_of_not_integrable h_int]
      have hneg_int : Integrable (fun x : Ω ↦ max 0 (-llr ν μ x)) ν := by
        have hrm : Measurable fun x : Ω ↦ max 0 (-llr ν μ x) :=
          measurable_const.max (Real.measurable_log.comp
            (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv ν μ))).neg
        refine ⟨hrm.aestronglyMeasurable, ?_⟩
        rw [HasFiniteIntegral]
        have hbound : ∫⁻ x, ‖max 0 (-llr ν μ x)‖ₑ ∂ν ≤ ∫⁻ _x, (1 : ℝ≥0∞) ∂μ := by
          have hrn := lintegral_rnDeriv_mul h_ac
            (f := fun x ↦ ENNReal.ofReal (max 0 (-llr ν μ x))) hrm.ennreal_ofReal.aemeasurable
          have heq : ∫⁻ x, ‖max 0 (-llr ν μ x)‖ₑ ∂ν =
              ∫⁻ x, ν.rnDeriv μ x * ENNReal.ofReal (max 0 (-llr ν μ x)) ∂μ := by
            rw [hrn]
            exact lintegral_congr fun x ↦ by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          rw [heq]
          refine lintegral_mono_ae ?_
          filter_upwards [Measure.rnDeriv_lt_top ν μ] with x hlt
          rw [show ν.rnDeriv μ x = ENNReal.ofReal (ν.rnDeriv μ x).toReal from
              (ENNReal.ofReal_toReal hlt.ne).symm,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal ?_
          by_cases hr0 : (ν.rnDeriv μ x).toReal = 0
          · simp [hr0]
          · have hr_pos : 0 < (ν.rnDeriv μ x).toReal :=
              lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
            by_cases h1 : (ν.rnDeriv μ x).toReal ≤ 1
            · have hlog_neg : 0 ≤ -Real.log (ν.rnDeriv μ x).toReal := by
                linarith [Real.log_nonpos hr_pos.le h1]
              rw [llr_def, max_eq_right hlog_neg]
              have hinv : -Real.log (ν.rnDeriv μ x).toReal =
                  Real.log ((ν.rnDeriv μ x).toReal)⁻¹ := (Real.log_inv _).symm
              rw [hinv]
              have hsub := Real.log_le_sub_one_of_pos (inv_pos.mpr hr_pos)
              have hm := mul_le_mul_of_nonneg_left hsub hr_pos.le
              rw [mul_sub, mul_inv_cancel₀ hr_pos.ne', mul_one] at hm
              linarith
            · push Not at h1
              have hlog_pos : -Real.log (ν.rnDeriv μ x).toReal ≤ 0 := by
                linarith [Real.log_nonneg h1.le]
              rw [llr_def, max_eq_left hlog_pos, mul_zero]; exact zero_le_one
        exact lt_of_le_of_lt hbound (by simp)
      have hpos_top : ∫⁻ x, ENNReal.ofReal (max 0 (llr ν μ x)) ∂ν = ⊤ := by
        by_contra hne_top
        have hpos_int : Integrable (fun x : Ω ↦ max 0 (llr ν μ x)) ν := by
          refine ⟨(measurable_const.max (Real.measurable_log.comp
            (ENNReal.measurable_toReal.comp
              (Measure.measurable_rnDeriv ν μ)))).aestronglyMeasurable, ?_⟩
          rw [HasFiniteIntegral]
          have : ∫⁻ x, ‖max 0 (llr ν μ x)‖ₑ ∂ν =
              ∫⁻ x, ENNReal.ofReal (max 0 (llr ν μ x)) ∂ν :=
            lintegral_congr fun x ↦ by
              rw [← ofReal_norm, Real.norm_eq_abs, abs_of_nonneg (le_max_left _ _)]
          rw [this]; exact lt_top_iff_ne_top.mpr hne_top
        have htot : Integrable (llr ν μ) ν :=
          (hpos_int.sub hneg_int).congr (ae_of_all _ fun x ↦ by
            dsimp only [Pi.sub_apply]
            rcases le_total 0 (llr ν μ x) with h | h
            · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
            · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg])
        exact h_int htot
      let φseq : ℕ → BoundedMeas Ω := fun n ↦
        ⟨fun x ↦ min (n : ℝ) (max 0 (llr ν μ x)),
          ⟨measurable_const.min (measurable_const.max
            (Real.measurable_log.comp
              (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv ν μ)))),
           ⟨n, fun x ↦ by
             rw [abs_of_nonneg (le_min (Nat.cast_nonneg n) (le_max_left _ _))]
             exact min_le_left _ _⟩⟩⟩
      have hsup_eq : (⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal ((φseq n).1 x) ∂ν) = ⊤ := by
        rw [← lintegral_iSup
          (fun n ↦ (φseq n).2.1.ennreal_ofReal)
          (fun i j hij x ↦ ENNReal.ofReal_le_ofReal
            (min_le_min_right _ (Nat.cast_le.mpr hij)))]
        rw [← hpos_top]
        refine lintegral_congr fun x ↦ le_antisymm ?_ ?_
        · exact iSup_le fun n ↦ ENNReal.ofReal_le_ofReal (min_le_right _ _)
        · obtain ⟨n, hn⟩ := exists_nat_ge (max 0 (llr ν μ x))
          exact le_trans (le_of_eq (by dsimp only [φseq]; rw [min_eq_right hn]))
            (le_iSup (fun n : ℕ ↦ ENNReal.ofReal ((φseq n).1 x)) n)
      have hlog_le : ∀ n : ℕ, Real.log (∫ x, Real.exp ((φseq n).1 x) ∂μ) ≤ Real.log 2 := fun n ↦ by
        have hr_int : Integrable (fun x : Ω ↦ (ν.rnDeriv μ x).toReal) μ :=
          Measure.integrable_toReal_rnDeriv
        have hI_pos : 0 < ∫ x, Real.exp ((φseq n).1 x) ∂μ := by
          refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
            (boundedMeas_exp_integrable μ (φseq n))).mpr ?_
          have : Function.support (fun x ↦ Real.exp ((φseq n).1 x)) = Set.univ := by
            ext x; simp [(Real.exp_pos _).ne']
          rw [this]; simp
        refine Real.log_le_log hI_pos ?_
        have hpt : ∀ᵐ x ∂μ, Real.exp ((φseq n).1 x) ≤ 1 + (ν.rnDeriv μ x).toReal := by
          filter_upwards [Measure.rnDeriv_lt_top ν μ] with x _
          calc Real.exp (min (n : ℝ) (max 0 (llr ν μ x)))
              ≤ Real.exp (max 0 (llr ν μ x)) := Real.exp_le_exp.mpr (min_le_right _ _)
            _ = max 1 (ν.rnDeriv μ x).toReal := by
                by_cases hr0 : (ν.rnDeriv μ x).toReal = 0
                · simp [llr_def, hr0]
                · have hr_pos : 0 < (ν.rnDeriv μ x).toReal :=
                    lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hr0)
                  rw [Monotone.map_max Real.exp_monotone, Real.exp_zero, llr_def,
                    Real.exp_log hr_pos]
            _ ≤ 1 + (ν.rnDeriv μ x).toReal :=
                max_le (by linarith [ENNReal.toReal_nonneg (a := ν.rnDeriv μ x)]) (by linarith)
        have hm := integral_mono_ae (boundedMeas_exp_integrable μ (φseq n))
          ((integrable_const 1).add hr_int) hpt
        dsimp only [Pi.add_apply] at hm
        rw [integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun x ↦ (ν.rnDeriv μ x).toReal)
            (integrable_const 1) hr_int, integral_const,
          Measure.integral_toReal_rnDeriv h_ac] at hm
        simp only [probReal_univ, smul_eq_mul, mul_one] at hm
        linarith
      refine le_of_forall_lt fun M hM ↦ ?_
      have hgt : ENNReal.ofReal (M.toReal + Real.log 2) <
          ⨆ n : ℕ, ∫⁻ x, ENNReal.ofReal ((φseq n).1 x) ∂ν := by
        rw [hsup_eq]; exact ENNReal.ofReal_lt_top
      obtain ⟨n, hn⟩ := lt_iSup_iff.mp hgt
      have hnn : ∀ x, 0 ≤ (φseq n).1 x := fun x ↦ le_min (Nat.cast_nonneg n) (le_max_left _ _)
      have hlin_eq : ∫⁻ x, ENNReal.ofReal ((φseq n).1 x) ∂ν =
          ENNReal.ofReal (∫ x, (φseq n).1 x ∂ν) :=
        (ofReal_integral_eq_lintegral_ofReal (boundedMeas_integrable ν (φseq n))
          (ae_of_all _ hnn)).symm
      rw [hlin_eq] at hn
      have hreal_lt : M.toReal + Real.log 2 < ∫ x, (φseq n).1 x ∂ν :=
        (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
          (add_nonneg ENNReal.toReal_nonneg (Real.log_nonneg (by norm_num)))).mp hn
      calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne_top).symm
        _ < ENNReal.ofReal (∫ x, (φseq n).1 x ∂ν -
              Real.log (∫ x, Real.exp ((φseq n).1 x) ∂μ)) := by
            have hdiff : M.toReal < ∫ x, (φseq n).1 x ∂ν -
                Real.log (∫ x, Real.exp ((φseq n).1 x) ∂μ) := by
              linarith [hlog_le n]
            exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hdiff
        _ ≤ ⨆ φ : BoundedMeas Ω,
              ENNReal.ofReal (∫ x, φ.1 x ∂ν - Real.log (∫ x, Real.exp (φ.1 x) ∂μ)) :=
            le_iSup (fun φ : BoundedMeas Ω ↦
              ENNReal.ofReal (∫ x, φ.1 x ∂ν - Real.log (∫ x, Real.exp (φ.1 x) ∂μ))) (φseq n)
  · -- Case 1: `¬ (ν ≪ μ)`. Pick measurable `A` with `μ A = 0` and `ν A > 0`.
    rw [klDiv_of_not_ac h_ac]
    have hnot : ∃ A : Set Ω, MeasurableSet A ∧ μ A = 0 ∧ ν A ≠ 0 := by
      by_contra hall; push Not at hall
      refine h_ac (Measure.AbsolutelyContinuous.mk fun A hAm hμA ↦ ?_)
      exact hall A hAm hμA
    obtain ⟨A, hAm, hμA, hνA⟩ := hnot
    have hν_pos : 0 < ν.real A := ENNReal.toReal_pos hνA (measure_ne_top ν A)
    let φseq : ℕ → BoundedMeas Ω := fun n ↦
      ⟨A.indicator (fun _ ↦ (n : ℝ)),
        ⟨measurable_const.indicator hAm,
         ⟨n, fun x ↦ by
           by_cases hx : x ∈ A
           · rw [Set.indicator_of_mem hx, abs_of_nonneg (Nat.cast_nonneg n)]
           · rw [Set.indicator_of_notMem hx, abs_zero]; exact Nat.cast_nonneg n⟩⟩⟩
    refine le_of_forall_lt fun M hM ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_gt (M.toReal / ν.real A)
    have hnu : ∫ x, (φseq n).1 x ∂ν = (n : ℝ) * ν.real A := by
      dsimp only [φseq]
      rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm]
    have hmu : ∫ x, Real.exp ((φseq n).1 x) ∂μ = 1 := by
      have hae : (fun x ↦ Real.exp ((φseq n).1 x)) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
        have hnotA : ∀ᵐ x ∂μ, x ∉ A := by rw [ae_iff]; simpa using hμA
        filter_upwards [hnotA] with x hx
        dsimp only [φseq]; rw [Set.indicator_of_notMem hx, Real.exp_zero]
      rw [integral_congr_ae hae, integral_const]; simp
    have hgt : M.toReal < (n : ℝ) * ν.real A := (div_lt_iff₀ hν_pos).mp hn
    calc M = ENNReal.ofReal M.toReal := (ENNReal.ofReal_toReal hM.ne_top).symm
      _ < ENNReal.ofReal (∫ x, (φseq n).1 x ∂ν - Real.log (∫ x, Real.exp ((φseq n).1 x) ∂μ)) := by
          rw [hnu, hmu, Real.log_one, sub_zero]
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg).mpr hgt
      _ ≤ ⨆ φ : BoundedMeas Ω,
            ENNReal.ofReal (∫ x, φ.1 x ∂ν - Real.log (∫ x, Real.exp (φ.1 x) ∂μ)) :=
          le_iSup (fun φ : BoundedMeas Ω ↦
            ENNReal.ofReal (∫ x, φ.1 x ∂ν - Real.log (∫ x, Real.exp (φ.1 x) ∂μ))) (φseq n)

/-! ### 2. Sharp general Pinsker inequality on any `[MeasurableSpace Ω]` -/

/-- **Bernoulli Hoeffding lemma:**
`log (1 - p + p * exp t) - p * t ≤ t² / 8` for ALL `p ∈ [0, 1]` and ALL `t ∈ ℝ`. -/
theorem bernoulli_hoeffding_le {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Real.log (1 - p + p * Real.exp t) - p * t ≤ t ^ 2 / 8 := by
  let ψ : ℝ → ℝ := fun s ↦ Real.log (1 - p + p * Real.exp s) - p * s
  let q : ℝ → ℝ := fun s ↦ p * Real.exp s / (1 - p + p * Real.exp s)
  have hden_pos : ∀ s : ℝ, 0 < 1 - p + p * Real.exp s := fun s ↦ by
    by_cases h0 : p = 0
    · subst h0; norm_num
    · have : 0 < p := lt_of_le_of_ne hp0 (Ne.symm h0)
      linarith [mul_pos this (Real.exp_pos s)]
  have hq_bd : ∀ s : ℝ, 0 ≤ q s ∧ q s ≤ 1 := fun s ↦ by
    dsimp only [q]
    have hd := hden_pos s
    exact ⟨div_nonneg (by positivity) hd.le, (div_le_one hd).mpr (by linarith)⟩
  have hψ' : ∀ s : ℝ, HasDerivAt ψ (q s - p) s := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp s) s := by
      simpa using ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
    have hlog := hd.log (hden_pos s).ne'
    have hlin : HasDerivAt (fun x ↦ p * x) p s := by simpa using (hasDerivAt_id s).const_mul p
    exact hlog.sub hlin
  have hq' : ∀ s : ℝ, HasDerivAt q (q s * (1 - q s)) s := fun s ↦ by
    have hd : HasDerivAt (fun x ↦ 1 - p + p * Real.exp x) (p * Real.exp s) s := by
      simpa using ((Real.hasDerivAt_exp s).const_mul p).const_add (1 - p)
    have hn : HasDerivAt (fun x ↦ p * Real.exp x) (p * Real.exp s) s :=
      (Real.hasDerivAt_exp s).const_mul p
    refine (hn.div hd (hden_pos s).ne').congr_deriv ?_
    dsimp only [q]; field_simp [(hden_pos s).ne']
  let g : ℝ → ℝ := fun s ↦ s ^ 2 / 8 - ψ s
  let g' : ℝ → ℝ := fun s ↦ s / 4 - (q s - p)
  have hg_d : ∀ s : ℝ, HasDerivAt g (g' s) s := fun s ↦
    ((((hasDerivAt_pow 2 s).div_const 8).congr_deriv (by ring)).sub (hψ' s))
  have hg'_d : ∀ s : ℝ, HasDerivAt g' (1 / 4 - q s * (1 - q s)) s := fun s ↦
    ((((hasDerivAt_id s).div_const 4).congr_deriv (by norm_num)).sub
      (((hq' s).sub (hasDerivAt_const s p)).congr_deriv (by ring)))
  have hg'_mono : Monotone g' :=
    monotone_of_deriv_nonneg (fun s ↦ (hg'_d s).differentiableAt) fun s ↦ by
      rw [(hg'_d s).deriv]
      have := sq_nonneg (q s - 1 / 2)
      linarith
  have hg'0 : g' 0 = 0 := by
    dsimp only [g', q]; simp
  have hg0 : g 0 = 0 := by dsimp only [g, ψ]; simp
  have hge0 : 0 ≤ g t := by
    rcases le_total 0 t with ht | ht
    · have hm : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hg_d s).deriv]; rw [interior_Ici] at hs
            exact hg'0 ▸ hg'_mono hs.le)
      exact hg0 ▸ hm le_rfl ht ht
    · have ha : AntitoneOn g (Set.Iic 0) :=
        antitoneOn_of_deriv_nonpos (convex_Iic 0)
          (fun s _ ↦ (hg_d s).continuousAt.continuousWithinAt)
          (fun s _ ↦ (hg_d s).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            rw [(hg_d s).deriv]; rw [interior_Iic] at hs
            exact hg'0 ▸ hg'_mono hs.le)
      exact hg0 ▸ ha ht le_rfl ht
  dsimp only [g, ψ] at hge0; linarith

/-- **Sharp general Pinsker inequality on any `[MeasurableSpace Ω]`:**
`2 * (ν.real A - μ.real A)² ≤ (klDiv ν μ).toReal` for ALL probability measures `ν, μ` and
measurable sets `A`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Sharp Pinsker inequality via Donsker–Varadhan)" (relation := adapted)]
theorem pinsker_set_ineq {Ω : Type*} [MeasurableSpace Ω]
    {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {A : Set Ω} (hAm : MeasurableSet A) (hkl : klDiv ν μ ≠ ∞) :
    2 * (ν.real A - μ.real A) ^ 2 ≤ (klDiv ν μ).toReal := by
  set t : ℝ := 4 * (ν.real A - μ.real A)
  let φ : Ω → ℝ := A.indicator fun _ ↦ t
  have hφν : Integrable φ ν := (integrable_const t).indicator hAm
  have hφμ : Integrable (fun x ↦ Real.exp (φ x)) μ :=
    (integrable_const (Real.exp |t|)).mono'
      (Real.continuous_exp.measurable.comp (measurable_const.indicator hAm)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine Real.exp_le_exp.mpr ?_
        dsimp only [φ]
        by_cases hx : x ∈ A
        · rw [Set.indicator_of_mem hx]; exact le_abs_self t
        · rw [Set.indicator_of_notMem hx]; exact abs_nonneg t)
  have hdv := donsker_varadhan_ineq_real hφν hφμ hkl
  have hnu : ∫ x, φ x ∂ν = t * ν.real A := by
    dsimp only [φ]; rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm]
  have hmu : ∫ x, Real.exp (φ x) ∂μ = 1 - μ.real A + μ.real A * Real.exp t := by
    have heq : (fun x ↦ Real.exp (φ x)) =
        fun x ↦ 1 + A.indicator (fun _ ↦ Real.exp t - 1) x := by
      ext x; dsimp only [φ]
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; ring
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, Real.exp_zero, add_zero]
    rw [heq, integral_add (integrable_const 1) ((integrable_const _).indicator hAm),
      integral_const, integral_indicator hAm, setIntegral_const]
    simp only [probReal_univ, smul_eq_mul, mul_one]; ring
  have hhoef := bernoulli_hoeffding_le (p := μ.real A) (t := t)
    ENNReal.toReal_nonneg (by
      calc μ.real A ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ A)
        _ = 1 := probReal_univ)
  rw [hnu, hmu] at hdv
  dsimp only [t] at hdv hhoef
  linarith

/-! ### 3. Bobkov–Götze (1999) Thm. 1.3 equivalence (`T₁` ↔ sub-Gaussian MGF) -/

/-- **General sub-Gaussian transport-entropy inequality** (`⇐` direction of Bobkov–Götze,
requires NO boundedness on `f`): if `∫ exp (lam * (f - ∫ f ∂μ)) ∂μ ≤ exp (c * lam² / 2)` for all
`lam > 0`, then `∫ f ∂ν - ∫ f ∂μ ≤ √(2 * c * (klDiv ν μ).toReal)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Bobkov–Götze transport-entropy inequality from sub-Gaussian MGF)"
  (relation := adapted)]
theorem transport_entropy_of_subgaussian {Ω : Type*} [MeasurableSpace Ω]
    {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {f : Ω → ℝ} {c : ℝ} (hc : 0 < c)
    (hfν : Integrable f ν)
    (hexp : ∀ lam : ℝ, 0 < lam →
      Integrable (fun x ↦ Real.exp (lam * (f x - ∫ y, f y ∂μ))) μ ∧
      ∫ x, Real.exp (lam * (f x - ∫ y, f y ∂μ)) ∂μ ≤ Real.exp (c * lam ^ 2 / 2))
    (hkl : klDiv ν μ ≠ ∞) :
    ∫ x, f x ∂ν - ∫ x, f x ∂μ ≤ Real.sqrt (2 * c * (klDiv ν μ).toReal) := by
  set r : ℝ := (klDiv ν μ).toReal
  set Δ : ℝ := ∫ x, f x ∂ν - ∫ x, f x ∂μ
  have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
  have hstep : ∀ lam : ℝ, 0 < lam → Δ ≤ r / lam + c * lam / 2 := fun lam hlam ↦ by
    have ⟨hi, hmgf⟩ := hexp lam hlam
    have hdv := donsker_varadhan_ineq_real
      (φ := fun x ↦ lam * (f x - ∫ y, f y ∂μ))
      ((hfν.sub (integrable_const _)).const_mul lam) hi hkl
    have hlin : ∫ x, lam * (f x - ∫ y, f y ∂μ) ∂ν = lam * Δ := by
      rw [integral_const_mul, integral_sub hfν (integrable_const _), integral_const]
      simp [Δ]
    have hI_pos : 0 < ∫ x, Real.exp (lam * (f x - ∫ y, f y ∂μ)) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hi).mpr ?_
      have : Function.support (fun x ↦ Real.exp (lam * (f x - ∫ y, f y ∂μ))) = Set.univ := by
        ext x; simp [(Real.exp_pos _).ne']
      rw [this]; simp
    have hlog : Real.log (∫ x, Real.exp (lam * (f x - ∫ y, f y ∂μ)) ∂μ) ≤ c * lam ^ 2 / 2 := by
      simpa [Real.log_exp] using Real.log_le_log hI_pos hmgf
    rw [hlin] at hdv
    have hmul : lam * Δ ≤ r + c * lam ^ 2 / 2 := by linarith
    have hdiv := (le_div_iff₀' hlam).mpr hmul
    rw [show (r + c * lam ^ 2 / 2) / lam = r / lam + c * lam / 2 by
      field_simp [hlam.ne']] at hdiv
    exact hdiv
  by_cases hr0 : r = 0
  · rw [hr0, mul_zero, Real.sqrt_zero]
    by_contra hgt; push Not at hgt
    have := hstep (Δ / c) (div_pos hgt hc)
    rw [hr0, zero_div, zero_add] at this
    have : c * (Δ / c) / 2 = Δ / 2 := by field_simp [hc.ne']
    linarith
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nn (Ne.symm hr0)
    have hlam_pos : 0 < Real.sqrt (2 * r / c) := Real.sqrt_pos.mpr (by positivity)
    have hres := hstep (Real.sqrt (2 * r / c)) hlam_pos
    have hopt : r / Real.sqrt (2 * r / c) + c * Real.sqrt (2 * r / c) / 2 =
        Real.sqrt (2 * c * r) := by
      have hsq : Real.sqrt (2 * r / c) ^ 2 = 2 * r / c := Real.sq_sqrt (by positivity)
      have h1 : (r / Real.sqrt (2 * r / c) + c * Real.sqrt (2 * r / c) / 2) ^ 2 =
          2 * c * r := by
        have hstep1 : c * Real.sqrt (2 * r / c) ^ 2 = 2 * r := by
          rw [hsq]; field_simp [hc.ne']
        have hsum_eq : r / Real.sqrt (2 * r / c) + c * Real.sqrt (2 * r / c) / 2 =
            2 * r / Real.sqrt (2 * r / c) := by
          field_simp [hlam_pos.ne']; rw [mul_comm r 2, hstep1]; ring
        rw [hsum_eq, div_pow, hsq]; field_simp [hr_pos.ne', hc.ne']
      rw [← h1, Real.sqrt_sq (by positivity)]
    exact hres.trans_eq hopt

/-- **Exact Bobkov–Götze (1999) Thm. 1.3 Equivalence** for ANY probability measure `μ`, `c > 0`,
and ANY class `ℱ` of bounded measurable functions on ANY `[MeasurableSpace Ω]`:
`T₁`-style transport-entropy bound ↔ uniform sub-Gaussian MGF bound!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Bobkov–Götze equivalence between transport-entropy and sub-Gaussianity)"
  (relation := adapted)]
theorem bobkov_gotze_equiv {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {c : ℝ} (hc : 0 < c)
    (ℱ : Set (BoundedMeas Ω)) :
    (∀ (ν : Measure Ω), IsProbabilityMeasure ν → klDiv ν μ ≠ ∞ → ∀ f ∈ ℱ,
      |∫ x, f.1 x ∂ν - ∫ x, f.1 x ∂μ| ≤ Real.sqrt (2 * c * (klDiv ν μ).toReal)) ↔
    (∀ f ∈ ℱ, ∀ lam : ℝ,
      ∫ x, Real.exp (lam * (f.1 x - ∫ y, f.1 y ∂μ)) ∂μ ≤ Real.exp (c * lam ^ 2 / 2)) := by
  constructor
  · intro hT f hf lam
    let g : BoundedMeas Ω :=
      ⟨fun x ↦ lam * (f.1 x - ∫ y, f.1 y ∂μ),
        ⟨measurable_const.mul (f.2.1.sub measurable_const),
         ⟨|lam| * (f.2.2.choose + |∫ y, f.1 y ∂μ|), fun x ↦ by
           rw [abs_mul]
           exact mul_le_mul_of_nonneg_left
             ((abs_sub _ _).trans (add_le_add (f.2.2.choose_spec x) le_rfl))
             (abs_nonneg lam)⟩⟩⟩
    have hg_exp : Integrable (fun x ↦ Real.exp (g.1 x)) μ := boundedMeas_exp_integrable μ g
    have : IsProbabilityMeasure (μ.tilted g.1) := isProbabilityMeasure_tilted hg_exp
    have hg_tilt : Integrable g.1 (μ.tilted g.1) := boundedMeas_integrable (μ.tilted g.1) g
    have hkl_eq := klDiv_tilted_left_eq μ g.2.1.aemeasurable hg_exp hg_tilt
    have hkl_ne : klDiv (μ.tilted g.1) μ ≠ ∞ := hkl_eq ▸ ENNReal.ofReal_ne_top
    have hdv := hT (μ.tilted g.1) inferInstance hkl_ne f hf
    set r : ℝ := (klDiv (μ.tilted g.1) μ).toReal
    have hr_nn : 0 ≤ r := ENNReal.toReal_nonneg
    have hlog_eq : Real.log (∫ x, Real.exp (g.1 x) ∂μ) =
        lam * (∫ x, f.1 x ∂(μ.tilted g.1) - ∫ x, f.1 x ∂μ) - r := by
      have hdv_eq := (donsker_varadhan_ineq_real hg_tilt hg_exp hkl_ne)
      have htilt_ge : r ≤ ∫ x, g.1 x ∂(μ.tilted g.1) - Real.log (∫ x, Real.exp (g.1 x) ∂μ) := by
        have hnn_d : 0 ≤ ∫ x, g.1 x ∂(μ.tilted g.1) - Real.log (∫ x, Real.exp (g.1 x) ∂μ) := by
          have h1 := (tilted_absolutelyContinuous μ g.1).ae_le
            (llr_tilted_left (μ := μ) (ν := μ) (f := g.1)
              Measure.AbsolutelyContinuous.rfl hg_exp g.2.1.aemeasurable)
          have hllr' : llr (μ.tilted g.1) μ =ᵐ[μ.tilted g.1]
              fun x ↦ g.1 x - Real.log (∫ z, Real.exp (g.1 z) ∂μ) := by
            filter_upwards [h1, (tilted_absolutelyContinuous μ g.1).ae_le (llr_self μ)]
              with x hx hs
            simp only [Pi.zero_apply] at hs; linarith
          have heq_l : ∫ x, g.1 x ∂(μ.tilted g.1) - Real.log (∫ x, Real.exp (g.1 x) ∂μ) =
              ∫ x, llr (μ.tilted g.1) μ x ∂(μ.tilted g.1) := by
            rw [integral_congr_ae hllr', integral_sub hg_tilt (integrable_const _),
              integral_const]; simp
          rw [heq_l]
          have := integral_llr_add_sub_measure_univ_nonneg
            (tilted_absolutelyContinuous μ g.1) (klDiv_ne_top_iff.mp hkl_ne).2
          simpa [probReal_univ] using this
        dsimp only [r]; rw [hkl_eq, ENNReal.toReal_ofReal hnn_d]
      have h_eq_real : r = ∫ x, g.1 x ∂(μ.tilted g.1) - Real.log (∫ x, Real.exp (g.1 x) ∂μ) :=
        le_antisymm htilt_ge hdv_eq
      have hlin : ∫ x, g.1 x ∂(μ.tilted g.1) =
          lam * (∫ x, f.1 x ∂(μ.tilted g.1) - ∫ x, f.1 x ∂μ) := by
        dsimp only [g]
        rw [integral_const_mul, integral_sub (boundedMeas_integrable _ f) (integrable_const _),
          integral_const]
        simp
      linarith
    have hlam_bound : lam * (∫ x, f.1 x ∂(μ.tilted g.1) - ∫ x, f.1 x ∂μ) ≤
        |lam| * Real.sqrt (2 * c * r) := by
      calc lam * (∫ x, f.1 x ∂(μ.tilted g.1) - ∫ x, f.1 x ∂μ)
          ≤ |lam * (∫ x, f.1 x ∂(μ.tilted g.1) - ∫ x, f.1 x ∂μ)| := le_abs_self _
        _ = |lam| * |∫ x, f.1 x ∂(μ.tilted g.1) - ∫ x, f.1 x ∂μ| := abs_mul _ _
        _ ≤ |lam| * Real.sqrt (2 * c * r) := mul_le_mul_of_nonneg_left hdv (abs_nonneg lam)
    have hyoung : |lam| * Real.sqrt (2 * c * r) ≤ c * lam ^ 2 / 2 + r := by
      have hsq := sq_nonneg (|lam| * Real.sqrt c - Real.sqrt (2 * r))
      have hsc : Real.sqrt c ^ 2 = c := Real.sq_sqrt hc.le
      have hsr : Real.sqrt (2 * r) ^ 2 = 2 * r := Real.sq_sqrt (by positivity)
      have hprod : Real.sqrt c * Real.sqrt (2 * r) = Real.sqrt (2 * c * r) := by
        rw [← Real.sqrt_mul hc.le]; congr 1; ring
      have hexp : (|lam| * Real.sqrt c - Real.sqrt (2 * r)) ^ 2 =
          lam ^ 2 * c - 2 * |lam| * Real.sqrt (2 * c * r) + 2 * r := by
        calc (|lam| * Real.sqrt c - Real.sqrt (2 * r)) ^ 2
            = |lam| ^ 2 * Real.sqrt c ^ 2 -
              2 * |lam| * (Real.sqrt c * Real.sqrt (2 * r)) + Real.sqrt (2 * r) ^ 2 := by ring
          _ = lam ^ 2 * c - 2 * |lam| * Real.sqrt (2 * c * r) + 2 * r := by
              rw [sq_abs, hsc, hsr, hprod]
      linarith
    have hlog_le : Real.log (∫ x, Real.exp (g.1 x) ∂μ) ≤ c * lam ^ 2 / 2 := by linarith
    have hI_pos : 0 < ∫ x, Real.exp (g.1 x) ∂μ := by
      refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hg_exp).mpr ?_
      have : Function.support (fun x ↦ Real.exp (g.1 x)) = Set.univ := by
        ext x; simp [(Real.exp_pos _).ne']
      rw [this]; simp
    exact (Real.exp_log hI_pos).symm.trans_le (Real.exp_le_exp.mpr hlog_le)
  · intro hmgf ν _ hkl f hf
    have hmk_int : ∀ lam : ℝ,
        Integrable (fun x ↦ Real.exp (lam * (f.1 x - ∫ y, f.1 y ∂μ))) μ := fun lam ↦ by
      let g : BoundedMeas Ω :=
        ⟨fun x ↦ lam * (f.1 x - ∫ y, f.1 y ∂μ),
          ⟨measurable_const.mul (f.2.1.sub measurable_const),
           ⟨|lam| * (f.2.2.choose + |∫ y, f.1 y ∂μ|), fun x ↦ by
             rw [abs_mul]
             exact mul_le_mul_of_nonneg_left
               ((abs_sub _ _).trans (add_le_add (f.2.2.choose_spec x) le_rfl))
               (abs_nonneg lam)⟩⟩⟩
      exact boundedMeas_exp_integrable μ g
    rw [abs_le]
    constructor
    · have hneg := transport_entropy_of_subgaussian hc
        (boundedMeas_integrable ν f).neg
        (fun lam _ ↦ by
          have heq : (fun x ↦ Real.exp (lam * ((-f.1) x - ∫ y, (-f.1) y ∂μ))) =
              fun x ↦ Real.exp ((-lam) * (f.1 x - ∫ y, f.1 y ∂μ)) := by
            ext x; simp only [Pi.neg_apply, integral_neg]; congr 1; ring
          rw [heq]
          exact ⟨hmk_int (-lam), by simpa [neg_sq] using hmgf f hf (-lam)⟩) hkl
      simp only [Pi.neg_apply, integral_neg] at hneg
      linarith
    · exact transport_entropy_of_subgaussian hc (boundedMeas_integrable ν f)
        (fun lam _ ↦ ⟨hmk_int lam, hmgf f hf lam⟩) hkl

/-! ### 4. Product-measure KL superadditivity (Marton tensorization) on any `[Fintype ι]` -/

/-- Helper: clamping a bounded measurable test function to `0` if its DV objective is negative. -/
private def dvTerm {Ω : Type*} [MeasurableSpace Ω] (ν μ : Measure Ω) (φ : BoundedMeas Ω) : ℝ :=
  ∫ x, φ.1 x ∂ν - Real.log (∫ x, Real.exp (φ.1 x) ∂μ)

private lemma dvTerm_zero {Ω : Type*} [MeasurableSpace Ω]
    (ν μ : Measure Ω) [IsProbabilityMeasure μ] :
    dvTerm ν μ ⟨fun _ ↦ 0, ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩⟩⟩ = 0 := by
  unfold dvTerm; simp

/-- **Exact product-measure KL superadditivity (Marton tensorization) on any `[Fintype ι]`:**
for arbitrary measurable spaces `X i`, probability measures `μ i`, and any joint probability
measure `ν` on `∀ i : ι, X i`:
`∑ i : ι, klDiv (ν.map (fun x ↦ x i)) (μ i) ≤ klDiv ν (Measure.pi μ)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Product-measure KL superadditivity / Marton tensorization)"
  (relation := adapted)]
theorem klDiv_pi_superadditive {ι : Type*} [Fintype ι] {X : ι → Type*}
    [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (ν : Measure (∀ i, X i)) [IsProbabilityMeasure ν] :
    ∑ i : ι, klDiv (ν.map (fun x ↦ x i)) (μ i) ≤ klDiv ν (Measure.pi μ) := by
  have : ∀ i, IsProbabilityMeasure (ν.map (fun x ↦ x i)) :=
    fun i ↦ ⟨by rw [Measure.map_apply (measurable_pi_apply i) MeasurableSet.univ]; simp⟩
  have hsum_dv : ∀ φ : (i : ι) → BoundedMeas (X i),
      ∑ i : ι, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i)) ≤
        klDiv ν (Measure.pi μ) := fun φ ↦ by
    let ψ : (i : ι) → BoundedMeas (X i) := fun i ↦
      if 0 ≤ dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i) then φ i
      else ⟨fun _ ↦ 0, ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩⟩⟩
    have hψ_nn : ∀ i : ι, 0 ≤ dvTerm (ν.map (fun x ↦ x i)) (μ i) (ψ i) := fun i ↦ by
      dsimp only [ψ]
      split_ifs with h
      · exact h
      · rw [dvTerm_zero]
    have hψ_ge : ∀ i : ι,
        ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i)) ≤
        ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (ψ i)) := fun i ↦ by
      dsimp only [ψ]
      split_ifs with h
      · exact le_rfl
      · rw [dvTerm_zero, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge h), ENNReal.ofReal_zero]
    let Φ : BoundedMeas (∀ i, X i) :=
      ⟨fun x ↦ ∑ i : ι, (ψ i).1 (x i),
        ⟨Finset.measurable_sum Finset.univ fun i _ ↦ (ψ i).2.1.comp (measurable_pi_apply i),
         ⟨∑ i : ι, (ψ i).2.2.choose, fun x ↦
           (Finset.abs_sum_le_sum_abs _ _).trans
             (Finset.sum_le_sum fun i _ ↦ (ψ i).2.2.choose_spec (x i))⟩⟩⟩
    have hnu : ∫ x, Φ.1 x ∂ν = ∑ i : ι, ∫ y, (ψ i).1 y ∂(ν.map (fun x ↦ x i)) := by
      dsimp only [Φ]
      rw [integral_finsetSum (f := fun i (x : ∀ j, X j) ↦ (ψ i).1 (x i)) Finset.univ fun i _ ↦
        (integrable_const (ψ i).2.2.choose).mono'
          ((ψ i).2.1.comp (measurable_pi_apply i)).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact (ψ i).2.2.choose_spec (x i))]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hm := integral_map (μ := ν) (φ := fun x : ∀ i, X i ↦ x i)
        (measurable_pi_apply i).aemeasurable (f := (ψ i).1) (ψ i).2.1.aestronglyMeasurable
      exact hm.symm
    have hmu : Real.log (∫ x, Real.exp (Φ.1 x) ∂(Measure.pi μ)) =
        ∑ i : ι, Real.log (∫ y, Real.exp ((ψ i).1 y) ∂(μ i)) := by
      have heq : (fun x : ∀ i, X i ↦ Real.exp (Φ.1 x)) =
          fun x : ∀ i, X i ↦ ∏ i : ι, Real.exp ((ψ i).1 (x i)) := by
        ext x; dsimp only [Φ]; rw [Real.exp_sum]
      rw [heq, integral_fintype_prod_eq_prod (f := fun i y ↦ Real.exp ((ψ i).1 y))]
      exact Real.log_prod fun i _ ↦ by
        refine ((integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le)
          (boundedMeas_exp_integrable (μ i) (ψ i))).mpr ?_).ne'
        have : Function.support (fun y ↦ Real.exp ((ψ i).1 y)) = Set.univ := by
          ext y; simp [(Real.exp_pos _).ne']
        rw [this]; simp
    have hdv_tot : dvTerm ν (Measure.pi μ) Φ =
        ∑ i : ι, dvTerm (ν.map (fun x ↦ x i)) (μ i) (ψ i) := by
      unfold dvTerm; rw [hnu, hmu, ← Finset.sum_sub_distrib]
    calc ∑ i : ι, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i))
        ≤ ∑ i : ι, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (ψ i)) :=
          Finset.sum_le_sum fun i _ ↦ hψ_ge i
      _ = ENNReal.ofReal (∑ i : ι, dvTerm (ν.map (fun x ↦ x i)) (μ i) (ψ i)) :=
          (ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hψ_nn i).symm
      _ = ENNReal.ofReal (dvTerm ν (Measure.pi μ) Φ) := by rw [hdv_tot]
      _ ≤ klDiv ν (Measure.pi μ) :=
          donsker_varadhan_ineq (boundedMeas_integrable ν Φ)
            (boundedMeas_exp_integrable (Measure.pi μ) Φ)
  classical
  have hstep : ∀ s : Finset ι,
      ∀ φ : (i : ι) → BoundedMeas (X i),
      (∑ i ∈ s, klDiv (ν.map (fun x ↦ x i)) (μ i)) +
        (∑ i ∈ sᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i))) ≤
      klDiv ν (Measure.pi μ) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro φ; simpa using hsum_dv φ
    | @insert a t hat ih =>
      intro φ
      have hsup : ∀ ψa : BoundedMeas (X a),
          ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x a)) (μ a) ψa) +
            ((∑ i ∈ t, klDiv (ν.map (fun x ↦ x i)) (μ i)) +
             (∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i)))) ≤
          klDiv ν (Measure.pi μ) := fun ψa ↦ by
        let φ' : (i : ι) → BoundedMeas (X i) := Function.update φ a ψa
        have hih := ih φ'
        have hcompl : tᶜ = insert a (insert a t)ᶜ := by
          ext i; simp only [Finset.mem_compl, Finset.mem_insert]
          by_cases hia : i = a
          · subst hia; simp [hat]
          · simp [hia]
        rw [hcompl, Finset.sum_insert (by simp)] at hih
        have ha_eq : φ' a = ψa := Function.update_self a ψa φ
        have hrest :
            ∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ' i)) =
            ∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i)) :=
          Finset.sum_congr rfl fun i hi ↦ by
            have hia : i ≠ a := fun h ↦ by subst h; simp at hi
            dsimp only [φ']; rw [Function.update_of_ne hia]
        rw [ha_eq, hrest] at hih
        calc ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x a)) (μ a) ψa) +
              ((∑ i ∈ t, klDiv (ν.map (fun x ↦ x i)) (μ i)) +
               (∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i))))
            = (∑ i ∈ t, klDiv (ν.map (fun x ↦ x i)) (μ i)) +
              (ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x a)) (μ a) ψa) +
               ∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i))) := by
              ring
          _ ≤ klDiv ν (Measure.pi μ) := hih
      have : Nonempty (BoundedMeas (X a)) :=
        ⟨⟨fun _ ↦ 0, ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩⟩⟩⟩
      have htot := iSup_le hsup
      rw [← ENNReal.iSup_add] at htot
      have hkl_a : (⨆ ψa : BoundedMeas (X a),
          ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x a)) (μ a) ψa)) =
          klDiv (ν.map (fun x ↦ x a)) (μ a) :=
        (by unfold dvTerm; exact (donsker_varadhan_kl_eq (ν.map (fun x ↦ x a)) (μ a)).symm)
      calc (∑ i ∈ insert a t, klDiv (ν.map (fun x ↦ x i)) (μ i)) +
            ∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i))
          = klDiv (ν.map (fun x ↦ x a)) (μ a) +
            ((∑ i ∈ t, klDiv (ν.map (fun x ↦ x i)) (μ i)) +
             ∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i))) := by
            rw [Finset.sum_insert hat]; ring
        _ = (⨆ ψa : BoundedMeas (X a),
              ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x a)) (μ a) ψa)) +
            ((∑ i ∈ t, klDiv (ν.map (fun x ↦ x i)) (μ i)) +
             ∑ i ∈ (insert a t)ᶜ, ENNReal.ofReal (dvTerm (ν.map (fun x ↦ x i)) (μ i) (φ i))) := by
            rw [← hkl_a]
        _ ≤ klDiv ν (Measure.pi μ) := htot
  have hfin := hstep Finset.univ
    (fun _ ↦ ⟨fun _ ↦ 0, ⟨measurable_const, ⟨0, fun _ ↦ by simp⟩⟩⟩)
  simpa using hfin

end OptimizationDynamics.Probability.DonskerVaradhanAndMarton
