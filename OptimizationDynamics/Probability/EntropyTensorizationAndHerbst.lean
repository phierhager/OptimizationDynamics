/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.DonskerVaradhanAndMarton
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Moments.SubGaussian
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Kernel.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-! # Data Processing, Efron–Stein, Entropy Tensorization, McDiarmid & Herbst

Builds directly on `DonskerVaradhanAndMarton.lean` (`b804642`) and Mathlib's
`InformationTheory.klDiv` / `ProbabilityTheory.Kernel` at maximal measure-theoretic generality
([kallenberg2021], Chapter 27):

1. **Universal Data-Processing Inequalities (arbitrary `[MeasurableSpace Ω]`, `Ω'`):**
   - `klDiv_data_processing_map`: `klDiv (ν.map T) (μ.map T) ≤ klDiv ν μ`.
   - `klDiv_data_processing_kernel`: `klDiv (ν.bind κ) (μ.bind κ) ≤ klDiv ν μ` for any Markov
     kernel `κ : Kernel Ω Ω'` (direct DV + pointwise Jensen proof; handles `∞` automatically!).
   - `fDiv`, `fDiv_nonneg`, `fDiv_data_processing_map`: general Csiszár `f`-divergence DPI for
     any convex `f : ℝ → ℝ` on `[0, ∞)` with `f 1 = 0`.
2. **Exact Efron–Stein & Entropy Subadditivity on `Measure.pi (fun i : Fin n ↦ μ i)`:**
   - `variance_prod_le` & `efron_stein_pi`: dimension-free variance tensorization on arbitrary
     spaces `X : Fin n → Type*` and probability measures `μ i` (zero `Fintype` assumption!).
   - `muEnt`, `muEnt_prod_le`, `entropy_subadditive_pi`, `lsi_tensorize_pi`: exact Han/Gross
     entropy tensorization for bounded strictly positive measurable functions via elementary
     convexity + Fubini (dimension-free LSI constant `2 c`!).
3. **Unconditional McDiarmid's Bounded-Differences Inequality on `Measure.pi`:**
   - `mcdiarmid_mgf_le`, `mcdiarmid_tail_le`, `mcdiarmid_two_sided_tail_le`, and
     `mcdiarmid_transport_entropy`.
4. **Unconditional Herbst's Argument (`Log-Sobolev ⇒ Sub-Gaussian MGF, Tail & T₁`):**
   - `herbst_mgf_le`, `herbst_subgaussian_tail`, and `herbst_transport_entropy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open OptimizationDynamics.Probability.DonskerVaradhanAndMarton
open scoped ENNReal NNReal BigOperators

namespace OptimizationDynamics.Probability.EntropyTensorizationAndHerbst

/-! ### Private reusable helpers -/

private lemma nonempty_of_isProb {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h; rw [not_nonempty_iff] at h
  have := IsProbabilityMeasure.measure_univ (μ := μ)
  simp [Set.univ_eq_empty_iff.mpr h] at this

private lemma bounded_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) : Integrable g μ :=
  (integrable_const C).mono' hg.aestronglyMeasurable
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hC x)

private lemma bounded_exp_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {g : Ω → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ x, |g x| ≤ C) :
    Integrable (fun x ↦ Real.exp (g x)) μ :=
  (integrable_const (Real.exp C)).mono'
    (Real.continuous_exp.measurable.comp hg).aestronglyMeasurable
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC x)))

private lemma integral_exp_pos_of_int {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hi : Integrable (fun x ↦ Real.exp (g x)) μ) :
    0 < ∫ x, Real.exp (g x) ∂μ := by
  refine (integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hi).mpr ?_
  have : Function.support (fun x ↦ Real.exp (g x)) = Set.univ := by
    ext x; simp [(Real.exp_pos _).ne']
  rw [this]; simp

private lemma mul_log_abs_le {x m M : ℝ} (hm : 0 < m) (hlo : m ≤ x) (hhi : x ≤ M) :
    |x * Real.log x| ≤ M * max |Real.log m| |Real.log M| := by
  have hx : 0 < x := lt_of_lt_of_le hm hlo
  have hM : 0 < M := lt_of_lt_of_le hx hhi
  rw [abs_mul, abs_of_pos hx]
  refine mul_le_mul hhi ?_ (abs_nonneg _) hM.le
  rw [abs_le]
  exact ⟨by linarith [Real.log_le_log hm hlo, neg_abs_le (Real.log m),
      le_max_left |Real.log m| |Real.log M|],
    by linarith [Real.log_le_log hx hhi, le_abs_self (Real.log M),
      le_max_right |Real.log m| |Real.log M|]⟩

private lemma bounded_mul_log_int {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : AEMeasurable g μ)
    {m M : ℝ} (hm : 0 < m) (hbd : ∀ x, m ≤ g x ∧ g x ≤ M) :
    Integrable (fun x ↦ g x * Real.log (g x)) μ :=
  (integrable_const (M * max |Real.log m| |Real.log M|)).mono'
    (hg.aestronglyMeasurable.mul (Real.measurable_log.comp_aemeasurable hg).aestronglyMeasurable)
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs]; exact mul_log_abs_le hm (hbd x).1 (hbd x).2)

private lemma avg_mem_Icc {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ}
    (hg : Integrable g μ) {m M : ℝ} (hbd : ∀ x, m ≤ g x ∧ g x ≤ M) :
    m ≤ ∫ x, g x ∂μ ∧ ∫ x, g x ∂μ ≤ M :=
  ⟨by calc m = ∫ _x, m ∂μ := by simp
        _ ≤ ∫ x, g x ∂μ := integral_mono (integrable_const _) hg fun x ↦ (hbd x).1,
   by calc ∫ x, g x ∂μ ≤ ∫ _x, M ∂μ := integral_mono hg (integrable_const _) fun x ↦ (hbd x).2
        _ = M := by simp⟩

private lemma exp_markov_real_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {g : Ω → ℝ} (hg : Measurable g)
    {lam t : ℝ} (hlam : 0 ≤ lam) (hi : Integrable (fun x ↦ Real.exp (lam * g x)) μ) :
    μ.real {x | t ≤ g x} ≤ Real.exp (-lam * t) * ∫ x, Real.exp (lam * g x) ∂μ := by
  let A : Set Ω := {x | t ≤ g x}
  have hAm : MeasurableSet A := measurableSet_le measurable_const hg
  have hmark : Real.exp (lam * t) * μ.real A ≤ ∫ x, Real.exp (lam * g x) ∂μ := by
    have hm := integral_mono ((integrable_const _).indicator hAm) hi fun x ↦ by
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]; exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hlam)
      · rw [Set.indicator_of_notMem hx]; exact (Real.exp_pos _).le
    rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm] at hm; exact hm
  have hmul := mul_le_mul_of_nonneg_left hmark (Real.exp_pos (-lam * t)).le
  rw [← mul_assoc, ← Real.exp_add, show -lam * t + lam * t = 0 by ring, Real.exp_zero,
    one_mul] at hmul
  exact hmul

/-! ### 1. Universal Data-Processing Inequalities (KL & Csiszár `f`-divergences) -/

/-- **KL data-processing inequality under measurable maps** on arbitrary measurable spaces,
deduced directly from `donsker_varadhan_kl_eq`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (KL data-processing inequality under measurable maps)" (relation := adapted)]
theorem klDiv_data_processing_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν μ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {T : Ω → Ω'} (hT : Measurable T) :
    klDiv (ν.map T) (μ.map T) ≤ klDiv ν μ := by
  have : IsProbabilityMeasure (ν.map T) := ⟨by rw [Measure.map_apply hT .univ]; simp⟩
  have : IsProbabilityMeasure (μ.map T) := ⟨by rw [Measure.map_apply hT .univ]; simp⟩
  rw [donsker_varadhan_kl_eq (ν.map T) (μ.map T)]
  refine iSup_le fun φ ↦ ?_
  have hnu : ∫ y, φ.1 y ∂(ν.map T) = ∫ x, φ.1 (T x) ∂ν :=
    integral_map hT.aemeasurable φ.2.1.aestronglyMeasurable
  have hmu : ∫ y, Real.exp (φ.1 y) ∂(μ.map T) = ∫ x, Real.exp (φ.1 (T x)) ∂μ :=
    integral_map hT.aemeasurable (Real.continuous_exp.measurable.comp φ.2.1).aestronglyMeasurable
  rw [hnu, hmu]
  obtain ⟨hφm, C, hC⟩ := φ.2
  exact donsker_varadhan_ineq (bounded_int ν (hφm.comp hT) fun x ↦ hC (T x))
    (bounded_exp_int μ (hφm.comp hT) fun x ↦ hC (T x))

/-- Bochner integral under `μ.bind κ` for a bounded measurable function and a Markov kernel `κ`. -/
private lemma integral_bind_of_bounded {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : Measure Ω) [IsProbabilityMeasure μ] (κ : Kernel Ω Ω') [IsMarkovKernel κ]
    {g : Ω' → ℝ} (hg : Measurable g) {C : ℝ} (hC : ∀ y, |g y| ≤ C) :
    ∫ y, g y ∂(μ.bind κ) = ∫ x, (∫ y, g y ∂(κ x)) ∂μ := by
  have : IsProbabilityMeasure (μ.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]; simp⟩
  have hshift : ∀ y, 0 ≤ g y + C := fun y ↦ by linarith [neg_abs_le (g y), hC y]
  have hlin : ∫⁻ y, ENNReal.ofReal (g y + C) ∂(μ.bind κ) =
      ∫⁻ x, ∫⁻ y, ENNReal.ofReal (g y + C) ∂(κ x) ∂μ :=
    Measure.lintegral_bind κ.measurable.aemeasurable
      (hg.add measurable_const).ennreal_ofReal.aemeasurable
  have hbd2 : ∀ y, |g y + C| ≤ 2 * C := fun y ↦ by
    rw [abs_of_nonneg (hshift y)]; linarith [le_abs_self (g y), hC y]
  have hi_b := bounded_int (μ.bind κ) (hg.add measurable_const) hbd2
  have hi_k : ∀ x, Integrable (fun y ↦ g y + C) (κ x) := fun x ↦
    bounded_int (κ x) (hg.add measurable_const) hbd2
  have hi_gb := bounded_int (μ.bind κ) hg hC
  have hi_gk : ∀ x, Integrable g (κ x) := fun x ↦ bounded_int (κ x) hg hC
  have hsm_k : Measurable (fun x ↦ ∫ y, g y + C ∂(κ x)) := by
    have hsm := Measurable.lintegral_kernel (κ := κ)
      (f := fun y ↦ ENNReal.ofReal (g y + C)) (hg.add measurable_const).ennreal_ofReal
    have heq : (fun x ↦ ∫ y, g y + C ∂(κ x)) =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (g y + C) ∂(κ x)).toReal := funext fun x ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (hi_k x) (ae_of_all _ hshift),
        ENNReal.toReal_ofReal (integral_nonneg hshift)]
    exact heq ▸ ENNReal.measurable_toReal.comp hsm
  have hi_outer : Integrable (fun x ↦ ∫ y, g y + C ∂(κ x)) μ :=
    bounded_int μ hsm_k fun x ↦ by
      rw [abs_of_nonneg (integral_nonneg hshift)]
      exact (avg_mem_Icc (κ x) (hi_k x) (m := 0) (M := 2 * C) fun y ↦ ⟨hshift y, by
        linarith [le_abs_self (g y), hC y]⟩).2
  have h3 : ENNReal.ofReal (∫ y, g y + C ∂(μ.bind κ)) =
      ENNReal.ofReal (∫ x, (∫ y, g y + C ∂(κ x)) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal (f := fun y ↦ g y + C) hi_b (ae_of_all _ hshift),
      hlin,
      ofReal_integral_eq_lintegral_ofReal hi_outer (ae_of_all _ fun _ ↦ integral_nonneg hshift)]
    exact lintegral_congr fun x ↦
      (ofReal_integral_eq_lintegral_ofReal (hi_k x) (ae_of_all _ hshift)).symm
  have heq_shift := congrArg ENNReal.toReal h3
  rw [ENNReal.toReal_ofReal (integral_nonneg hshift),
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ integral_nonneg hshift)] at heq_shift
  have hinner : (fun x ↦ ∫ y, g y + C ∂(κ x)) = fun x ↦ (∫ y, g y ∂(κ x)) + C :=
    funext fun x ↦ by rw [integral_add (hi_gk x) (integrable_const C), integral_const]; simp
  rw [integral_add hi_gb (integrable_const C), integral_const, hinner] at heq_shift
  have hi_gko : Integrable (fun x ↦ ∫ y, g y ∂(κ x)) μ :=
    (hi_outer.sub (integrable_const C)).congr (ae_of_all _ fun x ↦ by
      dsimp only [Pi.sub_apply]; rw [congrFun hinner x]; ring)
  rw [integral_add (f := fun x ↦ ∫ y, g y ∂(κ x)) (g := fun _ ↦ C)
      hi_gko (integrable_const C), integral_const] at heq_shift
  simp only [probReal_univ, smul_eq_mul, one_mul] at heq_shift
  linarith

/-- **KL data-processing inequality under ANY Markov kernel `κ : Kernel Ω Ω'`**
(proved directly from `donsker_varadhan_kl_eq` + pointwise Jensen; handles `∞` automatically!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (KL data-processing inequality under Markov kernels)" (relation := adapted)]
theorem klDiv_data_processing_kernel {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (ν μ : Measure Ω) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (κ : Kernel Ω Ω') [IsMarkovKernel κ] :
    klDiv (ν.bind κ) (μ.bind κ) ≤ klDiv ν μ := by
  have : IsProbabilityMeasure (ν.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]; simp⟩
  have : IsProbabilityMeasure (μ.bind κ) :=
    ⟨by rw [Measure.bind_apply MeasurableSet.univ κ.measurable.aemeasurable]; simp⟩
  rw [donsker_varadhan_kl_eq (ν.bind κ) (μ.bind κ)]
  refine iSup_le fun φ ↦ ?_
  obtain ⟨hφm, C, hC⟩ := φ.2
  let ψ : Ω → ℝ := fun x ↦ ∫ y, φ.1 y ∂(κ x)
  have hψ_bd : ∀ x, |ψ x| ≤ C := fun x ↦
    abs_integral_le_integral_abs.trans
      (avg_mem_Icc (κ x) (bounded_int (κ x) hφm hC).abs fun y ↦ ⟨abs_nonneg _, hC y⟩).2
  have hψ_meas : Measurable ψ := by
    have hshift : ∀ y, 0 ≤ φ.1 y + C := fun y ↦ by linarith [neg_abs_le (φ.1 y), hC y]
    have hsm := Measurable.lintegral_kernel (κ := κ)
      (f := fun y ↦ ENNReal.ofReal (φ.1 y + C)) (hφm.add measurable_const).ennreal_ofReal
    have heq : ψ = fun x ↦ (∫⁻ y, ENNReal.ofReal (φ.1 y + C) ∂(κ x)).toReal - C :=
      funext fun x ↦ by
        have hi := bounded_int (κ x) (g := fun y ↦ φ.1 y + C) (hφm.add measurable_const)
          (C := 2 * C) fun y ↦ by
          rw [abs_of_nonneg (hshift y)]; linarith [le_abs_self (φ.1 y), hC y]
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hshift),
          ENNReal.toReal_ofReal (integral_nonneg hshift),
          integral_add (bounded_int (κ x) hφm hC) (integrable_const C), integral_const]
        simp [ψ]
    exact heq ▸ (ENNReal.measurable_toReal.comp hsm).sub measurable_const
  have hnu : ∫ y, φ.1 y ∂(ν.bind κ) = ∫ x, ψ x ∂ν := integral_bind_of_bounded ν κ hφm hC
  have hexp_bd : ∀ y, |Real.exp (φ.1 y)| ≤ Real.exp C := fun y ↦ by
    rw [abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hC y))
  have hmu_eq : ∫ y, Real.exp (φ.1 y) ∂(μ.bind κ) = ∫ x, (∫ y, Real.exp (φ.1 y) ∂(κ x)) ∂μ :=
    integral_bind_of_bounded μ κ (Real.continuous_exp.measurable.comp hφm) hexp_bd
  have hjensen : ∀ x : Ω, Real.exp (ψ x) ≤ ∫ y, Real.exp (φ.1 y) ∂(κ x) := fun x ↦ by
    have hix := bounded_int (κ x) hφm hC
    have hiex := bounded_exp_int (κ x) hφm hC
    have hpt : ∀ y, Real.exp (ψ x) * (1 + (φ.1 y - ψ x)) ≤ Real.exp (φ.1 y) := fun y ↦ by
      calc Real.exp (ψ x) * (1 + (φ.1 y - ψ x))
          ≤ Real.exp (ψ x) * Real.exp (φ.1 y - ψ x) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (φ.1 y - ψ x)])
              (Real.exp_pos _).le
        _ = Real.exp (φ.1 y) := by rw [← Real.exp_add]; congr 1; ring
    have hm := integral_mono
      (((integrable_const 1).add (hix.sub (integrable_const _))).const_mul _) hiex hpt
    have hsub_i : Integrable (fun y ↦ φ.1 y - ψ x) (κ x) := hix.sub (integrable_const _)
    dsimp only [Pi.add_apply, Pi.sub_apply] at hm
    rw [integral_const_mul,
      integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun y ↦ φ.1 y - ψ x)
        (integrable_const 1) hsub_i,
      integral_const, integral_sub (f := φ.1) (g := fun _ ↦ ψ x) hix (integrable_const _),
      integral_const] at hm
    simp only [probReal_univ, smul_eq_mul, one_mul,
      show ∫ y, φ.1 y ∂(κ x) = ψ x from rfl, sub_self, add_zero, mul_one] at hm
    exact hm
  have hψ_iν := bounded_int ν hψ_meas hψ_bd
  have hψ_eiμ := bounded_exp_int μ hψ_meas hψ_bd
  have hexp_int_μ : Integrable (fun x ↦ ∫ y, Real.exp (φ.1 y) ∂(κ x)) μ := by
    have hsm := Measurable.lintegral_kernel (κ := κ)
      (f := fun y ↦ ENNReal.ofReal (Real.exp (φ.1 y)))
      (Real.continuous_exp.measurable.comp hφm).ennreal_ofReal
    have heq : (fun x ↦ ∫ y, Real.exp (φ.1 y) ∂(κ x)) =
        fun x ↦ (∫⁻ y, ENNReal.ofReal (Real.exp (φ.1 y)) ∂(κ x)).toReal := funext fun x ↦ by
      rw [← ofReal_integral_eq_lintegral_ofReal (bounded_exp_int (κ x) hφm hC)
            (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
    exact bounded_int μ (heq ▸ ENNReal.measurable_toReal.comp hsm) fun x ↦ by
      rw [abs_of_nonneg (integral_nonneg fun _ ↦ (Real.exp_pos _).le)]
      exact (avg_mem_Icc (κ x) (bounded_exp_int (κ x) hφm hC)
        fun y ↦ ⟨(Real.exp_pos _).le,
          Real.exp_le_exp.mpr ((le_abs_self _).trans (hC y))⟩).2
  have hlog_le : Real.log (∫ x, Real.exp (ψ x) ∂μ) ≤
      Real.log (∫ y, Real.exp (φ.1 y) ∂(μ.bind κ)) := by
    rw [hmu_eq]
    exact Real.log_le_log (integral_exp_pos_of_int μ hψ_eiμ)
      (integral_mono hψ_eiμ hexp_int_μ hjensen)
  calc ENNReal.ofReal (∫ y, φ.1 y ∂(ν.bind κ) - Real.log (∫ y, Real.exp (φ.1 y) ∂(μ.bind κ)))
      ≤ ENNReal.ofReal (∫ x, ψ x ∂ν - Real.log (∫ x, Real.exp (ψ x) ∂μ)) := by
        rw [hnu]; exact ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ klDiv ν μ := donsker_varadhan_ineq hψ_iν hψ_eiμ

/-- General Csiszár `f`-divergence `∫ x, f ((ν.rnDeriv μ x).toReal) ∂μ` (for `ν ≪ μ`). -/
def fDiv {Ω : Type*} [MeasurableSpace Ω] (f : ℝ → ℝ) (ν μ : Measure Ω) : ℝ :=
  ∫ x, f (ν.rnDeriv μ x).toReal ∂μ

/-- **Nonnegativity of Csiszár `f`-divergence** via Jensen's inequality (`f 1 = 0`).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Nonnegativity of Csiszár f-divergences)" (relation := adapted)]
theorem fDiv_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {f : ℝ → ℝ} (hf_cvx : ConvexOn ℝ (Set.Ici 0) f)
    (hf_cont : ContinuousOn f (Set.Ici 0)) (hf1 : f 1 = 0)
    {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h_ac : ν ≪ μ) (h_int : Integrable (fun x ↦ f (ν.rnDeriv μ x).toReal) μ) :
    0 ≤ fDiv f ν μ := by
  unfold fDiv
  have hj := hf_cvx.map_integral_le hf_cont isClosed_Ici
    (ae_of_all _ fun _ ↦ ENNReal.toReal_nonneg) Measure.integrable_toReal_rnDeriv h_int
  have h1 : ∫ x, (ν.rnDeriv μ x).toReal ∂μ = 1 := by
    rw [Measure.integral_toReal_rnDeriv h_ac]; simp
  rwa [h1, hf1] at hj

/-- **Csiszár `f`-divergence data-processing inequality** under any measurable map `T : Ω → Ω'`
(reusing Mathlib's `ConvexOn.comp_rnDeriv_map_le` + `ConvexOn.integrable_comp_rnDeriv_map`!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Data-processing inequality for Csiszár f-divergences)" (relation := adapted)]
theorem fDiv_data_processing_map {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {f : ℝ → ℝ} (hf_meas : StronglyMeasurable f)
    (hf_cvx : ConvexOn ℝ (Set.Ici 0) f) (hf_cont0 : ContinuousWithinAt f (Set.Ici 0) 0)
    {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (h_ac : ν ≪ μ) (h_int : Integrable (fun x ↦ f (ν.rnDeriv μ x).toReal) μ)
    {T : Ω → Ω'} (hT : Measurable T) :
    fDiv f (ν.map T) (μ.map T) ≤ fDiv f ν μ := by
  unfold fDiv
  have hmap_int := ConvexOn.integrable_comp_rnDeriv_map h_ac hT hf_meas hf_cvx hf_cont0 h_int
  have hle := ConvexOn.comp_rnDeriv_map_le h_ac hT hf_meas hf_cvx hf_cont0 h_int
  have hrm_map : AEMeasurable (fun y ↦ f ((ν.map T).rnDeriv (μ.map T) y).toReal) (μ.map T) :=
    (hf_meas.measurable.comp
      (ENNReal.measurable_toReal.comp (Measure.measurable_rnDeriv _ _))).aemeasurable
  rw [integral_map hT.aemeasurable hrm_map.aestronglyMeasurable]
  have hcomp_int : Integrable (fun x ↦ f ((ν.map T).rnDeriv (μ.map T) (T x)).toReal) μ :=
    (integrable_map_measure hrm_map.aestronglyMeasurable hT.aemeasurable).mp hmap_int
  have hm := integral_mono_ae hcomp_int integrable_condExp hle
  rwa [integral_condExp hT.comap_le] at hm

/-! ### 2. Efron–Stein Variance Inequality on `Measure.pi` -/

/-- **Two-factor variance subadditivity** on any product of probability spaces `α × β`. -/
private lemma sq_integral_le_integral_sq {γ : Type*} [MeasurableSpace γ]
    (ρ : Measure γ) [IsProbabilityMeasure ρ] {φ : γ → ℝ}
    (h1 : Integrable φ ρ) (h2 : Integrable (fun z ↦ (φ z) ^ 2) ρ) :
    (∫ z, φ z ∂ρ) ^ 2 ≤ ∫ z, (φ z) ^ 2 ∂ρ := by
  set c : ℝ := ∫ z, φ z ∂ρ
  have hm := integral_mono ((h1.const_mul (2 * c)).sub (integrable_const (c ^ 2))) h2
    (fun z ↦ by dsimp only [Pi.sub_apply]; nlinarith [sq_nonneg (φ z - c)])
  dsimp only [Pi.sub_apply] at hm
  rw [integral_sub (f := fun z ↦ 2 * c * φ z) (g := fun _ ↦ c ^ 2)
      (h1.const_mul _) (integrable_const _), integral_const_mul, integral_const] at hm
  simp only [probReal_univ, smul_eq_mul, one_mul] at hm
  linarith

theorem variance_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : α × β → ℝ} (hf : MemLp f 2 (μ₁.prod μ₂)) :
    variance f (μ₁.prod μ₂) ≤
      ∫ a, variance (fun b ↦ f (a, b)) μ₂ ∂μ₁ +
      ∫ b, variance (fun a ↦ f (a, b)) μ₁ ∂μ₂ := by
  have hf_int : Integrable f (μ₁.prod μ₂) := hf.integrable one_le_two
  have hf2_int : Integrable (fun p ↦ (f p) ^ 2) (μ₁.prod μ₂) := hf.integrable_sq
  let g : α → ℝ := fun a ↦ ∫ b, f (a, b) ∂μ₂
  let h : β → ℝ := fun b ↦ ∫ a, f (a, b) ∂μ₁
  let m : ℝ := ∫ p, f p ∂(μ₁.prod μ₂)
  have hm_g : ∫ a, g a ∂μ₁ = m := (integral_prod f hf_int).symm
  have hm_h : ∫ b, h b ∂μ₂ = m := (integral_prod_symm f hf_int).symm
  have hg_int : Integrable g μ₁ := hf_int.integral_prod_left
  have hh_int : Integrable h μ₂ := hf_int.integral_prod_right
  have hg_mem : MemLp g 2 μ₁ :=
    (memLp_two_iff_integrable_sq hg_int.aestronglyMeasurable).mpr
      (hf2_int.integral_prod_left.mono' (hg_int.aestronglyMeasurable.pow 2)
        (by filter_upwards [hf_int.prod_right_ae, hf2_int.prod_right_ae] with a h1 h2
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_integral_le_integral_sq μ₂ h1 h2))
  have hh_mem : MemLp h 2 μ₂ :=
    (memLp_two_iff_integrable_sq hh_int.aestronglyMeasurable).mpr
      (hf2_int.integral_prod_right.mono' (hh_int.aestronglyMeasurable.pow 2)
        (by filter_upwards [hf_int.prod_left_ae, hf2_int.prod_left_ae] with b h1 h2
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            exact sq_integral_le_integral_sq μ₁ h1 h2))
  have h_tot_var : variance f (μ₁.prod μ₂) =
      ∫ a, variance (fun b ↦ f (a, b)) μ₂ ∂μ₁ + variance g μ₁ := by
    have hvar_b : ∀ᵐ a ∂μ₁,
        variance (fun b ↦ f (a, b)) μ₂ = ∫ b, (f (a, b)) ^ 2 ∂μ₂ - (g a) ^ 2 := by
      filter_upwards [hf_int.prod_right_ae, hf2_int.prod_right_ae] with a h1 h2
      exact variance_eq_sub ((memLp_two_iff_integrable_sq h1.aestronglyMeasurable).mpr h2)
    have hsub_v := integral_sub (f := fun a ↦ ∫ b, (f (a, b)) ^ 2 ∂μ₂)
      (g := fun a ↦ (g a) ^ 2) hf2_int.integral_prod_left hg_mem.integrable_sq
    rw [integral_congr_ae hvar_b, hsub_v,
      variance_eq_sub hf, variance_eq_sub hg_mem, hm_g]
    change (∫ p, (f p) ^ 2 ∂(μ₁.prod μ₂)) - m ^ 2 = _
    rw [integral_prod _ hf2_int]; simp only [Pi.pow_apply]; ring
  have hprod_d2 : Integrable (fun p : α × β ↦ (f p - h p.2) ^ 2) (μ₁.prod μ₂) :=
    ((hf2_int.add (hh_mem.integrable_sq.comp_snd μ₁)).const_mul 2).mono'
      ((hf_int.aestronglyMeasurable.sub (hh_int.aestronglyMeasurable.comp_snd)).pow 2)
      (ae_of_all _ fun p ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (f p + h p.2)])
  have hdiff_sq : ∀ᵐ a ∂μ₁, (g a - m) ^ 2 ≤ ∫ b, (f (a, b) - h b) ^ 2 ∂μ₂ := by
    filter_upwards [hf_int.prod_right_ae, hprod_d2.prod_right_ae] with a h1 hd2
    have hm_sub : ∫ b, (f (a, b) - h b) ∂μ₂ = g a - m := by
      rw [integral_sub h1 hh_int, hm_h]
    exact hm_sub ▸ sq_integral_le_integral_sq μ₂ (h1.sub hh_int) hd2
  have hvar_g_le : variance g μ₁ ≤ ∫ b, variance (fun a ↦ f (a, b)) μ₁ ∂μ₂ := by
    calc variance g μ₁
        = ∫ a, (g a - m) ^ 2 ∂μ₁ := by rw [variance_eq_integral hg_int.aemeasurable, hm_g]
      _ ≤ ∫ a, (∫ b, (f (a, b) - h b) ^ 2 ∂μ₂) ∂μ₁ :=
          integral_mono_ae ((hg_mem.sub (memLp_const m)).integrable_sq)
            hprod_d2.integral_prod_left hdiff_sq
      _ = ∫ b, (∫ a, (f (a, b) - h b) ^ 2 ∂μ₁) ∂μ₂ := integral_integral_swap hprod_d2
      _ = ∫ b, variance (fun a ↦ f (a, b)) μ₁ ∂μ₂ := by
          refine integral_congr_ae ?_
          filter_upwards [hf_int.prod_left_ae] with b hb1
          exact (variance_eq_integral hb1.aemeasurable).symm
  linarith

private lemma piFinSuccAbove_symm_update_zero {k : ℕ} {X : Fin (k + 1) → Type*}
    [∀ i, MeasurableSpace (X i)]
    (p : X 0 × (∀ i : Fin k, X i.succ)) (y : X 0) :
    Function.update ((MeasurableEquiv.piFinSuccAbove X 0).symm p) 0 y =
      (MeasurableEquiv.piFinSuccAbove X 0).symm (y, p.2) := by
  apply (MeasurableEquiv.piFinSuccAbove X 0).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · change Function.update ((MeasurableEquiv.piFinSuccAbove X 0).symm p) 0 y 0 = y; simp
  · funext r
    have h1 := congrFun (congrArg Prod.snd
      ((MeasurableEquiv.piFinSuccAbove X 0).apply_symm_apply p)) r
    change Function.update ((MeasurableEquiv.piFinSuccAbove X 0).symm p) 0 y r.succ = p.2 r
    rw [Function.update_of_ne (Fin.succ_ne_zero r)]; exact h1

private lemma piFinSuccAbove_symm_update_succ {k : ℕ} {X : Fin (k + 1) → Type*}
    [∀ i, MeasurableSpace (X i)]
    (p : X 0 × (∀ i : Fin k, X i.succ)) (i : Fin k) (y : X i.succ) :
    Function.update ((MeasurableEquiv.piFinSuccAbove X 0).symm p) i.succ y =
      (MeasurableEquiv.piFinSuccAbove X 0).symm (p.1, Function.update p.2 i y) := by
  apply (MeasurableEquiv.piFinSuccAbove X 0).injective
  rw [MeasurableEquiv.apply_symm_apply]
  apply Prod.ext
  · have h0 := congrArg Prod.fst ((MeasurableEquiv.piFinSuccAbove X 0).apply_symm_apply p)
    change Function.update ((MeasurableEquiv.piFinSuccAbove X 0).symm p) i.succ y 0 = p.1
    rw [Function.update_of_ne (Fin.succ_ne_zero i).symm]; exact h0
  · funext r
    have hr_eq := congrFun (congrArg Prod.snd
      ((MeasurableEquiv.piFinSuccAbove X 0).apply_symm_apply p)) r
    change Function.update ((MeasurableEquiv.piFinSuccAbove X 0).symm p) i.succ y r.succ =
      Function.update p.2 i y r
    by_cases hr : r = i
    · subst hr; simp
    · rw [Function.update_of_ne (Fin.succ_inj.ne.mpr hr), Function.update_of_ne hr]; exact hr_eq

private lemma measurePreserving_update_prod {k : ℕ} {X : Fin k → Type*}
    [∀ i, MeasurableSpace (X i)] (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : Fin k) :
    MeasurePreserving (fun q : (∀ j : Fin k, X j) × X i ↦ Function.update q.1 i q.2)
      ((Measure.pi μ).prod (μ i)) (Measure.pi μ) := by
  have hmeas_u : Measurable (fun q : (∀ j : Fin k, X j) × X i ↦ Function.update q.1 i q.2) :=
    measurable_pi_iff.mpr fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa using measurable_snd
      · have hfn : (fun q : (∀ j : Fin k, X j) × X i ↦ Function.update q.1 i q.2 j) =
            fun q ↦ q.1 j := funext fun q ↦ Function.update_of_ne hj _ _
        rw [hfn]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hmeas_u, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hmeas_u (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (∀ j : Fin k, X j) × X i ↦ Function.update q.1 i q.2) ⁻¹' Set.univ.pi s =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ s i := by
    ext ⟨t, y⟩; simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h; refine ⟨fun j ↦ ?_, by simpa using h i⟩
      by_cases hj : j = i
      · subst hj; simp
      · simpa [hj] using h j
    · intro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase Finset.univ (fun j ↦ μ j (s j)) (Finset.mem_univ i)]
  simp only [Function.update_self, measure_univ, one_mul]
  rw [mul_comm]; congr 1
  exact Finset.prod_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

private lemma integrable_coord_variance {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ} (hf : MemLp f 2 (Measure.pi μ)) (i : Fin n) :
    Integrable (fun x ↦ variance (fun y ↦ f (Function.update x i y)) (μ i)) (Measure.pi μ) := by
  have hmp := measurePreserving_update_prod μ i
  have hf2_c : Integrable (fun q : (∀ j, X j) × X i ↦ (f (Function.update q.1 i q.2)) ^ 2)
      ((Measure.pi μ).prod (μ i)) :=
    hmp.integrable_comp_of_integrable hf.integrable_sq
  have hf1_c : Integrable (fun q : (∀ j, X j) × X i ↦ f (Function.update q.1 i q.2))
      ((Measure.pi μ).prod (μ i)) :=
    hmp.integrable_comp_of_integrable (hf.integrable one_le_two)
  have heq : (fun x ↦ variance (fun y ↦ f (Function.update x i y)) (μ i)) =ᵐ[Measure.pi μ]
      fun x ↦ ∫ y, (f (Function.update x i y)) ^ 2 ∂(μ i) -
        (∫ y, f (Function.update x i y) ∂(μ i)) ^ 2 := by
    filter_upwards [hf2_c.prod_right_ae, hf1_c.prod_right_ae] with x hx2 hx1
    exact variance_eq_sub ((memLp_two_iff_integrable_sq hx1.aestronglyMeasurable).mpr hx2)
  refine hf2_c.integral_prod_left.mono'
    ((hf2_c.integral_prod_left.aestronglyMeasurable.sub
      (hf1_c.integral_prod_left.aestronglyMeasurable.pow 2)).congr heq.symm) ?_
  filter_upwards [heq] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _), hx]
  linarith [sq_nonneg (∫ y, f (Function.update x i y) ∂(μ i))]

/-- **Unconditional Efron–Stein variance inequality** on `Measure.pi (fun i : Fin n ↦ μ i)`
for ANY measurable spaces `X i`, ANY probability measures `μ i`, and ANY `f ∈ L²(Measure.pi μ)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Efron–Stein variance inequality on product spaces)" (relation := adapted)]
theorem efron_stein_pi : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ}, MemLp f 2 (Measure.pi μ) →
    variance f (Measure.pi μ) ≤
      ∑ i : Fin n, ∫ x, variance (fun y ↦ f (Function.update x i y)) (μ i) ∂(Measure.pi μ)
  | 0, X, _, μ, _, f, _ => by
    let x₀ : ∀ i : Fin 0, X i := fun i ↦ i.elim0
    have heq : f = fun _ ↦ f x₀ := funext fun x ↦ congrArg f (funext fun i ↦ i.elim0)
    have hvar : variance f (Measure.pi μ) = 0 := by
      rw [heq, variance_eq_integral aemeasurable_const]; simp
    simp [hvar]
  | k + 1, X, _, μ, _, f, hf => by
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have hmp_inv := (measurePreserving_piFinSuccAbove μ 0).symm e
    let F : X 0 × (∀ i : Fin k, X i.succ) → ℝ := f ∘ e.symm
    have hF_mem : MemLp F 2 ((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) :=
      hf.comp_measurePreserving hmp_inv
    have hvar_eq : variance f (Measure.pi μ) =
        variance F ((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) := by
      rw [variance_eq_integral hf.aestronglyMeasurable.aemeasurable,
        variance_eq_integral hF_mem.aestronglyMeasurable.aemeasurable,
        show ∫ p, F p ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) =
          ∫ x, f x ∂(Measure.pi μ) from hmp_inv.integral_comp' f]
      exact (hmp_inv.integral_comp' (fun x ↦ (f x - ∫ z, f z ∂(Measure.pi μ)) ^ 2)).symm
    have hsplit := variance_prod_le (μ 0) (Measure.pi fun i : Fin k ↦ μ i.succ) hF_mem
    have htail_ae : ∀ᵐ a ∂(μ 0),
        variance (fun t ↦ F (a, t)) (Measure.pi fun i : Fin k ↦ μ i.succ) ≤
        ∑ i : Fin k, ∫ t, variance (fun y ↦ F (a, Function.update t i y)) (μ i.succ)
          ∂(Measure.pi fun i : Fin k ↦ μ i.succ) := by
      filter_upwards [hF_mem.integrable_sq.prod_right_ae,
        (hF_mem.integrable one_le_two).prod_right_ae] with a ha2 ha1
      exact efron_stein_pi (fun i : Fin k ↦ μ i.succ)
        ((memLp_two_iff_integrable_sq ha1.aestronglyMeasurable).mpr ha2)
    have hupd0 : ∀ p : X 0 × (∀ i : Fin k, X i.succ),
        variance (fun y ↦ f (Function.update (e.symm p) 0 y)) (μ 0) =
        variance (fun a ↦ F (a, p.2)) (μ 0) := fun p ↦ by
      congr 1; funext a; dsimp only [F, Function.comp_def, e]
      exact congrArg f (piFinSuccAbove_symm_update_zero p a)
    have hupd_s : ∀ (i : Fin k) (p : X 0 × (∀ j : Fin k, X j.succ)),
        variance (fun y ↦ f (Function.update (e.symm p) i.succ y)) (μ i.succ) =
        variance (fun y ↦ F (p.1, Function.update p.2 i y)) (μ i.succ) := fun i p ↦ by
      congr 1; funext y; dsimp only [F, Function.comp_def, e]
      exact congrArg f (piFinSuccAbove_symm_update_succ p i y)
    have hFi0 : Integrable (fun p : X 0 × (∀ i : Fin k, X i.succ) ↦
        variance (fun a ↦ F (a, p.2)) (μ 0))
        ((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) :=
      (hmp_inv.integrable_comp_of_integrable (integrable_coord_variance μ hf 0)).congr
        (ae_of_all _ hupd0)
    have hterm0 : ∫ t, variance (fun a ↦ F (a, t)) (μ 0)
        ∂(Measure.pi fun i : Fin k ↦ μ i.succ) =
        ∫ x, variance (fun y ↦ f (Function.update x 0 y)) (μ 0) ∂(Measure.pi μ) := by
      rw [← hmp_inv.integral_comp' (fun x ↦ variance (fun y ↦ f (Function.update x 0 y)) (μ 0))]
      change _ = ∫ p, variance (fun y ↦ f (Function.update (e.symm p) 0 y)) (μ 0)
        ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ))
      rw [show ∫ p, variance (fun y ↦ f (Function.update (e.symm p) 0 y)) (μ 0)
            ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) =
          ∫ p, variance (fun a ↦ F (a, p.2)) (μ 0)
            ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) from
        integral_congr_ae (ae_of_all _ hupd0), integral_prod_symm _ hFi0]
      simp
    have hFi_s : ∀ i : Fin k, Integrable (fun p : X 0 × (∀ j : Fin k, X j.succ) ↦
        variance (fun y ↦ F (p.1, Function.update p.2 i y)) (μ i.succ))
        ((μ 0).prod (Measure.pi fun j : Fin k ↦ μ j.succ)) := fun i ↦
      (hmp_inv.integrable_comp_of_integrable (integrable_coord_variance μ hf i.succ)).congr
        (ae_of_all _ (hupd_s i))
    have hvar_a_int : Integrable
        (fun a ↦ variance (fun t ↦ F (a, t)) (Measure.pi fun i : Fin k ↦ μ i.succ)) (μ 0) := by
      have heq : (fun a ↦ variance (fun t ↦ F (a, t)) (Measure.pi fun i : Fin k ↦ μ i.succ))
          =ᵐ[μ 0] fun a ↦ ∫ t, (F (a, t)) ^ 2 ∂(Measure.pi fun i : Fin k ↦ μ i.succ) -
            (∫ t, F (a, t) ∂(Measure.pi fun i : Fin k ↦ μ i.succ)) ^ 2 := by
        filter_upwards [hF_mem.integrable_sq.prod_right_ae,
          (hF_mem.integrable one_le_two).prod_right_ae] with a ha2 ha1
        exact variance_eq_sub ((memLp_two_iff_integrable_sq ha1.aestronglyMeasurable).mpr ha2)
      refine hF_mem.integrable_sq.integral_prod_left.mono'
        ((hF_mem.integrable_sq.integral_prod_left.aestronglyMeasurable.sub
          ((hF_mem.integrable one_le_two).integral_prod_left.aestronglyMeasurable.pow 2)).congr
          heq.symm) ?_
      filter_upwards [heq] with a ha
      rw [Real.norm_eq_abs, abs_of_nonneg (variance_nonneg _ _), ha]
      linarith [sq_nonneg (∫ t, F (a, t) ∂(Measure.pi fun i : Fin k ↦ μ i.succ))]
    have htail_int : ∫ a, variance (fun t ↦ F (a, t)) (Measure.pi fun i : Fin k ↦ μ i.succ) ∂(μ 0) ≤
        ∑ i : Fin k, ∫ x, variance (fun y ↦ f (Function.update x i.succ y)) (μ i.succ)
          ∂(Measure.pi μ) := by
      calc ∫ a, variance (fun t ↦ F (a, t)) (Measure.pi fun i : Fin k ↦ μ i.succ) ∂(μ 0)
          ≤ ∫ a, ∑ i : Fin k, ∫ t, variance (fun y ↦ F (a, Function.update t i y)) (μ i.succ)
              ∂(Measure.pi fun j : Fin k ↦ μ j.succ) ∂(μ 0) :=
            integral_mono_ae hvar_a_int
              (integrable_finsetSum Finset.univ fun i _ ↦ (hFi_s i).integral_prod_left) htail_ae
        _ = ∑ i : Fin k, ∫ a, ∫ t, variance (fun y ↦ F (a, Function.update t i y)) (μ i.succ)
              ∂(Measure.pi fun j : Fin k ↦ μ j.succ) ∂(μ 0) :=
            integral_finsetSum Finset.univ fun i _ ↦ (hFi_s i).integral_prod_left
        _ = ∑ i : Fin k, ∫ x, variance (fun y ↦ f (Function.update x i.succ y)) (μ i.succ)
              ∂(Measure.pi μ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← integral_prod _ (hFi_s i),
              ← hmp_inv.integral_comp'
                (fun x ↦ variance (fun y ↦ f (Function.update x i.succ y)) (μ i.succ))]
            exact (integral_congr_ae (ae_of_all _ (hupd_s i))).symm
    rw [hvar_eq, Fin.sum_univ_succ]; linarith

/-! ### 3. Exact Entropy Subadditivity & LSI Tensorization on `Measure.pi` -/

/-- Relative entropy functional `Ent_μ(f) = ∫ f log f dμ - (∫ f dμ) log (∫ f dμ)`. -/
def muEnt {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (f : Ω → ℝ) : ℝ :=
  ∫ x, f x * Real.log (f x) ∂μ - (∫ x, f x ∂μ) * Real.log (∫ x, f x ∂μ)

/-- **Two-factor entropy subadditivity** on ANY product of probability spaces `α × β`. -/
theorem muEnt_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : α × β → ℝ} (hf_m : Measurable f) {m M : ℝ} (hm : 0 < m)
    (hf_bd : ∀ p, m ≤ f p ∧ f p ≤ M) :
    muEnt (μ₁.prod μ₂) f ≤
      ∫ a, muEnt μ₂ (fun b ↦ f (a, b)) ∂μ₁ +
      ∫ b, muEnt μ₁ (fun a ↦ f (a, b)) ∂μ₂ := by
  have ⟨p₀⟩ := nonempty_of_isProb (μ₁.prod μ₂)
  have hM_pos : 0 < M := lt_of_lt_of_le hm ((hf_bd p₀).1.trans (hf_bd p₀).2)
  have hf_int : Integrable f (μ₁.prod μ₂) :=
    bounded_int _ hf_m fun p ↦ by rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd p).1)]; exact (hf_bd p).2
  have hfl_int : Integrable (fun p ↦ f p * Real.log (f p)) (μ₁.prod μ₂) :=
    bounded_mul_log_int _ hf_m.aemeasurable hm hf_bd
  let g : α → ℝ := fun a ↦ ∫ b, f (a, b) ∂μ₂
  let h : β → ℝ := fun b ↦ ∫ a, f (a, b) ∂μ₁
  let Z : ℝ := ∫ p, f p ∂(μ₁.prod μ₂)
  have hg_bd : ∀ a, m ≤ g a ∧ g a ≤ M := fun a ↦
    avg_mem_Icc μ₂ (m := m) (M := M)
      (bounded_int μ₂ (g := fun b ↦ f (a, b)) (hf_m.comp (measurable_const.prodMk measurable_id))
        fun b ↦ by
          rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd _).1)]; exact (hf_bd _).2) fun b ↦ hf_bd _
  have hh_bd : ∀ b, m ≤ h b ∧ h b ≤ M := fun b ↦
    avg_mem_Icc μ₁ (m := m) (M := M)
      (bounded_int μ₁ (g := fun a ↦ f (a, b)) (hf_m.comp (measurable_id.prodMk measurable_const))
        fun a ↦ by
          rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd _).1)]; exact (hf_bd _).2) fun a ↦ hf_bd _
  have hZ_bd := avg_mem_Icc (μ₁.prod μ₂) hf_int hf_bd
  have hZ_pos : 0 < Z := lt_of_lt_of_le hm hZ_bd.1
  have hg_int : Integrable g μ₁ := hf_int.integral_prod_left
  have hh_int : Integrable h μ₂ := hf_int.integral_prod_right
  have hg_Z : ∫ a, g a ∂μ₁ = Z := (integral_prod f hf_int).symm
  have hh_Z : ∫ b, h b ∂μ₂ = Z := (integral_prod_symm f hf_int).symm
  have hgl_int := bounded_mul_log_int μ₁ hg_int.aemeasurable hm hg_bd
  have hhl_int := bounded_mul_log_int μ₂ hh_int.aemeasurable hm hh_bd
  have hchain : muEnt (μ₁.prod μ₂) f =
      ∫ a, muEnt μ₂ (fun b ↦ f (a, b)) ∂μ₁ + muEnt μ₁ g := by
    unfold muEnt
    rw [integral_sub hfl_int.integral_prod_left hgl_int, ← integral_prod _ hfl_int, hg_Z]
    ring
  have hkey : muEnt μ₁ g ≤ ∫ b, muEnt μ₁ (fun a ↦ f (a, b)) ∂μ₂ := by
    have hfl_g_int : Integrable (fun p : α × β ↦ f p * Real.log (g p.1)) (μ₁.prod μ₂) :=
      (integrable_const (M * max |Real.log m| |Real.log M|)).mono'
        (hf_int.aestronglyMeasurable.mul
          (Real.measurable_log.comp_aemeasurable hg_int.aemeasurable).aestronglyMeasurable.comp_fst)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hm (hf_bd p).1)]
          refine mul_le_mul (hf_bd p).2 ?_ (abs_nonneg _) hM_pos.le
          rw [abs_le]
          exact ⟨by linarith [Real.log_le_log hm (hg_bd p.1).1, neg_abs_le (Real.log m),
              le_max_left |Real.log m| |Real.log M|],
            by linarith [Real.log_le_log (lt_of_lt_of_le hm (hg_bd p.1).1) (hg_bd p.1).2,
              le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]⟩)
    have hfl_h_int : Integrable (fun p : α × β ↦ f p * Real.log (h p.2)) (μ₁.prod μ₂) :=
      (integrable_const (M * max |Real.log m| |Real.log M|)).mono'
        (hf_int.aestronglyMeasurable.mul
          (Real.measurable_log.comp_aemeasurable hh_int.aemeasurable).aestronglyMeasurable.comp_snd)
        (ae_of_all _ fun p ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_pos (lt_of_lt_of_le hm (hf_bd p).1)]
          refine mul_le_mul (hf_bd p).2 ?_ (abs_nonneg _) hM_pos.le
          rw [abs_le]
          exact ⟨by linarith [Real.log_le_log hm (hh_bd p.2).1, neg_abs_le (Real.log m),
              le_max_left |Real.log m| |Real.log M|],
            by linarith [Real.log_le_log (lt_of_lt_of_le hm (hh_bd p.2).1) (hh_bd p.2).2,
              le_abs_self (Real.log M), le_max_right |Real.log m| |Real.log M|]⟩)
    have hgh_int : Integrable (fun p : α × β ↦ g p.1 * h p.2 / Z) (μ₁.prod μ₂) :=
      (hg_int.mul_prod hh_int).div_const Z
    have hpt : ∀ p : α × β,
        f p - g p.1 * h p.2 / Z ≤
        f p * Real.log (f p) - f p * Real.log (g p.1) - f p * Real.log (h p.2) +
          f p * Real.log Z := fun p ↦ by
      have hfp : 0 < f p := lt_of_lt_of_le hm (hf_bd p).1
      have hgp : 0 < g p.1 := lt_of_lt_of_le hm (hg_bd p.1).1
      have hhp : 0 < h p.2 := lt_of_lt_of_le hm (hh_bd p.2).1
      have hvp : 0 < g p.1 * h p.2 / Z := by positivity
      have hm1 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hvp hfp)) hfp.le
      have e1 : f p * (g p.1 * h p.2 / Z / f p - 1) = g p.1 * h p.2 / Z - f p := by
        field_simp [hfp.ne']
      have e2 : Real.log (g p.1 * h p.2 / Z / f p) =
          Real.log (g p.1) + Real.log (h p.2) - Real.log Z - Real.log (f p) := by
        rw [Real.log_div hvp.ne' hfp.ne', Real.log_div (by positivity) hZ_pos.ne',
          Real.log_mul hgp.ne' hhp.ne']
      rw [e1, e2] at hm1; linarith
    have hm_int := integral_mono (hf_int.sub hgh_int)
      (((hfl_int.sub hfl_g_int).sub hfl_h_int).add (hf_int.mul_const _)) hpt
    have hlhs_eq : ∫ p : α × β, (f p - g p.1 * h p.2 / Z) ∂(μ₁.prod μ₂) = 0 := by
      rw [integral_sub hf_int hgh_int, integral_div, integral_prod_mul g h, hg_Z, hh_Z]
      field_simp [hZ_pos.ne']; ring
    have hrhs_g : ∫ p : α × β, f p * Real.log (g p.1) ∂(μ₁.prod μ₂) =
        ∫ a, g a * Real.log (g a) ∂μ₁ := by
      rw [integral_prod _ hfl_g_int]
      exact integral_congr_ae (ae_of_all _ fun a ↦
        integral_mul_const (Real.log (g a)) (fun b ↦ f (a, b)))
    have hrhs_h : ∫ p : α × β, f p * Real.log (h p.2) ∂(μ₁.prod μ₂) =
        ∫ b, h b * Real.log (h b) ∂μ₂ := by
      rw [integral_prod_symm _ hfl_h_int]
      exact integral_congr_ae (ae_of_all _ fun b ↦
        integral_mul_const (Real.log (h b)) (fun a ↦ f (a, b)))
    dsimp only [Pi.add_apply, Pi.sub_apply] at hm_int
    have h1 := integral_add
      (f := fun p : α × β ↦ f p * Real.log (f p) - f p * Real.log (g p.1) - f p * Real.log (h p.2))
      (g := fun p : α × β ↦ f p * Real.log Z)
      ((hfl_int.sub hfl_g_int).sub hfl_h_int) (hf_int.mul_const _)
    have h2 := integral_sub
      (f := fun p : α × β ↦ f p * Real.log (f p) - f p * Real.log (g p.1))
      (g := fun p : α × β ↦ f p * Real.log (h p.2))
      (hfl_int.sub hfl_g_int) hfl_h_int
    have h3 := integral_sub
      (f := fun p : α × β ↦ f p * Real.log (f p))
      (g := fun p : α × β ↦ f p * Real.log (g p.1))
      hfl_int hfl_g_int
    rw [hlhs_eq, h1, h2, h3, integral_mul_const (Real.log Z) f, hrhs_g, hrhs_h,
      integral_prod_symm _ hfl_int] at hm_int
    unfold muEnt
    rw [integral_sub hfl_int.integral_prod_right hhl_int, hg_Z]
    linarith
  linarith

/-- **Unconditional entropy subadditivity on `Measure.pi (fun i : Fin n ↦ μ i)`**
for arbitrary measurable spaces `X i`, probability measures `μ i`, and bounded strictly positive
measurable `f` (zero `Fintype` assumption!).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Subadditivity of entropy on product probability spaces)"
  (relation := adapted)]
theorem entropy_subadditive_pi : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ}, Measurable f → ∀ {m M : ℝ}, 0 < m →
    (∀ x, m ≤ f x ∧ f x ≤ M) →
    muEnt (Measure.pi μ) f ≤
      ∑ i : Fin n, ∫ x, muEnt (μ i) (fun y ↦ f (Function.update x i y)) ∂(Measure.pi μ)
  | 0, X, _, μ, _, f, _, _, _, _, _ => by
    let x₀ : ∀ i : Fin 0, X i := fun i ↦ i.elim0
    have heq : f = fun _ ↦ f x₀ := funext fun x ↦ congrArg f (funext fun i ↦ i.elim0)
    rw [heq]; unfold muEnt; simp
  | k + 1, X, _, μ, _, f, hf_m, m, M, hm, hf_bd => by
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have hmp_inv := (measurePreserving_piFinSuccAbove μ 0).symm e
    let F : X 0 × (∀ i : Fin k, X i.succ) → ℝ := f ∘ e.symm
    have hFm : Measurable F := hf_m.comp e.symm.measurable
    have hF_bd : ∀ p, m ≤ F p ∧ F p ≤ M := fun p ↦ hf_bd (e.symm p)
    have hent_eq : muEnt (Measure.pi μ) f =
        muEnt ((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) F := by
      unfold muEnt
      rw [← hmp_inv.integral_comp' (fun x ↦ f x * Real.log (f x)), ← hmp_inv.integral_comp' f]; rfl
    have hsplit := muEnt_prod_le (μ 0) (Measure.pi fun i : Fin k ↦ μ i.succ) hFm hm hF_bd
    have hcoord_int : ∀ i : Fin (k + 1),
        Integrable (fun x ↦ muEnt (μ i) (fun y ↦ f (Function.update x i y))) (Measure.pi μ) := by
      intro i
      have hmp_u := measurePreserving_update_prod μ i
      have hfu_m : Measurable fun q : (∀ j, X j) × X i ↦ f (Function.update q.1 i q.2) :=
        hf_m.comp hmp_u.measurable
      have hful_i := bounded_mul_log_int ((Measure.pi μ).prod (μ i)) hfu_m.aemeasurable hm
        fun q ↦ hf_bd _
      have hfu_i := bounded_int ((Measure.pi μ).prod (μ i)) hfu_m fun q ↦ by
        rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd _).1)]; exact (hf_bd _).2
      have hgl_i := bounded_mul_log_int (Measure.pi μ) hfu_i.integral_prod_left.aemeasurable hm
        fun x ↦ avg_mem_Icc (μ i)
          (bounded_int (μ i) (g := fun y ↦ f (Function.update x i y))
            (hfu_m.comp (measurable_const.prodMk measurable_id)) fun y ↦ by
              rw [abs_of_pos (lt_of_lt_of_le hm (hf_bd _).1)]; exact (hf_bd _).2)
          fun y ↦ hf_bd _
      exact hful_i.integral_prod_left.sub hgl_i
    have hupd0 : ∀ p : X 0 × (∀ i : Fin k, X i.succ),
        muEnt (μ 0) (fun y ↦ f (Function.update (e.symm p) 0 y)) =
        muEnt (μ 0) (fun a ↦ F (a, p.2)) := fun p ↦ by
      congr 1; funext a; dsimp only [F, Function.comp_def, e]
      exact congrArg f (piFinSuccAbove_symm_update_zero p a)
    have hupd_s : ∀ (i : Fin k) (p : X 0 × (∀ j : Fin k, X j.succ)),
        muEnt (μ i.succ) (fun y ↦ f (Function.update (e.symm p) i.succ y)) =
        muEnt (μ i.succ) (fun y ↦ F (p.1, Function.update p.2 i y)) := fun i p ↦ by
      congr 1; funext y; dsimp only [F, Function.comp_def, e]
      exact congrArg f (piFinSuccAbove_symm_update_succ p i y)
    have hFi0 : Integrable (fun p : X 0 × (∀ i : Fin k, X i.succ) ↦
        muEnt (μ 0) (fun a ↦ F (a, p.2)))
        ((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) :=
      (hmp_inv.integrable_comp_of_integrable (hcoord_int 0)).congr (ae_of_all _ hupd0)
    have hterm0 : ∫ t, muEnt (μ 0) (fun a ↦ F (a, t)) ∂(Measure.pi fun i : Fin k ↦ μ i.succ) =
        ∫ x, muEnt (μ 0) (fun y ↦ f (Function.update x 0 y)) ∂(Measure.pi μ) := by
      rw [← hmp_inv.integral_comp' (fun x ↦ muEnt (μ 0) (fun y ↦ f (Function.update x 0 y)))]
      change _ = ∫ p, muEnt (μ 0) (fun y ↦ f (Function.update (e.symm p) 0 y))
        ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ))
      rw [show ∫ p, muEnt (μ 0) (fun y ↦ f (Function.update (e.symm p) 0 y))
            ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) =
          ∫ p, muEnt (μ 0) (fun a ↦ F (a, p.2))
            ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) from
        integral_congr_ae (ae_of_all _ hupd0), integral_prod_symm _ hFi0]
      simp
    have hFi_s : ∀ i : Fin k, Integrable (fun p : X 0 × (∀ j : Fin k, X j.succ) ↦
        muEnt (μ i.succ) (fun y ↦ F (p.1, Function.update p.2 i y)))
        ((μ 0).prod (Measure.pi fun j : Fin k ↦ μ j.succ)) := fun i ↦
      (hmp_inv.integrable_comp_of_integrable (hcoord_int i.succ)).congr
        (ae_of_all _ (hupd_s i))
    have hEnt_a_int : Integrable
        (fun a ↦ muEnt (Measure.pi fun i : Fin k ↦ μ i.succ) (fun t ↦ F (a, t))) (μ 0) := by
      have hFl_i := bounded_mul_log_int ((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ))
        hFm.aemeasurable hm hF_bd
      have hF_i := bounded_int ((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) hFm fun p ↦ by
        rw [abs_of_pos (lt_of_lt_of_le hm (hF_bd p).1)]; exact (hF_bd p).2
      have hgl_i := bounded_mul_log_int (μ 0) hF_i.integral_prod_left.aemeasurable hm
        fun a ↦ avg_mem_Icc (Measure.pi fun i : Fin k ↦ μ i.succ)
          (bounded_int (Measure.pi fun i : Fin k ↦ μ i.succ) (g := fun t ↦ F (a, t))
            (hFm.comp (measurable_const.prodMk measurable_id)) fun t ↦ by
              rw [abs_of_pos (lt_of_lt_of_le hm (hF_bd _).1)]; exact (hF_bd _).2)
          fun t ↦ hF_bd _
      exact hFl_i.integral_prod_left.sub hgl_i
    have htail_le : ∫ a, muEnt (Measure.pi fun i : Fin k ↦ μ i.succ) (fun t ↦ F (a, t)) ∂(μ 0) ≤
        ∑ i : Fin k, ∫ x, muEnt (μ i.succ) (fun y ↦ f (Function.update x i.succ y))
          ∂(Measure.pi μ) := by
      calc ∫ a, muEnt (Measure.pi fun i : Fin k ↦ μ i.succ) (fun t ↦ F (a, t)) ∂(μ 0)
          ≤ ∫ a, ∑ i : Fin k, ∫ t, muEnt (μ i.succ) (fun y ↦ F (a, Function.update t i y))
              ∂(Measure.pi fun j : Fin k ↦ μ j.succ) ∂(μ 0) :=
            integral_mono hEnt_a_int
              (integrable_finsetSum Finset.univ fun i _ ↦ (hFi_s i).integral_prod_left)
              fun a ↦ entropy_subadditive_pi (fun i : Fin k ↦ μ i.succ)
                (hFm.comp (measurable_const.prodMk measurable_id)) hm fun t ↦ hF_bd (a, t)
        _ = ∑ i : Fin k, ∫ a, ∫ t, muEnt (μ i.succ) (fun y ↦ F (a, Function.update t i y))
              ∂(Measure.pi fun j : Fin k ↦ μ j.succ) ∂(μ 0) :=
            integral_finsetSum Finset.univ fun i _ ↦ (hFi_s i).integral_prod_left
        _ = ∑ i : Fin k, ∫ x, muEnt (μ i.succ) (fun y ↦ f (Function.update x i.succ y))
              ∂(Measure.pi μ) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← integral_prod _ (hFi_s i),
              ← hmp_inv.integral_comp'
                (fun x ↦ muEnt (μ i.succ) (fun y ↦ f (Function.update x i.succ y)))]
            exact (integral_congr_ae (ae_of_all _ (hupd_s i))).symm
    rw [hent_eq, Fin.sum_univ_succ]; linarith

/-- **Dimension-free Gross LSI tensorization** on `Measure.pi (fun i : Fin n ↦ μ i)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Dimension-free tensorization of the log-Sobolev inequality)"
  (relation := adapted)]
theorem lsi_tensorize_pi {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {D : ∀ i : Fin n, (X i → ℝ) → ℝ} {c : ℝ}
    {f : (∀ i, X i) → ℝ} (hf_m : Measurable f) {m M : ℝ} (hm : 0 < m)
    (hf_bd : ∀ x, m ≤ f x ∧ f x ≤ M)
    (hcoord_lsi : ∀ (i : Fin n) (x : ∀ j, X j),
      muEnt (μ i) (fun y ↦ (f (Function.update x i y)) ^ 2) ≤
        2 * c * D i (fun y ↦ f (Function.update x i y)))
    (hcoord_int : ∀ i : Fin n,
      Integrable (fun x ↦ D i (fun y ↦ f (Function.update x i y))) (Measure.pi μ))
    (hent_int : ∀ i : Fin n,
      Integrable (fun x ↦ muEnt (μ i) (fun y ↦ (f (Function.update x i y)) ^ 2)) (Measure.pi μ)) :
    muEnt (Measure.pi μ) (fun x ↦ (f x) ^ 2) ≤
      2 * c * ∑ i : Fin n, ∫ x, D i (fun y ↦ f (Function.update x i y)) ∂(Measure.pi μ) := by
  have hsub := entropy_subadditive_pi μ (hf_m.pow_const 2) (sq_pos_of_pos hm) (M := M ^ 2)
    (fun x ↦ ⟨pow_le_pow_left₀ hm.le (hf_bd x).1 2,
      pow_le_pow_left₀ (lt_of_lt_of_le hm (hf_bd x).1).le (hf_bd x).2 2⟩)
  calc muEnt (Measure.pi μ) (fun x ↦ (f x) ^ 2)
      ≤ ∑ i : Fin n, ∫ x, muEnt (μ i) (fun y ↦ (f (Function.update x i y)) ^ 2) ∂(Measure.pi μ) :=
        hsub
    _ ≤ ∑ i : Fin n, ∫ x, 2 * c * D i (fun y ↦ f (Function.update x i y)) ∂(Measure.pi μ) :=
        Finset.sum_le_sum fun i _ ↦ integral_mono (hent_int i) ((hcoord_int i).const_mul _)
          (fun x ↦ hcoord_lsi i x)
    _ = 2 * c * ∑ i : Fin n, ∫ x, D i (fun y ↦ f (Function.update x i y)) ∂(Measure.pi μ) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ integral_const_mul _ _

/-! ### 4. Unconditional McDiarmid's Bounded-Differences Inequality on `Measure.pi` -/

private lemma mcdiarmid_prod_mgf_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ₁ : Measure α) (μ₂ : Measure β) [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    {f : α × β → ℝ} (hf_m : Measurable f) {C c₁ v₂ : ℝ} (hc₁ : 0 ≤ c₁)
    (hf_bd : ∀ p, |f p| ≤ C) (hdiff₁ : ∀ a₁ a₂ b, |f (a₁, b) - f (a₂, b)| ≤ c₁)
    (hmgf₂ : ∀ (a : α) (lam : ℝ),
      ∫ b, Real.exp (lam * (f (a, b) - ∫ b', f (a, b') ∂μ₂)) ∂μ₂ ≤
        Real.exp (lam ^ 2 * v₂ / 2))
    (lam : ℝ) :
    ∫ p, Real.exp (lam * (f p - ∫ q, f q ∂(μ₁.prod μ₂))) ∂(μ₁.prod μ₂) ≤
      Real.exp (lam ^ 2 * (c₁ ^ 2 / 4 + v₂) / 2) := by
  have ⟨a₀⟩ := nonempty_of_isProb μ₁
  have hf_int := bounded_int (μ₁.prod μ₂) hf_m hf_bd
  let g : α → ℝ := fun a ↦ ∫ b, f (a, b) ∂μ₂
  let m : ℝ := ∫ q, f q ∂(μ₁.prod μ₂)
  have hia : ∀ a, Integrable (fun b ↦ f (a, b)) μ₂ := fun a ↦
    bounded_int μ₂ (hf_m.comp (measurable_const.prodMk measurable_id)) fun b ↦ hf_bd _
  have hg_diff : ∀ a₁ a₂ : α, |g a₁ - g a₂| ≤ c₁ := fun a₁ a₂ ↦ by
    rw [show g a₁ - g a₂ = ∫ b, (f (a₁, b) - f (a₂, b)) ∂μ₂ from
      (integral_sub (hia a₁) (hia a₂)).symm]
    exact abs_integral_le_integral_abs.trans
      (avg_mem_Icc μ₂ ((hia a₁).sub (hia a₂)).abs fun b ↦ ⟨abs_nonneg _, hdiff₁ a₁ a₂ b⟩).2
  have hg_bdd : BddBelow (Set.range g) := ⟨g a₀ - c₁, by
    rintro _ ⟨a, rfl⟩; linarith [neg_abs_le (g a - g a₀), hg_diff a a₀]⟩
  let lo : ℝ := sInf (Set.range g)
  have hg_mem : ∀ a : α, g a ∈ Set.Icc lo (lo + c₁) := fun a ↦
    ⟨csInf_le hg_bdd ⟨a, rfl⟩, by
      have : g a - c₁ ≤ lo := le_csInf ⟨g a₀, ⟨a₀, rfl⟩⟩ (by
        rintro _ ⟨a', rfl⟩; linarith [le_abs_self (g a - g a'), hg_diff a a'])
      linarith⟩
  have hsg := hasSubgaussianMGF_of_mem_Icc hf_int.integral_prod_left.aemeasurable
    (ae_of_all _ hg_mem)
  have hm_g : ∫ a, g a ∂μ₁ = m := (integral_prod f hf_int).symm
  have hmgf_g : ∫ a, Real.exp (lam * (g a - m)) ∂μ₁ ≤ Real.exp (lam ^ 2 * (c₁ ^ 2 / 4) / 2) := by
    have h1 := hsg.mgf_le lam
    rw [hm_g] at h1
    change ∫ a, Real.exp (lam * (g a - m)) ∂μ₁ ≤ _ at h1
    exact h1.trans_eq (congrArg Real.exp (by
      simp [Real.norm_eq_abs, abs_of_nonneg hc₁]; ring))
  have hi_prod : Integrable (fun p : α × β ↦ Real.exp (lam * (f p - m))) (μ₁.prod μ₂) :=
    bounded_exp_int (μ₁.prod μ₂) (measurable_const.mul (hf_m.sub measurable_const))
      (C := |lam| * (C + |m|)) fun p ↦ by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hf_bd p) le_rfl)) (abs_nonneg lam)
  rw [integral_prod _ hi_prod]
  have hfact : ∀ a, ∫ b, Real.exp (lam * (f (a, b) - m)) ∂μ₂ =
      Real.exp (lam * (g a - m)) * ∫ b, Real.exp (lam * (f (a, b) - g a)) ∂μ₂ := fun a ↦ by
    have heq : (fun b ↦ Real.exp (lam * (f (a, b) - m))) =
        fun b ↦ Real.exp (lam * (g a - m)) * Real.exp (lam * (f (a, b) - g a)) :=
      funext fun b ↦ by rw [← Real.exp_add]; congr 1; ring
    rw [heq, integral_const_mul]
  calc ∫ a, (∫ b, Real.exp (lam * (f (a, b) - m)) ∂μ₂) ∂μ₁
      = ∫ a, Real.exp (lam * (g a - m)) *
          (∫ b, Real.exp (lam * (f (a, b) - g a)) ∂μ₂) ∂μ₁ :=
        integral_congr_ae (ae_of_all _ hfact)
    _ ≤ ∫ a, Real.exp (lam * (g a - m)) * Real.exp (lam ^ 2 * v₂ / 2) ∂μ₁ :=
        integral_mono (hi_prod.integral_prod_left.congr (ae_of_all _ hfact))
          (by rw [← hm_g] at *; exact (hsg.integrable_exp_mul lam).mul_const _)
          fun a ↦ mul_le_mul_of_nonneg_left (hmgf₂ a lam) (Real.exp_pos _).le
    _ = (∫ a, Real.exp (lam * (g a - m)) ∂μ₁) * Real.exp (lam ^ 2 * v₂ / 2) :=
        integral_mul_const _ _
    _ ≤ Real.exp (lam ^ 2 * (c₁ ^ 2 / 4) / 2) * Real.exp (lam ^ 2 * v₂ / 2) :=
        mul_le_mul_of_nonneg_right hmgf_g (Real.exp_pos _).le
    _ = Real.exp (lam ^ 2 * (c₁ ^ 2 / 4 + v₂) / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- **Unconditional McDiarmid MGF bound** on `Measure.pi (fun i : Fin n ↦ μ i)`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (McDiarmid bounded-differences MGF inequality)" (relation := adapted)]
theorem mcdiarmid_mgf_le : ∀ {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ}, Measurable f →
    ∀ {c : Fin n → ℝ}, (∀ i, 0 ≤ c i) →
    (∀ (i : Fin n) (x : ∀ j, X j) (y : X i), |f x - f (Function.update x i y)| ≤ c i) →
    ∀ (lam : ℝ),
    Integrable (fun x ↦ Real.exp (lam * (f x - ∫ z, f z ∂(Measure.pi μ)))) (Measure.pi μ) ∧
    ∫ x, Real.exp (lam * (f x - ∫ z, f z ∂(Measure.pi μ))) ∂(Measure.pi μ) ≤
      Real.exp (lam ^ 2 * (∑ i : Fin n, c i ^ 2) / 8)
  | 0, X, _, μ, _, f, _, _, _, _, lam => by
    let x₀ : ∀ i : Fin 0, X i := fun i ↦ i.elim0
    have heq : f = fun _ ↦ f x₀ := funext fun z ↦ congrArg f (funext fun i ↦ i.elim0)
    rw [heq]
    exact ⟨by simp, by simp⟩
  | k + 1, X, _, μ, _, f, hf_m, c, hc, hdiff, lam => by
    let e := MeasurableEquiv.piFinSuccAbove X 0
    have hmp_inv := (measurePreserving_piFinSuccAbove μ 0).symm e
    let F : X 0 × (∀ i : Fin k, X i.succ) → ℝ := f ∘ e.symm
    have hFm : Measurable F := hf_m.comp e.symm.measurable
    have hd1 : ∀ a₁ a₂ t, |F (a₁, t) - F (a₂, t)| ≤ c 0 := fun a₁ a₂ t ↦ by
      have heq : F (a₂, t) = f (Function.update (e.symm (a₁, t)) 0 a₂) := by
        dsimp only [F, Function.comp_def, e]
        exact congrArg f (piFinSuccAbove_symm_update_zero (a₁, t) a₂).symm
      rw [heq]; exact hdiff 0 (e.symm (a₁, t)) a₂
    have hdt : ∀ (a : X 0) (i : Fin k) (t : ∀ j : Fin k, X j.succ) (y : X i.succ),
        |F (a, t) - F (a, Function.update t i y)| ≤ c i.succ := fun a i t y ↦ by
      have heq : F (a, Function.update t i y) = f (Function.update (e.symm (a, t)) i.succ y) := by
        dsimp only [F, Function.comp_def, e]
        exact congrArg f (piFinSuccAbove_symm_update_succ (a, t) i y).symm
      rw [heq]; exact hdiff i.succ (e.symm (a, t)) y
    have ⟨x₀⟩ := nonempty_of_isProb (Measure.pi μ)
    have hf_bdd : ∀ x, |f x| ≤ |f x₀| + ∑ i : Fin (k + 1), c i := by
      have htel : ∀ m (hm : m ≤ k + 1) (x : ∀ i, X i),
          ∃ z : ∀ i, X i, (∀ i : Fin (k + 1), i.1 < m → z i = x i) ∧
            |f z - f x₀| ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < m), c i := by
        intro m; induction m with
        | zero => intro _ _; exact ⟨x₀, fun _ h ↦ (Nat.not_lt_zero _ h).elim, by simp⟩
        | succ r ih =>
          intro hr x
          obtain ⟨z, hz, hzd⟩ := ih (by omega) x
          let idx : Fin (k + 1) := ⟨r, hr⟩
          refine ⟨Function.update z idx (x idx), fun i hi ↦ ?_, ?_⟩
          · by_cases hri : i = idx
            · subst hri; simp
            · rw [Function.update_of_ne hri]
              exact hz i (by have : i.1 ≠ r := fun h ↦ hri (Fin.ext h); omega)
          · have hstep : |f (Function.update z idx (x idx)) - f z| ≤ c idx := by
              rw [abs_sub_comm]; exact hdiff idx z (x idx)
            have hfilt : Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < r + 1) =
                insert idx (Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < r)) := by
              ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                Fin.ext_iff, idx]; exact Nat.lt_succ_iff_lt_or_eq.trans or_comm
            rw [hfilt, Finset.sum_insert (by simp [idx])]
            exact (abs_sub_le _ _ _).trans (add_le_add hstep hzd)
      intro x; obtain ⟨z, hz, hzd⟩ := htel (k + 1) le_rfl x
      rw [show z = x from funext fun i ↦ hz i i.2] at hzd
      have htri : |f x| ≤ |f x - f x₀| + |f x₀| := by
        simpa using abs_add_le (f x - f x₀) (f x₀)
      have htot := htri.trans (add_le_add hzd le_rfl)
      have hfilt_eq : Finset.univ.filter (fun i : Fin (k + 1) ↦ i.1 < k + 1) = Finset.univ := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact i.2
      rw [hfilt_eq] at htot; linarith
    let Ctot : ℝ := |f x₀| + ∑ i : Fin (k + 1), c i
    have hi_mgf := bounded_exp_int (Measure.pi μ) (measurable_const.mul (hf_m.sub measurable_const))
      (C := |lam| * (Ctot + |∫ z, f z ∂(Measure.pi μ)|)) fun x ↦ by
        dsimp only [Pi.mul_apply, Pi.sub_apply]
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left
          ((abs_sub _ _).trans (add_le_add (hf_bdd x) le_rfl)) (abs_nonneg lam)
    refine ⟨hi_mgf, ?_⟩
    have hm_eq : ∫ z, f z ∂(Measure.pi μ) =
        ∫ q, F q ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) :=
      (hmp_inv.integral_comp' f).symm
    have hI_eq : ∫ x, Real.exp (lam * (f x - ∫ z, f z ∂(Measure.pi μ))) ∂(Measure.pi μ) =
        ∫ p, Real.exp (lam * (F p -
          ∫ q, F q ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ))))
          ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)) := by
      rw [hm_eq]
      exact (hmp_inv.integral_comp' (fun x ↦ Real.exp (lam * (f x -
        ∫ q, F q ∂((μ 0).prod (Measure.pi fun i : Fin k ↦ μ i.succ)))))).symm
    rw [hI_eq, Fin.sum_univ_succ]
    refine (mcdiarmid_prod_mgf_le (μ 0) (Measure.pi fun i : Fin k ↦ μ i.succ)
      hFm (hc 0) (fun p ↦ hf_bdd (e.symm p)) hd1 (v₂ := (∑ i : Fin k, c i.succ ^ 2) / 4)
      (fun a l ↦ (mcdiarmid_mgf_le (fun i : Fin k ↦ μ i.succ)
        (hFm.comp (measurable_const.prodMk measurable_id))
        (fun i ↦ hc i.succ) (hdt a) l).2.trans_eq (congrArg Real.exp (by ring)))
      lam).trans_eq (congrArg Real.exp (by ring))

/-- **Unconditional McDiarmid one-sided tail inequality**.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (McDiarmid bounded-differences tail inequality)" (relation := adapted)]
theorem mcdiarmid_tail_le {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ} (hf_m : Measurable f)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hcs : 0 < ∑ i : Fin n, c i ^ 2)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, X j) (y : X i), |f x - f (Function.update x i y)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ f x - ∫ z, f z ∂(Measure.pi μ)} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : Fin n, c i ^ 2) := by
  set S : ℝ := ∑ i : Fin n, c i ^ 2
  set lam : ℝ := 4 * t / S
  have ⟨hi, hmgf⟩ := mcdiarmid_mgf_le μ hf_m hc hdiff lam
  let g : (∀ i, X i) → ℝ := fun x ↦ f x - ∫ z, f z ∂(Measure.pi μ)
  have hreal := exp_markov_real_le (Measure.pi μ) (g := g) (t := t) (hf_m.sub measurable_const)
    (by positivity : 0 ≤ lam) hi
  calc (Measure.pi μ).real {x | t ≤ g x}
      ≤ Real.exp (-lam * t) * ∫ x, Real.exp (lam * g x) ∂(Measure.pi μ) := hreal
    _ ≤ Real.exp (-lam * t) * Real.exp (lam ^ 2 * S / 8) :=
        mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-2 * t ^ 2 / S) := by
        rw [← Real.exp_add]; congr 1; dsimp only [lam]; field_simp [hcs.ne']; ring

/-- **McDiarmid two-sided tail inequality**. -/
theorem mcdiarmid_two_sided_tail_le {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, X i) → ℝ} (hf_m : Measurable f)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hcs : 0 < ∑ i : Fin n, c i ^ 2)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, X j) (y : X i), |f x - f (Function.update x i y)| ≤ c i)
    {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi μ).real {x | t ≤ |f x - ∫ z, f z ∂(Measure.pi μ)|} ≤
      2 * Real.exp (-2 * t ^ 2 / ∑ i : Fin n, c i ^ 2) := by
  let g : (∀ i, X i) → ℝ := fun x ↦ f x - ∫ z, f z ∂(Measure.pi μ)
  have hsub : {x | t ≤ |g x|} ⊆ {x | t ≤ g x} ∪ {x | t ≤ -g x} := fun x hx ↦ by
    have hx' : t ≤ |g x| := hx; exact le_abs.mp hx'
  have hpos := mcdiarmid_tail_le μ hf_m hc hcs hdiff ht
  have hneg : (Measure.pi μ).real {x | t ≤ -g x} ≤
      Real.exp (-2 * t ^ 2 / ∑ i : Fin n, c i ^ 2) := by
    have h := mcdiarmid_tail_le μ hf_m.neg hc hcs
      (fun i x y ↦ by
        simp only [Pi.neg_apply]
        rw [show -f x - -f (Function.update x i y) = -(f x - f (Function.update x i y)) by ring,
          abs_neg]
        exact hdiff i x y) ht
    have heq : {x | t ≤ (-f) x - ∫ z, (-f) z ∂(Measure.pi μ)} = {x | t ≤ -g x} := by
      ext x; simp only [Set.mem_ofPred_eq, Pi.neg_apply, integral_neg, g]
      constructor <;> intro hx <;> linarith
    rwa [heq] at h
  calc (Measure.pi μ).real {x | t ≤ |g x|}
      ≤ (Measure.pi μ).real ({x | t ≤ g x} ∪ {x | t ≤ -g x}) := measureReal_mono hsub
    _ ≤ (Measure.pi μ).real {x | t ≤ g x} + (Measure.pi μ).real {x | t ≤ -g x} :=
        measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-2 * t ^ 2 / ∑ i : Fin n, c i ^ 2) := by linarith

/-- **McDiarmid transport-entropy corollary**. -/
theorem mcdiarmid_transport_entropy {n : ℕ} {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)]
    {ν : Measure (∀ i, X i)} [IsProbabilityMeasure ν]
    {f : (∀ i, X i) → ℝ} (hf_m : Measurable f)
    {c : Fin n → ℝ} (hc : ∀ i, 0 ≤ c i) (hcs : 0 < ∑ i : Fin n, c i ^ 2)
    (hdiff : ∀ (i : Fin n) (x : ∀ j, X j) (y : X i), |f x - f (Function.update x i y)| ≤ c i)
    (hfν : Integrable f ν) (hkl : klDiv ν (Measure.pi μ) ≠ ∞) :
    ∫ x, f x ∂ν - ∫ x, f x ∂(Measure.pi μ) ≤
      Real.sqrt ((∑ i : Fin n, c i ^ 2) / 2 * (klDiv ν (Measure.pi μ)).toReal) := by
  have h := transport_entropy_of_subgaussian (c := (∑ i : Fin n, c i ^ 2) / 4)
    (by positivity) hfν
    (fun lam _ ↦ by
      have hm := mcdiarmid_mgf_le μ hf_m hc hdiff lam
      exact ⟨hm.1, hm.2.trans_eq (congrArg Real.exp (by ring))⟩) hkl
  exact h.trans_eq (congrArg Real.sqrt (by ring))

/-! ### 5. Unconditional Herbst's Argument (`Log-Sobolev ⇒ Sub-Gaussian MGF, Tail & T₁`) -/

/-- **Unconditional Herbst's argument** on any `[MeasurableSpace Ω]`.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Herbst argument: log-Sobolev implies sub-Gaussian MGF)" (relation := adapted)]
theorem herbst_mgf_le {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg_m : Measurable g) {C c : ℝ} (_hc : 0 < c)
    (hg_bd : ∀ x, |g x| ≤ C)
    (hlsi : ∀ lam : ℝ,
      muEnt μ (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂μ))) ≤
        (c / 2) * lam ^ 2 * ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂μ)) ∂μ) :
    ∀ lam : ℝ,
      ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂μ)) ∂μ ≤ Real.exp (c * lam ^ 2 / 2) := by
  have ⟨x₀⟩ := nonempty_of_isProb μ
  let g₀ : Ω → ℝ := fun x ↦ g x - ∫ y, g y ∂μ
  let B : ℝ := C + |∫ y, g y ∂μ|
  have hB : ∀ x, |g₀ x| ≤ B := fun x ↦ (abs_sub _ _).trans (add_le_add (hg_bd x) le_rfl)
  have hB_nn : 0 ≤ B := (abs_nonneg (g₀ x₀)).trans (hB x₀)
  have hg₀_m : Measurable g₀ := hg_m.sub measurable_const
  have hmean0 : ∫ x, g₀ x ∂μ = 0 := by
    dsimp only [g₀]
    rw [integral_sub (bounded_int μ hg_m hg_bd) (integrable_const _), integral_const]
    simp
  let Z : ℝ → ℝ := fun t ↦ ∫ x, Real.exp (t * g₀ x) ∂μ
  have hZ_int : ∀ t : ℝ, Integrable (fun x ↦ Real.exp (t * g₀ x)) μ := fun t ↦
    bounded_exp_int μ (measurable_const.mul hg₀_m) (C := |t| * B) fun x ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hB x) (abs_nonneg t)
  have hZ_pos : ∀ t : ℝ, 0 < Z t := fun t ↦ integral_exp_pos_of_int μ (hZ_int t)
  have hZ_d : ∀ t : ℝ, HasDerivAt Z (∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) t := fun t ↦
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun s x ↦ Real.exp (s * g₀ x)) (F' := fun s x ↦ g₀ x * Real.exp (s * g₀ x))
      (bound := fun _ ↦ B * Real.exp ((|t| + 1) * B)) (Metric.ball_mem_nhds t one_pos)
      (Eventually.of_forall fun s ↦
        (Real.continuous_exp.measurable.comp (measurable_const.mul hg₀_m)).aestronglyMeasurable)
      (hZ_int t)
      (hg₀_m.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul hg₀_m))).aestronglyMeasurable
      (ae_of_all _ fun x s hs ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        have hs_bd : |s| ≤ |t| + 1 := by
          have : |s - t| < 1 := by simpa [Real.dist_eq] using hs
          linarith [abs_sub_abs_le_abs_sub s t]
        exact mul_le_mul (hB x) (Real.exp_le_exp.mpr ((le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul hs_bd (hB x) (abs_nonneg _) (by positivity))))
          (Real.exp_pos _).le hB_nn)
      (integrable_const _)
      (ae_of_all _ fun x s _ ↦
        (((hasDerivAt_id s).mul_const (g₀ x)).exp).congr_deriv
          (by dsimp only [id_eq]; ring))).2
  let Λ : ℝ → ℝ := fun t ↦ Real.log (Z t)
  have hΛ_d : ∀ t : ℝ, HasDerivAt Λ ((∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) / Z t) t := fun t ↦
    (hZ_d t).log (hZ_pos t).ne'
  have hΛ0 : Λ 0 = 0 := by dsimp only [Λ, Z]; simp
  have hΛ'0 : (∫ x, g₀ x * Real.exp (0 * g₀ x) ∂μ) / Z 0 = 0 := by
    dsimp only [Z]; simp [hmean0]
  have hEnt_eq : ∀ t : ℝ,
      muEnt μ (fun x ↦ Real.exp (t * g₀ x)) =
      t * (∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) - Z t * Λ t := fun t ↦ by
    unfold muEnt
    simp_rw [show ∀ x, Real.exp (t * g₀ x) * Real.log (Real.exp (t * g₀ x)) =
        t * (g₀ x * Real.exp (t * g₀ x)) from fun x ↦ by rw [Real.log_exp]; ring,
      integral_const_mul]; rfl
  let ψ : ℝ → ℝ := fun t ↦ if t = 0 then 0 else Λ t / t
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun t ↦ by
    by_cases ht : t = 0
    · subst ht
      have hslope : Tendsto (fun s : ℝ ↦ (Λ s - Λ 0) / s) (𝓝[≠] 0) (𝓝 0) := by
        have hs0 := hasDerivAt_iff_tendsto_slope.mp (hΛ_d 0)
        rw [hΛ'0] at hs0
        exact hs0.congr fun s ↦ by simp [slope_def_field]
      have hslope' : Tendsto ψ (𝓝[≠] 0) (𝓝 0) := hslope.congr' (by
        filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0); simp [ψ, hs, hΛ0])
      rw [continuousAt_iff_punctured_nhds, show ψ 0 = 0 by simp [ψ]]
      exact hslope'
    · exact ((hΛ_d t).continuousAt.div continuousAt_id ht).congr (by
        filter_upwards [eventually_ne_nhds ht] with s hs; simp [ψ, hs])
  have hψ_d : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt ψ ((t * ((∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) / Z t) - Λ t) / t ^ 2) t :=
    fun t ht ↦ (((hΛ_d t).div (hasDerivAt_id t) ht).congr_deriv
      (by dsimp only [id_eq]; ring)).congr_of_eventuallyEq
      (by filter_upwards [eventually_ne_nhds ht] with s hs; simp [ψ, hs])
  have hψ'_le : ∀ t : ℝ, t ≠ 0 →
      (t * ((∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) / Z t) - Λ t) / t ^ 2 ≤ c / 2 := fun t ht ↦ by
    have hl := hlsi t; rw [hEnt_eq t] at hl
    have hZt := hZ_pos t
    rw [div_le_iff₀ (sq_pos_of_ne_zero ht)]
    have hm := (div_le_iff₀ hZt).mpr (by linarith :
      t * (∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) - Z t * Λ t ≤ c / 2 * t ^ 2 * Z t)
    have heq : (t * (∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) - Z t * Λ t) / Z t =
        t * ((∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) / Z t) - Λ t := by field_simp [hZt.ne']
    linarith
  let F : ℝ → ℝ := fun t ↦ c / 2 * t - ψ t
  have hF_d : ∀ t : ℝ, t ≠ 0 →
      HasDerivAt F (c / 2 - (t * ((∫ x, g₀ x * Real.exp (t * g₀ x) ∂μ) / Z t) - Λ t) / t ^ 2) t :=
    fun t ht ↦ (((hasDerivAt_id t).const_mul (c / 2)).congr_deriv (by ring)).sub (hψ_d t ht)
  have hF_mono_pos : MonotoneOn F (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      ((continuous_const.mul continuous_id).sub hψ_cont).continuousOn
      (fun t ht ↦ (hF_d t (by
        have : 0 < t := by rw [interior_Ici] at ht; exact ht
        exact this.ne')).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_pos : 0 < t := by rw [interior_Ici] at ht; exact ht
        rw [(hF_d t ht_pos.ne').deriv]; linarith [hψ'_le t ht_pos.ne'])
  have hF_mono_neg : MonotoneOn F (Set.Iic 0) :=
    monotoneOn_of_deriv_nonneg (convex_Iic 0)
      ((continuous_const.mul continuous_id).sub hψ_cont).continuousOn
      (fun t ht ↦ (hF_d t (by
        have : t < 0 := by rw [interior_Iic] at ht; exact ht
        exact this.ne)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        have ht_neg : t < 0 := by rw [interior_Iic] at ht; exact ht
        rw [(hF_d t ht_neg.ne).deriv]; linarith [hψ'_le t ht_neg.ne])
  have hF0 : F 0 = 0 := by dsimp only [F, ψ]; simp
  intro lam
  have hΛ_le : Λ lam ≤ c * lam ^ 2 / 2 := by
    by_cases hl0 : lam = 0
    · subst hl0; rw [hΛ0]; norm_num
    · rcases lt_or_gt_of_ne hl0 with hneg | hpos
      · have hle : F lam ≤ F 0 := hF_mono_neg hneg.le le_rfl hneg.le
        rw [hF0] at hle; dsimp only [F, ψ] at hle; rw [ite_eq_right hl0] at hle
        have := mul_le_mul_of_nonpos_right (by linarith : c / 2 * lam ≤ Λ lam / lam) hneg.le
        rw [div_mul_cancel₀ _ hl0] at this; linarith
      · have hge : F 0 ≤ F lam := hF_mono_pos le_rfl hpos.le hpos.le
        rw [hF0] at hge; dsimp only [F, ψ] at hge; rw [ite_eq_right hl0] at hge
        have := mul_le_mul_of_nonneg_right (by linarith : Λ lam / lam ≤ c / 2 * lam) hpos.le
        rw [div_mul_cancel₀ _ hl0] at this; linarith
  exact (Real.exp_log (hZ_pos lam)).symm.trans_le (Real.exp_le_exp.mpr hΛ_le)

/-- **Herbst sub-Gaussian tail bound**.
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Herbst sub-Gaussian tail bound)" (relation := adapted)]
theorem herbst_subgaussian_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg_m : Measurable g) {C c : ℝ} (hc : 0 < c)
    (hg_bd : ∀ x, |g x| ≤ C)
    (hlsi : ∀ lam : ℝ,
      muEnt μ (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂μ))) ≤
        (c / 2) * lam ^ 2 * ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂μ)) ∂μ)
    {t : ℝ} (ht : 0 ≤ t) :
    μ.real {x | t ≤ g x - ∫ y, g y ∂μ} ≤ Real.exp (-t ^ 2 / (2 * c)) := by
  let g₀ : Ω → ℝ := fun x ↦ g x - ∫ y, g y ∂μ
  set lam : ℝ := t / c
  have hi := bounded_exp_int μ (g := fun x ↦ lam * g₀ x)
    (measurable_const.mul (hg_m.sub measurable_const))
    (C := |lam| * (C + |∫ y, g y ∂μ|)) fun x ↦ by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left
        ((abs_sub _ _).trans (add_le_add (hg_bd x) le_rfl)) (abs_nonneg lam)
  have hreal := exp_markov_real_le μ (g := g₀) (t := t) (hg_m.sub measurable_const)
    (by positivity : 0 ≤ lam) hi
  calc μ.real {x | t ≤ g₀ x}
      ≤ Real.exp (-lam * t) * ∫ x, Real.exp (lam * g₀ x) ∂μ := hreal
    _ ≤ Real.exp (-lam * t) * Real.exp (c * lam ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (herbst_mgf_le μ hg_m hc hg_bd hlsi lam) (Real.exp_pos _).le
    _ = Real.exp (-t ^ 2 / (2 * c)) := by
        rw [← Real.exp_add]; congr 1; dsimp only [lam]; field_simp [hc.ne']; ring

/-- **Herbst transport-entropy inequality** (`Log-Sobolev ⇒ T₁`).
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021
  "Chapter 27 (Herbst transport-entropy inequality from log-Sobolev)" (relation := adapted)]
theorem herbst_transport_entropy {Ω : Type*} [MeasurableSpace Ω]
    {ν μ : Measure Ω} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg_m : Measurable g) {C c : ℝ} (hc : 0 < c)
    (hg_bd : ∀ x, |g x| ≤ C)
    (hlsi : ∀ lam : ℝ,
      muEnt μ (fun x ↦ Real.exp (lam * (g x - ∫ y, g y ∂μ))) ≤
        (c / 2) * lam ^ 2 * ∫ x, Real.exp (lam * (g x - ∫ y, g y ∂μ)) ∂μ)
    (hkl : klDiv ν μ ≠ ∞) :
    ∫ x, g x ∂ν - ∫ x, g x ∂μ ≤ Real.sqrt (2 * c * (klDiv ν μ).toReal) :=
  transport_entropy_of_subgaussian hc (bounded_int ν hg_m hg_bd)
    (fun lam _ ↦ ⟨bounded_exp_int μ (measurable_const.mul (hg_m.sub measurable_const))
        (C := |lam| * (C + |∫ y, g y ∂μ|)) fun x ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left
            ((abs_sub _ _).trans (add_le_add (hg_bd x) le_rfl)) (abs_nonneg lam),
      herbst_mgf_le μ hg_m hc hg_bd hlsi lam⟩) hkl

end OptimizationDynamics.Probability.EntropyTensorizationAndHerbst
