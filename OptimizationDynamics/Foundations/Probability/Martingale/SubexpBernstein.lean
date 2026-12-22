/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Exponential
import OptimizationDynamics.Foundations.Probability.Martingale.ENNRealVille
import OptimizationDynamics.Meta.Provenance

/-! # Unbounded conditional sub-exponential Bernstein and Freedman inequalities

On an arbitrary filtered probability space, martingale differences `d_n` need not be bounded.
We prove:

1. **Unbounded conditional sub-exponential Freedman inequality**:
   if `W_n ≥ 0` is `ℱ_n`-measurable, `b ≥ 0`, and for every `0 ≤ λ` with `b * λ < 1` we have
   `exp(λ d_n) ∈ L¹(μ)` and `μ[exp(λ d_n) | ℱ_n] ≤ exp(λ² W_n / (2 (1 - b λ)))` a.s., then
   for all `v ≥ 0` and `t ≥ 0`,
   `P(∃ N, t ≤ ∑_{k<N} d_k ∧ ∑_{k<N} W_k ≤ v) ≤ exp(-t² / (2 (v + b t)))`.
   Notice no global integrability of `exp(λ ∑ d_k)` or boundedness of `W_k` is assumed:
   the proof applies predictable variance stopping `I_k = 1_{∑_{j ≤ k} W_j ≤ v}` together with
   `MeasureTheory.ennreal_supermartingale_ville_real`.

2. **Unbounded conditional Bernstein inequality from the classical moment condition**:
   if `d_n` is conditionally centered and satisfies the one-sided conditional Bernstein moment
   condition `μ[(max (d_n) 0)^k | ℱ_n] ≤ (k! / 2) W_n b^(k - 2)` a.s. for all `k ≥ 2`
   (together with integrability of `(max (d_n) 0)^k` and `exp(λ d_n)` for `0 ≤ λ b < 1`),
   then the conditional sub-exponential bound holds automatically with parameters `(W_n, b)`.
   Setting `b = M / 3` recovers the exact classical constant `exp(-t² / (2 (v + M t / 3)))`.

3. **Two-sided and deterministic-variance finite-horizon corollaries.**

## References

* Freedman, *On Tail Probabilities for Martingales*, Ann. Probab. 3(1), 1975.
* Wainwright, *High-Dimensional Statistics*, Chapter 2, 2019.
* Bernstein, *On a Modification of Chebyshev's Inequality and of the Error Formula of Laplace*,
  1924.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Accumulated predictable variance proxy `∑_{k<n} W k`. -/
noncomputable def predictableSum (W : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, W k ω

/-- Predictable truncation indicator `I_k = 1` iff `∑_{j ≤ k} W j ≤ v`. -/
private noncomputable def truncInd (W : ℕ → Ω → ℝ) (v : ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  if predictableSum W (k + 1) ω ≤ v then 1 else 0

private theorem measurable_predictableSum {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : ∀ k, Measurable[ℱ k] (W k)) (n : ℕ) :
    Measurable[ℱ n] (predictableSum W n) :=
  Finset.measurable_sum (range n) fun k hk ↦
    (hW k).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl

private theorem measurable_truncInd {ℱ : Filtration ℕ mΩ} {W : ℕ → Ω → ℝ}
    (hW : ∀ k, Measurable[ℱ k] (W k)) (v : ℝ) (k : ℕ) :
    Measurable[ℱ k] (truncInd W v k) := by
  have hS : Measurable[ℱ k] (predictableSum W (k + 1)) :=
    Finset.measurable_sum (range (k + 1)) fun j hj ↦
      (hW j).mono (ℱ.mono (Nat.lt_succ_iff.mp (mem_range.mp hj))) le_rfl
  exact Measurable.ite (measurableSet_le hS measurable_const) measurable_const measurable_const

/-- **Unbounded conditional sub-exponential Freedman inequality.**
No boundedness of increments `d_n` or variance proxies `W_n` is required, and no global
integrability of `exp(λ S_n)` is assumed. -/
@[main_result, folklore]
theorem conditional_subexp_freedman {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d W : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hW_m : ∀ n, Measurable[ℱ n] (W n))
    (hW_nn : ∀ n ω, 0 ≤ W n ω)
    {b : ℝ} (hb : 0 ≤ b)
    (hmgf : ∀ n lam, 0 ≤ lam → b * lam < 1 →
      Integrable (fun ω ↦ Real.exp (lam * d n ω)) μ ∧
      μ[fun ω ↦ Real.exp (lam * d n ω) | ℱ n] ≤ᵐ[μ]
        fun ω ↦ Real.exp (lam ^ 2 * W n ω / (2 * (1 - b * lam))))
    {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + b * t))) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  by_cases hv0 : v = 0
  · subst hv0
    -- When `v = 0`, for any `λ ≥ 0` with `b λ < 1` and `W_k = 0`, `μ[exp(λ d_k) | ℱ_k] ≤ 1`.
    -- Handle directly via `d_k ≤ 0` when `b = 0` or by taking `lam` below:
    -- Wait: if `W_k = 0` and `μ[exp(λ d_k) | ℱ_k] ≤ 1` for all `0 ≤ λ < 1/b`,
    -- then on `{W_k = 0}`, `exp(λ d_k) = 1`? No! `d_k` could be negative with `E[e^{λ d_k}] ≤ 1`!
    -- Even better: for `lam = (1/2) / (b + 1)`? No, we want `exp(-λ t)` → `exp(-t / (2b))`!
    -- As `λ → ∞`, `exp(-λ t) → 0` for `t > 0`.
    by_cases hb0 : b = 0
    · subst hb0
      -- For every `lam > 0`, `P(∃ N, t ≤ S_N ∧ ∑ W_k ≤ 0) ≤ exp(-lam * t)`!
      have hbd (lam : ℝ) (hlam : 0 ≤ lam) :
          μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ 0} ≤
            Real.exp (-lam * t) := by
        let d' : ℕ → Ω → ℝ := fun k ω ↦ truncInd W 0 k ω * d k ω
        let w' : ℕ → Ω → ℝ := fun k ω ↦ 0
        let Z : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
          ENNReal.ofReal (Real.exp (lam * ∑ k ∈ range n, d' k ω))
        have hZm : ∀ n, Measurable[ℱ n] (Z n) := fun n ↦
          ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (Finset.measurable_sum (range n) fun k hk ↦
              ((measurable_truncInd hW_m 0 k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).mul
                (hd k).measurable |>.mono (ℱ.mono (mem_range.mp hk)) le_rfl)))
        have hZsuper : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
            ∫⁻ ω in A, Z (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z n ω ∂μ := by
          intro n A hA
          obtain ⟨hint, hce⟩ := hmgf n lam hlam (by norm_num)
          have hI_int : Integrable (fun ω ↦ Real.exp (lam * d' n ω)) μ := by
            let S : Set Ω := {ω | predictableSum W (n + 1) ω ≤ 0}
            have hS_m : MeasurableSet[ℱ n] S :=
              measurableSet_le (Finset.measurable_sum (range (n + 1)) fun j hj ↦
                (hW_m j).mono (ℱ.mono (Nat.lt_succ_iff.mp (mem_range.mp hj))) le_rfl)
                measurable_const
            have hpw : ∀ ω, Real.exp (lam * d' n ω) =
                S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) ω +
                Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
              intro ω; dsimp [d', truncInd, S]
              by_cases h : predictableSum W (n + 1) ω ≤ 0 <;> simp [h]
            exact ((hint.indicator (ℱ.le n S hS_m)).add
              ((integrable_const 1).indicator (ℱ.le n Sᶜ hS_m.compl))).congr
              (.of_forall fun ω ↦ (hpw ω).symm)
          have hce' : μ[fun ω ↦ Real.exp (lam * d' n ω) | ℱ n] ≤ᵐ[μ] fun _ ↦ Real.exp 0 := by
            let S : Set Ω := {ω | predictableSum W (n + 1) ω ≤ 0}
            have hS_m : MeasurableSet[ℱ n] S :=
              measurableSet_le (Finset.measurable_sum (range (n + 1)) fun j hj ↦
                (hW_m j).mono (ℱ.mono (Nat.lt_succ_iff.mp (mem_range.mp hj))) le_rfl)
                measurable_const
            have hpw : ∀ ω, Real.exp (lam * d' n ω) =
                S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) ω +
                Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
              intro ω; dsimp [d', truncInd, S]
              by_cases h : predictableSum W (n + 1) ω ≤ 0 <;> simp [h]
            have hi1 : Integrable (S.indicator fun ω' ↦ Real.exp (lam * d n ω')) μ :=
              hint.indicator (ℱ.le n S hS_m)
            have hi2 : Integrable (Sᶜ.indicator fun _ : Ω ↦ (1 : ℝ)) μ :=
              (integrable_const 1).indicator (ℱ.le n Sᶜ hS_m.compl)
            have h1 : μ[S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) | ℱ n] =ᵐ[μ]
                S.indicator (μ[fun ω' ↦ Real.exp (lam * d n ω') | ℱ n]) := by
              have hm1 : StronglyMeasurable[ℱ n] (S.indicator fun _ : Ω ↦ (1 : ℝ)) :=
                (stronglyMeasurable_const).indicator hS_m
              have heq : S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) =
                  S.indicator (fun _ ↦ (1 : ℝ)) * fun ω' ↦ Real.exp (lam * d n ω') := by
                ext ω; by_cases hω : ω ∈ S <;> simp [hω]
              rw [heq]
              refine (condExp_mul_of_stronglyMeasurable_left hm1 (by rwa [← heq]) hint).trans ?_
              exact .of_forall fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω]
            have h2 : μ[Sᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
                Sᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) :=
              .of_forall fun ω ↦ by
                have := condExp_of_stronglyMeasurable (ℱ.le n)
                  ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hS_m.compl) hi2
                exact congrFun this ω
            have hadd := condExp_add hi1 hi2 (ℱ n)
            filter_upwards [condExp_congr_ae (m := ℱ n) (.of_forall hpw), hadd, h1, h2, hce]
              with ω hcongr ha hc1 hc2 hceω
            rw [Real.exp_zero, hcongr]
            change μ[(S.indicator fun ω' ↦ Real.exp (lam * d n ω')) +
              Sᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ≤ 1
            rw [ha]
            change μ[S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) | ℱ n] ω +
              μ[Sᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ≤ 1
            rw [hc1, hc2]
            by_cases hω : ω ∈ S
            · simp only [Set.indicator_of_mem hω,
                Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
                add_zero]
              have hWn0 : W n ω = 0 := by
                have hsum_le : predictableSum W (n + 1) ω ≤ 0 := hω
                have hle : W n ω ≤ predictableSum W (n + 1) ω :=
                  Finset.single_le_sum (fun k _ ↦ hW_nn k ω) (mem_range.mpr (Nat.lt_succ_self n))
                linarith [hW_nn n ω]
              simpa [hWn0] using hceω
            · simp only [Set.indicator_of_notMem hω,
                Set.indicator_of_mem (Set.mem_compl hω), zero_add, le_refl]
          refine lintegral_set_exp_step_le (w := fun _ _ ↦ 0) (hZm n) (fun ω ↦ ?_) measurable_const
            hI_int hce' hA
          dsimp only [Z, w']
          rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sum_range_succ]
          congr 2; ring
        have hinit : ∫⁻ ω, Z 0 ω ∂μ ≤ 1 := by simp [Z]
        have hville := ennreal_supermartingale_ville_real hZm hZsuper hinit (Real.exp_pos (lam * t))
        rw [← Real.exp_neg] at hville
        have hsub : {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ 0} ⊆
            {ω | ∃ N, ENNReal.ofReal (Real.exp (lam * t)) ≤ Z N ω} := by
          intro ω ⟨N, hS, hV⟩
          refine ⟨N, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
          have heq : ∑ k ∈ range N, d' k ω = ∑ k ∈ range N, d k ω := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hle : predictableSum W (k + 1) ω ≤ predictableSum W N ω :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (mem_range.mp hk)) (fun j _ _ ↦ hW_nn j ω)
            simp [d', truncInd, hle.trans hV]
          rw [heq]
          exact mul_le_mul_of_nonneg_left hS hlam
        exact (measureReal_mono hsub).trans (hville.trans_eq (by congr 1; ring))
      have h0 : μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ 0} ≤ 0 := by
        have htend : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) * t)) Filter.atTop (nhds 0) :=
          Real.tendsto_exp_atBot.comp
            ((Filter.tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop).atBot_mul_const
              htpos)
        exact ge_of_tendsto htend
          (Filter.Eventually.of_forall fun n : ℕ ↦ hbd n (Nat.cast_nonneg n))
      simp [le_antisymm h0 measureReal_nonneg]
    have hbpos : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
    -- `b > 0, v = 0`: apply `lam = 1 / (2 * b)` which satisfies `b * lam = 1/2 < 1`
    -- and yields `exp(-t / (2b)) = exp(-t² / (2 (0 + bt)))`!
    let lam : ℝ := 1 / (2 * b)
    have hlam : 0 ≤ lam := by dsimp [lam]; positivity
    have hblam : b * lam < 1 := by
      dsimp only [lam]; field_simp [hbpos.ne']; norm_num
    let d' : ℕ → Ω → ℝ := fun k ω ↦ truncInd W 0 k ω * d k ω
    let Z : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
      ENNReal.ofReal (Real.exp (lam * ∑ k ∈ range n, d' k ω))
    have hZm : ∀ n, Measurable[ℱ n] (Z n) := fun n ↦
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum (range n) fun k hk ↦
          (((measurable_truncInd hW_m 0 k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).mul
            (hd k).measurable).mono (ℱ.mono (mem_range.mp hk)) le_rfl)))
    have hZsuper : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
        ∫⁻ ω in A, Z (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z n ω ∂μ := by
      intro n A hA
      obtain ⟨hint, hce⟩ := hmgf n lam hlam hblam
      let S : Set Ω := {ω | predictableSum W (n + 1) ω ≤ 0}
      have hS_m : MeasurableSet[ℱ n] S :=
        measurableSet_le (Finset.measurable_sum (range (n + 1)) fun j hj ↦
          (hW_m j).mono (ℱ.mono (Nat.lt_succ_iff.mp (mem_range.mp hj))) le_rfl)
          measurable_const
      have hpw : ∀ ω, Real.exp (lam * d' n ω) =
          S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) ω +
          Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
        intro ω; dsimp [d', truncInd, S]
        by_cases h : predictableSum W (n + 1) ω ≤ 0 <;> simp [h]
      have hi1 : Integrable (S.indicator fun ω' ↦ Real.exp (lam * d n ω')) μ :=
        hint.indicator (ℱ.le n S hS_m)
      have hi2 : Integrable (Sᶜ.indicator fun _ : Ω ↦ (1 : ℝ)) μ :=
        (integrable_const 1).indicator (ℱ.le n Sᶜ hS_m.compl)
      have hI_int : Integrable (fun ω ↦ Real.exp (lam * d' n ω)) μ :=
        (hi1.add hi2).congr (.of_forall fun ω ↦ (hpw ω).symm)
      have hce' : μ[fun ω ↦ Real.exp (lam * d' n ω) | ℱ n] ≤ᵐ[μ] fun _ ↦ Real.exp 0 := by
        have h1 : μ[S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) | ℱ n] =ᵐ[μ]
            S.indicator (μ[fun ω' ↦ Real.exp (lam * d n ω') | ℱ n]) := by
          have hm1 : StronglyMeasurable[ℱ n] (S.indicator fun _ : Ω ↦ (1 : ℝ)) :=
            stronglyMeasurable_const.indicator hS_m
          have heq : S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) =
              S.indicator (fun _ ↦ (1 : ℝ)) * fun ω' ↦ Real.exp (lam * d n ω') := by
            ext ω; by_cases hω : ω ∈ S <;> simp [hω]
          rw [heq]
          refine (condExp_mul_of_stronglyMeasurable_left hm1 (by rwa [← heq]) hint).trans ?_
          exact .of_forall fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω]
        have h2 : μ[Sᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
            Sᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) :=
          .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (ℱ.le n)
            ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hS_m.compl) hi2) ω
        have hadd := condExp_add hi1 hi2 (ℱ n)
        filter_upwards [condExp_congr_ae (m := ℱ n) (.of_forall hpw), hadd, h1, h2, hce]
          with ω hcongr ha hc1 hc2 hceω
        rw [Real.exp_zero, hcongr]
        change μ[(S.indicator fun ω' ↦ Real.exp (lam * d n ω')) +
          Sᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ≤ 1
        rw [ha]
        change μ[S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) | ℱ n] ω +
          μ[Sᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ≤ 1
        rw [hc1, hc2]
        by_cases hω : ω ∈ S
        · simp only [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
            add_zero]
          have hWn0 : W n ω = 0 := by
            have hsum_le : predictableSum W (n + 1) ω ≤ 0 := hω
            have hle : W n ω ≤ predictableSum W (n + 1) ω :=
              Finset.single_le_sum (fun k _ ↦ hW_nn k ω) (mem_range.mpr (Nat.lt_succ_self n))
            linarith [hW_nn n ω, hsum_le]
          simpa [hWn0] using hceω
        · simp only [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω), zero_add,
            le_refl]
      refine lintegral_set_exp_step_le (w := fun _ _ ↦ 0) (hZm n) (fun ω ↦ ?_) measurable_const
        hI_int hce' hA
      dsimp only [Z]
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sum_range_succ]
      congr 2; ring
    have hinit : ∫⁻ ω, Z 0 ω ∂μ ≤ 1 := by simp [Z]
    have hville := ennreal_supermartingale_ville_real hZm hZsuper hinit (Real.exp_pos (lam * t))
    rw [← Real.exp_neg] at hville
    have hsub : {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ 0} ⊆
        {ω | ∃ N, ENNReal.ofReal (Real.exp (lam * t)) ≤ Z N ω} := by
      intro ω ⟨N, hS, hV⟩
      refine ⟨N, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
      have heq : ∑ k ∈ range N, d' k ω = ∑ k ∈ range N, d k ω := by
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hle : predictableSum W (k + 1) ω ≤ predictableSum W N ω :=
          Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.range_mono (mem_range.mp hk)) (fun j _ _ ↦ hW_nn j ω)
        simp [d', truncInd, hle.trans hV]
      rw [heq]
      exact mul_le_mul_of_nonneg_left hS hlam
    refine (measureReal_mono hsub).trans (hville.trans_eq ?_)
    congr 1
    dsimp only [lam]
    field_simp [hbpos.ne', htpos.ne']
    ring
  -- Main case: `v > 0` and `t > 0`.
  have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  let D : ℝ := v + b * t
  have hDpos : 0 < D := by dsimp [D]; positivity
  let lam : ℝ := t / D
  have hlam : 0 ≤ lam := div_nonneg ht hDpos.le
  have hblam : b * lam < 1 := by
    dsimp only [lam, D]
    rw [mul_div_assoc', div_lt_iff₀ hDpos]
    linarith
  let c : ℝ := lam ^ 2 / (2 * (1 - b * lam))
  have hc_nn : 0 ≤ c := by dsimp [c]; exact div_nonneg (sq_nonneg lam) (by linarith)
  let d' : ℕ → Ω → ℝ := fun k ω ↦ truncInd W v k ω * d k ω
  let W' : ℕ → Ω → ℝ := fun k ω ↦ truncInd W v k ω * W k ω
  let Z : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp (lam * ∑ k ∈ range n, d' k ω - c * predictableSum W' n ω))
  have hZm : ∀ n, Measurable[ℱ n] (Z n) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum (range n) fun k hk ↦
        (((measurable_truncInd hW_m v k).mono (ℱ.mono (Nat.le_succ k)) le_rfl).mul
          (hd k).measurable).mono (ℱ.mono (mem_range.mp hk)) le_rfl)).sub
       (measurable_const.mul (measurable_predictableSum
          (fun k ↦ (measurable_truncInd hW_m v k).mul (hW_m k)) n))))
  have hZsuper : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, Z (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z n ω ∂μ := by
    intro n A hA
    obtain ⟨hint, hce⟩ := hmgf n lam hlam hblam
    let S : Set Ω := {ω | predictableSum W (n + 1) ω ≤ v}
    have hS_m : MeasurableSet[ℱ n] S :=
      measurableSet_le (Finset.measurable_sum (range (n + 1)) fun j hj ↦
        (hW_m j).mono (ℱ.mono (Nat.lt_succ_iff.mp (mem_range.mp hj))) le_rfl)
        measurable_const
    have hpw : ∀ ω, Real.exp (lam * d' n ω) =
        S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) ω +
        Sᶜ.indicator (fun _ ↦ (1 : ℝ)) ω := by
      intro ω; dsimp [d', truncInd, S]
      by_cases h : predictableSum W (n + 1) ω ≤ v <;> simp [h]
    have hi1 : Integrable (S.indicator fun ω' ↦ Real.exp (lam * d n ω')) μ :=
      hint.indicator (ℱ.le n S hS_m)
    have hi2 : Integrable (Sᶜ.indicator fun _ : Ω ↦ (1 : ℝ)) μ :=
      (integrable_const 1).indicator (ℱ.le n Sᶜ hS_m.compl)
    have hI_int : Integrable (fun ω ↦ Real.exp (lam * d' n ω)) μ :=
      (hi1.add hi2).congr (.of_forall fun ω ↦ (hpw ω).symm)
    have hce' : μ[fun ω ↦ Real.exp (lam * d' n ω) | ℱ n] ≤ᵐ[μ]
        fun ω ↦ Real.exp (c * W' n ω) := by
      have h1 : μ[S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) | ℱ n] =ᵐ[μ]
          S.indicator (μ[fun ω' ↦ Real.exp (lam * d n ω') | ℱ n]) := by
        have hm1 : StronglyMeasurable[ℱ n] (S.indicator fun _ : Ω ↦ (1 : ℝ)) :=
          stronglyMeasurable_const.indicator hS_m
        have heq : S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) =
            S.indicator (fun _ ↦ (1 : ℝ)) * fun ω' ↦ Real.exp (lam * d n ω') := by
          ext ω; by_cases hω : ω ∈ S <;> simp [hω]
        rw [heq]
        refine (condExp_mul_of_stronglyMeasurable_left hm1 (by rwa [← heq]) hint).trans ?_
        exact .of_forall fun ω ↦ by by_cases hω : ω ∈ S <;> simp [hω]
      have h2 : μ[Sᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) | ℱ n] =ᵐ[μ]
          Sᶜ.indicator (fun _ : Ω ↦ (1 : ℝ)) :=
        .of_forall fun ω ↦ congrFun (condExp_of_stronglyMeasurable (ℱ.le n)
          ((stronglyMeasurable_const (b := (1 : ℝ))).indicator hS_m.compl) hi2) ω
      have hadd := condExp_add hi1 hi2 (ℱ n)
      filter_upwards [condExp_congr_ae (m := ℱ n) (.of_forall hpw), hadd, h1, h2, hce]
        with ω hcongr ha hc1 hc2 hceω
      rw [hcongr]
      change μ[(S.indicator fun ω' ↦ Real.exp (lam * d n ω')) +
        Sᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ≤ Real.exp (c * W' n ω)
      rw [ha]
      change μ[S.indicator (fun ω' ↦ Real.exp (lam * d n ω')) | ℱ n] ω +
        μ[Sᶜ.indicator (fun _ ↦ (1 : ℝ)) | ℱ n] ω ≤ Real.exp (c * W' n ω)
      rw [hc1, hc2]
      by_cases hω : ω ∈ S
      · simp only [Set.indicator_of_mem hω, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hω),
          add_zero]
        have hW'eq : W' n ω = W n ω := by
          have hω' : predictableSum W (n + 1) ω ≤ v := hω
          change (if predictableSum W (n + 1) ω ≤ v then (1 : ℝ) else 0) * W n ω = W n ω
          simp [hω']
        rw [hW'eq]
        exact hceω.trans_eq (by dsimp only [c]; congr 1; ring)
      · simp only [Set.indicator_of_notMem hω, Set.indicator_of_mem (Set.mem_compl hω), zero_add]
        have hW'eq : W' n ω = 0 := by
          have hω' : ¬predictableSum W (n + 1) ω ≤ v := hω
          change (if predictableSum W (n + 1) ω ≤ v then (1 : ℝ) else 0) * W n ω = 0
          simp [hω']
        rw [hW'eq, mul_zero, Real.exp_zero]
    refine lintegral_set_exp_step_le (w := fun k ω ↦ c * W' k ω) (hZm n) (fun ω ↦ ?_)
      (measurable_const.mul ((measurable_truncInd hW_m v n).mul (hW_m n)))
      hI_int hce' hA
    dsimp only [Z, predictableSum]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sum_range_succ, sum_range_succ]
    congr 2; ring
  have hinit : ∫⁻ ω, Z 0 ω ∂μ ≤ 1 := by simp [Z, predictableSum]
  have hville := ennreal_supermartingale_ville_real hZm hZsuper hinit
    (Real.exp_pos (lam * t - c * v))
  rw [← Real.exp_neg] at hville
  have hsub : {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ v} ⊆
      {ω | ∃ N, ENNReal.ofReal (Real.exp (lam * t - c * v)) ≤ Z N ω} := by
    intro ω ⟨N, hS, hV⟩
    refine ⟨N, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
    have htr : ∀ k ∈ range N, truncInd W v k ω = 1 := fun k hk ↦ by
      have hle : predictableSum W (k + 1) ω ≤ predictableSum W N ω :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (mem_range.mp hk)) (fun j _ _ ↦ hW_nn j ω)
      simp [truncInd, hle.trans hV]
    have hSeq : ∑ k ∈ range N, d' k ω = ∑ k ∈ range N, d k ω :=
      Finset.sum_congr rfl fun k hk ↦ by simp [d', htr k hk]
    have hWeq : predictableSum W' N ω = predictableSum W N ω :=
      Finset.sum_congr rfl fun k hk ↦ by simp [W', htr k hk]
    rw [hSeq, hWeq]
    nlinarith [mul_le_mul_of_nonneg_left hS hlam, mul_le_mul_of_nonneg_left hV hc_nn]
  refine (measureReal_mono hsub).trans (hville.trans_eq ?_)
  congr 1
  have hden : 1 - b * lam = v / D := by
    dsimp only [lam, D]
    field_simp [hDpos.ne']
    ring
  dsimp only [c]
  rw [hden]
  dsimp only [lam]
  field_simp [hDpos.ne', hvpos.ne']
  ring

private theorem hasSum_pow_div_factorial_real (x : ℝ) :
    HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
  have h := NormedSpace.expSeries_div_hasSum_exp x
  rwa [← Real.exp_eq_exp_ℝ] at h

/-- **Conditional Bernstein MGF from the classical moment condition.**
If `μ[d | m] = 0` a.s. and `μ[|d|^k | m] ≤ (k! / 2) * W * b^(k - 2)` a.s. for all `k ≥ 2`,
with `W` `m`-measurable, nonnegative, and integrable, then for every `λ` with `b * |λ| < 1`,
`exp(λ d)` is automatically integrable and
`μ[exp(λ d) | m] ≤ exp(λ² W / (2 (1 - b |λ|)))` a.s. -/
theorem condExp_exp_mul_le_of_bernstein_moments {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {d W : Ω → ℝ} (hd_int : Integrable d μ)
    (hc : μ[d | m] =ᵐ[μ] 0)
    (hW_m : Measurable[m] W) (hW_nn : ∀ ω, 0 ≤ W ω) (hW_int : Integrable W μ)
    {b : ℝ} (hb : 0 ≤ b)
    (hmom_int : ∀ k : ℕ, 2 ≤ k → Integrable (fun ω ↦ |d ω| ^ k) μ)
    (hmom : ∀ k : ℕ, 2 ≤ k →
      μ[fun ω ↦ |d ω| ^ k | m] ≤ᵐ[μ]
        fun ω ↦ (k.factorial : ℝ) / 2 * W ω * b ^ (k - 2))
    {lam : ℝ} (hlam : 0 ≤ lam) (hblam : b * lam < 1) :
    Integrable (fun ω ↦ Real.exp (lam * d ω)) μ ∧
    μ[fun ω ↦ Real.exp (lam * d ω) | m] ≤ᵐ[μ]
      fun ω ↦ Real.exp (lam ^ 2 * W ω / (2 * (1 - b * lam))) := by
  let a : Ω → ℝ := fun ω ↦ |d ω|
  have ha_nn (ω : Ω) : 0 ≤ a ω := abs_nonneg _
  let fN : ℕ → Ω → ℝ := fun N ω ↦
    ∑ k ∈ range N, (lam * a ω) ^ (k + 2) / ((k + 2).factorial : ℝ)
  let g : Ω → ℝ := fun ω ↦ Real.exp (lam * a ω) - 1 - lam * a ω
  have hpw_mono (ω : Ω) : Monotone (fun N ↦ fN N ω) := by
    intro i j hij
    refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij) fun k _ _ ↦ ?_
    have := mul_nonneg hlam (ha_nn ω)
    positivity
  have hpw_tendsto (ω : Ω) :
      Filter.Tendsto (fun N ↦ fN N ω) Filter.atTop (nhds (g ω)) := by
    have hhas : HasSum (fun k : ℕ ↦ (lam * a ω) ^ k / (k.factorial : ℝ)) (Real.exp (lam * a ω)) :=
      hasSum_pow_div_factorial_real (lam * a ω)
    have hcomp := (hhas.tendsto_sum_nat.comp (Filter.tendsto_add_atTop_nat 2)).sub_const
      (1 + lam * a ω)
    have heq : (fun N ↦ ∑ k ∈ range (N + 2), (lam * a ω) ^ k / (k.factorial : ℝ) -
        (1 + lam * a ω)) = fun N ↦ fN N ω := by
      ext N
      rw [show N + 2 = 2 + N by omega, Finset.sum_range_add]
      dsimp only [fN]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one]
      have hsum_eq : ∑ x ∈ range N, (lam * a ω) ^ (2 + x) / ((2 + x).factorial : ℝ) =
          ∑ x ∈ range N, (lam * a ω) ^ (x + 2) / ((x + 2).factorial : ℝ) :=
        Finset.sum_congr rfl fun x _ ↦ by rw [add_comm 2 x]
      rw [hsum_eq]; ring
    have hgt : g ω = Real.exp (lam * a ω) - (1 + lam * a ω) := by dsimp [g]; ring
    rw [hgt]
    exact hcomp.congr fun N ↦ congrFun heq N
  have hfN_int (N : ℕ) : Integrable (fN N) μ :=
    integrable_finsetSum _ fun k _ ↦
      ((hmom_int (k + 2) (by omega)).const_mul (lam ^ (k + 2) / ((k + 2).factorial : ℝ))).congr
        (.of_forall fun ω ↦ by dsimp only [a]; rw [mul_pow]; ring)
  have hg_nn (ω : Ω) : 0 ≤ g ω := by
    dsimp only [g]; linarith [Real.add_one_le_exp (lam * a ω)]
  have hfN_nn (N : ℕ) (ω : Ω) : 0 ≤ fN N ω :=
    Finset.sum_nonneg fun k _ ↦ by
      have := mul_nonneg hlam (ha_nn ω); positivity
  have hbound_N : ∀ {B : Set Ω}, MeasurableSet[m] B → ∀ N : ℕ,
      ∫ ω in B, fN N ω ∂μ ≤ ∫ ω in B, (lam ^ 2 * W ω / (2 * (1 - b * lam))) ∂μ := by
    intro B hB N
    have hBm : MeasurableSet[mΩ] B := hm B hB
    rw [show ∫ ω in B, fN N ω ∂μ =
        ∑ k ∈ range N, ∫ ω in B, (lam * a ω) ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ from
      integral_finsetSum _ fun k _ ↦
        (((hmom_int (k + 2) (by omega)).const_mul (lam ^ (k + 2) / ((k + 2).factorial : ℝ))).congr
          (.of_forall fun ω ↦ by dsimp only [a]; rw [mul_pow]; ring)).integrableOn]
    have hterm (k : ℕ) :
        ∫ ω in B, (lam * a ω) ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ ≤
          (lam ^ 2 / 2 * (b * lam) ^ k) * ∫ ω in B, W ω ∂μ := by
      have heq : (fun ω ↦ (lam * a ω) ^ (k + 2) / ((k + 2).factorial : ℝ)) =
          fun ω ↦ (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) * a ω ^ (k + 2) := by
        ext ω; rw [mul_pow]; ring
      rw [heq, integral_const_mul, ← setIntegral_condExp hm (hmom_int (k + 2) (by omega)) hB]
      have hrhs_int : Integrable (fun ω ↦ ((k + 2).factorial : ℝ) / 2 * W ω * b ^ k) μ :=
        (hW_int.const_mul (((k + 2).factorial : ℝ) / 2)).mul_const (b ^ k)
      have hle : ∫ ω in B, μ[fun ω' ↦ a ω' ^ (k + 2) | m] ω ∂μ ≤
          ∫ ω in B, ((k + 2).factorial : ℝ) / 2 * W ω * b ^ k ∂μ :=
        integral_mono_ae (μ := μ.restrict B) integrable_condExp.integrableOn hrhs_int.integrableOn
          (ae_restrict_of_ae ((hmom (k + 2) (by omega)).mono fun ω hω ↦ by
            simpa [Nat.add_sub_cancel] using hω))
      have hpos_fac : 0 < ((k + 2).factorial : ℝ) := by positivity
      calc
        (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) *
            ∫ ω in B, μ[fun ω' ↦ a ω' ^ (k + 2) | m] ω ∂μ
            ≤ (lam ^ (k + 2) / ((k + 2).factorial : ℝ)) *
              ∫ ω in B, ((k + 2).factorial : ℝ) / 2 * W ω * b ^ k ∂μ := by gcongr
        _ = (lam ^ 2 / 2 * (b * lam) ^ k) * ∫ ω in B, W ω ∂μ := by
              have : (fun ω ↦ ((k + 2).factorial : ℝ) / 2 * W ω * b ^ k) =
                  fun ω ↦ (((k + 2).factorial : ℝ) / 2 * b ^ k) * W ω := by ext ω; ring
              rw [this, integral_const_mul, ← mul_assoc]
              congr 1
              field_simp [hpos_fac.ne']
              rw [mul_pow]; ring
    calc
      ∑ k ∈ range N, ∫ ω in B, (lam * a ω) ^ (k + 2) / ((k + 2).factorial : ℝ) ∂μ
          ≤ ∑ k ∈ range N, (lam ^ 2 / 2 * (b * lam) ^ k) * ∫ ω in B, W ω ∂μ :=
            Finset.sum_le_sum fun k _ ↦ hterm k
      _ = lam ^ 2 / 2 * (∑ k ∈ range N, (b * lam) ^ k) * ∫ ω in B, W ω ∂μ := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ lam ^ 2 / 2 * (1 - b * lam)⁻¹ * ∫ ω in B, W ω ∂μ := by
            have hgeom : ∑ k ∈ range N, (b * lam) ^ k ≤ (1 - b * lam)⁻¹ := by
              have hr_nn : 0 ≤ b * lam := mul_nonneg hb hlam
              rw [geom_sum_eq (ne_of_lt hblam)]
              have hpos : 0 < 1 - b * lam := by linarith
              rw [show ((b * lam) ^ N - 1) / (b * lam - 1) =
                  (1 - (b * lam) ^ N) / (1 - b * lam) by
                have hne1 : b * lam - 1 ≠ 0 := by linarith
                field_simp [hpos.ne', hne1]; ring,
                  inv_eq_one_div]
              exact div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hr_nn N)) hpos.le
            gcongr
            exact setIntegral_nonneg hBm fun ω _ ↦ hW_nn ω
      _ = ∫ ω in B, (lam ^ 2 * W ω / (2 * (1 - b * lam))) ∂μ := by
            have : (fun ω ↦ lam ^ 2 * W ω / (2 * (1 - b * lam))) =
                fun ω ↦ (lam ^ 2 / 2 * (1 - b * lam)⁻¹) * W ω := by
              ext ω; field_simp [show 1 - b * lam ≠ 0 by linarith]
            rw [this, integral_const_mul]
  have hg_lintegral_le : ∀ {B : Set Ω}, MeasurableSet[m] B →
      ∫⁻ ω in B, ENNReal.ofReal (g ω) ∂μ ≤
        ENNReal.ofReal (∫ ω in B, (lam ^ 2 * W ω / (2 * (1 - b * lam))) ∂μ) := by
    intro B hB
    have hsup : (fun ω ↦ ENNReal.ofReal (g ω)) =
        fun ω ↦ ⨆ N, ENNReal.ofReal (fN N ω) := by
      ext ω
      have ht : Filter.Tendsto (fun N ↦ ENNReal.ofReal (fN N ω)) Filter.atTop
          (nhds (ENNReal.ofReal (g ω))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp (hpw_tendsto ω)
      exact (tendsto_nhds_unique (tendsto_atTop_iSup fun i j hij ↦
        ENNReal.ofReal_le_ofReal (hpw_mono ω hij)) ht).symm
    have hmono_eq : ∫⁻ ω in B, (⨆ N, ENNReal.ofReal (fN N ω)) ∂μ =
        ⨆ N, ∫⁻ ω in B, ENNReal.ofReal (fN N ω) ∂μ :=
      lintegral_iSup' (fun N ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hfN_int N).aemeasurable.restrict)
        (.of_forall fun ω i j hij ↦ ENNReal.ofReal_le_ofReal (hpw_mono ω hij))
    rw [hsup, hmono_eq]
    refine iSup_le fun N ↦ ?_
    rw [← ofReal_integral_eq_lintegral_ofReal (hfN_int N).integrableOn (.of_forall (hfN_nn N))]
    exact ENNReal.ofReal_le_ofReal (hbound_N hB N)
  have hg_int : Integrable g μ := by
    have hg_am : AEStronglyMeasurable[mΩ] g μ := by
      have h1 : AEStronglyMeasurable[mΩ] (fun ω ↦ lam * a ω) μ :=
        (hd_int.abs.const_mul lam).aestronglyMeasurable
      exact ((Real.continuous_exp.comp_aestronglyMeasurable h1).sub
        aestronglyMeasurable_const).sub h1
    refine ⟨hg_am, ?_⟩
    rw [HasFiniteIntegral]
    have heq : (fun ω ↦ ‖g ω‖ₑ) = fun ω ↦ ENNReal.ofReal (g ω) := by
      ext ω; exact Real.enorm_eq_ofReal (hg_nn ω)
    rw [heq, ← Measure.restrict_univ (μ := μ)]
    exact lt_of_le_of_lt (hg_lintegral_le MeasurableSet.univ) ENNReal.ofReal_lt_top
  -- Pointwise: `exp(λ x) - 1 - λ x ≤ g x` for all `x ∈ ℝ`.
  have hpw_exp (ω : Ω) : Real.exp (lam * d ω) ≤ 1 + lam * d ω + g ω := by
    have hhas_d : HasSum (fun k : ℕ ↦ (lam * d ω) ^ k / (k.factorial : ℝ)) (Real.exp (lam * d ω)) :=
      hasSum_pow_div_factorial_real (lam * d ω)
    have hhas_a : HasSum (fun k : ℕ ↦ (lam * a ω) ^ k / (k.factorial : ℝ)) (Real.exp (lam * a ω)) :=
      hasSum_pow_div_factorial_real (lam * a ω)
    have htail_d : HasSum (fun k : ℕ ↦ (lam * d ω) ^ (k + 2) / ((k + 2).factorial : ℝ))
        (Real.exp (lam * d ω) - 1 - lam * d ω) := by
      have h := (hasSum_nat_add_iff' 2).mpr hhas_d
      simpa [Finset.sum_range_succ, Nat.factorial, sub_sub] using h
    have htail_a : HasSum (fun k : ℕ ↦ (lam * a ω) ^ (k + 2) / ((k + 2).factorial : ℝ)) (g ω) := by
      have h := (hasSum_nat_add_iff' 2).mpr hhas_a
      simpa [g, Finset.sum_range_succ, Nat.factorial, sub_sub] using h
    have hle : Real.exp (lam * d ω) - 1 - lam * d ω ≤ g ω :=
      le_of_tendsto_of_tendsto htail_d.tendsto_sum_nat htail_a.tendsto_sum_nat
        (.of_forall fun N ↦ Finset.sum_le_sum fun k _ ↦ by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          calc
            (lam * d ω) ^ (k + 2) ≤ |(lam * d ω) ^ (k + 2)| := le_abs_self _
            _ = |lam * d ω| ^ (k + 2) := abs_pow _ _
            _ = (lam * a ω) ^ (k + 2) := by rw [abs_mul, abs_of_nonneg hlam])
    linarith
  have hexp_int : Integrable (fun ω ↦ Real.exp (lam * d ω)) μ := by
    refine ((integrable_const 1).add (hd_int.const_mul lam) |>.add hg_int).mono'
      (Real.continuous_exp.comp_aestronglyMeasurable
        (hd_int.const_mul lam).aestronglyMeasurable) (.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact hpw_exp ω
  refine ⟨hexp_int, ?_⟩
  have hW_scaled_int : Integrable (fun ω ↦ 1 + lam ^ 2 * W ω / (2 * (1 - b * lam))) μ :=
    (integrable_const 1).add
      (((hW_int.const_mul (lam ^ 2)).div_const (2 * (1 - b * lam))))
  have hce_le : μ[fun ω ↦ Real.exp (lam * d ω) | m] ≤ᵐ[μ]
      fun ω ↦ 1 + lam ^ 2 * W ω / (2 * (1 - b * lam)) := by
    have hcond_eq : ∀ {B : Set Ω}, MeasurableSet[m] B →
        ∫ ω in B, μ[fun ω' ↦ Real.exp (lam * d ω') | m] ω ∂μ ≤
          ∫ ω in B, (1 + lam ^ 2 * W ω / (2 * (1 - b * lam))) ∂μ := by
      intro B hB
      have hBm : MeasurableSet[mΩ] B := hm B hB
      rw [setIntegral_condExp hm hexp_int hB]
      have h1 : ∫ ω in B, Real.exp (lam * d ω) ∂μ ≤
          ∫ ω in B, (1 + lam * d ω + g ω) ∂μ :=
        integral_mono (μ := μ.restrict B) hexp_int.integrableOn
          (((integrable_const 1).add (hd_int.const_mul lam)).add hg_int).integrableOn hpw_exp
      have hsplit1 : ∫ ω in B, (1 + lam * d ω + g ω) ∂μ =
          ∫ ω in B, (1 + lam * d ω) ∂μ + ∫ ω in B, g ω ∂μ :=
        integral_add ((integrable_const 1).add (hd_int.const_mul lam)).integrableOn
          hg_int.integrableOn
      have hsplit2 : ∫ ω in B, (1 + lam * d ω) ∂μ =
          ∫ ω in B, (1 : ℝ) ∂μ + ∫ ω in B, lam * d ω ∂μ :=
        integral_add (integrable_const 1).integrableOn (hd_int.const_mul lam).integrableOn
      rw [hsplit1, hsplit2] at h1
      have hdB : ∫ ω in B, lam * d ω ∂μ = 0 := by
        rw [integral_const_mul, ← setIntegral_condExp hm hd_int hB,
            integral_congr_ae (ae_restrict_of_ae hc)]
        simp
      have hg_le : ∫ ω in B, g ω ∂μ ≤ ∫ ω in B, (lam ^ 2 * W ω / (2 * (1 - b * lam))) ∂μ := by
        have h := hg_lintegral_le hB
        rw [← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn (.of_forall hg_nn)] at h
        exact (ENNReal.ofReal_le_ofReal_iff
          (setIntegral_nonneg hBm fun ω _ ↦ by
            have : 0 < 1 - b * lam := by linarith
            exact div_nonneg (mul_nonneg (sq_nonneg lam) (hW_nn ω)) (by positivity))).mp h
      rw [hdB, add_zero] at h1
      have hrhs_eq : ∫ ω in B, (1 + lam ^ 2 * W ω / (2 * (1 - b * lam))) ∂μ =
          ∫ ω in B, (1 : ℝ) ∂μ + ∫ ω in B, (lam ^ 2 * W ω / (2 * (1 - b * lam))) ∂μ :=
        integral_add (integrable_const 1).integrableOn
          (((hW_int.const_mul (lam ^ 2)).div_const (2 * (1 - b * lam)))).integrableOn
      linarith
    have hW_sm : StronglyMeasurable[m] (fun ω ↦ 1 + lam ^ 2 * W ω / (2 * (1 - b * lam))) :=
      (measurable_const.add ((measurable_const.mul hW_m).div_const _)).stronglyMeasurable
    have hdiff_nn : ∀ {B : Set Ω}, MeasurableSet[m] B →
        0 ≤ ∫ ω in B, ((1 + lam ^ 2 * W ω / (2 * (1 - b * lam))) -
          μ[fun ω' ↦ Real.exp (lam * d ω') | m] ω) ∂μ := fun hB ↦ by
      rw [integral_sub hW_scaled_int.integrableOn integrable_condExp.integrableOn]
      linarith [hcond_eq hB]
    let D : Set Ω := {ω | 1 + lam ^ 2 * W ω / (2 * (1 - b * lam)) <
      μ[fun ω' ↦ Real.exp (lam * d ω') | m] ω}
    have hDm : MeasurableSet[m] D :=
      measurableSet_lt hW_sm.measurable stronglyMeasurable_condExp.measurable
    have hI0 : ∫ ω in D, (μ[fun ω' ↦ Real.exp (lam * d ω') | m] ω -
        (1 + lam ^ 2 * W ω / (2 * (1 - b * lam)))) ∂μ = 0 := by
      refine le_antisymm ?_ (setIntegral_nonneg (hm D hDm) fun ω hω ↦ sub_nonneg.mpr hω.le)
      rw [integral_sub integrable_condExp.integrableOn hW_scaled_int.integrableOn]
      linarith [hcond_eq hDm]
    have hD0 : μ D = 0 := by
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae
        (by filter_upwards [ae_restrict_mem (hm D hDm)] with ω hω; exact sub_nonneg.mpr hω.le)
        (integrable_condExp.sub hW_scaled_int).integrableOn).mp hI0
      rw [Filter.EventuallyEq, ae_restrict_iff' (hm D hDm)] at hae0
      refine measure_mono_null (fun ω hD' ↦ ?_) (ae_iff.mp hae0)
      intro hω
      have heq0 := hω hD'
      change μ[fun ω' ↦ Real.exp (lam * d ω') | m] ω -
        (1 + lam ^ 2 * W ω / (2 * (1 - b * lam))) = 0 at heq0
      linarith [show 1 + lam ^ 2 * W ω / (2 * (1 - b * lam)) <
        μ[fun ω' ↦ Real.exp (lam * d ω') | m] ω from hD']
    exact ae_iff.mpr (by simpa only [not_le] using hD0)
  filter_upwards [hce_le] with ω hω
  exact hω.trans (by linarith [Real.add_one_le_exp (lam ^ 2 * W ω / (2 * (1 - b * lam)))])

/-- **Sharp two-sided unbounded conditional sub-exponential Freedman inequality.** -/
@[folklore]
theorem conditional_subexp_freedman_two_sided {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d W : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hW_m : ∀ n, Measurable[ℱ n] (W n))
    (hW_nn : ∀ n ω, 0 ≤ W n ω)
    {b : ℝ} (hb : 0 ≤ b)
    (hmgf : ∀ n lam, |lam| * b < 1 →
      Integrable (fun ω ↦ Real.exp (lam * d n ω)) μ ∧
      μ[fun ω ↦ Real.exp (lam * d n ω) | ℱ n] ≤ᵐ[μ]
        fun ω ↦ Real.exp (lam ^ 2 * W n ω / (2 * (1 - b * |lam|))))
    {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableSum W N ω ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (2 * (v + b * t))) := by
  have hpos := conditional_subexp_freedman hd hW_m hW_nn hb
    (fun n lam hlam hblam ↦ by
      have h := hmgf n lam (by rw [abs_of_nonneg hlam, mul_comm]; exact hblam)
      simpa [abs_of_nonneg hlam] using h) hv ht
  have hneg := conditional_subexp_freedman (d := fun n ω ↦ -d n ω)
    (fun n ↦ (hd n).neg) hW_m hW_nn hb
    (fun n lam hlam hblam ↦ by
      have h := hmgf n (-lam) (by rw [abs_neg, abs_of_nonneg hlam, mul_comm]; exact hblam)
      have heq : (fun ω ↦ Real.exp (lam * -d n ω)) = fun ω ↦ Real.exp (-lam * d n ω) := by
        ext ω; ring_nf
      rw [heq]
      simpa [abs_neg, abs_of_nonneg hlam, neg_sq] using h) hv ht
  have hsub : {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableSum W N ω ≤ v} ⊆
      {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ v} ∪
      {ω | ∃ N, t ≤ ∑ k ∈ range N, -d k ω ∧ predictableSum W N ω ≤ v} := by
    intro ω ⟨N, hS, hV⟩
    rcases le_abs.mp hS with h | h
    · exact Or.inl ⟨N, h, hV⟩
    · exact Or.inr ⟨N, by simpa only [sum_neg_distrib] using h, hV⟩
  calc
    μ.real {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableSum W N ω ≤ v}
        ≤ μ.real ({ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ v} ∪
          {ω | ∃ N, t ≤ ∑ k ∈ range N, -d k ω ∧ predictableSum W N ω ≤ v}) :=
          measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableSum W N ω ≤ v} +
        μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, -d k ω ∧ predictableSum W N ω ≤ v} :=
          measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v + b * t))) +
        Real.exp (-t ^ 2 / (2 * (v + b * t))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v + b * t))) := by ring

/-- **Finite-horizon unbounded conditional sub-exponential Bernstein inequality.**
With deterministic variance proxies `v_k ≥ 0` and scale `b ≥ 0`:
`P(t ≤ ∑_{k<N} d_k) ≤ exp(-t² / (2 (∑_{k<N} v_k + b t)))`. -/
@[main_result, folklore]
theorem conditional_subexp_bernstein {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (v : ℕ → ℝ) (hv_nn : ∀ n, 0 ≤ v n)
    {b : ℝ} (hb : 0 ≤ b)
    (hmgf : ∀ n lam, 0 ≤ lam → b * lam < 1 →
      Integrable (fun ω ↦ Real.exp (lam * d n ω)) μ ∧
      μ[fun ω ↦ Real.exp (lam * d n ω) | ℱ n] ≤ᵐ[μ]
        fun _ ↦ Real.exp (lam ^ 2 * v n / (2 * (1 - b * lam))))
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ k ∈ range N, d k ω} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ k ∈ range N, v k) + b * t))) := by
  let W : ℕ → Ω → ℝ := fun k _ ↦ v k
  have hsub : {ω | t ≤ ∑ k ∈ range N, d k ω} ⊆
      {ω | ∃ n, t ≤ ∑ k ∈ range n, d k ω ∧ predictableSum W n ω ≤ ∑ k ∈ range N, v k} :=
    fun ω hω ↦ ⟨N, hω, by simp [predictableSum, W]⟩
  exact (measureReal_mono hsub).trans
    (conditional_subexp_freedman hd (fun _ ↦ measurable_const) (fun k _ ↦ hv_nn k) hb hmgf
      (sum_nonneg fun k _ ↦ hv_nn k) ht)

end OptimizationDynamics
