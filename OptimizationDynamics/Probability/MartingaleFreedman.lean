/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Martingale.Basic
import OptimizationDynamics.Foundations.Probability.Martingale.Ville
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.MartingaleBernstein

/-! # Exponential supermartingales with the original predictable variance

The original bounded, conditionally centered increments construct the native
exponential supermartingale. Its compensator is the sum of the original native
conditional second moments, without deterministic variance certificates.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- The accumulated original conditional second moments through the horizon. -/
noncomputable def predictableVariance (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ n ∈ range N, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω

/-- The exponential process compensated by the actual predictable variance. -/
noncomputable def varianceExponential (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (t : ℝ) (N : ℕ) (ω : Ω) : ℝ :=
  Real.exp (t * (∑ n ∈ range N, d n ω) - t ^ 2 * predictableVariance μ ℱ d N ω)

/-- The existing original predictable variance has the native one-step sum identity. -/
theorem predictableVariance_succ (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    predictableVariance μ ℱ d (n + 1) ω = predictableVariance μ ℱ d n ω +
      μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω := by
  simp only [predictableVariance, sum_range_succ]

/-- The actual accumulated native conditional second moments are adapted. -/
theorem stronglyMeasurable_predictableVariance (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (n : ℕ) :
    StronglyMeasurable[ℱ n] (predictableVariance μ ℱ d n) :=
  (range n).stronglyMeasurable_fun_sum fun k hk ↦
    (stronglyMeasurable_condExp (μ := μ) (m := ℱ k) (f := fun ω ↦ (d k ω) ^ 2)).mono
      (ℱ.mono (Nat.le_of_lt (mem_range.mp hk)))

/-- Native conditional positivity gives nonnegativity of the actual predictable variance. -/
theorem predictableVariance_nonneg (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ predictableVariance μ ℱ d n ω := by
  have hq (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω ↦ (d k ω) ^ 2 | ℱ k] ω :=
    condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (d k ω))
  filter_upwards [ae_all_iff.mpr hq] with ω hω
  exact sum_nonneg fun k _ ↦ hω k

/-- Original increment bounds control the actual native conditional square at
each step; no supplied conditional variance bound is needed. -/
theorem bounded_condExp_sq_bounds (μ : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → ℝ) (C : ℝ≥0) (hC : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω ↦ (X ω) ^ 2 | m] ω ∧
      μ[fun ω ↦ (X ω) ^ 2 | m] ω ≤ (C : ℝ) ^ 2 := by
  apply (condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (X ω))).and
  apply condExp_le_nonneg_const (sq_nonneg (C : ℝ))
  filter_upwards [hC] with ω hω
  simpa only [Real.norm_eq_abs, sq_abs] using pow_le_pow_left₀ (norm_nonneg _) hω 2

/-- Original boundedness controls the existing predictable variance at all
horizons on one full-measure set. -/
theorem predictableVariance_bounds (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)
    (d : ℕ → Ω → ℝ) (C : ℝ≥0) (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, ∀ n, 0 ≤ predictableVariance μ ℱ d n ω ∧
      predictableVariance μ ℱ d n ω ≤ (n : ℝ) * (C : ℝ) ^ 2 := by
  filter_upwards [ae_all_iff.mpr (fun n ↦ bounded_condExp_sq_bounds μ (ℱ n) (d n) C (hC n))]
    with ω hω
  intro n
  constructor
  · exact sum_nonneg fun k _ ↦ (hω k).1
  · calc
      _ ≤ ∑ _k ∈ range n, (C : ℝ) ^ 2 := sum_le_sum fun k _ ↦ (hω k).2
      _ = _ := by simp

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}

/-- Original boundedness and native conditional centering construct the actual
native exponential supermartingale with its original predictable variance. -/
theorem bounded_martingale_difference_exponential_supermartingale
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) {t : ℝ} (ht : |t| * C ≤ 1) :
    Supermartingale (varianceExponential μ ℱ d t) ℱ μ := by
  let A (n : ℕ) (ω : Ω) := ∑ k ∈ range n, d k ω
  let V := predictableVariance μ ℱ d
  let c (n : ℕ) := μ[fun ω ↦ (d n ω) ^ 2 | ℱ n]
  have hsmA (n : ℕ) : StronglyMeasurable[ℱ n] (A n) :=
    (range n).stronglyMeasurable_fun_sum fun k hk ↦ (hd k).mono (ℱ.mono (mem_range.mp hk))
  have hsmc (n : ℕ) : StronglyMeasurable[ℱ n] (c n) := stronglyMeasurable_condExp
  have hsmV (n : ℕ) : StronglyMeasurable[ℱ n] (V n) :=
    stronglyMeasurable_predictableVariance μ ℱ d n
  have hsm (n : ℕ) : StronglyMeasurable[ℱ n] (varianceExponential μ ℱ d t n) :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul (hsmA n)).sub (stronglyMeasurable_const.mul (hsmV n)))
  have hV0 (n : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ V n ω := predictableVariance_nonneg μ ℱ d n
  have hAb (n : ℕ) : ∀ᵐ ω ∂μ, ‖A n ω‖ ≤ (n : ℝ) * C := by
    filter_upwards [ae_all_iff.mpr hC] with ω hω
    calc
      ‖A n ω‖ ≤ ∑ k ∈ range n, ‖d k ω‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range n, (C : ℝ) := sum_le_sum fun k _ ↦ hω k
      _ = (n : ℝ) * C := by simp
  have hI (n : ℕ) : Integrable (varianceExponential μ ℱ d t n) μ := by
    refine .of_bound ((hsm n).mono (ℱ.le n)).aestronglyMeasurable
      (Real.exp (|t| * (n : ℝ) * C)) ?_
    filter_upwards [hV0 n, hAb n] with ω hv hω
    change ‖Real.exp (t * A n ω - t ^ 2 * V n ω)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    calc
      t * A n ω - t ^ 2 * V n ω ≤ t * A n ω := sub_le_self _ (by positivity)
      _ ≤ |t| * |A n ω| := by simpa only [abs_mul] using le_abs_self (t * A n ω)
      _ ≤ |t| * ((n : ℝ) * C) := mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using hω) (abs_nonneg t)
      _ = _ := by ring
  apply supermartingale_nat hsm hI
  intro n
  let G (ω : Ω) := Real.exp (t * A n ω - t ^ 2 * (V n ω + c n ω))
  have hG : StronglyMeasurable[ℱ n] G :=
    Real.continuous_exp.comp_stronglyMeasurable
      ((stronglyMeasurable_const.mul (hsmA n)).sub
        (stronglyMeasurable_const.mul ((hsmV n).add (hsmc n))))
  have he (ω : Ω) : varianceExponential μ ℱ d t (n + 1) ω =
      G ω * Real.exp (t * d n ω) := by
    rw [← Real.exp_add]
    simp only [varianceExponential, predictableVariance, A, V, c, sum_range_succ]
    congr 1
    ring
  have hiE : Integrable (fun ω ↦ Real.exp (t * d n ω)) μ :=
    integrable_exp_mul_of_mem_Icc ((hd n).mono (ℱ.le (n + 1))).measurable.aemeasurable (by
      filter_upwards [hC n] with ω hω
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hω))
  have hiP : Integrable (G * fun ω ↦ Real.exp (t * d n ω)) μ :=
    (hI (n + 1)).congr (.of_forall he)
  have hCE := (condExp_congr_ae (m := ℱ n) (.of_forall he)).trans
    (condExp_mul_of_stronglyMeasurable_left hG hiP hiE)
  have hlocal := condExp_exp_mul_le_condExp_sq (ℱ.le n)
    ((hd n).mono (ℱ.le (n + 1))).aestronglyMeasurable C (hC n) (hc n) ht
  filter_upwards [hCE, hlocal] with ω h₁ h₂
  change μ[varianceExponential μ ℱ d t (n + 1) | ℱ n] ω ≤ varianceExponential μ ℱ d t n ω
  change μ[varianceExponential μ ℱ d t (n + 1) | ℱ n] ω =
    G ω * μ[fun ω ↦ Real.exp (t * d n ω) | ℱ n] ω at h₁
  rw [h₁]
  calc
    G ω * μ[fun ω ↦ Real.exp (t * d n ω) | ℱ n] ω ≤
        G ω * Real.exp (c n ω * t ^ 2) := mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
    _ = varianceExponential μ ℱ d t n ω := by
      dsimp only [G, varianceExponential]
      rw [← Real.exp_add]
      congr 1
      ring


/-- The original bounded differences control simultaneous crossing of a sum
threshold and a bound on their actual accumulated conditional second moments. -/
theorem bounded_martingale_difference_freedman_exponential
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v : ℝ≥0) (ε : ℝ)
    {t : ℝ} (ht : 0 ≤ t) (htC : |t| * C ≤ 1) :
    μ.real {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ v} ≤
      Real.exp (-t * ε + (v : ℝ) * t ^ 2) := by
  have hsuper := bounded_martingale_difference_exponential_supermartingale hd hc C hC htC
  have hville := hsuper.ville_inequality
    (fun n ω ↦ (Real.exp_pos _).le) (Real.exp_pos (t * ε - (v : ℝ) * t ^ 2))
  have hinit : (∫ ω, varianceExponential μ ℱ d t 0 ω ∂μ) = 1 := by
    simp [varianceExponential, predictableVariance]
  rw [hinit, one_div, ← Real.exp_neg] at hville
  have hsub : {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ v} ⊆
      {ω | ∃ N, Real.exp (t * ε - (v : ℝ) * t ^ 2) ≤ varianceExponential μ ℱ d t N ω} := by
    intro ω ⟨N, hS, hV⟩
    refine ⟨N, Real.exp_le_exp.mpr ?_⟩
    nlinarith [mul_le_mul_of_nonneg_left hS ht,
      mul_le_mul_of_nonneg_left hV (sq_nonneg t)]
  have hprob := (measureReal_mono hsub).trans hville
  convert hprob using 1
  congr 1
  ring

/-- **Time-uniform Freedman bound with the actual predictable variance.** Original
boundedness, future adaptedness and conditional centering derive a probability
bound for crossing the sum threshold at any time while the original accumulated
conditional second moments remain below `v`. Constants are conservative. -/
@[main_result, folklore]
theorem bounded_martingale_difference_freedman
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ v} ≤
      Real.exp (-ε ^ 2 / (4 * (v : ℝ) + 2 * (C : ℝ) * ε)) := by
  let D := 2 * (v : ℝ) + (C : ℝ) * ε
  have hD0 : 0 ≤ D := by positivity
  have hden : 4 * (v : ℝ) + 2 * (C : ℝ) * ε = 2 * D := by dsimp only [D]; ring
  rw [hden]
  by_cases hz : D = 0
  · simpa only [hz, mul_zero, div_zero, Real.exp_zero] using
      (measureReal_le_one (μ := μ) (s :=
        {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ v}))
  have hD : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hz)
  let t := ε / D
  have ht : 0 ≤ t := div_nonneg hε hD.le
  have htC : |t| * C ≤ 1 := by
    rw [abs_of_nonneg ht]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    dsimp only [D]
    nlinarith [v.coe_nonneg]
  have heq : -ε ^ 2 / (2 * D) - (-t * ε + (v : ℝ) * t ^ 2) =
      ε ^ 2 * (C : ℝ) * ε / (2 * D ^ 2) := by
    dsimp only [t]
    field_simp
    dsimp only [D]
    ring
  refine (bounded_martingale_difference_freedman_exponential hd hc C hC v ε ht htC).trans
    (Real.exp_le_exp.mpr ?_)
  have hp : 0 ≤ -ε ^ 2 / (2 * D) - (-t * ε + (v : ℝ) * t ^ 2) := by
    rw [heq]
    positivity
  linarith

/-- The two-sided time-uniform Freedman bound uses the same original predictable
variance for both signs of the original martingale sum. -/
@[folklore]
theorem bounded_martingale_difference_freedman_two_sided
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v : ℝ≥0) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ∃ N, ε ≤ |∑ n ∈ range N, d n ω| ∧ predictableVariance μ ℱ d N ω ≤ v} ≤
      2 * Real.exp (-ε ^ 2 / (4 * (v : ℝ) + 2 * (C : ℝ) * ε)) := by
  have hcneg (n : ℕ) : μ[fun ω ↦ -d n ω | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_neg (μ := μ) (d n) (ℱ n), hc n] with ω h₁ h₂
    change μ[fun ω ↦ -d n ω | ℱ n] ω = 0
    change μ[fun ω ↦ -d n ω | ℱ n] ω = -μ[d n | ℱ n] ω at h₁
    rw [h₁, h₂]
    simp only [Pi.zero_apply, neg_zero]
  have hVneg (N : ℕ) (ω : Ω) : predictableVariance μ ℱ (fun n ω ↦ -d n ω) N ω =
      predictableVariance μ ℱ d N ω := by simp only [predictableVariance, neg_sq]
  have hneg := bounded_martingale_difference_freedman (d := fun n ω ↦ -d n ω)
    (fun n ↦ (hd n).neg) hcneg C (by simpa only [norm_neg] using hC) v hε
  have hpos := bounded_martingale_difference_freedman hd hc C hC v hε
  have hsub : {ω | ∃ N, ε ≤ |∑ n ∈ range N, d n ω| ∧ predictableVariance μ ℱ d N ω ≤ v} ⊆
      {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ v} ∪
        {ω | ∃ N, ε ≤ ∑ n ∈ range N, -d n ω ∧
          predictableVariance μ ℱ (fun n ω ↦ -d n ω) N ω ≤ v} := by
    intro ω ⟨N, hS, hV⟩
    rcases le_abs.mp hS with h | h
    · exact Or.inl ⟨N, h, hV⟩
    · exact Or.inr ⟨N, by simpa only [sum_neg_distrib] using h, by simpa only [hVneg] using hV⟩
  calc
    μ.real {ω | ∃ N, ε ≤ |∑ n ∈ range N, d n ω| ∧ predictableVariance μ ℱ d N ω ≤ v} ≤
        μ.real ({ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ v} ∪
          {ω | ∃ N, ε ≤ ∑ n ∈ range N, -d n ω ∧
            predictableVariance μ ℱ (fun n ω ↦ -d n ω) N ω ≤ v}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ v} +
        μ.real {ω | ∃ N, ε ≤ ∑ n ∈ range N, -d n ω ∧
          predictableVariance μ ℱ (fun n ω ↦ -d n ω) N ω ≤ v} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (4 * (v : ℝ) + 2 * (C : ℝ) * ε)) +
        Real.exp (-ε ^ 2 / (4 * (v : ℝ) + 2 * (C : ℝ) * ε)) := add_le_add hpos hneg
    _ = _ := by ring

end OptimizationDynamics
