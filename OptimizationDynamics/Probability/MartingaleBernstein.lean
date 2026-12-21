/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
public import Mathlib.Probability.Moments.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance

/-! # Variance-sensitive concentration from original martingale differences

Native conditional expectation and the native second-order exponential remainder
control bounded increments using their original conditional second moments.
The exponential parameter is restricted by the original increment bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Original boundedness and conditional centering derive the exponential
estimate with the original conditional second moment as a random function. -/
theorem condExp_exp_mul_le_condExp_sq {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X : Ω → ℝ} (hX : AEStronglyMeasurable[mΩ] X μ) (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C) (hc : μ[X | m] =ᵐ[μ] 0)
    {t : ℝ} (ht : |t| * C ≤ 1) :
    μ[fun ω ↦ Real.exp (t * X ω) | m] ≤ᵐ[μ]
      fun ω ↦ Real.exp (μ[fun ω ↦ (X ω) ^ 2 | m] ω * t ^ 2) := by
  have hi : Integrable X μ := .of_bound hX C hC
  have hLp : MemLp X 2 μ := .of_bound hX C hC
  have hi2 : Integrable (fun ω ↦ (X ω) ^ 2) μ := hLp.integrable_sq
  have hiE : Integrable (fun ω ↦ Real.exp (t * X ω)) μ :=
    integrable_exp_mul_of_mem_Icc hX.aemeasurable (by
      filter_upwards [hC] with ω hω
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hω))
  have hpoint : (fun ω ↦ Real.exp (t * X ω)) ≤ᵐ[μ]
      fun ω ↦ 1 + t * X ω + t ^ 2 * (X ω) ^ 2 := by
    filter_upwards [hC] with ω hω
    have htx : |t * X ω| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left
        (by simpa only [Real.norm_eq_abs] using hω) (abs_nonneg t)).trans ht
    have hrem := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le htx)).2
    nlinarith [hrem]
  have hadd := condExp_add ((integrable_const (1 : ℝ)).add (hi.const_mul t))
    (hi2.const_mul (t ^ 2)) m
  have hadd' := condExp_add (integrable_const (1 : ℝ)) (hi.const_mul t) m
  have hscale := condExp_smul (μ := μ) t X m
  have hscale2 := condExp_smul (μ := μ) (t ^ 2) (fun ω ↦ (X ω) ^ 2) m
  have hone := condExp_const (μ := μ) hm (1 : ℝ)
  filter_upwards [condExp_mono hiE
    (((integrable_const (1 : ℝ)).add (hi.const_mul t)).add (hi2.const_mul (t ^ 2))) hpoint,
    hadd, hadd', hscale, hscale2, hc] with ω hω ha hb hs hs2 hcω
  change μ[fun ω ↦ Real.exp (t * X ω) | m] ω ≤
    μ[fun ω ↦ 1 + t * X ω + t ^ 2 * (X ω) ^ 2 | m] ω at hω
  change μ[fun ω ↦ 1 + t * X ω + t ^ 2 * (X ω) ^ 2 | m] ω =
    μ[fun ω ↦ 1 + t * X ω | m] ω + μ[fun ω ↦ t ^ 2 * (X ω) ^ 2 | m] ω at ha
  change μ[fun ω ↦ 1 + t * X ω | m] ω =
    μ[fun _ ↦ (1 : ℝ) | m] ω + μ[fun ω ↦ t * X ω | m] ω at hb
  change μ[fun ω ↦ t * X ω | m] ω = t * μ[X | m] ω at hs
  change μ[fun ω ↦ t ^ 2 * (X ω) ^ 2 | m] ω =
    t ^ 2 * μ[fun ω ↦ (X ω) ^ 2 | m] ω at hs2
  rw [ha, hb, hone, hs, hs2, hcω] at hω
  simp only [Pi.zero_apply, mul_zero, add_zero] at hω
  refine hω.trans ?_
  linarith [Real.add_one_le_exp (μ[fun ω ↦ (X ω) ^ 2 | m] ω * t ^ 2)]

/-- An original bounded centered increment and its original conditional second
moment derive a conditional exponential estimate for small parameters. -/
theorem condExp_exp_mul_le_of_bounded_centered {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {X : Ω → ℝ} (hX : AEStronglyMeasurable[mΩ] X μ) (C : ℝ≥0)
    (hC : ∀ᵐ ω ∂μ, ‖X ω‖ ≤ C) (hc : μ[X | m] =ᵐ[μ] 0)
    (v : ℝ≥0) (hv : μ[fun ω ↦ (X ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ (v : ℝ))
    {t : ℝ} (ht : |t| * C ≤ 1) :
    μ[fun ω ↦ Real.exp (t * X ω) | m] ≤ᵐ[μ] fun _ ↦ Real.exp ((v : ℝ) * t ^ 2) := by
  filter_upwards [condExp_exp_mul_le_condExp_sq hm hX C hC hc ht, hv] with ω hω hvω
  exact hω.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hvω (sq_nonneg t)))

/-- The sum's exponential moment is controlled by the original conditional
second moments on the parameter interval given by the original increment bound. -/
theorem bounded_martingale_difference_local_mgf {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v : ℕ → ℝ≥0)
    (hv : ∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ (v n : ℝ))
    {t : ℝ} (ht : |t| * C ≤ 1) (N : ℕ) :
    Integrable (fun ω ↦ Real.exp (t * ∑ n ∈ range N, d n ω)) μ ∧
      mgf (fun ω ↦ ∑ n ∈ range N, d n ω) μ t ≤
        Real.exp ((∑ n ∈ range N, (v n : ℝ)) * t ^ 2) := by
  let A (n : ℕ) (ω : Ω) := ∑ k ∈ range n, d k ω
  have hsm (n : ℕ) : StronglyMeasurable[ℱ n] (A n) :=
    (range n).stronglyMeasurable_fun_sum fun k hk ↦ (hd k).mono (ℱ.mono (mem_range.mp hk))
  have hbound (n : ℕ) : ∀ᵐ ω ∂μ, ‖A n ω‖ ≤ (n : ℝ) * C := by
    filter_upwards [ae_all_iff.mpr hC] with ω hω
    calc
      ‖A n ω‖ ≤ ∑ k ∈ range n, ‖d k ω‖ := norm_sum_le _ _
      _ ≤ ∑ _k ∈ range n, (C : ℝ) := sum_le_sum fun k _ ↦ hω k
      _ = (n : ℝ) * C := by simp
  have hI (n : ℕ) : Integrable (fun ω ↦ Real.exp (t * A n ω)) μ :=
    integrable_exp_mul_of_mem_Icc ((hsm n).mono (ℱ.le n)).measurable.aemeasurable (by
      filter_upwards [hbound n] with ω hω
      exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hω))
  have hcond (n : ℕ) : μ[fun ω ↦ Real.exp (t * d n ω) | ℱ n] ≤ᵐ[μ]
      fun _ ↦ Real.exp ((v n : ℝ) * t ^ 2) :=
    condExp_exp_mul_le_of_bounded_centered (ℱ.le n)
      ((hd n).mono (ℱ.le (n + 1))).aestronglyMeasurable C (hC n) (hc n) (v n) (hv n) ht
  refine ⟨hI N, ?_⟩
  change mgf (A N) μ t ≤ _
  induction N with
  | zero => simp [A, mgf]
  | succ N ih =>
    have he (ω : Ω) : Real.exp (t * A (N + 1) ω) =
        Real.exp (t * A N ω) * Real.exp (t * d N ω) := by
      simp only [A, sum_range_succ, mul_add, Real.exp_add]
    have hiD : Integrable (fun ω ↦ Real.exp (t * d N ω)) μ :=
      integrable_exp_mul_of_mem_Icc
        ((hd N).mono (ℱ.le (N + 1))).measurable.aemeasurable (by
          filter_upwards [hC N] with ω hω
          exact abs_le.mp (by simpa only [Real.norm_eq_abs] using hω))
    have hiP : Integrable ((fun ω ↦ Real.exp (t * A N ω)) *
        fun ω ↦ Real.exp (t * d N ω)) μ := (hI (N + 1)).congr (.of_forall he)
    have hmeas : StronglyMeasurable[ℱ N] (fun ω ↦ Real.exp (t * A N ω)) :=
      Real.continuous_exp.comp_stronglyMeasurable (stronglyMeasurable_const.mul (hsm N))
    have hpull := condExp_mul_of_stronglyMeasurable_left hmeas hiP hiD
    calc
      mgf (A (N + 1)) μ t = ∫ ω, Real.exp (t * A N ω) * Real.exp (t * d N ω) ∂μ :=
        integral_congr_ae (.of_forall he)
      _ = ∫ ω, μ[(fun ω ↦ Real.exp (t * A N ω)) *
          fun ω ↦ Real.exp (t * d N ω) | ℱ N] ω ∂μ :=
        (integral_condExp (ℱ.le N)).symm
      _ ≤ ∫ ω, Real.exp (t * A N ω) * Real.exp ((v N : ℝ) * t ^ 2) ∂μ := by
        apply integral_mono_ae integrable_condExp ((hI N).mul_const _)
        filter_upwards [hpull, hcond N] with ω h₁ h₂
        change _ ≤ Real.exp (t * A N ω) * Real.exp ((v N : ℝ) * t ^ 2)
        rw [h₁]
        exact mul_le_mul_of_nonneg_left h₂ (Real.exp_pos _).le
      _ = mgf (A N) μ t * Real.exp ((v N : ℝ) * t ^ 2) := integral_mul_const _ _
      _ ≤ Real.exp ((∑ k ∈ range N, (v k : ℝ)) * t ^ 2) *
          Real.exp ((v N : ℝ) * t ^ 2) :=
        mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp ((∑ k ∈ range (N + 1), (v k : ℝ)) * t ^ 2) := by
        rw [← Real.exp_add, sum_range_succ]
        congr 1
        ring


/-- A Bernstein upper tail using original boundedness, conditional centering and
conditional second moments. The constants are conservative. -/
@[folklore]
theorem bounded_martingale_difference_bernstein_upper_tail
    {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v : ℕ → ℝ≥0)
    (hv : ∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ (v n : ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ ∑ n ∈ range N, d n ω} ≤
      Real.exp (-ε ^ 2 / (4 * ∑ n ∈ range N, (v n : ℝ) + 2 * (C : ℝ) * ε)) := by
  let V : ℝ := ∑ n ∈ range N, (v n : ℝ)
  have hV : 0 ≤ V := sum_nonneg fun n _ ↦ (v n).coe_nonneg
  let D := 2 * V + (C : ℝ) * ε
  have hD0 : 0 ≤ D := by positivity
  have hden : 4 * V + 2 * (C : ℝ) * ε = 2 * D := by dsimp only [D]; ring
  change μ.real {ω | ε ≤ ∑ n ∈ range N, d n ω} ≤
    Real.exp (-ε ^ 2 / (4 * V + 2 * (C : ℝ) * ε))
  rw [hden]
  by_cases hz : D = 0
  · simpa only [hz, mul_zero, div_zero, Real.exp_zero] using
      (measureReal_le_one (μ := μ) (s := {ω | ε ≤ ∑ n ∈ range N, d n ω}))
  have hD : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hz)
  let t := ε / D
  have ht : 0 ≤ t := div_nonneg hε hD.le
  have htc : |t| * C ≤ 1 := by
    rw [abs_of_nonneg ht]
    dsimp only [t]
    rw [div_mul_eq_mul_div, div_le_iff₀ hD]
    dsimp only [D]
    nlinarith
  obtain ⟨hint, hmgf⟩ := bounded_martingale_difference_local_mgf hd hc C hC v hv htc N
  have heq : -ε ^ 2 / (2 * D) - (-t * ε + V * t ^ 2) =
      ε ^ 2 * (C : ℝ) * ε / (2 * D ^ 2) := by
    dsimp only [t]
    field_simp
    dsimp only [D]
    ring
  have hexp : -t * ε + V * t ^ 2 ≤ -ε ^ 2 / (2 * D) := by
    have hp : 0 ≤ -ε ^ 2 / (2 * D) - (-t * ε + V * t ^ 2) := by
      rw [heq]
      positivity
    linarith
  calc
    μ.real {ω | ε ≤ ∑ n ∈ range N, d n ω} ≤
        Real.exp (-t * ε) * mgf (fun ω ↦ ∑ n ∈ range N, d n ω) μ t :=
      measure_ge_le_exp_mul_mgf ε ht hint
    _ ≤ Real.exp (-t * ε) * Real.exp (V * t ^ 2) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t * ε + V * t ^ 2) := (Real.exp_add _ _).symm
    _ ≤ Real.exp (-ε ^ 2 / (2 * D)) := Real.exp_le_exp.mpr hexp

/-- **Two-sided Bernstein concentration for bounded martingale differences.**
The original conditional second moments, rather than squared increment bounds,
control the variance term. Original boundedness and centering derive every
exponential-moment estimate used in this bound. -/
@[main_result, folklore]
theorem bounded_martingale_difference_bernstein {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (v : ℕ → ℝ≥0)
    (hv : ∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ (v n : ℝ))
    (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ n ∈ range N, d n ω|} ≤
      2 * Real.exp (-ε ^ 2 / (4 * ∑ n ∈ range N, (v n : ℝ) + 2 * (C : ℝ) * ε)) := by
  have hcneg (n : ℕ) : μ[fun ω ↦ -d n ω | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_neg (μ := μ) (d n) (ℱ n), hc n] with ω h₁ h₂
    change μ[fun ω ↦ -d n ω | ℱ n] ω = 0
    change μ[fun ω ↦ -d n ω | ℱ n] ω = -μ[d n | ℱ n] ω at h₁
    rw [h₁, h₂]
    simp only [Pi.zero_apply, neg_zero]
  have hneg := bounded_martingale_difference_bernstein_upper_tail
    (d := fun n ω ↦ -d n ω)
    (fun n ↦ (hd n).neg) hcneg C (by simpa only [norm_neg] using hC) v
    (by simpa only [neg_sq] using hv) N hε
  have hpos := bounded_martingale_difference_bernstein_upper_tail hd hc C hC v hv N hε
  have hsub : {ω | ε ≤ |∑ n ∈ range N, d n ω|} ⊆
      {ω | ε ≤ ∑ n ∈ range N, d n ω} ∪ {ω | ε ≤ ∑ n ∈ range N, -d n ω} := by
    intro ω hω
    change ε ≤ ∑ n ∈ range N, d n ω ∨ ε ≤ ∑ n ∈ range N, -d n ω
    rw [sum_neg_distrib]
    exact le_abs.mp hω
  calc
    μ.real {ω | ε ≤ |∑ n ∈ range N, d n ω|} ≤
        μ.real ({ω | ε ≤ ∑ n ∈ range N, d n ω} ∪
          {ω | ε ≤ ∑ n ∈ range N, -d n ω}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ε ≤ ∑ n ∈ range N, d n ω} +
        μ.real {ω | ε ≤ ∑ n ∈ range N, -d n ω} := measureReal_union_le _ _
    _ ≤ Real.exp (-ε ^ 2 / (4 * ∑ n ∈ range N, (v n : ℝ) + 2 * (C : ℝ) * ε)) +
        Real.exp (-ε ^ 2 / (4 * ∑ n ∈ range N, (v n : ℝ) + 2 * (C : ℝ) * ε)) :=
      add_le_add hpos hneg
    _ = _ := by ring

end OptimizationDynamics
