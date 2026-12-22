/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Foundations.Probability.Moments.SubGaussian
import OptimizationDynamics.Meta.Provenance

/-!
# Hoeffding's inequality for sums with heterogeneous ranges

Let `X i`, `i ∈ s`, be independent real random variables with `X i ∈ [a i, b i]` almost surely;
their means may differ. Hoeffding's lemma makes the centered variables sub-Gaussian with proxies
`((b i - a i) / 2)²`, so the centered sum satisfies the two-sided bound
`P(ε ≤ |Σ_{i ∈ s} (X i - E X i)|) ≤ 2 exp(-2 ε² / Σ_{i ∈ s} (b i - a i)²)`
(`ProbabilityTheory.hoeffding_twoSided`). This is [hoeffding1963],
Theorem 2, (2.6), made two-sided by (1.4), for the sum `S - E S` (with `ε = n t`).

## Main results

* `ProbabilityTheory.hoeffding_twoSided`.

## References

* [hoeffding1963]
-/

@[expose] public section

open MeasureTheory Finset
open scoped NNReal

namespace ProbabilityTheory

variable {Ω ι : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Hoeffding's inequality with heterogeneous ranges.** Let the real random variables `X i`,
`i ∈ s`, be independent, with `X i ∈ [a i, b i]` almost surely. Then for `ε ≥ 0`,
`P(ε ≤ |Σ_{i ∈ s} (X i - E X i)|) ≤ 2 exp(-2 ε² / Σ_{i ∈ s} (b i - a i)²)`. This is
[hoeffding1963], Theorem 2, (2.6), for the sum, made two-sided by (1.4). -/
@[main_result, cite hoeffding1963 "Theorem 2, (2.6), with (1.4)"]
theorem hoeffding_twoSided [IsProbabilityMeasure μ]
    {X : ι → Ω → ℝ} (hind : iIndepFun X μ) {s : Finset ι} (hX : ∀ i ∈ s, AEMeasurable (X i) μ)
    {a b : ι → ℝ} (hab : ∀ i ∈ s, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (a i) (b i)) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ)|} ≤
      2 * Real.exp (-2 * ε ^ 2 / ∑ i ∈ s, (b i - a i) ^ 2) := by
  classical
  -- the centered variables, extended by `0` outside `s`
  set Y : ι → Ω → ℝ := fun i ω ↦ if i ∈ s then X i ω - ∫ x, X i x ∂μ else 0 with hY
  have hYind : iIndepFun Y μ := by
    refine hind.comp (fun i x ↦ if i ∈ s then x - ∫ y, X i y ∂μ else 0) fun i ↦ ?_
    by_cases hi : i ∈ s
    · simpa [hi] using measurable_id.sub_const _
    · simp [hi]
  have hYsub : ∀ i ∈ s, HasSubgaussianMGF (Y i) ((‖b i - a i‖₊ / 2) ^ 2) μ := fun i hi ↦ by
    simpa [hY, hi] using hasSubgaussianMGF_of_mem_Icc (hX i hi) (hab i hi)
  have h := (HasSubgaussianMGF.sum_of_iIndepFun hYind hYsub).measureReal_abs_ge_le hε
  have hsum : ∀ ω, ∑ i ∈ s, Y i ω = ∑ i ∈ s, (X i ω - ∫ x, X i x ∂μ) := fun ω ↦
    sum_congr rfl fun i hi ↦ by simp [hY, hi]
  simp_rw [hsum] at h
  refine h.trans (le_of_eq ?_)
  have hproxy : (2 * ((∑ i ∈ s, (‖b i - a i‖₊ / 2) ^ 2 : ℝ≥0) : ℝ)) =
      (∑ i ∈ s, (b i - a i) ^ 2) / 2 := by
    push_cast
    rw [mul_sum, sum_div]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [Real.norm_eq_abs, div_pow, sq_abs]
    ring
  rw [hproxy]
  congr 2
  rcases eq_or_ne (∑ i ∈ s, (b i - a i) ^ 2) 0 with h0 | h0
  · simp [h0]
  · field_simp

end ProbabilityTheory

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias _root_.ProbabilityTheory.measureReal_le_abs_sum_sub_integral_le_of_mem_Icc :=
  ProbabilityTheory.hoeffding_twoSided

end OptimizationDynamics
