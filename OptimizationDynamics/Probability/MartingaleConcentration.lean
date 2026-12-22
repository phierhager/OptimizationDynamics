/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Moments.SubGaussian
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Moments.SubGaussian
import OptimizationDynamics.Probability.ConditionalSubgaussian

/-! # Finite-horizon concentration from original bounded martingale differences

The existing conditional Hoeffding lemma, the existing successor-indexed
conditional sub-Gaussian sum theorem, and the existing two-sided tail bound
derive concentration from original adaptedness, centering and boundedness.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}

/-- Original bounded conditionally centered increments derive the sum's native
sub-Gaussian property, with the proxy given by the original horizon and bound. -/
theorem bounded_martingale_difference_sum_mgf
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (N : ℕ) :
    HasSubgaussianMGF (fun ω ↦ ∑ n ∈ range N, d n ω) ((N : ℝ≥0) * C ^ 2) μ := by
  have hcond (n : ℕ) : HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (d n) (C ^ 2) μ :=
    hasCondSubgaussianMGF_of_abs_le_of_condExp_eq_zero (ℱ.le n)
      ((hd n).mono (ℱ.le (n + 1))).aemeasurable
      (by simpa only [Real.norm_eq_abs] using hC n) (hc n)
  simpa only [sum_const, card_range, nsmul_eq_mul] using
    hasSubgaussianMGF_sum_range_of_conditional_succ hd hcond N

/-- **Two-sided Azuma–Hoeffding for original bounded martingale differences.**
Native future adaptedness, conditional centering and an original a.e. norm bound
derive the actual sum's probability bound. Independence and a supplied moment-
generating-function estimate are unnecessary. -/
@[main_result, folklore]
theorem bounded_martingale_difference_concentration
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) (N : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    μ.real {ω | ε ≤ |∑ n ∈ range N, d n ω|} ≤
      2 * Real.exp (-ε ^ 2 / (2 * (N : ℝ) * (C : ℝ) ^ 2)) := by
  simpa only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_natCast, mul_assoc] using
    (bounded_martingale_difference_sum_mgf hd hc C hC N).measureReal_abs_ge_le hε

end OptimizationDynamics
