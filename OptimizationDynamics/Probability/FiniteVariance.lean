/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.Probability.FiniteKernelMatrix

/-! # Native variances of original finite transition rows

The existing native variance is exactly the original finite second moment minus
the square of the original finite mean. A finite maximum of those native row
variances supplies a nonnegative variance budget without a caller certificate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [MeasurableSpace S] [MeasurableSingletonClass S]
  {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)

/-- Native row variance equals the original finite second-moment expression. -/
theorem variance_toKernel (b : S → ℝ) (s : S) :
    variance b (toKernel hK s) = expectation (K s) (fun t ↦ (b t) ^ 2) -
      (expectation (K s) b) ^ 2 := by
  have hb : MemLp b 2 (toKernel hK s) := .of_bound
    (measurable_of_countable b).aestronglyMeasurable ‖b‖₊
    (.of_forall fun t ↦ norm_le_pi_norm b t)
  rw [variance_eq_sub hb, integral_toKernel hK s (b ^ 2), integral_toKernel hK s b]
  rfl

/-- The maximum native variance among the original transition rows. -/
noncomputable def rowVarianceBound (b : S → ℝ) : ℝ≥0 :=
  univ.sup fun s ↦ (variance b (toKernel hK s)).toNNReal

/-- Every original row variance is bounded by the constructed finite maximum. -/
theorem variance_toKernel_le_rowVarianceBound (b : S → ℝ) (s : S) :
    variance b (toKernel hK s) ≤ rowVarianceBound hK b := by
  calc
    _ ≤ ((variance b (toKernel hK s)).toNNReal : ℝ) := Real.le_coe_toNNReal _
    _ ≤ (rowVarianceBound hK b : ℝ) := by
      exact_mod_cast (le_sup (f := fun s ↦ (variance b (toKernel hK s)).toNNReal)
        (mem_univ s))

/-- The original finite variance expression has the same constructed budget. -/
theorem rowVariance_le_bound (b : S → ℝ) (s : S) :
    expectation (K s) (fun t ↦ (b t) ^ 2) - (expectation (K s) b) ^ 2 ≤
      rowVarianceBound hK b := by
  rw [← variance_toKernel hK b s]
  exact variance_toKernel_le_rowVarianceBound hK b s

/-- The constructed original row-variance maximum never exceeds the squared
supremum norm of the original observable. -/
theorem rowVarianceBound_le_norm_sq (b : S → ℝ) :
    (rowVarianceBound hK b : ℝ) ≤ ‖b‖ ^ 2 := by
  have hrow (s : S) : variance b (toKernel hK s) ≤ ‖b‖ ^ 2 := by
    rw [variance_toKernel]
    have hmoment : expectation (K s) (fun t ↦ (b t) ^ 2) ≤ ‖b‖ ^ 2 := by
      apply (expectation_mono (hK s) fun t ↦ ?_).trans_eq (expectation_const (hK s) _)
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (b t))
        (show |b t| ≤ ‖b‖ from norm_le_pi_norm b t) 2
    linarith [sq_nonneg (expectation (K s) b)]
  have hsup : rowVarianceBound hK b ≤ ‖b‖₊ ^ 2 := by
    change (univ.sup fun s ↦ (variance b (toKernel hK s)).toNNReal) ≤ ‖b‖₊ ^ 2
    apply Finset.sup_le
    intro s _hs
    apply Real.toNNReal_le_iff_le_coe.mpr
    simpa only [NNReal.coe_pow, coe_nnnorm] using hrow s
  exact_mod_cast hsup

end OptimizationDynamics.FiniteProbability
