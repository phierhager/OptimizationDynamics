/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.Recurrence
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Mean-square contraction of stochastic updates

A stochastic update rule (for instance stochastic pacing of a multiplier) replaces a
deterministic update `det`, which contracts towards the target `x⋆`
(`|det - x⋆| ≤ ρ |cur - x⋆|`), by a random update `next` that is unbiased given the past
(`μ[next - det | m] = 0`) with conditional variance at most `σ²`. The bias–variance
decomposition then gives the conditional recursion

`μ[(next - x⋆)² | m] ≤ ρ² (cur - x⋆)² + σ²`,

whose expectations satisfy `E[(x (t+1) - x⋆)²] ≤ ρ² E[(x t - x⋆)²] + σ²`; iterating,
`E[(x t - x⋆)²] ≤ (ρ²)ᵗ E[(x 0 - x⋆)²] + σ² / (1 - ρ²)` for `|ρ| < 1`: mean-square convergence
to a ball of radius `σ² / (1 - ρ²)`. This is the textbook stochastic-approximation recursion,
derived here from conditional expectations.

## Main results

* `OptimizationDynamics.integral_sub_sq_eq_add`, `OptimizationDynamics.integral_sub_sq_le`: the
  unconditional bias–variance decomposition and bound.
* `OptimizationDynamics.condExp_sub_sq_le`: the conditional bias–variance bound.
* `OptimizationDynamics.integral_le_sq_mul_integral_add_of_condExp_le`: the tower step.
* `OptimizationDynamics.stochasticContraction_mean_square_bound`: mean-square convergence to the
  `σ² / (1 - ρ²)` ball.

## References

* [robbins1951] for the stochastic-approximation recursion; [balseiro2019] for stochastic
  budget pacing.
-/

public section

open MeasureTheory

namespace OptimizationDynamics

variable {Ω : Type*} {m₀ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **Bias–variance decomposition.** For a probability measure, if `next - target` is integrable,
square integrable and centred, then
`∫ (next - x⋆)² = ∫ (next - target)² + (target - x⋆)²`. -/
theorem integral_sub_sq_eq_add [IsProbabilityMeasure μ] {next : Ω → ℝ} {target xStar : ℝ}
    (hint : Integrable (fun ω ↦ next ω - target) μ)
    (hint2 : Integrable (fun ω ↦ (next ω - target) ^ 2) μ)
    (hmean : ∫ ω, (next ω - target) ∂μ = 0) :
    ∫ ω, (next ω - xStar) ^ 2 ∂μ = ∫ ω, (next ω - target) ^ 2 ∂μ + (target - xStar) ^ 2 := by
  have hexp : (fun ω ↦ (next ω - xStar) ^ 2) = fun ω ↦ (next ω - target) ^ 2 +
      (2 * (target - xStar) * (next ω - target) + (target - xStar) ^ 2) := by
    funext ω; ring
  rw [hexp, integral_add hint2 ((hint.const_mul _).fun_add (integrable_const _)),
    integral_add (hint.const_mul _) (integrable_const _), integral_const_mul, hmean]
  simp

/-- **One stochastic pacing step in mean square.** If `next` is an unbiased random update of a
deterministic `target` with variance at most `σ²`, and `|target - x⋆| ≤ ρ d`, then
`∫ (next - x⋆)² ≤ ρ² d² + σ²`. -/
theorem integral_sub_sq_le [IsProbabilityMeasure μ] {next : Ω → ℝ} {target xStar d ρ σ2 : ℝ}
    (hint : Integrable (fun ω ↦ next ω - target) μ)
    (hint2 : Integrable (fun ω ↦ (next ω - target) ^ 2) μ)
    (hmean : ∫ ω, (next ω - target) ∂μ = 0) (hvar : ∫ ω, (next ω - target) ^ 2 ∂μ ≤ σ2)
    (hcontract : |target - xStar| ≤ ρ * d) :
    ∫ ω, (next ω - xStar) ^ 2 ∂μ ≤ ρ ^ 2 * d ^ 2 + σ2 := by
  rw [integral_sub_sq_eq_add hint hint2 hmean]
  have : (target - xStar) ^ 2 ≤ (ρ * d) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hcontract 2
  nlinarith

/-- **The tower step.** If `μ[Y | m] ≤ ρ² Z + σ²` almost everywhere with `Z` integrable, then
`∫ Y ≤ ρ² ∫ Z + σ²`. -/
theorem integral_le_sq_mul_integral_add_of_condExp_le [IsProbabilityMeasure μ]
    {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {Y Z : Ω → ℝ} {ρ σ2 : ℝ} (hZ : Integrable Z μ)
    (hcond : μ[Y | m] ≤ᵐ[μ] fun ω ↦ ρ ^ 2 * Z ω + σ2) :
    ∫ ω, Y ω ∂μ ≤ ρ ^ 2 * ∫ ω, Z ω ∂μ + σ2 := by
  calc ∫ ω, Y ω ∂μ = ∫ ω, (μ[Y | m]) ω ∂μ := (integral_condExp hm).symm
    _ ≤ ∫ ω, (ρ ^ 2 * Z ω + σ2) ∂μ :=
        integral_mono_ae integrable_condExp ((hZ.const_mul _).fun_add (integrable_const _)) hcond
    _ = ρ ^ 2 * ∫ ω, Z ω ∂μ + σ2 := by
        rw [integral_add (hZ.const_mul _) (integrable_const _), integral_const_mul]
        simp

/-- **Conditional bias–variance bound.** Let `det` be `m`-measurable (up to the constant `x⋆`)
and contract towards `x⋆`, `|det - x⋆| ≤ ρ |cur - x⋆|` a.e., and let `next` be conditionally
unbiased, `μ[next - det | m] = 0`, with conditional variance `μ[(next - det)² | m] ≤ σ²`. Then
`μ[(next - x⋆)² | m] ≤ ρ² (cur - x⋆)² + σ²` almost everywhere. -/
theorem condExp_sub_sq_le [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ m₀)
    {next det cur : Ω → ℝ} {xStar ρ σ2 : ℝ}
    (hdet : StronglyMeasurable[m] fun ω ↦ det ω - xStar)
    (hint : Integrable (fun ω ↦ next ω - det ω) μ)
    (hint2 : Integrable (fun ω ↦ (next ω - det ω) ^ 2) μ)
    (hcross : Integrable (fun ω ↦ 2 * (det ω - xStar) * (next ω - det ω)) μ)
    (hdet2 : Integrable (fun ω ↦ (det ω - xStar) ^ 2) μ)
    (hmean : μ[fun ω ↦ next ω - det ω | m] =ᵐ[μ] 0)
    (hvar : μ[fun ω ↦ (next ω - det ω) ^ 2 | m] ≤ᵐ[μ] fun _ ↦ σ2)
    (hcontract : ∀ᵐ ω ∂μ, |det ω - xStar| ≤ ρ * |cur ω - xStar|) :
    μ[fun ω ↦ (next ω - xStar) ^ 2 | m] ≤ᵐ[μ] fun ω ↦ ρ ^ 2 * (cur ω - xStar) ^ 2 + σ2 := by
  have hf : StronglyMeasurable[m] fun ω ↦ 2 * (det ω - xStar) :=
    stronglyMeasurable_const.mul hdet
  have hcross' : Integrable ((fun ω ↦ 2 * (det ω - xStar)) * fun ω ↦ next ω - det ω) μ := by
    simpa [Pi.mul_def, mul_assoc] using hcross
  -- the cross term has vanishing conditional expectation
  have hB : μ[(fun ω ↦ 2 * (det ω - xStar)) * fun ω ↦ next ω - det ω | m] =ᵐ[μ] 0 := by
    filter_upwards [condExp_mul_of_stronglyMeasurable_left hf hcross' hint, hmean] with ω h1 h2
    simp [h1, h2]
  have hexp : (fun ω ↦ (next ω - xStar) ^ 2) =
      ((fun ω ↦ (next ω - det ω) ^ 2) +
        (fun ω ↦ 2 * (det ω - xStar)) * fun ω ↦ next ω - det ω) +
        fun ω ↦ (det ω - xStar) ^ 2 := by
    funext ω; simp only [Pi.add_apply, Pi.mul_apply]; ring
  have hC : μ[fun ω ↦ (det ω - xStar) ^ 2 | m] = fun ω ↦ (det ω - xStar) ^ 2 :=
    condExp_of_stronglyMeasurable hm (hdet.pow 2) hdet2
  have hsum := condExp_add (hint2.add hcross') hdet2 m
  have hsum' := condExp_add hint2 hcross' m
  rw [hexp]
  filter_upwards [hsum, hsum', hB, hvar, hcontract] with ω h1 h2 h3 h4 h5
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, hC]
  have : (det ω - xStar) ^ 2 ≤ ρ ^ 2 * (cur ω - xStar) ^ 2 := by
    rw [← sq_abs, ← sq_abs (cur ω - xStar), ← mul_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h5 2
  simp only [Pi.zero_apply, add_zero]
  linarith [h4]

/-- **Mean-square convergence of a stochastic contraction** (e.g. stochastic pacing). Let `x t`
be square integrable around `x⋆` with the conditional recursion
`μ[(x (t+1) - x⋆)² | ℱ t] ≤ ρ² (x t - x⋆)² + σ²`, `|ρ| < 1`,
`σ² ≥ 0`. Then `E[(x t - x⋆)²] ≤ (ρ²)ᵗ E[(x 0 - x⋆)²] + σ² / (1 - ρ²)`. -/
@[main_result, folklore]
theorem stochasticContraction_mean_square_bound [IsProbabilityMeasure μ] {ℱ : ℕ → MeasurableSpace Ω}
    (hℱ : ∀ t, ℱ t ≤ m₀) {x : ℕ → Ω → ℝ} {xStar ρ σ2 : ℝ} (hρ : |ρ| < 1)
    (hσ : 0 ≤ σ2) (hint : ∀ t, Integrable (fun ω ↦ (x t ω - xStar) ^ 2) μ)
    (hcond : ∀ t, μ[fun ω ↦ (x (t + 1) ω - xStar) ^ 2 | ℱ t] ≤ᵐ[μ]
      fun ω ↦ ρ ^ 2 * (x t ω - xStar) ^ 2 + σ2) (t : ℕ) :
    ∫ ω, (x t ω - xStar) ^ 2 ∂μ ≤
      (ρ ^ 2) ^ t * ∫ ω, (x 0 ω - xStar) ^ 2 ∂μ + σ2 / (1 - ρ ^ 2) := by
  have hq0 : 0 ≤ ρ ^ 2 := sq_nonneg ρ
  have hq1 : ρ ^ 2 < 1 := by
    rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  have h := le_pow_mul_add_one_sub_pow_mul_div (u := fun t ↦ ∫ ω, (x t ω - xStar) ^ 2 ∂μ) hq0 hq1
    (fun t ↦ integral_le_sq_mul_integral_add_of_condExp_le (hℱ t) (hint t) (hcond t)) t
  have hpow : 0 ≤ 1 - (ρ ^ 2) ^ t := sub_nonneg.2 (pow_le_one₀ hq0 hq1.le)
  have hpow1 : 1 - (ρ ^ 2) ^ t ≤ 1 := by linarith [pow_nonneg hq0 t]
  have hball : 0 ≤ σ2 / (1 - ρ ^ 2) := div_nonneg hσ (by linarith)
  nlinarith [mul_le_of_le_one_left hball hpow1]

@[deprecated (since := "2026-12-13")]
alias integral_sub_sq_le_pow_mul_add := OptimizationDynamics.stochasticContraction_mean_square_bound

@[deprecated (since := "2026-12-13")]
alias stochasticContraction_meanSquareBound :=
  OptimizationDynamics.stochasticContraction_mean_square_bound

end OptimizationDynamics
