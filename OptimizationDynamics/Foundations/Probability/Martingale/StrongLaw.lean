/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.SpecificLimits.Kronecker
import Mathlib.Analysis.PSeries
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Process.Filtration
import OptimizationDynamics.Foundations.Probability.Martingale.Convergence

/-! # Strong laws for native martingale differences

The existing martingale-series convergence theorem applied to the original
differences divided by `n + 1`, followed by Kronecker's lemma, proves a strong
law under the weighted second-moment criterion. Uniform variance and bounded
differences derive that criterion. Independence is not an assumption.
-/

@[expose] public section

open MeasureTheory Filter Finset Topology
open scoped ENNReal NNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}

/-- **Martingale difference strong law.** Summable second moments after division
by `(n + 1)²` imply almost-sure convergence of the original arithmetic averages.
Ordered weighted partial sums are obtained from the existing martingale-series
theorem; absolute summability of the sampled weighted series is unnecessary. -/
@[main_result, folklore]
theorem martingale_difference_strong_law
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) (hd2 : ∀ n, MemLp (d n) 2 μ)
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    (hs : Summable (fun n ↦ (∫ ω, d n ω ^ 2 ∂μ) / ((n + 1 : ℕ) : ℝ) ^ 2)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (∑ k ∈ range n, d k ω) / (n : ℝ)) atTop (𝓝 0) := by
  let w : ℕ → Ω → ℝ := fun n ω ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * d n ω
  have hw (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (w n) := (hd n).const_mul _
  have hw2 (n : ℕ) : MemLp (w n) 2 μ := (hd2 n).const_mul _
  have hwc (n : ℕ) : μ[w n | ℱ n] =ᵐ[μ] 0 := by
    have hsc := condExp_smul (μ := μ) (((n + 1 : ℕ) : ℝ)⁻¹) (d n) (ℱ n)
    filter_upwards [hsc, hc n] with ω h₁ h₂
    change μ[w n | ℱ n] ω = ((n + 1 : ℕ) : ℝ)⁻¹ * μ[d n | ℱ n] ω at h₁
    rw [h₁, h₂]
    simp
  have hws : Summable (fun n ↦ ∫ ω, w n ω ^ 2 ∂μ) := by
    convert hs using 1
    funext n
    simp only [w, mul_pow, integral_const_mul, inv_pow, div_eq_mul_inv]
    ring
  filter_upwards [ae_tendsto_sum_range_of_summable_integral_sq hw hw2 hwc hws] with ω ⟨l, hl⟩
  have hl' : Tendsto (fun n ↦ ∑ k ∈ range n, d k ω / (k + 1 : ℕ)) atTop (𝓝 l) := by
    simpa only [w, div_eq_mul_inv, mul_comm] using hl
  exact hl'.kronecker_average_convergence

/-- A uniform original variance bound implies the weighted strong-law criterion. -/
@[folklore]
theorem martingale_difference_strong_law_of_variance_bound
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) (hd2 : ∀ n, MemLp (d n) 2 μ)
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (V : ℝ)
    (hV : ∀ n, ∫ ω, d n ω ^ 2 ∂μ ≤ V) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (∑ k ∈ range n, d k ω) / (n : ℝ)) atTop (𝓝 0) := by
  apply martingale_difference_strong_law hd hd2 hc
  have hs : Summable (fun n : ℕ ↦ 1 / ((n + 1 : ℕ) : ℝ) ^ 2) := by
    exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num))
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg (integral_nonneg fun ω ↦ sq_nonneg _) ?_)
    (fun n ↦ ?_) (hs.mul_left V)
  · positivity
  · simpa only [mul_one_div] using div_le_div_of_nonneg_right (hV n) (by positivity)

/-- **Strong law for bounded martingale differences.** Native adaptedness,
conditional centering and a uniform a.e. bound on the original differences derive
almost-sure arithmetic-average convergence, with no supplied variance bounds. -/
@[main_result, folklore]
theorem martingale_difference_strong_law_of_bound
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) (C : ℝ≥0)
    (hC : ∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ (∑ k ∈ range n, d k ω) / (n : ℝ)) atTop (𝓝 0) := by
  have hd2 (n : ℕ) : MemLp (d n) 2 μ :=
    MemLp.of_bound ((hd n).mono (ℱ.le (n + 1))).aestronglyMeasurable C (hC n)
  apply martingale_difference_strong_law_of_variance_bound hd hd2 hc
    ((C : ℝ) ^ 2 * μ.real Set.univ)
  intro n
  have hle : (∫ ω, d n ω ^ 2 ∂μ) ≤ ∫ _ω : Ω, (C : ℝ) ^ 2 ∂μ := by
    apply integral_mono_ae (hd2 n).integrable_sq (integrable_const _)
    filter_upwards [hC n] with ω hω
    rw [Real.norm_eq_abs] at hω
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) C.coe_nonneg).mpr hω
  simpa only [integral_const, smul_eq_mul, mul_comm] using hle

end MeasureTheory
