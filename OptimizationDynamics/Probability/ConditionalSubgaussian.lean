/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Concentration for oracle increments indexed by query time

An oracle answer sampled after the query at time t is known at time t + 1 and
conditionally sub-Gaussian given time t. Mathlib's sub-Gaussian martingale argument
applies to the sum under this indexing, including the first oracle answer.
-/

public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {D : ℕ → Ω → ℝ} {ν : ℕ → NNReal}

/-- The sum of centered conditionally sub-Gaussian increments is sub-Gaussian with
the sum of the variance proxies. An increment indexed by t is revealed at time t + 1. -/
theorem hasSubgaussianMGF_sum_range_of_conditional_succ
    (hD : ∀ n, StronglyMeasurable[ℱ (n + 1)] (D n))
    (hν : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (D n) (ν n) μ) (T : ℕ) :
    HasSubgaussianMGF (fun ω ↦ ∑ n ∈ range T, D n ω) (∑ n ∈ range T, ν n) μ := by
  induction T with
  | zero => simp
  | succ T ih =>
    simp_rw [sum_range_succ]
    refine HasSubgaussianMGF.add_of_hasCondSubgaussianMGF (ℱ.le T) ?_ (hν T)
    exact HasSubgaussianMGF.trim (ℱ.le T)
      (measurable_fun_sum _ fun n hn ↦ ((hD n).mono (ℱ.mono (mem_range.mp hn))).measurable) ih

/-- Azuma–Hoeffding for oracle increments with summable variance proxies up to the query horizon. -/
theorem measureReal_sum_range_ge_le_of_conditional_succ
    (hD : ∀ n, StronglyMeasurable[ℱ (n + 1)] (D n))
    (hν : ∀ n, HasCondSubgaussianMGF (ℱ n) (ℱ.le n) (D n) (ν n) μ) (T : ℕ)
    {r : ℝ} (hr : 0 ≤ r) :
    μ.real {ω | r ≤ ∑ t ∈ range T, D t ω} ≤
      Real.exp (-r ^ 2 / (2 * ∑ t ∈ range T, (ν t : ℝ))) := by
  simpa only [NNReal.coe_sum] using
    (hasSubgaussianMGF_sum_range_of_conditional_succ hD hν T).measure_ge_le hr

end OptimizationDynamics
