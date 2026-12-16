/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.Bernstein
import OptimizationDynamics.Probability.PoissonVariance
import Mathlib.Tactic.NormNum

/-! # Actual row variances and Bernstein tails for dependent samples -/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics
  OptimizationDynamics.FiniteProbability Finset

open scoped NNReal

namespace OptimizationDynamicsTest.MarkovBernstein

private def K (s t : Bool) : ℝ := if s = t then 3 / 4 else 1 / 4

private lemma hK (s : Bool) : K s ∈ simplex Bool := by
  constructor
  · intro t; cases s <;> cases t <;> norm_num [K]
  · cases s <;> norm_num [K, Fintype.sum_bool]

private def g (s : Bool) : ℝ := if s then 1 else 0
private def bias (s : Bool) : ℝ := if s then 1 else -1

private lemma row_variance (s : Bool) :
    OptimizationDynamics.markovOperator (toKernel hK) (fun t ↦ (bias t) ^ 2) s -
      (OptimizationDynamics.markovOperator (toKernel hK) bias s) ^ 2 = 3 / 4 := by
  simp only [OptimizationDynamics.markovOperator, integral_toKernel]
  cases s <;> norm_num [expectation, K, bias, Fintype.sum_bool]

-- The conditional second moment is derived under the actual infinite-path law
-- and whole-history filtration, with the original row variance computed exactly.
example (μ : ProbabilityMeasure Bool) (n : ℕ) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool))[
      fun ω ↦ (poissonDifference (toKernel hK) bias n ω) ^ 2 | Filtration.piLE n]
      =ᵐ[markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)] fun _ ↦ (3 / 4 : ℝ) := by
  simpa only [row_variance] using poissonDifference_condExp_sq (toKernel hK) (μ : Measure Bool)
    (measurable_of_countable bias).stronglyMeasurable 1
    (fun s ↦ by cases s <;> norm_num [bias]) n

-- The exact row variance is 3/4, while the squared innovation bound is 4.
-- The resulting variance-sensitive tail improves on Azuma for small deviations.
example (μ : ProbabilityMeasure Bool) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real
      {ω | 2 / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N - 1 / 2|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (3 + 4 * ε)) := by
  have hP (s : Bool) : bias s - OptimizationDynamics.markovOperator (toKernel hK) bias s =
      g s - 1 / 2 := by
    simp only [OptimizationDynamics.markovOperator, integral_toKernel]
    cases s <;> norm_num [expectation, K, bias, g, Fintype.sum_bool]
  have ht := markovChain_poisson_bernstein (toKernel hK) (μ : Measure Bool)
    (measurable_of_countable bias).stronglyMeasurable 1
    (fun s ↦ by cases s <;> norm_num [bias]) (3 / 4)
    (fun s ↦ by rw [row_variance]; norm_num) (1 / 2) hP hN hε
  norm_num at ht ⊢
  exact ht

private lemma hη : (fun _ : Bool ↦ (1 / 2 : ℝ)) ∈ simplex Bool := by
  constructor
  · intro t; norm_num
  · norm_num [Fintype.sum_bool]

private lemma minor (s t : Bool) : (1 / 2 : ℝ) * (1 / 2) ≤ K s t := by
  cases s <;> cases t <;> norm_num [K]

private lemma norm_g : ‖g‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro s
    cases s <;> norm_num [g]
  · simpa [g] using norm_le_pi_norm g true

-- Original rows alone also construct the invariant center, Poisson bias and
-- variance bound. Their conservative tail is explicit from every initial law.
example (μ : ProbabilityMeasure Bool) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real
      {ω | 8 / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N - 1 / 2|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (64 + 16 * ε)) := by
  obtain ⟨π, hπ, htail⟩ := markovChain_sampled_bernstein_concentration hK hη
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) minor
  have hsum : π false + π true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using hπ.1.2
  have heq := congrFun hπ.2 true
  have htrue : π true = 1 / 2 := by
    norm_num [mix, Fintype.sum_bool, K] at heq
    linarith
  have hmean : expectation π g = 1 / 2 := by simp [expectation, g, htrue]
  have hoff : 4 * ‖g‖ / ((1 / 2 : ℝ) * N) = 8 / N := by rw [norm_g]; ring
  have hexp : -(N : ℝ) * (1 / 2 : ℝ) ^ 2 * ε ^ 2 /
      (16 * ‖g‖ ^ 2 + 8 * (1 / 2 : ℝ) * ‖g‖ * ε) =
      -(N : ℝ) * ε ^ 2 / (64 + 16 * ε) := by
    rw [norm_g]
    have hden : 0 < 16 + 4 * ε := by positivity
    have hden' : 0 < 64 + 16 * ε := by positivity
    norm_num
    field_simp
    ring
  simpa only [hmean, hoff, hexp] using htail g μ N hN ε hε

private def absorb (_s t : Bool) : ℝ := if t then 0 else 1

private lemma hAbsorb (s : Bool) : absorb s ∈ simplex Bool := by
  constructor
  · intro t; cases t <;> norm_num [absorb]
  · norm_num [absorb, Fintype.sum_bool]

-- All transition noise disappears after the initial draw. Zero row variance is
-- permitted without requiring a positive conditional-variance denominator.
example (μ : ProbabilityMeasure Bool) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 < ε) :
    (markovTrajectoryMeasure (toKernel hAbsorb) (μ : Measure Bool)).real
      {ω | 2 / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N|} ≤
      2 * Real.exp (-(N : ℝ) * ε / 4) := by
  have hP (s : Bool) : g s - OptimizationDynamics.markovOperator (toKernel hAbsorb) g s =
      g s - 0 := by
    simp [OptimizationDynamics.markovOperator, integral_toKernel, expectation, absorb, g]
  have hv (s : Bool) :
      OptimizationDynamics.markovOperator (toKernel hAbsorb) (fun t ↦ (g t) ^ 2) s -
        (OptimizationDynamics.markovOperator (toKernel hAbsorb) g s) ^ 2 ≤ (0 : ℝ≥0) := by
    norm_num [OptimizationDynamics.markovOperator, integral_toKernel, expectation, absorb, g]
  have ht := markovChain_poisson_bernstein (toKernel hAbsorb) (μ : Measure Bool)
    (measurable_of_countable g).stronglyMeasurable 1
    (fun s ↦ by cases s <;> norm_num [g]) 0 hv 0 hP hN hε.le
  have he : -(N : ℝ) * ε ^ 2 / (4 * ε) = -(N : ℝ) * ε / 4 := by field_simp
  simpa only [NNReal.coe_one, NNReal.coe_zero, mul_zero, zero_add, mul_one, sub_zero, he] using ht

end OptimizationDynamicsTest.MarkovBernstein
