/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.Freedman
import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.Probability.PoissonPredictableVariance
import Mathlib.Tactic.NormNum
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-! # A genuinely state-dependent predictable-variance budget -/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics
  OptimizationDynamics.FiniteProbability Finset

namespace OptimizationDynamicsTest.MarkovFreedman

private def K (s t : Bool) : ℝ := if s then 1 / 2 else if t then 1 / 4 else 3 / 4

private lemma hK (s : Bool) : K s ∈ simplex Bool := by
  constructor
  · intro t; cases s <;> cases t <;> norm_num [K]
  · cases s <;> norm_num [K, Fintype.sum_bool]

private def b (s : Bool) : ℝ := if s then 1 else 0
private def f (s : Bool) : ℝ := if s then 1 / 2 else -1 / 4
private def q (s : Bool) : ℝ := if s then 1 / 4 else 3 / 16

private lemma row_variance (s : Bool) :
    OptimizationDynamics.markovOperator (toKernel hK) (fun t ↦ (b t) ^ 2) s -
      (OptimizationDynamics.markovOperator (toKernel hK) b s) ^ 2 = q s := by
  simp only [OptimizationDynamics.markovOperator, integral_toKernel]
  cases s <;> norm_num [expectation, K, b, q, Fintype.sum_bool]

-- The variance process is random: the original true and false rows have distinct
-- variances 1/4 and 3/16. The actual whole-history conditional moments produce
-- the accumulated row-variance budget simultaneously at every horizon.
example (μ : ProbabilityMeasure Bool) :
    ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool), ∀ N,
      predictableVariance (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool))
        Filtration.piLE (poissonDifference (toKernel hK) b) N ω =
        ∑ n ∈ range N, q (ω n) := by
  filter_upwards [poissonDifference_predictableVariance (toKernel hK) (μ : Measure Bool)
    (measurable_of_countable b).stronglyMeasurable 1
    (fun s ↦ by cases s <;> norm_num [b])] with ω hω
  intro N
  simpa only [row_variance] using hω N

-- This is an all-time crossing event, with a path-dependent budget computed
-- directly from the original rows. The initial law may be arbitrary.
example (μ : ProbabilityMeasure Bool) (v : NNReal) (r : ℝ) (hr : 0 ≤ r) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real {ω | ∃ N > 0,
      (2 + r) / N ≤ |(∑ n ∈ range N, f (ω n)) / N| ∧
        (∑ n ∈ range N, q (ω n)) ≤ v} ≤
      2 * Real.exp (-r ^ 2 / (4 * (v : ℝ) + 4 * r)) := by
  have hP (s : Bool) : b s - OptimizationDynamics.markovOperator (toKernel hK) b s = f s - 0 := by
    simp only [OptimizationDynamics.markovOperator, integral_toKernel]
    cases s <;> norm_num [expectation, K, b, f, Fintype.sum_bool]
  simpa only [row_variance, NNReal.coe_one, mul_one, sub_zero] using
    markovChain_poisson_freedman (toKernel hK) (μ : Measure Bool)
      (measurable_of_countable b).stronglyMeasurable 1
      (fun s ↦ by cases s <;> norm_num [b]) 0 hP v hr

end OptimizationDynamicsTest.MarkovFreedman
