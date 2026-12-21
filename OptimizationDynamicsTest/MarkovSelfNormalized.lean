/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.SelfNormalized
import OptimizationDynamics.Probability.FiniteKernel
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.NormNum

/-! # Confidence radii selected from actual state-dependent row variances -/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics
  OptimizationDynamics.FiniteProbability Finset

namespace OptimizationDynamicsTest.MarkovSelfNormalized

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

-- The original rows have distinct variances. The observed occupation path
-- selects its own confidence radius, simultaneously at every horizon.
example (μ : ProbabilityMeasure Bool) (δ : NNReal) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real {ω | ∃ N > 0,
      (2 + selfNormalizedRadius 2 1 δ (∑ n ∈ range N, q (ω n))) / N ≤
        |(∑ n ∈ range N, f (ω n)) / N|} ≤ δ := by
  have hP (s : Bool) : b s - OptimizationDynamics.markovOperator (toKernel hK) b s = f s - 0 := by
    simp only [OptimizationDynamics.markovOperator, integral_toKernel]
    cases s <;> norm_num [expectation, K, b, f, Fintype.sum_bool]
  simpa only [row_variance, NNReal.coe_one, mul_one, sub_zero] using
    markovChain_poisson_self_normalized (toKernel hK) (μ : Measure Bool)
      (measurable_of_countable b).stronglyMeasurable 1
      (fun s ↦ by cases s <;> norm_num [b]) 0 hP 1 δ (by norm_num) hδ hδ1

end OptimizationDynamicsTest.MarkovSelfNormalized
