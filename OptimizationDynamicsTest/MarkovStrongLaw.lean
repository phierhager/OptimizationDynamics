/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.StrongLaw
import Mathlib.Tactic.NormNum

/-! # Sampled ergodic averages with persistence and periodicity -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function OptimizationDynamics
  OptimizationDynamics.FiniteProbability Finset Topology

namespace OptimizationDynamicsTest.MarkovStrongLaw

private def K (s t : Bool) : ℝ := if s = t then 3 / 4 else 1 / 4

private lemma hK (s : Bool) : K s ∈ simplex Bool := by
  constructor
  · intro t
    cases s <;> cases t <;> norm_num [K]
  · cases s <;> norm_num [K, Fintype.sum_bool]

private lemma hη : (fun _ : Bool ↦ (1 / 2 : ℝ)) ∈ simplex Bool := by
  constructor
  · intro t; norm_num
  · norm_num [Fintype.sum_bool]

private lemma minor (s t : Bool) : (1 / 2 : ℝ) * (1 / 2) ≤ K s t := by
  cases s <;> cases t <;> norm_num [K]

private def g (s : Bool) : ℝ := if s then 1 else 0

-- Original state-dependent random transitions construct the invariant law and
-- the almost-sure true-state frequency from every original initial probability.
example (μ : ProbabilityMeasure Bool) :
    ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool),
      Tendsto (fun n ↦ (∑ k ∈ range n, g (ω k)) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  obtain ⟨π, hπ, hSL⟩ := markovChain_sampled_ergodic_strong_law hK hη
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) minor
  have hsum : π false + π true = 1 := by simpa only [Fintype.sum_bool, add_comm] using hπ.1.2
  have heq := congrFun hπ.2 true
  have htrue : π true = 1 / 2 := by
    norm_num [mix, Fintype.sum_bool, K] at heq
    linarith
  have hmean : expectation π g = 1 / 2 := by
    simp [expectation, g, htrue]
  simpa only [hmean] using hSL g μ

private def absorb (_s t : Bool) : ℝ := if t then 0 else 1

private lemma hAbsorb (s : Bool) : absorb s ∈ simplex Bool := by
  constructor
  · intro t; cases t <;> norm_num [absorb]
  · norm_num [absorb, Fintype.sum_bool]

-- The original criterion permits transient states and a minorizing probability
-- with zero weights. Starting at true does not obstruct the empirical limit.
example (μ : ProbabilityMeasure Bool) :
    ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hAbsorb) (μ : Measure Bool),
      Tendsto (fun n ↦ (∑ k ∈ range n, g (ω k)) / (n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨π, hπ, hSL⟩ := markovChain_sampled_ergodic_strong_law hAbsorb (hAbsorb false)
    (δ := 1) (by norm_num) le_rfl (by intro s t; simp [absorb])
  have htrue : π true = 0 := by
    have h := congrFun hπ.2 true
    simpa [mix, absorb] using h.symm
  have hmean : expectation π g = 0 := by simp [expectation, g, htrue]
  simpa only [hmean] using hSL g μ

private def periodic : Kernel Bool Bool := Kernel.deterministic Bool.not (by fun_prop)

private instance : IsMarkovKernel periodic := by unfold periodic; infer_instance

private def bias (s : Bool) : ℝ := if s then 1 / 2 else 0

-- A periodic chain also has the empirical limit although its point-started
-- marginal laws alternate. Its bounded Poisson bias is computed explicitly.
example (μ : ProbabilityMeasure Bool) :
    ∀ᵐ ω ∂markovTrajectoryMeasure periodic (μ : Measure Bool),
      Tendsto (fun n ↦ (∑ k ∈ range n, g (ω k)) / (n : ℝ)) atTop (𝓝 (1 / 2)) := by
  apply markovChain_poisson_strong_law periodic (μ : Measure Bool)
    (b := bias) (measurable_of_countable bias).stronglyMeasurable (1 / 2)
    (fun s ↦ by cases s <;> norm_num [bias]) (1 / 2)
  intro s
  simp only [OptimizationDynamics.markovOperator, periodic, Kernel.deterministic_apply,
    integral_dirac]
  cases s <;> norm_num [bias, g]

end OptimizationDynamicsTest.MarkovStrongLaw
