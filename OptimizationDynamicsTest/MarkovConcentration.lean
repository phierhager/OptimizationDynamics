/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.Concentration
import Mathlib.Tactic.NormNum

/-! # Actual sampled tails for persistent and transient chains -/

noncomputable section

open MeasureTheory ProbabilityTheory OptimizationDynamics
  OptimizationDynamics.FiniteProbability Finset

namespace OptimizationDynamicsTest.MarkovConcentration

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

private lemma norm_g : ‖g‖ = 1 := by
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg zero_le_one).2
    intro s
    cases s <;> norm_num [g]
  · simpa [g] using norm_le_pi_norm g true

-- The raw row criterion constructs the invariant center and an actual path-law
-- tail. Original state dependence is retained; no independence is assumed.
example (μ : ProbabilityMeasure Bool) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real
      {ω | 8 / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N - 1 / 2|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / 128) := by
  obtain ⟨π, hπ, htail⟩ := markovChain_sampled_ergodic_concentration hK hη
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) minor
  have hsum : π false + π true = 1 := by
    simpa only [Fintype.sum_bool, add_comm] using hπ.1.2
  have heq := congrFun hπ.2 true
  have htrue : π true = 1 / 2 := by
    norm_num [mix, Fintype.sum_bool, K] at heq
    linarith
  have hmean : expectation π g = 1 / 2 := by simp [expectation, g, htrue]
  have hoff : 4 * ‖g‖ / ((1 / 2 : ℝ) * N) = 8 / N := by rw [norm_g]; ring
  have hexp : -(N : ℝ) * (1 / 2 : ℝ) ^ 2 * ε ^ 2 / (32 * ‖g‖ ^ 2) =
      -(N : ℝ) * ε ^ 2 / 128 := by rw [norm_g]; ring
  simpa only [hmean, hoff, hexp] using htail g μ N hN ε hε

private def bias (s : Bool) : ℝ := if s then 1 else -1

-- Computing the original Poisson solution improves both the endpoint correction
-- and the exponent for the same persistent chain and arbitrary initial law.
example (μ : ProbabilityMeasure Bool) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure (toKernel hK) (μ : Measure Bool)).real
      {ω | 2 / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N - 1 / 2|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / 8) := by
  have hP (s : Bool) : bias s - OptimizationDynamics.markovOperator (toKernel hK) bias s =
      g s - 1 / 2 := by
    simp only [OptimizationDynamics.markovOperator, integral_toKernel]
    cases s <;> norm_num [expectation, K, bias, g, Fintype.sum_bool]
  simpa using markovChain_poisson_concentration (toKernel hK) (μ : Measure Bool)
    (measurable_of_countable bias).stronglyMeasurable 1
    (fun s ↦ by cases s <;> norm_num [bias]) (1 / 2) hP hN hε

private def absorb (_s t : Bool) : ℝ := if t then 0 else 1

private lemma hAbsorb (s : Bool) : absorb s ∈ simplex Bool := by
  constructor
  · intro t; cases t <;> norm_num [absorb]
  · norm_num [absorb, Fintype.sum_bool]

-- Full minorization (δ = 1) permits a transient starting state and zero weights
-- in the minorizing law. The geometric Green-series bound includes this endpoint.
example (μ : ProbabilityMeasure Bool) (N : ℕ) (hN : 0 < N) (ε : ℝ) (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure (toKernel hAbsorb) (μ : Measure Bool)).real
      {ω | 4 / N + ε ≤ |(∑ k ∈ range N, g (ω k)) / N|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / 32) := by
  obtain ⟨π, hπ, htail⟩ := markovChain_sampled_ergodic_concentration hAbsorb (hAbsorb false)
    (δ := 1) (by norm_num) le_rfl (by intro s t; simp [absorb])
  have htrue : π true = 0 := by
    have h := congrFun hπ.2 true
    simpa [mix, absorb] using h.symm
  have hmean : expectation π g = 0 := by simp [expectation, g, htrue]
  simpa only [hmean, norm_g, mul_one, one_mul, one_pow, sub_zero] using
    htail g μ N hN ε hε

end OptimizationDynamicsTest.MarkovConcentration
