/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.CentralLimit
import OptimizationDynamics.Probability.FiniteIrreduciblePoisson
import OptimizationDynamics.Probability.FiniteVariance
import OptimizationDynamics.Probability.MartingaleCentralLimit
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Gaussian actual sampled limits beyond independent identical increments -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Function Topology OptimizationDynamics
  OptimizationDynamics.FiniteProbability
open scoped NNReal

namespace OptimizationDynamicsTest.MartingaleCentralLimit

-- The degenerate Gaussian target is obtained from original zero increments on
-- an arbitrary filtered probability space.
example {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) :
    TendstoInDistribution (fun (_n : ℕ) (_ω : Ω) ↦ (0 : ℝ)) atTop (id : ℝ → ℝ)
      (fun _ ↦ μ) (gaussianReal 0 0) := by
  have h := bounded_martingale_difference_central_limit (μ := μ) (ℱ := ℱ)
    (d := fun _ _ ↦ (0 : ℝ)) (fun _ ↦ stronglyMeasurable_const)
    (fun n ↦ by
      change μ[(0 : Ω → ℝ) | ℱ n] =ᵐ[μ] 0
      simpa only [condExp_zero] using (Filter.EventuallyEq.rfl : (0 : Ω → ℝ) =ᵐ[μ] 0))
    0 0 (fun _ ↦ by simp) (fun _ ↦ by simp)
  simpa using h

-- Even states use the ±1 law; odd states use the law giving ±2 probability
-- 1/8 each and zero probability 3/4. Both laws have mean zero and variance one,
-- but different fourth moments. The actual chain alternates between the groups.
private def K : Matrix (Fin 5) (Fin 5) ℝ := fun s t ↦
  if s.val % 2 = 0 then
    if t = 1 ∨ t = 3 then 1 / 2 else 0
  else if t = 0 ∨ t = 4 then 1 / 8 else if t = 2 then 3 / 4 else 0

private def b (s : Fin 5) : ℝ := (s.val : ℝ) - 2

private lemma hK (s : Fin 5) : K s ∈ simplex (Fin 5) := by
  constructor
  · intro t; fin_cases s <;> fin_cases t <;> norm_num [K]
  · fin_cases s <;> norm_num [K, Fin.sum_univ_succ]

private lemma hI : Matrix.IsIrreducible K := by
  apply (Matrix.isIrreducible_iff_exists_pow_pos (fun s t ↦ (hK s).1 t)).2
  intro s t
  fin_cases s <;> fin_cases t
  all_goals
    first
    | refine ⟨1, by norm_num, ?_⟩; norm_num [K]; done
    | refine ⟨2, by norm_num, ?_⟩
      norm_num [pow_two, Matrix.mul_apply, K, Fin.sum_univ_succ]

private lemma operator_b : FiniteProbability.markovOperator K b = 0 := by
  funext s
  fin_cases s <;>
    norm_num [FiniteProbability.markovOperator, expectation, K, b, Fin.sum_univ_succ]

private lemma row_variance (s : Fin 5) : variance b (toKernel hK s) = (1 : ℝ) := by
  rw [variance_toKernel hK b s]
  fin_cases s <;> norm_num [expectation, K, b, Fin.sum_univ_succ]

-- The original row distributions differ, so the native IID characteristic
-- product formula cannot stand in for the martingale argument.
example : expectation (K 0) (fun t ↦ (b t) ^ 4) = 1 := by
  norm_num [expectation, K, b, Fin.sum_univ_succ]

example : expectation (K 1) (fun t ↦ (b t) ^ 4) = 4 := by
  norm_num [expectation, K, b, Fin.sum_univ_succ]

-- Actual native kernel powers confirm the original alternating two-step law.
example : ((toKernel hK) ^ 2) (0 : Fin 5) {2} = ENNReal.ofReal (3 / 4) := by
  rw [kernel_power_singleton]
  norm_num [pow_two, Matrix.mul_apply, K, Fin.sum_univ_succ]

-- Raw graph data construct the actual invariant law and centered bias. Its
-- equations identify the bias with the original observable, and the native
-- original row variance then gives an actual Gaussian limit for every initial law.
example (μ : ProbabilityMeasure (Fin 5)) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → Fin 5) ↦ (Real.sqrt (n : ℝ))⁻¹ * ∑ k ∈ range n, b (ω k))
      atTop (id : ℝ → ℝ) (fun _ ↦ markovTrajectoryMeasure (toKernel hK) (μ : Measure (Fin 5)))
      (gaussianReal 0 1) := by
  obtain ⟨π, hπ, _hunique, hsolve⟩ := markovChain_irreducible_central_limit hK hI
  obtain ⟨u, hcenter, hP, hlimit⟩ := hsolve b
  have hmean : expectation π b = 0 := by
    calc
      expectation π b = expectation (mix π K) b := by rw [hπ.2]
      _ = expectation π (FiniteProbability.markovOperator K b) := expectation_mix π K b
      _ = 0 := by rw [operator_b]; simp [expectation]
  have hPb : b - FiniteProbability.markovOperator K b = b - fun _ ↦ expectation π b := by
    funext s
    have hs := congrFun operator_b s
    simp only [Pi.zero_apply] at hs
    change b s - FiniteProbability.markovOperator K b s = b s - expectation π b
    rw [hs, hmean]
  have hu : u = b := poisson_solution_unique_of_irreducible hK hI hπ hP hPb hcenter hmean
  rw [hu] at hlimit
  simpa only [hmean, mul_zero, sub_zero] using hlimit 1 row_variance μ

end OptimizationDynamicsTest.MartingaleCentralLimit
