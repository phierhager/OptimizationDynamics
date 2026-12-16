/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.Irreducible
import OptimizationDynamics.Probability.FiniteIrreduciblePoisson
import OptimizationDynamics.Probability.FiniteLazy
import OptimizationDynamics.Probability.FinitePoissonPower
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Periodic original chains: constructed Poisson biases and sampled limits -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Finset Topology OptimizationDynamics
  OptimizationDynamics.FiniteProbability

namespace OptimizationDynamicsTest.IrreduciblePoisson

private def cycle : Matrix (Fin 3) (Fin 3) ℝ := fun s t ↦ if t = s + 1 then 1 else 0

private lemma hCycle (s : Fin 3) : cycle s ∈ simplex (Fin 3) := by
  constructor
  · intro t; fin_cases s <;> fin_cases t <;> norm_num [cycle]
  · fin_cases s <;> norm_num [cycle, Fin.sum_univ_succ]

private lemma cycle_cube : cycle ^ 3 = 1 := by
  ext s t
  fin_cases s <;> fin_cases t <;>
    norm_num [pow_succ, Matrix.mul_apply, cycle, Fin.sum_univ_succ, Matrix.one_apply]

private lemma hI : Matrix.IsIrreducible cycle := by
  apply (Matrix.isIrreducible_iff_exists_pow_pos (fun s t ↦ (hCycle s).1 t)).2
  intro s t
  fin_cases s <;> fin_cases t
  · exact ⟨3, by norm_num, by rw [cycle_cube]; norm_num⟩
  · exact ⟨1, by norm_num, by norm_num [cycle]⟩
  · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, cycle, Fin.sum_univ_succ]⟩
  · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, cycle, Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by rw [cycle_cube]; norm_num⟩
  · exact ⟨1, by norm_num, by norm_num [cycle]⟩
  · exact ⟨1, by norm_num, by norm_num [cycle]⟩
  · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, cycle, Fin.sum_univ_succ]⟩
  · exact ⟨3, by norm_num, by rw [cycle_cube]; norm_num⟩

private def f (s : Fin 3) : ℝ := s.val

private lemma invariant_uniform {π : Fin 3 → ℝ} (hπ : IsInvariant cycle π) :
    π = fun _ ↦ (1 / 3 : ℝ) := by
  have hmass := hπ.1.2
  have h0 := congrFun hπ.2 0
  have h1 := congrFun hπ.2 1
  have h2 := congrFun hπ.2 2
  norm_num [mix, cycle, Fin.sum_univ_succ] at h0 h1 h2 hmass
  funext s
  fin_cases s <;> dsimp <;> linarith

private lemma mean_f : expectation (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) f = 1 := by
  norm_num [expectation, f, Fin.sum_univ_succ]

-- The original chain has no holding. Raw native graph data still construct its
-- centered Poisson bias; original equations compute the selected bias exactly.
example : ∃ b : Fin 3 → ℝ, b 0 = -2 / 3 ∧ b 1 = 1 / 3 ∧ b 2 = 1 / 3 ∧
    b - markovOperator cycle b = f - fun _ ↦ (1 : ℝ) := by
  obtain ⟨π, hπ, _hunique, _C, _hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hCycle hI
  have hπeq := invariant_uniform hπ
  obtain ⟨b, hb, _hub⟩ := hsolve f
  rw [hπeq, mean_f] at hb
  have hcenter := hb.1
  have h0 := congrFun hb.2.1 0
  have h1 := congrFun hb.2.1 1
  have h2 := congrFun hb.2.1 2
  norm_num [expectation, FiniteProbability.markovOperator, cycle, f, Fin.sum_univ_succ]
    at hcenter h0 h1 h2
  exact ⟨b, by linarith, by linarith, by linarith, hb.2.1⟩

-- The original centered Green series is not summable in this periodic example.
-- The new solver must rescale the holding-chain bias instead of treating that
-- original series as a Poisson solution.
example : ¬Summable (fun n ↦ (markovOperator cycle)^[n] f 0 -
    expectation (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) f) := by
  intro hs
  have hfixed : (markovOperator cycle)^[3] f = f := by
    rw [markovOperator_iterate_matrix_power, cycle_cube]
    exact Matrix.one_mulVec f
  have hblock (n : ℕ) : (markovOperator cycle)^[3 * n] f = f := by
    rw [iterate_mul]
    exact iterate_fixed hfixed n
  have hthree : Tendsto (fun n : ℕ ↦ 3 * n) atTop atTop := by
    refine tendsto_atTop.2 fun b ↦ ?_
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  have hz := hs.tendsto_atTop_zero.comp hthree
  have hconst : Tendsto (fun _ : ℕ ↦ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hblock, mean_f, f, Fin.val_zero, Nat.cast_zero,
      zero_sub] using hz
  have hbad : (-1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hconst
  norm_num at hbad

-- Original irreducibility alone gives the actual periodic sampled limit from
-- every initial probability, without an explicitly supplied Poisson bias.
example (μ : ProbabilityMeasure (Fin 3)) :
    ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hCycle) (μ : Measure (Fin 3)),
      Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨π, hπ, _hunique, hSL⟩ := markovChain_irreducible_sampled_strong_law hCycle hI
  have h := hSL f μ
  rwa [invariant_uniform hπ, mean_f] at h

-- The same raw graph constructs a primitive holding chain. Its independently
-- sampled random paths have the same invariant mean, also without a supplied bias.
example (μ : ProbabilityMeasure (Fin 3)) :
    ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel (lazyTransition_rows_stochastic hCycle))
      (μ : Measure (Fin 3)),
      Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ)) atTop (𝓝 1) := by
  obtain ⟨π, hπ, _hunique, hSL⟩ := markovChain_primitive_sampled_strong_law
    (lazyTransition_rows_stochastic hCycle) (lazyTransition_primitive hCycle hI)
  have hπeq := invariant_uniform ((invariant_lazyTransition_iff cycle π).mp hπ)
  have h := hSL f μ
  rwa [hπeq, mean_f] at h

end OptimizationDynamicsTest.IrreduciblePoisson
