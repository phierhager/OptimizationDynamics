/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.Primitive
import OptimizationDynamics.Probability.FiniteIrreducible
import OptimizationDynamics.Probability.FiniteKernelMatrix
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # A lazy cycle with no one-step common component -/

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function OptimizationDynamics
  OptimizationDynamics.FiniteProbability Finset Topology

namespace OptimizationDynamicsTest.PrimitiveMarkov

private def K : Matrix (Fin 3) (Fin 3) ℝ :=
  fun s t ↦ if t = s ∨ t = s + 1 then 1 / 2 else 0

private lemma hK (s : Fin 3) : K s ∈ simplex (Fin 3) := by
  constructor
  · intro t; fin_cases s <;> fin_cases t <;> norm_num [K]
  · fin_cases s <;> norm_num [K, Fin.sum_univ_succ]

private lemma power_entry (s t : Fin 3) :
    (K ^ 2 : Matrix (Fin 3) (Fin 3) ℝ) s t = if t = s + 1 then 1 / 2 else 1 / 4 := by
  fin_cases s <;> fin_cases t <;> norm_num [pow_two, Matrix.mul_apply, K, Fin.sum_univ_succ]

private lemma hP : Matrix.IsPrimitive K := by
  refine ⟨fun s t ↦ (hK s).1 t, 2, by norm_num, ?_⟩
  intro s t
  rw [power_entry]
  split_ifs <;> norm_num

private lemma hI : Matrix.IsIrreducible K := hP.isIrreducible

private lemma hη : (fun _ : Fin 3 ↦ (1 / 3 : ℝ)) ∈ simplex (Fin 3) := by
  constructor
  · intro t; norm_num
  · norm_num [Fin.sum_univ_succ]

private lemma minor (s t : Fin 3) : (3 / 4 : ℝ) * (1 / 3) ≤ (K ^ 2) s t := by
  rw [power_entry]
  split_ifs <;> norm_num

-- No positive one-step minorization by any original probability vector exists.
-- Every state is excluded by one of the original rows.
example : ¬∃ η ∈ simplex (Fin 3), ∃ δ : ℝ, 0 < δ ∧ ∀ s t, δ * η t ≤ K s t := by
  intro ⟨η, hη, δ, hδ, hminor⟩
  have hzero (t : Fin 3) : K (t + 1) t = 0 := by fin_cases t <;> norm_num [K]
  have hηzero (t : Fin 3) : η t = 0 := by
    have h := hminor (t + 1) t
    rw [hzero] at h
    have hle : η t ≤ 0 / δ := (le_div_iff₀ hδ).2 (by simpa only [mul_comm] using h)
    exact le_antisymm (by simpa only [zero_div] using hle) (hη.1 t)
  have hsum := hη.2
  simp only [hηzero, sum_const_zero] at hsum
  norm_num at hsum

-- Original two-step entries yield a sharp common component despite that failure.
-- Incomplete blocks retain the bound at every original horizon.
example {p q : Fin 3 → ℝ} (hp : p ∈ simplex (Fin 3)) (hq : q ∈ simplex (Fin 3)) (n : ℕ) :
    l1Distance ((fun μ ↦ mix μ K)^[n] p) ((fun μ ↦ mix μ K)^[n] q) ≤
      (1 / 4 : ℝ) ^ (n / 2) * l1Distance p q := by
  have h := markovChain_power_l1_mixing_le hK 2 hη (by norm_num : (3 / 4 : ℝ) ≤ 1)
    minor hp hq n
  norm_num at h ⊢
  exact h

-- Matrix and actual native-kernel powers have the same singleton transition mass.
example : ((toKernel hK) ^ 2) (0 : Fin 3) {1} = ENNReal.ofReal (1 / 2) := by
  rw [kernel_power_singleton, power_entry]
  norm_num

-- Original graph and holding data construct the unique invariant law. Its
-- equations identify that constructed law as the uniform distribution.
example : ∃ m > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    (∀ p ∈ simplex (Fin 3), ∀ n : ℕ,
      l1Distance ((fun μ ↦ mix μ K)^[n] p) (fun _ ↦ (1 / 3 : ℝ)) ≤
        (1 - δ) ^ (n / m) * l1Distance p (fun _ ↦ (1 / 3 : ℝ))) ∧
    ∀ p ∈ simplex (Fin 3),
      Tendsto (fun n ↦ l1Distance ((fun μ ↦ mix μ K)^[n] p) (fun _ ↦ (1 / 3 : ℝ)))
        atTop (𝓝 0) := by
  obtain ⟨π, hπ, _hunique, m, hm, δ, hδ, hδ1, hrate, hlim⟩ :=
    markovChain_irreducible_holding_mixing hK hI (fun s ↦ by fin_cases s <;> norm_num [K])
  have hmass := hπ.1.2
  have h0 := congrFun hπ.2 0
  have h1 := congrFun hπ.2 1
  have h2 := congrFun hπ.2 2
  norm_num [mix, K, Fin.sum_univ_succ] at h0 h1 h2 hmass
  have hπeq : π = fun _ ↦ (1 / 3 : ℝ) := by
    funext s
    fin_cases s <;> dsimp <;> linarith
  rw [hπeq] at hrate hlim
  exact ⟨m, hm, δ, hδ, hδ1, hrate, hlim⟩

private def toggle : Matrix Bool Bool ℝ := fun s t ↦ if t = !s then 1 else 0

private lemma hToggle (s : Bool) : toggle s ∈ simplex Bool := by
  constructor
  · intro t; cases s <;> cases t <;> norm_num [toggle]
  · cases s <;> norm_num [toggle, Fintype.sum_bool]

private lemma toggle_irreducible : Matrix.IsIrreducible toggle := by
  apply (Matrix.isIrreducible_iff_exists_pow_pos (fun s t ↦ (hToggle s).1 t)).2
  intro s t
  cases s <;> cases t
  · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, toggle, Fintype.sum_bool]⟩
  · exact ⟨1, by norm_num, by norm_num [toggle]⟩
  · exact ⟨1, by norm_num, by norm_num [toggle]⟩
  · exact ⟨2, by norm_num, by norm_num [pow_two, Matrix.mul_apply, toggle, Fintype.sum_bool]⟩

-- The irreducibility bridge also covers a periodic chain with no holding.
example : Kernel.IsIrreducible Measure.count (toKernel hToggle) :=
  (matrix_irreducible_iff_kernel_count hToggle).mp toggle_irreducible

example : toggle false false = 0 := by norm_num [toggle]

end OptimizationDynamicsTest.PrimitiveMarkov
