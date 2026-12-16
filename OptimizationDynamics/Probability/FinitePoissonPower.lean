/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FinitePoisson
import OptimizationDynamics.Probability.FiniteKernelMatrix
import OptimizationDynamics.Meta.Provenance
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import OptimizationDynamics.Probability.FinitePrimitive

/-! # Poisson solutions from original transition powers

The existing one-step Green-series solver applies to a positive common component
of an original transition power. Summing finitely many original observable
iterates of that solution telescopes to the original one-step Poisson equation.
This construction does not require summing a second infinite series.
-/

@[expose] public section

open Finset Function

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Original observable iterates are native matrix-power actions. -/
theorem markovOperator_iterate_matrix_power (K : Matrix S S ℝ) (f : S → ℝ) (n : ℕ) :
    (markovOperator K)^[n] f = markovOperator (K ^ n) f := by
  change (Matrix.mulVec K)^[n] f = Matrix.mulVec (K ^ n) f
  induction n with
  | zero => exact (Matrix.one_mulVec f).symm
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ', Matrix.mulVec_mulVec]

/-- An original invariant probability is invariant under each transition power. -/
theorem IsInvariant.matrix_power {K : Matrix S S ℝ} {π : S → ℝ}
    (hπ : IsInvariant K π) (n : ℕ) : IsInvariant (K ^ n) π := by
  refine ⟨hπ.1, ?_⟩
  rw [← iterate_mix_matrix_power K π n]
  exact iterate_fixed hπ.2 n

omit [DecidableEq S] in
/-- Original probability rows do not enlarge the supremum norm of an observable. -/
theorem markovOperator_norm_le {K : S → S → ℝ} (hK : ∀ s, K s ∈ simplex S)
    (f : S → ℝ) : ‖markovOperator K f‖ ≤ ‖f‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro s
  exact abs_expectation_le (hK s) (fun t ↦ norm_le_pi_norm f t)

omit [DecidableEq S] in
/-- Every original observable iterate obeys the same supremum bound. -/
theorem markovOperator_iterate_norm_le {K : S → S → ℝ} (hK : ∀ s, K s ∈ simplex S)
    (f : S → ℝ) (n : ℕ) : ‖(markovOperator K)^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact (markovOperator_norm_le hK _).trans ih

omit [DecidableEq S] in
/-- The original observable operator commutes with finite sums. -/
theorem markovOperator_finset_sum {I : Type*} (K : Matrix S S ℝ) (u : Finset I)
    (g : I → S → ℝ) :
    markovOperator K (∑ i ∈ u, g i) = ∑ i ∈ u, markovOperator K (g i) := by
  funext s
  simp only [markovOperator, expectation, Finset.sum_apply, mul_sum]
  exact sum_comm

/-- A finite original orbit of the existing powered-chain Green-series solution. -/
noncomputable def poissonBlockBias (K : Matrix S S ℝ) (π f : S → ℝ) (m : ℕ) : S → ℝ :=
  ∑ j ∈ range m, (markovOperator K)^[j] (poissonBias (K ^ m) π f)

variable {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (m : ℕ)
  {η : S → ℝ} (hη : η ∈ simplex S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hminor : ∀ s t, δ * η t ≤ (K ^ m) s t)

include hK hη hδ hδ1 hminor

/-- The constructed block bias solves the original one-step Poisson equation. -/
theorem poissonBlockBias_equation {π : S → ℝ} (hπ : IsInvariant K π) (f : S → ℝ) :
    poissonBlockBias K π f m - markovOperator K (poissonBlockBias K π f m) =
      f - fun _ ↦ expectation π f := by
  have hP := poissonBias_equation (matrix_power_rows_stochastic hK m)
    hη hδ hδ1 hminor (hπ.matrix_power m) f
  calc
    _ = ∑ j ∈ range m, ((markovOperator K)^[j] (poissonBias (K ^ m) π f) -
        (markovOperator K)^[j + 1] (poissonBias (K ^ m) π f)) := by
      rw [poissonBlockBias, markovOperator_finset_sum, ← sum_sub_distrib]
      simp only [iterate_succ_apply']
    _ = poissonBias (K ^ m) π f -
        (markovOperator K)^[m] (poissonBias (K ^ m) π f) :=
      sum_range_sub' _ m
    _ = _ := by rw [markovOperator_iterate_matrix_power]; exact hP

/-- Centering of the existing Green series is preserved by the finite original orbit. -/
theorem expectation_poissonBlockBias {π : S → ℝ} (hπ : IsInvariant K π) (f : S → ℝ) :
    expectation π (poissonBlockBias K π f m) = 0 := by
  have hzero := expectation_poissonBias (matrix_power_rows_stochastic hK m)
    hη hδ hδ1 hminor (hπ.matrix_power m) f
  unfold poissonBlockBias expectation
  simp only [Finset.sum_apply, mul_sum]
  rw [sum_comm]
  change (∑ j ∈ range m, expectation π
    ((markovOperator K)^[j] (poissonBias (K ^ m) π f))) = 0
  simp only [hπ.expectation_markovOperator_iterate, hzero, sum_const_zero]

/-- The original powered minorization gives a block-length-scaled bias bound. -/
theorem poissonBlockBias_norm_le {π : S → ℝ} (hπ : IsInvariant K π) (f : S → ℝ) :
    ‖poissonBlockBias K π f m‖ ≤ (m : ℝ) * (2 * ‖f‖ / δ) := by
  have hb := poissonBias_norm_le (matrix_power_rows_stochastic hK m)
    hη hδ hδ1 hminor (hπ.matrix_power m) f
  calc
    _ ≤ ∑ j ∈ range m, ‖(markovOperator K)^[j] (poissonBias (K ^ m) π f)‖ :=
      norm_sum_le _ _
    _ ≤ ∑ _j ∈ range m, (2 * ‖f‖ / δ) :=
      sum_le_sum fun j _ ↦ (markovOperator_iterate_norm_le hK _ j).trans hb
    _ = _ := by simp

/-- Original one-step Poisson solutions agree after centering whenever an original
transition power has a positive common component. -/
theorem poisson_solution_unique_of_power {π f b c : S → ℝ} (hπ : IsInvariant K π)
    (hb : b - markovOperator K b = f - fun _ ↦ expectation π f)
    (hc : c - markovOperator K c = f - fun _ ↦ expectation π f)
    (hb0 : expectation π b = 0) (hc0 : expectation π c = 0) : b = c := by
  have hfix : markovOperator K (b - c) = b - c := by
    rw [markovOperator_sub K b c]
    funext s
    have hbs := congrFun hb s
    have hcs := congrFun hc s
    change b s - markovOperator K b s = f s - expectation π f at hbs
    change c s - markovOperator K c s = f s - expectation π f at hcs
    change markovOperator K b s - markovOperator K c s = b s - c s
    linarith
  have hpow : markovOperator (K ^ m) (b - c) = b - c := by
    rw [← markovOperator_iterate_matrix_power]
    exact iterate_fixed hfix m
  have hzero : b - c = 0 := poisson_solution_unique
    (matrix_power_rows_stochastic hK m) hη hδ hδ1 hminor (hπ.matrix_power m)
    (f := 0) (b := b - c) (c := 0)
    (by rw [hpow]; funext s; simp [expectation])
    (by
      funext s
      change 0 - expectation ((K ^ m) s) (0 : S → ℝ) =
        0 - expectation π (0 : S → ℝ)
      simp [expectation])
    (by rw [expectation_sub, hb0, hc0, sub_self]) (by simp [expectation])
  exact sub_eq_zero.mp hzero

omit hK hη hδ hδ1 hminor in
/-- **Constructed Poisson solutions for original primitive chains.** Native
primitivity supplies a common component of an original power. The existing
powered Green series and a finite original orbit construct the unique centered
solution of the original one-step equation for every observable. -/
@[main_result, folklore]
theorem exists_invariant_and_unique_poisson_solution_of_primitive [Nonempty S]
    {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (hP : Matrix.IsPrimitive K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧
      ∃ m : ℕ, 0 < m ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ f : S → ℝ,
        ∃! b : S → ℝ, expectation π b = 0 ∧
          b - markovOperator K b = (f - fun _ ↦ expectation π f) ∧
            ‖b‖ ≤ (m : ℝ) * (2 * ‖f‖ / δ) := by
  classical
  let a := Classical.arbitrary S
  obtain ⟨m, hm, δ, hδ, hδ1, hminor⟩ := primitive_matrix_minorization hK hP a
  have hη := single_mem_simplex a
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  refine ⟨π, hπ, fun q hq ↦ (hq.matrix_power m).unique_of_minorization
    (matrix_power_rows_stochastic hK m) hη hδ hminor (hπ.matrix_power m),
    m, hm, δ, hδ, hδ1, fun f ↦ ?_⟩
  refine ⟨poissonBlockBias K π f m, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact expectation_poissonBlockBias hK m hη hδ hδ1 hminor hπ f
  · exact poissonBlockBias_equation hK m hη hδ hδ1 hminor hπ f
  · exact poissonBlockBias_norm_le hK m hη hδ hδ1 hminor hπ f
  · intro b hb
    exact poisson_solution_unique_of_power hK m hη hδ hδ1 hminor hπ hb.2.1
      (poissonBlockBias_equation hK m hη hδ hδ1 hminor hπ f) hb.1
      (expectation_poissonBlockBias hK m hη hδ hδ1 hminor hπ f)

end OptimizationDynamics.FiniteProbability
