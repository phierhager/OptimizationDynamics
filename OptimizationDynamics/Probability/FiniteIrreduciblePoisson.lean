/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Probability.FiniteKernelMatrix
import OptimizationDynamics.Meta.Provenance
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import OptimizationDynamics.Probability.FinitePoisson
import OptimizationDynamics.Probability.FiniteLazy
import OptimizationDynamics.Probability.FinitePoissonPower
import OptimizationDynamics.Probability.FinitePrimitive

/-! # Original irreducible finite chains and Poisson equations

The original graph criterion, including periodic chains, constructs a unique
invariant probability and a unique centered Poisson solution for every real
observable. Lazification and a positive transition power supply the existing
Green-series solver. Exact rescaling solves the original one-step equation;
no mixing of the original single-time laws is needed.
-/

@[expose] public section

open Finset Function

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S]

/-- Native original graph irreducibility makes the original invariant probability
unique, even for periodic chains. -/
theorem IsInvariant.unique_of_irreducible {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) {p q : S → ℝ}
    (hp : IsInvariant K p) (hq : IsInvariant K q) : p = q := by
  classical
  have : Nonempty S := nonempty_of_mem_simplex hp.1
  let a := Classical.arbitrary S
  have hL := lazyTransition_rows_stochastic hK
  obtain ⟨m, _hm, δ, hδ, _hδ1, hminor⟩ :=
    primitive_matrix_minorization hL (lazyTransition_primitive hK hI) a
  have hpL := (invariant_lazyTransition_iff K p).mpr hp
  have hqL := (invariant_lazyTransition_iff K q).mpr hq
  exact (hpL.matrix_power m).unique_of_minorization
    (matrix_power_rows_stochastic hL m) (single_mem_simplex a) hδ hminor (hqL.matrix_power m)

/-- Every original finite irreducible chain has exactly one invariant probability. -/
theorem existsUnique_invariant_distribution_of_irreducible [Nonempty S] {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃! π, IsInvariant K π := by
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  exact ⟨π, hπ, fun q hq ↦ hq.unique_of_irreducible hK hI hπ⟩

/-- Centering makes original Poisson solutions unique under original native graph
irreducibility; aperiodicity and one-step minorization are unnecessary. -/
theorem poisson_solution_unique_of_irreducible {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) {π f b c : S → ℝ}
    (hπ : IsInvariant K π)
    (hb : b - markovOperator K b = f - fun _ ↦ expectation π f)
    (hc : c - markovOperator K c = f - fun _ ↦ expectation π f)
    (hb0 : expectation π b = 0) (hc0 : expectation π c = 0) : b = c := by
  classical
  have : Nonempty S := nonempty_of_mem_simplex hπ.1
  let a := Classical.arbitrary S
  have hL := lazyTransition_rows_stochastic hK
  obtain ⟨m, _hm, δ, hδ, hδ1, hminor⟩ :=
    primitive_matrix_minorization hL (lazyTransition_primitive hK hI) a
  have hπL := (invariant_lazyTransition_iff K π).mpr hπ
  have hdouble : (2 : ℝ) • b = (2 : ℝ) • c :=
    poisson_solution_unique_of_power hL m (single_mem_simplex a) hδ hδ1 hminor hπL
      (by rw [poisson_lazy_double]; exact hb)
      (by rw [poisson_lazy_double]; exact hc)
      (by
        change expectation π (fun s ↦ (2 : ℝ) * b s) = 0
        rw [expectation_mul, hb0, mul_zero])
      (by
        change expectation π (fun s ↦ (2 : ℝ) * c s) = 0
        rw [expectation_mul, hc0, mul_zero])
  funext s
  have h := congrFun hdouble s
  change 2 * b s = 2 * c s at h
  linarith

/-- **Constructed original Poisson solutions for every finite irreducible chain.**
The original stochastic rows and native graph irreducibility construct the
unique invariant probability, a positive uniform bias constant, and the unique
centered solution for every observable. Periodic original chains are included.
The solver uses the holding chain only internally and rescales back to the
original one-step equation. -/
@[main_result, folklore]
theorem exists_invariant_and_unique_poisson_solution_of_irreducible [Nonempty S]
    {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ f : S → ℝ,
        ∃! b : S → ℝ, expectation π b = 0 ∧
          b - markovOperator K b = (f - fun _ ↦ expectation π f) ∧ ‖b‖ ≤ C * ‖f‖ := by
  classical
  let a := Classical.arbitrary S
  have hL := lazyTransition_rows_stochastic hK
  obtain ⟨m, hm, δ, hδ, hδ1, hminor⟩ :=
    primitive_matrix_minorization hL (lazyTransition_primitive hK hI) a
  have hη := single_mem_simplex a
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  have hπL := (invariant_lazyTransition_iff K π).mpr hπ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨π, hπ, fun q hq ↦ hq.unique_of_irreducible hK hI hπ,
    (m : ℝ) / δ, div_pos hm' hδ, fun f ↦ ?_⟩
  let bL := poissonBlockBias (lazyTransition K) π f m
  have hP : (1 / 2 : ℝ) • bL - markovOperator K ((1 / 2 : ℝ) • bL) =
      f - fun _ ↦ expectation π f := by
    rw [poisson_lazy_rescale]
    exact poissonBlockBias_equation hL m hη hδ hδ1 hminor hπL f
  have hcenter : expectation π ((1 / 2 : ℝ) • bL) = 0 := by
    change expectation π (fun s ↦ (1 / 2 : ℝ) * bL s) = 0
    rw [expectation_mul, expectation_poissonBlockBias hL m hη hδ hδ1 hminor hπL f,
      mul_zero]
  refine ⟨(1 / 2 : ℝ) • bL, ⟨hcenter, hP, ?_⟩, fun b hb ↦
    poisson_solution_unique_of_irreducible hK hI hπ hb.2.1 hP hb.1 hcenter⟩
  calc
    ‖(1 / 2 : ℝ) • bL‖ = (1 / 2 : ℝ) * ‖bL‖ := by rw [norm_smul]; norm_num
    _ ≤ (1 / 2 : ℝ) * ((m : ℝ) * (2 * ‖f‖ / δ)) :=
      mul_le_mul_of_nonneg_left (poissonBlockBias_norm_le hL m hη hδ hδ1 hminor hπL f)
        (by norm_num)
    _ = _ := by ring

end OptimizationDynamics.FiniteProbability
