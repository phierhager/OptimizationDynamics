/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import OptimizationDynamics.Geometry.Simplex.Basic
import OptimizationDynamics.Foundations.LinearAlgebra.Matrix.Primitive
import OptimizationDynamics.Probability.FiniteKernelMatrix

/-! # Constructed minorization for original primitive finite chains

A native primitive power has positive entries. The minimum of one original
column constructs a positive common probability component of that power.
Original irreducibility and positive holding entries construct the power too.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]

/-- An original native primitive stochastic matrix constructs a positive
minorization of a matrix power, around any chosen original reference state. -/
theorem primitive_matrix_minorization {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hP : Matrix.IsPrimitive K) (a : S) :
    ∃ N > 0, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ s t, δ * (Pi.single a 1 : S → ℝ) t ≤ (K ^ N) s t := by
  classical
  obtain ⟨N, hN, hpos⟩ := hP.exists_pos_pow
  let δ := (univ : Finset S).inf' univ_nonempty (fun s ↦ (K ^ N) s a)
  have hδ : 0 < δ := (lt_inf'_iff univ_nonempty).mpr fun s _ ↦ hpos s a
  have hδs (s : S) : δ ≤ (K ^ N) s a := inf'_le _ (mem_univ s)
  have hp := matrix_power_rows_stochastic hK N
  have hentry : (K ^ N) a a ≤ 1 := by
    calc
      (K ^ N) a a ≤ ∑ t, (K ^ N) a t := single_le_sum (fun t _ ↦ (hp a).1 t) (mem_univ a)
      _ = 1 := (hp a).2
  refine ⟨N, hN, δ, hδ, (hδs a).trans hentry, ?_⟩
  intro s t
  by_cases ht : t = a
  · subst t
    simpa using hδs s
  · simpa [Pi.single_apply, ht] using (hp s).1 t

/-- **Constructed common-power minorization from original graph data.** Original
irreducibility, stochastic rows and positive holding entries produce the power,
positive minorization mass and common component used for quantitative mixing. -/
@[main_result, folklore]
theorem irreducible_holding_power_minorization {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) (hdiag : ∀ s, 0 < K s s) :
    ∃ N > 0, ∃ η ∈ simplex S, ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
      ∀ s t, δ * η t ≤ (K ^ N) s t := by
  classical
  let a := Classical.arbitrary S
  obtain ⟨N, hN, δ, hδ, hδ1, hminor⟩ :=
    primitive_matrix_minorization hK (hI.primitive_of_positive_diagonal hdiag) a
  exact ⟨N, hN, Pi.single a 1, single_mem_simplex a, δ, hδ, hδ1, hminor⟩

end OptimizationDynamics.FiniteProbability
