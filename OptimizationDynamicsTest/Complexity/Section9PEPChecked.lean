/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Complexity.Interpolation.GramRealization
import OptimizationDynamics.Complexity.Interpolation.GramRank
import OptimizationDynamics.Complexity.Interpolation.PEP
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Regression tests for Section 9 Gram realization, rank constraints, and PEP duality

Pins concrete witnesses for:
* PSD Gram matrix factorization and realization in `EuclideanSpace ℝ (Fin 2)` (`9.01`).
* Strict non-realizability of the `2 × 2` identity Gram matrix in `ℝ^1` (`9.02`).
* Exact rank-1 spectral decomposition and trace truncation error bound (`9.02`).
* Concrete weak SDP PEP duality certificate on an arbitrary real inner product space (`9.03`).
* Axiom audit (`#print axioms`) for every `@[main_result]` in `GramRealization`, `GramRank`,
  and `PEP`.
-/

open OptimizationDynamics OptimizationDynamics.ConvexDuality Matrix Set
open scoped InnerProductSpace

section Section9Witnesses

/-- The `2 × 2` identity matrix is PSD of rank 2, realizable in `ℝ^2`, and not realizable in
`ℝ^1`. -/
example :
    (∃ v : Fin 2 → EuclideanSpace ℝ (Fin 2), Matrix.gram ℝ v = (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    ¬ ∃ v : Fin 2 → EuclideanSpace ℝ (Fin 1),
        Matrix.gram ℝ v = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hpsd : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := Matrix.PosSemidef.one
  have hrank : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank = 2 := by
    simp [Matrix.rank_one]
  refine ⟨(pos_semidef_rank_le_iff_exists_gram_euclidean _ 2).mp ⟨hpsd, by omega⟩, ?_⟩
  refine not_exists_gram_of_finrank_lt_rank ?_
  rw [finrank_euclideanSpace_fin, hrank]
  omega

/-- Spectral rank-1 truncation of the `2 × 2` identity at target rank `d = 1` achieves trace
error at most `(2 - 1) / 2 * trace(I₂) = 1`. -/
example :
    ∃ G₁ : Matrix (Fin 2) (Fin 2) ℝ,
      G₁.PosSemidef ∧ G₁.rank ≤ 1 ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - G₁).PosSemidef ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - G₁).trace ≤ 1 := by
  obtain ⟨G₁, hpsd, hrank, hrem, htr⟩ :=
    exists_low_rank_psd_truncation_trace_le (G := (1 : Matrix (Fin 2) (Fin 2) ℝ))
      Matrix.PosSemidef.one 1
  have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℝ).trace = 2 := by simp [Matrix.trace_one]
  have htr' : (2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) - G₁).trace ≤
      1 * (1 : Matrix (Fin 2) (Fin 2) ℝ).trace := by
    convert htr using 2 <;> norm_num
  refine ⟨G₁, hpsd, hrank, hrem, ?_⟩
  rw [htr1] at htr'
  linarith

/-- Any `L`-smooth convex function on an arbitrary real inner product space satisfies the
dimension-free PEP relaxation bound `pepPrimalValue H P L ≤ pepSDPValue P L`. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (P : PEPProblem (Fin 2) (Fin 1) (Fin 1)) :
    pepPrimalValue H P 1 ≤ pepSDPValue P 1 :=
  pep_primal_value_le_sdp_value P (by norm_num)

end Section9Witnesses

#print axioms OptimizationDynamics.pos_semidef_iff_exists_transpose_mul_self
#print axioms OptimizationDynamics.pos_semidef_iff_exists_gram
#print axioms OptimizationDynamics.exists_gram_eq_of_pos_semidef_of_card_le_finrank
#print axioms OptimizationDynamics.exists_gram_eq_of_pos_semidef_of_not_finite_dimensional
#print axioms OptimizationDynamics.gram_eq_iff_exists_linear_isometry_equiv
#print axioms OptimizationDynamics.smooth_convex_gram_realization_iff
#print axioms OptimizationDynamics.smooth_convex_hilbert_gram_realization_iff
#print axioms OptimizationDynamics.smooth_strongly_convex_gram_realization_iff

#print axioms OptimizationDynamics.pos_semidef_rank_le_iff_exists_factor
#print axioms OptimizationDynamics.pos_semidef_rank_le_iff_exists_gram_euclidean
#print axioms OptimizationDynamics.gram_rank_le_finrank
#print axioms OptimizationDynamics.pos_semidef_rank_le_finrank_iff_exists_gram
#print axioms OptimizationDynamics.not_exists_gram_of_finrank_lt_rank
#print axioms OptimizationDynamics.smooth_convex_gram_realization_dim_iff
#print axioms OptimizationDynamics.smooth_convex_gram_realization_dim_free_of_card_le
#print axioms OptimizationDynamics.exists_pos_rank_one_sum_of_pos_semidef
#print axioms OptimizationDynamics.exists_low_rank_psd_truncation_trace_le

#print axioms OptimizationDynamics.pep_smooth_convex_sup_eq
#print axioms OptimizationDynamics.pep_smooth_strongly_convex_sup_eq
#print axioms OptimizationDynamics.pep_primal_value_le_sdp_value
#print axioms OptimizationDynamics.cocoercive_gram_constraint
#print axioms OptimizationDynamics.monotone_lipschitz_gram_constraints
#print axioms OptimizationDynamics.smooth_convex_gram_implies_cocoercive_gram
#print axioms OptimizationDynamics.pep_smooth_convex_weak_duality_sdp_le
#print axioms OptimizationDynamics.pep_smooth_convex_weak_duality_certificate
#print axioms OptimizationDynamics.pep_smooth_convex_strong_duality
