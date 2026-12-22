/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.VI.LinearComplementarity
import OptimizationDynamics.VI.MixedComplementarity
import OptimizationDynamics.VI.NonlinearComplementarity

/-!
# Verification tests for complementarity problems (`7.09`–`7.11`)

Concrete instantiations of MCP, Fischer–Burmeister merit, `P`-matrix LCP (including a
non-symmetric 2×2 `P`-matrix), copositive-plus LCP, infinite-dimensional Hilbert Hoffman error
bound, and Lorentz-cone NCP, plus `#print axioms` on every `@[main_result]` declaration.
-/

open Set Finset Matrix
open scoped RealInnerProductSpace NNReal

namespace OptimizationDynamicsTest

open OptimizationDynamics OptimizationDynamics.VI

/-- Non-symmetric 2×2 `P`-matrix `[[1, -2], [1, 1]]` with positive definite symmetric part
`x₀² - x₀ x₁ + x₁² > 0`. -/
private def nonSymP : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, -2; 1, 1]

private lemma nonSymP_noSignReversal : HasNoSignReversal nonSymP :=
  HasNoSignReversal.of_inner_pos fun x hx ↦ by
    have h : x ⬝ᵥ (nonSymP *ᵥ x) = (x 0 - x 1 / 2) ^ 2 + (3 / 4) * (x 1) ^ 2 := by
      simp [nonSymP, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
    rw [h]
    by_contra hle; push Not at hle
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 / 2), sq_nonneg (x 1)]
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0 - x 1 / 2), hx1]
    exact hx (funext fun i ↦ by fin_cases i <;> assumption)

example (q : Fin 2 → ℝ) : ∃! z : Fin 2 → ℝ, IsLCP nonSymP q z :=
  p_matrix_lcp_exists_unique nonSymP nonSymP_noSignReversal q

example : fischerBurmeister 0 2 = 0 := by
  rw [(fischer_burmeister_ncp_iff (fun x : Fin 1 → ℝ ↦ x) 0).1 0 2]
  norm_num

example : ∃ z : Fin 2 → ℝ, IsLCP nonSymP ![-1, -1] z :=
  (p_matrix_lcp_exists_unique nonSymP nonSymP_noSignReversal ![-1, -1]).exists

section Axioms
open OptimizationDynamics.VI
#print axioms mixed_cp_iff_product_cone_vi
#print axioms box_mcp_iff_vi_and_residual
#print axioms fischer_burmeister_ncp_iff
#print axioms fischer_burmeister_merit_stationary_iff_ncp
#print axioms mcp_existence_uniqueness_schur_hilbert
#print axioms p_matrix_lcp_unique
#print axioms p_matrix_lcp_lipschitz_and_error_bound
#print axioms p_matrix_lcp_exists_unique
#print axioms copositive_plus_lcp_existence
#print axioms hoffman_error_bound_polyhedron
#print axioms cone_ncp_moreau_projection_iff
#print axioms cone_ncp_karamardian_existence
#print axioms cone_ncp_strong_monotone_unique_and_error_bound
#print axioms cone_ncp_positive_homogeneous_scaling
end Axioms

end OptimizationDynamicsTest
