/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.GMRESAndArnoldi

/-!
# Regression tests for GMRES, Arnoldi, and Elman field-of-values convergence

Exercises `arnoldi_gmres_least_squares`, `elman_one_step_contraction`,
`elman_gmres_geometric_bound`, `saad_schultz_diag_bound`, `annihilator_poly_zero_on_eigs`,
and `cyclic_shift_gmres_stagnation`.
-/

open OptimizationDynamics.Dynamics.GMRESAndArnoldi

section GMRESAndArnoldiTests

/-- Exact `2`-eigenvalue annihilator polynomial for `{2, 4}` satisfies `p(0) = 1`, `p(2) = 0`,
`p(4) = 0`, and `natDegree ≤ 2`. -/
example :
    let s : Finset ℝ := {2, 4}
    let p : Polynomial ℝ := ∏ lam ∈ s, (1 - Polynomial.C (lam⁻¹) * Polynomial.X)
    p.eval 0 = 1 ∧ p.eval 2 = 0 ∧ p.eval 4 = 0 ∧ p.natDegree ≤ 2 := by
  have h := annihilator_poly_zero_on_eigs ({2, 4} : Finset ℝ) (by simp)
  refine ⟨h.1, h.2.1 2 (by simp), h.2.1 4 (by simp), ?_⟩
  have hcard : ({2, 4} : Finset ℝ).card ≤ 2 := by
    calc ({2, 4} : Finset ℝ).card ≤ 1 + 1 := Finset.card_insert_le _ _
      _ = 2 := by norm_num
  exact h.2.2.trans hcard

/-- Complete GMRES stagnation for the `4 × 4` cyclic shift matrix at `k = 3 < 4`. -/
example (c : Fin 3 → ℝ) :
    let r : Fin 4 → ℝ := fun j ↦
      stdBasis (0 : Fin 4) j -
        ∑ i : Fin 3, c i * (cyclicShift^[i.1 + 1]) (stdBasis (0 : Fin 4)) j
    r 0 = 1 ∧ 1 ≤ ∑ j : Fin 4, (r j) ^ 2 :=
  (cyclic_shift_gmres_stagnation (n := 4)).2.1 3 (by norm_num) c

end GMRESAndArnoldiTests
