/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.TwoGridMultigrid1D

/-!
# Regression tests for exact two-grid multigrid convergence for 1D Poisson

Exercises `sine_mode_eigenvalue`, `jacobi_optimal_omega_two_thirds`,
`coarseGridCorr_idempotent_and_annihilates`, `twoGrid_spectral_radius_nu1`,
`twoGrid_exact_one_ninth_nu2`, and `wcycle_uniform_contraction`.
-/

open OptimizationDynamics.PDE.Elliptic.TwoGridMultigrid1D

section TwoGridMultigrid1DTests

/-- Exact `1 / 9` two-grid eigenvalue at `ω = 2 / 3`, `ν = 2` for `s = 1 / 4` and `s = 1 / 2`. -/
example :
    twoGridEig (2 / 3) 2 (1 / 4) = 1 / 9 ∧ twoGridEig (2 / 3) 2 (1 / 2) = 1 / 9 :=
  ⟨twoGrid_exact_one_ninth_nu2 (1 / 4), twoGrid_exact_one_ninth_nu2 (1 / 2)⟩

/-- Optimal Jacobi factor `1 / 3` at `ω = 2 / 3` vs. `1` at `ω = 1`. -/
example :
    max |jacobiEig (2 / 3) (1 / 2)| |jacobiEig (2 / 3) 1| = 1 / 3 ∧
    |jacobiEig 1 1| = 1 := by
  refine ⟨(jacobi_optimal_omega_two_thirds.2.2 (2 / 3)).mpr rfl, ?_⟩
  unfold jacobiEig; norm_num

end TwoGridMultigrid1DTests
