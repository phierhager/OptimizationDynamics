/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.DiscontinuousGalerkin1D

/-!
# Regression tests for 1D SIPG/NIPG discontinuous Galerkin

Exercises `sipgForm_coercive`, `nipgForm_coercive`, `sipg_zero_of_energy_zero`, and
`sipg_sharp_counterexample`.
-/

open OptimizationDynamics.PDE.Elliptic.DG1D

section DiscontinuousGalerkin1DTests

/-- Concrete SIPG coercivity at `σ = 4` on `n = 4` elements (`h = 1 / 4`): constant `1 / 4`. -/
example (v : DG1 4) :
    (1 / 4 : ℝ) * dgNormSq (1 / 4) v ≤ sipgForm (1 / 4) 4 v v := by
  have h := sipgForm_coercive (h := 1 / 4) (σ := 4) (by norm_num) (by norm_num) v
  norm_num at h ⊢
  exact h

/-- Sharp coercivity failure at `σ = 1 < 2`: `sipgForm 1 1 v v = -1 / 2 < 0`. -/
example :
    let v : DG1 1 := fun _ ↦ (0, 1)
    sipgForm 1 1 v v = -(1 / 2 : ℝ) := by
  intro v
  have h := (sipg_sharp_counterexample 1).2
  norm_num at h ⊢
  exact h

/-- NIPG is coercive even for tiny penalty `σ = 1 / 10`. -/
example (v : DG1 4) :
    (1 / 10 : ℝ) * dgNormSq (1 / 4) v ≤ nipgForm (1 / 4) (1 / 10) v v := by
  have h := nipgForm_coercive (h := 1 / 4) (σ := 1 / 10) (by norm_num) v
  norm_num at h ⊢
  exact h

end DiscontinuousGalerkin1DTests
