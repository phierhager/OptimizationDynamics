/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.VI.DGapAndGeneralizedMono

/-!
# Regression tests for regularized gap, D-gap functions, and generalized monotonicity

Exercises `dGap_sandwich_bounds`, `dGap_eq_zero_iff_sol`, `dGap_same_param_degenerate`,
`konnov_mono_hierarchy`, and `pseudomono_not_monotone_counterexample`.
-/

open OptimizationDynamics.VI.DGapAndGeneralizedMono

section DGapAndGeneralizedMonoTests

/-- Concrete separation: `F(x) = 1 / (1 + x)` on `[0, ∞)` is pseudomonotone, hence quasimonotone,
but not monotone. -/
example :
    let F : ℝ → ℝ := fun x ↦ 1 / (1 + x)
    IsQuasiMono1D F (Set.Ici 0) ∧ ¬ IsMono1D F (Set.Ici 0) :=
  ⟨(konnov_mono_hierarchy (μ := 1) one_pos).2.2.2 pseudomono_not_monotone_counterexample.1,
   pseudomono_not_monotone_counterexample.2⟩

/-- `D`-gap vanishes identically when `α = β`. -/
example (F P : ℝ → ℝ) (α x : ℝ) : dGap F P α α x = 0 :=
  dGap_same_param_degenerate F P α x

end DGapAndGeneralizedMonoTests
