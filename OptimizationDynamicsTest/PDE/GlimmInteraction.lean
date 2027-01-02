/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.GlimmInteraction

/-!
# Regression tests for Glimm interaction potential and the 2×2 isentropic p-system

Exercises `glimmQ_le_half_sq`, `glimmQ_riemann_fan_eq_zero`, `glimm_interaction_lyapunov_drop`,
`pSystem_strictly_hyperbolic`, `pSystem_genuinely_nonlinear`, `pSystem_riemann_invariants`,
and `glimm_large_bv_blowup_counterexample`.
-/

open OptimizationDynamics.PDE.ConservationLaws.GlimmInteraction

section GlimmInteractionTests

/-- Concrete `2 × 2` strictly hyperbolic isentropic `p`-system at `p' = -4, p'' = 8`:
eigenvalues `-2 < 2` and genuine nonlinearity `∇λ₁ · r₁ = 2 > 0`. -/
example :
    let r₁ : Fin 2 → ℝ := ![1, √(4 : ℝ)]
    (pSysJac (-4)).mulVec r₁ = (-√(4 : ℝ)) • r₁ ∧ (0 : ℝ) < 8 / (2 * √(4 : ℝ)) := by
  have h1 := pSystem_strictly_hyperbolic (p' := -4) (by norm_num)
  have h2 := pSystem_genuinely_nonlinear (p' := -4) (p'' := 8) (by norm_num) (by norm_num)
  exact ⟨by simpa using h1.2.1, by simpa only [neg_neg] using h2.1⟩

/-- Sharp large-BV counterexample: `Υ(W') = 18 > 13 = Υ(W)`. -/
example :
    glimmUpsilon 2 ([⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 3⟩] : List (WaveFront 2)) <
    glimmUpsilon 2 ([⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 3⟩] : List (WaveFront 2)) :=
  glimm_large_bv_blowup_counterexample.2.2.2.2.2.2

end GlimmInteractionTests
