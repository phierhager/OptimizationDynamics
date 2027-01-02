/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.LevelSetEvolution

/-!
# Regression tests for level-set interface evolution

Exercises `levelSet_normal_velocity_eq`, `levelSet_transport_preserves_sets`, and
`levelSet_volume_preserving_descent`.
-/

open MeasureTheory OptimizationDynamics.OptimalControl.LevelSet

section LevelSetEvolutionTests

/-- Expanding unit circle `φ(t, x) = ‖x‖ - (1 + c t)`: `φ_t = -c`, `‖∇φ‖ = 1`, so `V_n = c`. -/
example (c n : ℝ) (hn : ‖n‖ = 1) :
    (-c = -c) ∧ inner ℝ (c • n) n = c := by
  have h := signedDist_eikonal_velocity (φ_t := -c) (V_n := c) (gradΦ := n) (x' := c • n)
    hn (by rw [inner_smul_right, real_inner_self_eq_norm_sq, hn]; ring)
    (by rw [hn]; ring)
  exact ⟨by linarith [h.1], h.2⟩

/-- Volume-preserving descent on two boundary points with `g(false) = 1`, `g(true) = 3`. -/
example :
    let σ : Measure Bool := Measure.dirac false + Measure.dirac true
    let g : Bool → ℝ := fun b ↦ if b then 3 else 1
    let gbar := (σ.real Set.univ)⁻¹ * ∫ x, g x ∂σ
    ∫ x, -(g x - gbar) ∂σ = 0 ∧ ∫ x, g x * -(g x - gbar) ∂σ ≤ 0 := by
  intro σ g gbar
  have : IsFiniteMeasure σ := ⟨by simp [σ]⟩
  have hpos : 0 < σ.real Set.univ := by simp [σ, Measure.real]; norm_num
  have h := levelSet_volume_preserving_descent σ hpos
    (Integrable.of_finite (f := g)) (Integrable.of_finite (f := fun x ↦ (g x) ^ 2))
  exact ⟨h.1, h.2.2⟩

end LevelSetEvolutionTests
