/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Directional tests for bounded oracle errors

Scalar error bounds retain only generator norms. A directional test retains the
inner products with the generators. These tests are necessary conditions for a
robust terminal error bound and can certify precision-budget lower bounds.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace

namespace OptimizationDynamics.Precision

variable {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Fintype ι]

/-- Every error in a specified box produces a terminal error of norm at most `ε`.
The columns `g` can already include propagation through later algorithm steps. -/
def RobustBoxBound (base : H) (g : ι → H) (scale : ι → ℝ) (ε : ℝ) : Prop :=
  ∀ z : ι → ℝ, (∀ i, |z i| ≤ scale i) → ‖base + ∑ i, z i • g i‖ ≤ ε

/-- Every vector in the unit ball gives a necessary directional constraint for a
robust box bound. The sign of each scalar error is chosen independently. -/
theorem RobustBoxBound.directional_constraint {base v : H} {g : ι → H}
    {scale : ι → ℝ} {ε : ℝ} (h : RobustBoxBound base g scale ε)
    (hscale : ∀ i, 0 ≤ scale i) (hv : ‖v‖ ≤ 1) :
    ∑ i, scale i * |⟪v, g i⟫_ℝ| ≤ ε - ⟪v, base⟫_ℝ := by
  classical
  let z : ι → ℝ := fun i ↦ if 0 ≤ ⟪v, g i⟫_ℝ then scale i else -scale i
  have hz : ∀ i, |z i| ≤ scale i := by
    intro i
    dsimp [z]
    split <;> simp [abs_of_nonneg (hscale i)]
  have hsign (i : ι) : z i * ⟪v, g i⟫_ℝ = scale i * |⟪v, g i⟫_ℝ| := by
    dsimp [z]
    split_ifs with hi
    · rw [abs_of_nonneg hi]
    · rw [abs_of_neg (lt_of_not_ge hi)]
      ring
  have heq : ⟪v, base + ∑ i, z i • g i⟫_ℝ =
      ⟪v, base⟫_ℝ + ∑ i, scale i * |⟪v, g i⟫_ℝ| := by
    simp only [inner_add_right, inner_sum, real_inner_smul_right, hsign]
  have hinner := real_inner_le_norm v (base + ∑ i, z i • g i)
  have hnorm := h z hz
  have hmul : ‖v‖ * ‖base + ∑ i, z i • g i‖ ≤ ‖base + ∑ i, z i • g i‖ :=
    mul_le_of_le_one_left (norm_nonneg _) hv
  rw [heq] at hinner
  linarith

end OptimizationDynamics.Precision
