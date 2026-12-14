/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientDescent

/-!
# Euler steps for overdamped Langevin dynamics

The unadjusted Langevin algorithm uses the Euler–Maruyama update of
`dX = −∇U(X) dt + √2 dB`. The noise argument is one standardized increment,
so the deterministic step can be used along a sampled noise sequence.
-/

@[expose] public section

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The unadjusted Langevin step with standardized noise input `ξ`. -/
noncomputable def langevinStep (h : ℝ) (F : H → H) (x ξ : H) : H :=
  gradientStep h F x + Real.sqrt (2 * h) • ξ

@[simp]
theorem langevinStep_zero_noise (h : ℝ) (F : H → H) (x : H) :
    langevinStep h F x 0 = gradientStep h F x := by simp [langevinStep]

/-- The Euler recursion driven by the given sequence of standardized increments. -/
noncomputable def langevinIterate (h : ℝ) (F : H → H) (ξ : ℕ → H) (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 => langevinStep h F (langevinIterate h F ξ x₀ n) (ξ n)

/-- A synchronous coupling cancels the stochastic increment exactly. -/
theorem langevinStep_sub_same_noise (h : ℝ) (F : H → H) (x y ξ : H) :
    langevinStep h F x ξ - langevinStep h F y ξ = gradientStep h F x - gradientStep h F y := by
  simp [langevinStep]

alias ulaStep := langevinStep

alias unadjustedLangevinStep := langevinStep

alias ulaIterate := langevinIterate

alias unadjustedLangevinIterate := langevinIterate

end OptimizationDynamics
