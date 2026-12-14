/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex

/-!
# The classical subgradient method

Each update subtracts a positive multiple of a selected convex
subgradient. The subgradient is selected at the current iterate and may
vary arbitrarily among the elements of the subdifferential.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Take a subgradient step with the supplied subgradient `g`. -/
def subgradientStep (η : ℝ) (g x : H) : H := x - η • g

/-- An unconstrained subgradient trajectory with step sizes `η` and
subgradient selections `g`. -/
structure IsSubgradientDescent (f : H → ℝ) (η : ℕ → ℝ) (x g : ℕ → H) : Prop where
  subgradient : ∀ n, g n ∈ subdifferentialOn f univ (x n)
  step : ∀ n, x (n + 1) = subgradientStep (η n) (g n) (x n)

/-- The one-step comparison inequality against any point `p`. -/
theorem IsSubgradientDescent.sq_dist_add_objective_sub_le
    {f : H → ℝ} {η : ℕ → ℝ} {x g : ℕ → H} (h : IsSubgradientDescent f η x g)
    (p : H) (n : ℕ) (hη : 0 ≤ η n) :
    ‖x (n + 1) - p‖ ^ 2 + 2 * η n * (f (x n) - f p) ≤
      ‖x n - p‖ ^ 2 + η n ^ 2 * ‖g n‖ ^ 2 := by
  have hg := (h.subgradient n).2 p (mem_univ p)
  rw [← neg_sub (x n) p, inner_neg_right] at hg
  have hlin : f (x n) - f p ≤ ⟪g n, x n - p⟫_ℝ := by linarith only [hg]
  rw [h.step, subgradientStep, show x n - η n • g n - p = (x n - p) - η n • g n by abel,
    norm_sub_sq_real, real_inner_smul_right, real_inner_comm (g n) (x n - p),
    norm_smul, mul_pow, Real.norm_of_nonneg hη]
  linarith only [mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 * η n by positivity)]

end OptimizationDynamics
