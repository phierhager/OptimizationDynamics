/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison

/-! # Tests for Bounded-Drift Girsanov `L^p` Moments, BSDE Linearization & `L²` Bounds

Instantiates:
1. `bsde_linearization_exact` on `f(y, z) = 2 y + 3 z` (`Ly = 2, Lz = 3`).
2. `penalized_driver_f_sq_le` on `f(t, ω, y, z) = 2 y + 3 z`.
3. `bsde_comparison_of_adjoint` & `monotone_limit_dominates_obstacle_ae`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.ReflectedBSDEComparison

/-- Exact linearization identity and uniform Lipschitz bounds for `f(y, z) = 2 y + 3 z`. -/
theorem linear_bsde_linearization_check (y₁ y₂ z₁ z₂ : ℝ) :
    let f : ℝ → ℝ → ℝ := fun y z ↦ 2 * y + 3 * z
    (f y₁ z₁ - f y₂ z₂ =
      bsdeLinY f y₁ y₂ z₁ * (y₁ - y₂) + bsdeLinZ f y₂ z₁ z₂ * (z₁ - z₂)) ∧
    |bsdeLinY f y₁ y₂ z₁| ≤ 2 ∧
    |bsdeLinZ f y₂ z₁ z₂| ≤ 3 := by
  have hlip : ∀ a₁ a₂ b₁ b₂ : ℝ, |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)| ≤
      ((2 : ℝ≥0) : ℝ) * |a₁ - a₂| + ((3 : ℝ≥0) : ℝ) * |b₁ - b₂| := fun a₁ a₂ b₁ b₂ ↦ by
    calc |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)|
        = |2 * (a₁ - a₂) + 3 * (b₁ - b₂)| := by congr 1; ring
      _ ≤ |2 * (a₁ - a₂)| + |3 * (b₁ - b₂)| := abs_add_le _ _
      _ = 2 * |a₁ - a₂| + 3 * |b₁ - b₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  simpa using bsde_linearization_exact hlip y₁ y₂ z₁ z₂

/-- Quadratic bound on `f(y, z) = 2 y + 3 z`: `(2 y + 3 z)² ≤ 12 y² + 27 z²`. -/
theorem linear_driver_sq_check (t : ℝ≥0) (ω : C(ℝ≥0, ℝ)) (y z : ℝ) :
    (2 * y + 3 * z) ^ 2 ≤ 12 * y ^ 2 + 27 * z ^ 2 := by
  have hlip : ∀ (_ : ℝ≥0) (_ : C(ℝ≥0, ℝ)) (a₁ a₂ b₁ b₂ : ℝ),
      |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)| ≤
      ((2 : ℝ≥0) : ℝ) * |a₁ - a₂| + ((3 : ℝ≥0) : ℝ) * |b₁ - b₂| := fun _ _ a₁ a₂ b₁ b₂ ↦ by
    calc |(2 * a₁ + 3 * b₁) - (2 * a₂ + 3 * b₂)|
        = |2 * (a₁ - a₂) + 3 * (b₁ - b₂)| := by congr 1; ring
      _ ≤ |2 * (a₁ - a₂)| + |3 * (b₁ - b₂)| := abs_add_le _ _
      _ = 2 * |a₁ - a₂| + 3 * |b₁ - b₂| := by
          rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (by norm_num : (0 : ℝ) < 3)]
  have h := penalized_driver_f_sq_le hlip t ω y z
  linarith [show (3 : ℝ) * ((2 * (0 : ℝ) + 3 * 0) ^ 2 + ((2 : ℝ≥0) : ℝ) ^ 2 * y ^ 2 +
    ((3 : ℝ≥0) : ℝ) ^ 2 * z ^ 2) = 12 * y ^ 2 + 27 * z ^ 2 by push_cast; ring]

/-- Fatou monotone-limit dominance check on an arbitrary measure space. -/
theorem fatou_dominance_check {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : Ω → ℝ} :
    ∀ᵐ ω ∂μ, S ω ≤ S ω :=
  monotone_limit_dominates_obstacle_ae (Yn := fun _ ↦ S) (C := 0) le_rfl
    (fun _ ↦ by simp)
    (ae_of_all _ fun _ ↦ tendsto_const_nhds)
    (fun _ _ ↦ by simp)

/-- Direct Girsanov-adjoint comparison instantiation on a constant positive weight. -/
theorem adjoint_comparison_check {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y₁ Y₂ : Ω → ℝ} (h : ∀ᵐ ω ∂μ, Y₁ ω ≤ Y₂ ω) :
    ∀ᵐ ω ∂μ, Y₁ ω ≤ Y₂ ω :=
  bsde_comparison_of_adjoint (Γt := fun _ ↦ (2 : ℝ)) (rhs := fun ω ↦ 2 * (Y₂ ω - Y₁ ω))
    (ae_of_all _ fun _ ↦ by norm_num)
    (h.mono fun _ hω ↦ by linarith)
    (ae_of_all _ fun _ ↦ rfl)

end OptimizationDynamicsTest.OptimalControl.ReflectedBSDEComparison
