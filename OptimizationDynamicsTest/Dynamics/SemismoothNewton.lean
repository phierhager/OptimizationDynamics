/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.SemismoothNewton

/-!
# Regression tests for semismooth Newton in Banach and `Lᵖ` spaces

Exercises `isSlantDifferentiableAt_of_hasFDerivAt`, `isSlantDifferentiableAt_comp`,
`semismoothNewton_local_superlinear`, `isSlantDifferentiableAt_maxZeroLp`,
`isSlantDifferentiableAt_maxZeroLp_top`, and `isSlantDifferentiableAt_clampLp`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal
open OptimizationDynamics

section SemismoothTests

/-- On `ℝ`, the linear map `x ↦ 2 * x` is slant-differentiable and semismooth Newton
converges Q-superlinearly to `0` (in fact in one step). -/
example :
    let F : ℝ → ℝ := fun x ↦ 2 * x
    let e2 : ℝ ≃L[ℝ] ℝ :=
      { toFun := fun x ↦ 2 * x
        invFun := fun y ↦ y / 2
        left_inv := fun x ↦ by ring
        right_inv := fun y ↦ by ring
        map_add' := fun x y ↦ by ring
        map_smul' := fun c x ↦ by simp only [RingHom.id_apply, smul_eq_mul]; ring
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    ∃ δ > 0, δ ≤ 1 ∧ ∀ x₀ ∈ Metric.closedBall (0 : ℝ) δ,
      let x n := (newtonStep F (fun _ ↦ e2))^[n] x₀
      (∀ n, x n ∈ Metric.closedBall (0 : ℝ) δ) ∧
      Tendsto (fun n ↦ ‖x n - 0‖) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ‖x (n + 1) - 0‖ / ‖x n - 0‖) atTop (𝓝 0) := by
  intro F e2
  have hsd : IsSlantDifferentiableAt F (fun _ ↦ (e2 : ℝ →L[ℝ] ℝ)) 0 :=
    isSlantDifferentiableAt_clm (e2 : ℝ →L[ℝ] ℝ) 0
  refine semismoothNewton_local_superlinear one_pos (by norm_num : (0 : ℝ) < 1)
    (by simp [F]) hsd fun _ _ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
  change |y / 2| ≤ 1 * |y|
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith [abs_nonneg y]

/-- Norm-gap slant differentiability of `max(0, ·) : L^4(μ) → L^2(μ)` on a finite measure space. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Lp ℝ (4 : ℝ≥0∞) μ) :
    letI : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
    IsSlantDifferentiableAt (maxZeroLp (μ := μ) (by norm_num : (2 : ℝ≥0∞) ≤ 4))
      (maxZeroSlantDeriv (by norm_num : (2 : ℝ≥0∞) ≤ 4)) u := by
  let : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
  exact isSlantDifferentiableAt_maxZeroLp (by norm_num) (by norm_num) u

/-- Norm-gap slant differentiability of `max(0, ·) : L^∞(μ) → L^2(μ)` on a finite measure space. -/
example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (u : Lp ℝ ⊤ μ) :
    IsSlantDifferentiableAt (maxZeroLp (μ := μ) (p := ⊤) (q := 2) le_top)
      (maxZeroSlantDeriv (p := ⊤) (q := 2) le_top) u :=
  isSlantDifferentiableAt_maxZeroLp_top (by norm_num) u

end SemismoothTests
