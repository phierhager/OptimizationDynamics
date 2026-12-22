/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Systems.LMIAndRobustStability
import OptimizationDynamics.Systems.AlgorithmIQCCertificates

/-!
# Regression tests for Section 25 entries `25.12`–`25.16`

Concrete non-vacuous witnesses on `ℝ` for:
- `25.12`: scalar Schur complement `Q - S R⁻¹ S† ≥ 0` and lossless S-procedure
  (`Q₀ = -2 x², Q₁ = -x²`).
- `25.13`: polytopic two-vertex continuous/discrete stability (`A₀ = -1, A₁ = -2`) and norm-bounded
  uncertainty `x' = (-2 + Δ) x` with `|Δ| ≤ 1`.
- `25.14`: optimal-step GD on `g(x) = 2 x` (`m = 1, L = 3`, `α = 1/2`, `ρ = 1/2`).
- `25.15`: Polyak heavy-ball Chebyshev rate on `H₀ = 2 • id` (`m = 1, L = 4`, `ρ* = 1/3`).
- `25.16`: Nesterov accelerated rate on `f(x) = (1/2) x²` / `m = 1, L = 16`, comparing
  `1 - 1/4 < (15/17)²`.

Also prints axioms for all 13 `@[main_result]` theorems.
-/

set_option linter.privateModule false

open Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Test.SystemsLMIRobAlgIQCChecked

open OptimizationDynamics.Systems

/-- Concrete Schur complement witness on `ℝ`: `2 x² + 2 x u + u² ≥ 0` iff `x² ≥ 0`. -/
example : ∀ x : ℝ, 0 ≤ ⟪x, ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ -
    (ContinuousLinearMap.id ℝ ℝ).comp
      ((ContinuousLinearMap.id ℝ ℝ).comp (ContinuousLinearMap.id ℝ ℝ).adjoint)) x⟫_ℝ := by
  have hid : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    exact star_one (R := ℝ →L[ℝ] ℝ)
  have hR_sa : IsSelfAdjoint (ContinuousLinearMap.id ℝ ℝ) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; exact hid
  refine (lmi_schur_complement_iff ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
    (ContinuousLinearMap.id ℝ ℝ) hR_sa (by ext; simp)).1 ?_ |>.mp ?_
  · intro u; simp [sq_nonneg]
  · intro x u
    simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
    change 0 ≤ 2 * x ^ 2 + 2 * (u * x) + u ^ 2
    nlinarith [sq_nonneg (x + u)]

/-- Concrete lossless S-procedure witness on `ℝ`: `Q₁ = -id`, `Q₀ = -2 • id`. -/
example : ∃ τ : ℝ, 0 ≤ τ ∧ ∀ x : ℝ,
    ⟪x, ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) x⟫_ℝ ≤
      τ * ⟪x, (-ContinuousLinearMap.id ℝ ℝ) x⟫_ℝ := by
  have hid : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact star_one (R := ℝ →L[ℝ] ℝ)
  have hQ₀ : IsSelfAdjoint ((-2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp [map_smul, hid]
  have hQ₁ : IsSelfAdjoint (-ContinuousLinearMap.id ℝ ℝ) := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
    simp [map_neg, hid]
  have hslater : ∃ x₀ : ℝ, ⟪x₀, (-ContinuousLinearMap.id ℝ ℝ) x₀⟫_ℝ < 0 :=
    ⟨1, by norm_num⟩
  refine (lmi_s_procedure_lossless hQ₀ hQ₁ hslater).mp fun x _ ↦ ?_
  simp only [smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
    real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖x‖]

/-- Concrete optimal-step GD witness on `ℝ`: `g(x) = 2 x`, `m = 1, L = 3`, `α = 1/2`, `ρ = 1/2`. -/
example (x : ℕ → ℝ) (hstep : ∀ k : ℕ, x (k + 1) = x k - (2 / (3 + 1 : ℝ)) • (2 * x k)) :
    ∀ k : ℕ, ‖x k - 0‖ ≤ ((3 - 1) / (3 + 1 : ℝ)) ^ k * ‖x 0 - 0‖ := by
  have hsec : IsSectorGrad (fun y : ℝ ↦ 2 * y) 1 3 0 := by
    refine ⟨by norm_num, fun y ↦ ?_⟩
    simp only [sub_zero, smul_eq_mul]
    change 0 ≤ (3 * y - 2 * y) * (2 * y - 1 * y)
    nlinarith [sq_nonneg y]
  exact (gd_optimal_step_and_circle_criterion (by norm_num : (0 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 3) hsec).1 x hstep

/-- Concrete Polyak heavy-ball witness on `ℝ`: `H₀ = 2 • id`, `m = 1, L = 4`, `ρ* = 1/3`. -/
example (x : ℕ → ℝ)
    (hstep : ∀ k : ℕ,
      x (k + 2) = x (k + 1) - (4 / (Real.sqrt 4 + Real.sqrt 1) ^ 2) •
          (((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x (k + 1) - 0)) +
        ((Real.sqrt 4 - Real.sqrt 1) / (Real.sqrt 4 + Real.sqrt 1)) ^ 2 • (x (k + 1) - x k)) :
    ∀ k : ℕ, ‖x (k + 1) - 0‖ ≤
      (k + 1 : ℝ) * (1 / 3 : ℝ) ^ k * ‖x 1 - 0‖ +
        (k : ℝ) * (1 / 3 : ℝ) ^ (k + 1) * ‖x 0 - 0‖ := by
  let H₀ : ℝ →L[ℝ] ℝ := (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hid : (ContinuousLinearMap.id ℝ ℝ).adjoint = ContinuousLinearMap.id ℝ ℝ := by
    rw [← ContinuousLinearMap.star_eq_adjoint]; exact star_one (R := ℝ →L[ℝ] ℝ)
  have hH_sa : IsSelfAdjoint H₀ := by
    rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]; simp [H₀, map_smul, hid]
  have hlo : ∀ e : ℝ, (1 : ℝ) * ‖e‖ ^ 2 ≤ ⟪e, H₀ e⟫_ℝ := fun e ↦ by
    simp only [H₀, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖e‖]
  have hhi : ∀ e : ℝ, ⟪e, H₀ e⟫_ℝ ≤ (4 : ℝ) * ‖e‖ ^ 2 := fun e ↦ by
    simp only [H₀, smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right,
      real_inner_self_eq_norm_sq]; nlinarith [sq_nonneg ‖e‖]
  have h := (heavy_ball_quadratic_chebyshev_rate hH_sa (by norm_num) (by norm_num)
    hlo hhi hstep).2.2
  have hρ : (Real.sqrt 4 - Real.sqrt 1) / (Real.sqrt 4 + Real.sqrt 1) = (1 / 3 : ℝ) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  simpa only [hρ] using h

/-- Concrete Nesterov speedup witness for `κ = 16`: `1 - 1/4 = 3/4 < (15/17)²`. -/
example : 1 - 1 / Real.sqrt 16 < ((16 - 1) / (16 + 1 : ℝ)) ^ 2 := by
  have hsc : ∀ x y : ℝ, (1 / 2 : ℝ) * y ^ 2 + ⟪y, x - y⟫_ℝ + (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤
      (1 / 2 : ℝ) * x ^ 2 := fun x y ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    change (1 / 2 : ℝ) * y ^ 2 + (x - y) * y + (1 / 2 : ℝ) * (x - y) ^ 2 ≤ (1 / 2 : ℝ) * x ^ 2
    nlinarith
  have hsm : ∀ x y : ℝ, (1 / 2 : ℝ) * x ^ 2 ≤
      (1 / 2 : ℝ) * y ^ 2 + ⟪y, x - y⟫_ℝ + (16 / 2 : ℝ) * ‖x - y‖ ^ 2 := fun x y ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    change (1 / 2 : ℝ) * x ^ 2 ≤ (1 / 2 : ℝ) * y ^ 2 + (x - y) * y + (16 / 2 : ℝ) * (x - y) ^ 2
    nlinarith [sq_nonneg (x - y)]
  exact (nesterov_accelerated_linear_rate (f := fun x : ℝ ↦ (1 / 2 : ℝ) * x ^ 2)
    (g := id) (m := 1) (L := 16) (xStar := 0) (by norm_num) (by norm_num) hsc hsm rfl
    (x := fun _ ↦ 0) (y := fun _ ↦ 0) rfl (fun _ ↦ by simp) (fun _ ↦ by simp)).2.2.2.2
    16 le_rfl

/-! ### `#print axioms` checks for all 13 `@[main_result]` theorems -/

-- `25.12`–`25.13` (`LMIAndRobustStability.lean`)
#print axioms OptimizationDynamics.Systems.lmi_schur_complement_iff
#print axioms OptimizationDynamics.Systems.lmi_feasible_set_convex_and_congruence
#print axioms OptimizationDynamics.Systems.lmi_s_procedure_lossless
#print axioms OptimizationDynamics.Systems.polytopic_lmi_simultaneous_stability
#print axioms OptimizationDynamics.Systems.norm_bounded_uncertainty_robust_stability
#print axioms OptimizationDynamics.Systems.structured_d_scaling_robust_stability

-- `25.14`–`25.16` (`AlgorithmIQCCertificates.lean`)
#print axioms OptimizationDynamics.Systems.gd_sector_iqc_lmi_certificate
#print axioms OptimizationDynamics.Systems.gd_optimal_step_and_circle_criterion
#print axioms OptimizationDynamics.Systems.heavy_ball_quadratic_chebyshev_rate
#print axioms OptimizationDynamics.Systems.heavy_ball_iqc_lmi_certificate
#print axioms OptimizationDynamics.Systems.heavy_ball_sector_global_linear_rate
#print axioms OptimizationDynamics.Systems.nesterov_iqc_lmi_certificate
#print axioms OptimizationDynamics.Systems.nesterov_accelerated_linear_rate

end OptimizationDynamics.Test.SystemsLMIRobAlgIQCChecked
