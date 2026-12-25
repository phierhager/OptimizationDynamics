/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.MixedEllipticControl

/-!
# Regression tests for mixed saddle-point elliptic optimal control and boundary multipliers

Exercises `elliptic_control_saddle_point_well_posed`, `elliptic_control_is_minimizer`, and
`dirichlet_boundary_multiplier_well_posed` on concrete finite-dimensional Hilbert models.
-/

open OptimizationDynamics.PDE.Elliptic
open scoped InnerProductSpace

section ControlSaddlePointTests

/-- Concrete 1D linear-quadratic state-constrained tracking problem (`Y = U = Z = ℝ`,
`e y q = y * q`, `C u q = u * q`, `D = 0`, `ν = 1`). Note `D = 0` so the tracking form is NOT
coercive on `Y × U`, yet `elliptic_control_saddle_point_well_posed` applies directly! -/
example (yd : ℝ) (g : StrongDual ℝ ℝ) :
    let e : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let C : ℝ →L[ℝ] StrongDual ℝ ℝ := ContinuousLinearMap.mul ℝ ℝ
    let D : ℝ →L[ℝ] ℝ := 0
    ∃! xp : ControlStateSpace ℝ ℝ × ℝ,
      (∀ v : ControlStateSpace ℝ ℝ,
        controlTrackingForm D 1 xp.1 v + controlConstraintForm e C v xp.2 =
          controlTargetDual D yd v) ∧
      (∀ q : ℝ, controlConstraintForm e C xp.1 q = g q) ∧
      ‖xp.1‖ ≤ (1 / ((1 : ℝ) / (1 + (‖C‖ / 1) ^ 2))) * ‖controlTargetDual (U := ℝ) D yd‖ +
        (1 / 1) * (1 + ‖controlTrackingForm (U := ℝ) D 1‖ /
          ((1 : ℝ) / (1 + (‖C‖ / 1) ^ 2))) * ‖g‖ ∧
      ‖xp.2‖ ≤ (1 / 1) * (1 + ‖controlTrackingForm (U := ℝ) D 1‖ /
          ((1 : ℝ) / (1 + (‖C‖ / 1) ^ 2))) * ‖controlTargetDual (U := ℝ) D yd‖ +
        (‖controlTrackingForm (U := ℝ) D 1‖ / 1 ^ 2) *
          (1 + ‖controlTrackingForm (U := ℝ) D 1‖ /
            ((1 : ℝ) / (1 + (‖C‖ / 1) ^ 2))) * ‖g‖ := by
  intro e C D
  have he : SatisfiesInfSup e 1 :=
    satisfiesInfSup_of_coercive one_pos fun v ↦ by
      change 1 * |v| * |v| ≤ v * v
      rw [one_mul, ← sq, sq_abs, sq]
  have he_flip : SatisfiesInfSup e.flip 1 :=
    satisfiesInfSup_of_coercive one_pos fun v ↦ by
      change 1 * |v| * |v| ≤ v * v
      rw [one_mul, ← sq, sq_abs, sq]
  exact elliptic_control_saddle_point_well_posed e C D he he_flip one_pos yd g

end ControlSaddlePointTests

section BoundaryMultiplierTests

/-- Concrete Dirichlet boundary multiplier enforcement on `V = EuclideanSpace ℝ (Fin 2)`, `Q = ℝ`:
`aBulk (x, y) = x 0 * y 0` (NOT coercive on `V`), `γ x = x 1`. -/
example (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (g : StrongDual ℝ ℝ) :
    let e0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (0 : Fin 2)
    let γ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    let aBulk : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.mul ℝ ℝ).comp e0).flip.comp e0
    ∃! ul : EuclideanSpace ℝ (Fin 2) × ℝ,
      (∀ v : EuclideanSpace ℝ (Fin 2), aBulk ul.1 v + inner ℝ (γ v) ul.2 = f v) ∧
      (∀ q : ℝ, inner ℝ (γ ul.1) q = g q) ∧
      ‖ul.1‖ ≤ (1 / 1) * ‖f‖ + (1 / 1) * (1 + ‖aBulk‖ / 1) * ‖g‖ ∧
      ‖ul.2‖ ≤ (1 / 1) * (1 + ‖aBulk‖ / 1) * ‖f‖ + (‖aBulk‖ / 1 ^ 2) * (1 + ‖aBulk‖ / 1) * ‖g‖ := by
  intro e0 γ aBulk
  have hco : ∀ v : EuclideanSpace ℝ (Fin 2), γ v = 0 → (1 : ℝ) * ‖v‖ * ‖v‖ ≤ aBulk v v := by
    intro v hv
    have hv1 : v 1 = 0 := hv
    have hnorm_sq : ‖v‖ ^ 2 = v 0 * v 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv1]
      simp [sq]
    change 1 * ‖v‖ * ‖v‖ ≤ v 0 * v 0
    rw [one_mul, ← sq, hnorm_sq]
  have hγ : ∀ q : ℝ, (1 : ℝ) * ‖q‖ ≤ ‖γ.adjoint q‖ := by
    intro q
    let v1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have h := (innerSL ℝ (γ.adjoint q)).le_opNorm v1
    have hnorm1 : ‖v1‖ = 1 := by simp [v1]
    rw [innerSL_apply_norm, hnorm1, mul_one] at h
    have hval : inner ℝ (γ.adjoint q) v1 = q := by
      rw [ContinuousLinearMap.adjoint_inner_left, RCLike.inner_apply, conj_trivial]
      simp [γ, v1]
    rw [innerSL_apply_apply, hval] at h
    simpa [one_mul] using h
  exact dirichlet_boundary_multiplier_well_posed aBulk γ one_pos hco one_pos hγ f g

end BoundaryMultiplierTests
