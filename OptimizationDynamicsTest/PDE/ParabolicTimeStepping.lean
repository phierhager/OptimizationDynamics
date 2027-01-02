/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Parabolic.TimeStepping
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Regression tests for parabolic backward Euler and Crank–Nicolson time-stepping

Exercises `resolventH_energy_identity`, `crankNicolson_energy_identity`,
`crankNicolsonOp_norm_le`, `backwardEuler_homogeneous_error_le`,
`crankNicolson_homogeneous_error_le`, and `backwardEuler_semigroup_domain_error_le`
on the concrete scalar parabolic ODE `y'(t) + y(t) = 0` (`V = H = ℝ`, `ι = id`, `a u v = u * v`).
-/

open MeasureTheory Set
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic

section ScalarParabolicTests

private noncomputable def scalarForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ :=
  ContinuousLinearMap.mul ℝ ℝ

private lemma scalarForm_isCoercive : IsCoercive scalarForm := by
  refine ⟨1, one_pos, fun x ↦ ?_⟩
  change 1 * ‖x‖ * ‖x‖ ≤ x * x
  rw [one_mul, Real.norm_eq_abs, ← sq, sq_abs, sq]

private lemma scalar_parabolic_mem (y : ℝ) :
    y ∈ parabolicOperator (ContinuousLinearMap.id ℝ ℝ) scalarForm y :=
  ⟨y, rfl, fun v ↦ by
    change y * v = inner ℝ y v
    simp [mul_comm]⟩

/-- Energy dissipation and contractivity of backward Euler and Crank–Nicolson on `ℝ`. -/
example (τ : ℝ) (hτ : 0 < τ) (z : ℝ) :
    ‖crankNicolsonOp (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive τ hτ z‖ ≤ ‖z‖ ∧
    ‖resolventH (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive hτ z‖ ≤ ‖z‖ :=
  ⟨crankNicolsonOp_norm_le _ _ scalarForm_isCoercive hτ z,
   resolventH_norm_le _ _ scalarForm_isCoercive hτ z⟩

/-- Concrete `O(τ)` backward Euler and `O(τ²)` Crank–Nicolson error bounds for
`y(t) = exp(-t)` on `[0, n * τ]`. -/
example (τ : ℝ) (hτ : 0 < τ) (n : ℕ) :
    let R := resolventH (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive hτ
    let C := crankNicolsonOp (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive τ hτ
    ‖(R : ℝ → ℝ)^[n] 1 - Real.exp (-((n : ℝ) * τ))‖ ≤
      τ * ∫ s in (0 : ℝ)..((n : ℝ) * τ), ‖Real.exp (-s)‖ ∧
    ‖(C : ℝ → ℝ)^[n] 1 - Real.exp (-((n : ℝ) * τ))‖ ≤
      (τ ^ 2 / 8) * ∫ s in (0 : ℝ)..((n : ℝ) * τ), ‖-Real.exp (-s)‖ := by
  intro R C
  let T : ℝ := (n : ℝ) * τ
  let y : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let y' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  let y'' : ℝ → ℝ := fun t ↦ Real.exp (-t)
  let y''' : ℝ → ℝ := fun t ↦ -Real.exp (-t)
  have hy : ∀ t, HasDerivAt y (y' t) t := fun t ↦
    ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)).congr_deriv (by simp [y'])
  have hy' : ∀ t, HasDerivAt y' (y'' t) t := fun t ↦
    ((hy t).neg).congr_deriv (by simp [y', y''])
  have hy'' : ∀ t, HasDerivAt y'' (y''' t) t := hy
  have hpde : ∀ t ∈ Icc 0 T,
      -y' t ∈ parabolicOperator (ContinuousLinearMap.id ℝ ℝ) scalarForm (y t) := by
    intro t _
    simpa [y, y'] using scalar_parabolic_mem (Real.exp (-t))
  refine ⟨?_, ?_⟩
  · simpa [y, y''] using backwardEuler_homogeneous_error_le
      (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive (T := T) hτ
      (by fun_prop) (by fun_prop) (fun t _ ↦ hy t) (fun t _ ↦ hy' t) (by fun_prop) hpde n le_rfl
  · simpa [y, y'''] using crankNicolson_homogeneous_error_le
      (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive (T := T) hτ
      (by fun_prop) (by fun_prop) (by fun_prop)
      (fun t _ ↦ hy t) (fun t _ ↦ hy' t) (fun t _ ↦ hy'' t) (by fun_prop) hpde n le_rfl

/-- Concrete `O(τ)` and `O(τ²)` semigroup-domain error bounds on `ℝ`. -/
example (τ : ℝ) (hτ : 0 < τ) (n : ℕ) :
    let hdense : DenseRange (ContinuousLinearMap.id ℝ ℝ) := denseRange_id
    let R := resolventH (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive hτ
    let C := crankNicolsonOp (ContinuousLinearMap.id ℝ ℝ) scalarForm scalarForm_isCoercive τ hτ
    ‖(R : ℝ → ℝ)^[n] 1 -
        semigroup (ContinuousLinearMap.id ℝ ℝ) scalarForm hdense scalarForm_isCoercive
          ((n : ℝ) * τ) 1‖ ≤ (n : ℝ) * τ ^ 2 * ‖(1 : ℝ)‖ ∧
    ‖(C : ℝ → ℝ)^[n] 1 -
        semigroup (ContinuousLinearMap.id ℝ ℝ) scalarForm hdense scalarForm_isCoercive
          ((n : ℝ) * τ) 1‖ ≤ (n : ℝ) * τ ^ 3 / 8 * ‖(1 : ℝ)‖ := by
  intro hdense R C
  have h1 := scalar_parabolic_mem 1
  exact ⟨backwardEuler_semigroup_domain_error_le _ _ hdense scalarForm_isCoercive h1 h1 hτ n,
    crankNicolson_semigroup_domain_error_le _ _ hdense scalarForm_isCoercive h1 h1 h1 hτ n⟩

end ScalarParabolicTests
