/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Elliptic
import OptimizationDynamics.PDE.Elliptic.Galerkin
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Independent weak-control and Galerkin regressions

A forced scalar problem has an active upper control constraint. A nonsymmetric
two-dimensional weak form distinguishes state and adjoint solutions. The zero
trial space checks an actual Galerkin error, and zero regularization is shown
to permit multiple minimizers. Hilbert-space statements impose no finite dimension.
-/

noncomputable section

open Set OptimizationDynamics OptimizationDynamics.OptimalControl
open OptimizationDynamics.PDE.Elliptic

namespace OptimizationDynamicsTest.EllipticControl

private def scalarForm : ℝ →L[ℝ] StrongDual ℝ ℝ := (2 : ℝ) • innerSL ℝ

private theorem scalar_coercive : IsCoercive scalarForm := by
  refine ⟨2, by norm_num, fun v ↦ ?_⟩
  change 2 * |v| * |v| ≤ 2 * (v * v)
  nlinarith only [sq_abs v]

private theorem scalar_state (u : ℝ) :
    Elliptic.state scalarForm scalar_coercive (innerSL ℝ) (innerSL ℝ 2) u = (u + 2) / 2 := by
  apply Eq.symm
  apply solutionOperator_unique scalarForm scalar_coercive
  intro v
  change 2 * (v * ((u + 2) / 2)) = v * u + v * 2
  ring

private theorem scalar_adjoint (u : ℝ) :
    Elliptic.adjointState scalarForm scalar_coercive (innerSL ℝ) (innerSL ℝ 2)
      (ContinuousLinearMap.id ℝ ℝ) 3 u = (u - 4) / 4 := by
  apply Eq.symm
  apply solutionOperator_unique scalarForm.flip (isCoercive_flip scalarForm scalar_coercive)
  intro v
  change scalarForm v ((u - 4) / 4) =
    inner ℝ (Elliptic.state scalarForm scalar_coercive (innerSL ℝ) (innerSL ℝ 2) u - 3) v
  rw [scalar_state]
  change 2 * (((u - 4) / 4) * v) = v * ((u + 2) / 2 - 3)
  ring

-- Nonzero forcing must shift the reduced objective. The admissible optimum
-- is on the upper boundary, so its gradient is nonzero.
example : IsMinOn
    (Elliptic.reducedObjective scalarForm scalar_coercive (innerSL ℝ) (innerSL ℝ 2)
      (ContinuousLinearMap.id ℝ ℝ) 3 1) (Icc 0 (1 / 2)) (1 / 2) := by
  apply (Elliptic.isMinOn_reducedObjective_iff _ _ _ _ _ _ _ (convex_Icc 0 (1 / 2))
    (by norm_num) (by constructor <;> norm_num)).mpr
  intro v hv
  rw [scalar_adjoint]
  change 0 ≤ ((1 / 2 - 4) / 4) * (v - 1 / 2) + 1 * ((v - 1 / 2) * (1 / 2))
  nlinarith only [hv.2]

example : HasFDerivAt
    (Elliptic.reducedObjective scalarForm scalar_coercive (innerSL ℝ) (innerSL ℝ 2)
      (ContinuousLinearMap.id ℝ ℝ) 3 1) (innerSL ℝ (-3 / 8 : ℝ)) (1 / 2) := by
  have h := Elliptic.hasFDerivAt_reducedObjective scalarForm scalar_coercive (innerSL ℝ)
    (innerSL ℝ 2) (ContinuousLinearMap.id ℝ ℝ) 3 1 (1 / 2)
  convert! h using 1
  apply ContinuousLinearMap.ext
  intro v
  rw [scalar_adjoint]
  change v * (-3 / 8) = ((1 / 2 - 4) / 4) * v + 1 * (v * (1 / 2))
  ring

private abbrev V := EuclideanSpace ℝ (Fin 2)

private def nonsymmetricMap : V →ₗ[ℝ] V where
  toFun x := WithLp.toLp 2 ![2 * x 0 + x 1, -x 0 + 2 * x 1]
  map_add' x y := by ext i; fin_cases i <;> simp <;> ring
  map_smul' c x := by ext i; fin_cases i <;> simp <;> ring

private def nonsymmetricForm : V →L[ℝ] StrongDual ℝ V :=
  (innerSL ℝ).comp nonsymmetricMap.toContinuousLinearMap

private theorem nonsymmetric_coercive : IsCoercive nonsymmetricForm := by
  refine ⟨2, by norm_num, fun x ↦ ?_⟩
  have heq : nonsymmetricForm x x = 2 * ‖x‖ ^ 2 := by
    simp [nonsymmetricForm, nonsymmetricMap, PiLp.inner_apply,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ring
  rw [heq]
  nlinarith only [sq_nonneg ‖x‖]

private def e₀ : V := WithLp.toLp 2 ![1, 0]
private def y : V := WithLp.toLp 2 ![2 / 5, 1 / 5]
private def p : V := WithLp.toLp 2 ![2 / 5, -1 / 5]

private theorem actual_state : solutionOperator nonsymmetricForm nonsymmetric_coercive
    (innerSL ℝ e₀) = y := by
  apply Eq.symm
  apply solutionOperator_unique
  intro v
  simp [nonsymmetricForm, nonsymmetricMap, PiLp.inner_apply, y, e₀,
    Fin.sum_univ_two]
  ring

private theorem actual_adjoint : adjointSolutionOperator nonsymmetricForm nonsymmetric_coercive
    (innerSL ℝ e₀) = p := by
  apply Eq.symm
  apply solutionOperator_unique
  intro v
  simp [nonsymmetricForm, nonsymmetricMap, PiLp.inner_apply, p, e₀,
    Fin.sum_univ_two]
  ring

-- Reusing the state solver as its own adjoint would fail on this coercive form.
example : solutionOperator nonsymmetricForm nonsymmetric_coercive (innerSL ℝ e₀) ≠
    adjointSolutionOperator nonsymmetricForm nonsymmetric_coercive (innerSL ℝ e₀) := by
  rw [actual_state, actual_adjoint]
  intro heq
  have h := congrArg (fun z : V ↦ z 1) heq
  norm_num [y, p] at h

private theorem zero_galerkin :
    (galerkinSolutionOperator nonsymmetricForm nonsymmetric_coercive (⊥ : Submodule ℝ V)
    (innerSL ℝ e₀) : V) = 0 := by
  simpa only [Submodule.mem_bot] using
    (galerkinSolutionOperator nonsymmetricForm nonsymmetric_coercive (⊥ : Submodule ℝ V)
        (innerSL ℝ e₀)).property

-- The actual discrete error is nonzero and agrees with a separate coordinate calculation.
example : ‖solutionOperator nonsymmetricForm nonsymmetric_coercive (innerSL ℝ e₀) -
    (galerkinSolutionOperator nonsymmetricForm nonsymmetric_coercive (⊥ : Submodule ℝ V)
      (innerSL ℝ e₀) : V)‖ ^ 2 = 1 / 5 := by
  rw [actual_state, zero_galerkin, sub_zero, EuclideanSpace.real_norm_sq_eq]
  norm_num [y, Fin.sum_univ_two]

-- A complete full trial space recovers the continuous solution, independently of symmetry.
section FullTrialSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

local instance : CompleteSpace (⊤ : Submodule ℝ E) :=
  (show IsClosed ((⊤ : Submodule ℝ E) : Set E) from isClosed_univ).completeSpace_coe

example (a : E →L[ℝ] StrongDual ℝ E) (ha : IsCoercive a) (ℓ : StrongDual ℝ E) :
    (galerkinSolutionOperator a ha (⊤ : Submodule ℝ E) ℓ : E) = solutionOperator a ha ℓ := by
  apply solutionOperator_unique
  intro v
  exact galerkinSolutionOperator_spec a ha (⊤ : Submodule ℝ E) ℓ ⟨v, trivial⟩

end FullTrialSpace

-- Positive regularization is necessary for the general uniqueness theorem.
example : IsMinOn (trackingObjective (0 : ℝ →L[ℝ] ℝ) 3 0) univ 0 ∧
    IsMinOn (trackingObjective (0 : ℝ →L[ℝ] ℝ) 3 0) univ 1 := by
  constructor <;> intro v _ <;> simp [trackingObjective]

example {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (d : E) : ∃! u, u ∈ (univ : Set E) ∧
      IsMinOn (trackingObjective (ContinuousLinearMap.id ℝ E) d 1) univ u :=
  existsUnique_tracking_minimizer _ _ _ convex_univ isClosed_univ univ_nonempty (by norm_num)

end OptimizationDynamicsTest.EllipticControl
