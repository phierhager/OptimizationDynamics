/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.ExplicitMPC
import OptimizationDynamics.Meta.Provenance

/-! # Tests for explicit / multiparametric quadratic MPC -/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamicsTest.OptimalControl.ExplicitMPC

open OptimizationDynamics.OptimalControl

/-- Scalar constrained mpQP: `min_u (1/2) u² + x u` subject to `-1 ≤ u ≤ 1` (`m = 2`).
Its exact explicit piecewise-affine MPC law is the saturation function `u*(x) = clamp(-x, -1, 1)`
with 3 closed convex critical regions:
- `CR₀ = (-∞, -1]` (`u = 1`, upper bound active),
- `CR₁ = [-1, 1]` (`u = -x`, unconstrained),
- `CR₂ = [1, ∞)` (`u = -1`, lower bound active). -/
def scalarSaturationMPQP : MPQP ℝ ℝ 2 where
  H := ContinuousLinearMap.id ℝ ℝ
  F := ContinuousLinearMap.id ℝ ℝ
  c := 0
  g := fun i ↦ if i = 0 then 1 else -1
  e := fun _ ↦ 0
  w := fun _ ↦ 1
  hH_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; rfl
  hH_pd := ⟨1, one_pos, fun u ↦ by
    change 1 * ‖u‖ ^ 2 ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq]; linarith⟩

/-- Verifies the unconstrained critical region `CR_∅ = [-1, 1]` gives exact optimal control
`u*(x) = -x`. -/
example {x : ℝ} (hx : -1 ≤ x ∧ x ≤ 1) :
    IsMPQPSol scalarSaturationMPQP x (-x) := by
  have hlaw : IsActiveSetLaw scalarSaturationMPQP ∅ (-ContinuousLinearMap.id ℝ ℝ) 0
      (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨fun y ↦ by simp [scalarSaturationMPQP], fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
  have hmem : x ∈ criticalRegion scalarSaturationMPQP ∅ (-ContinuousLinearMap.id ℝ ℝ) 0
      (fun _ ↦ 0) (fun _ ↦ 0) := by
    refine ⟨fun i ↦ ?_, fun _ hi ↦ absurd hi (Finset.notMem_empty _)⟩
    fin_cases i <;> simp [scalarSaturationMPQP] <;> linarith
  have h := (mpqp_affine_feedback_optimal_on_criticalRegion scalarSaturationMPQP hlaw hmem).1
  simpa using h

/-- Verifies the upper-saturated critical region `CR_{0} = (-∞, -1]` gives exact optimal control
`u*(x) = 1`. -/
example {x : ℝ} (hx : x ≤ -1) :
    IsMPQPSol scalarSaturationMPQP x 1 := by
  have hlaw : IsActiveSetLaw scalarSaturationMPQP {0} 0 1
      (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ -1) := by
    refine ⟨fun y ↦ ?_, fun i hi y ↦ ?_⟩
    · simp [scalarSaturationMPQP]
    · simp only [Finset.mem_singleton] at hi; subst hi
      simp [scalarSaturationMPQP]
  have hmem : x ∈ criticalRegion scalarSaturationMPQP {0} 0 1
      (fun _ ↦ -ContinuousLinearMap.id ℝ ℝ) (fun _ ↦ -1) := by
    refine ⟨fun i ↦ ?_, fun i hi ↦ ?_⟩
    · fin_cases i <;> simp [scalarSaturationMPQP]
    · simp only [Finset.mem_singleton] at hi; subst hi
      change 0 ≤ -x + (-1); linarith
  have h := (mpqp_affine_feedback_optimal_on_criticalRegion scalarSaturationMPQP hlaw hmem).1
  simpa using h

end OptimizationDynamicsTest.OptimalControl.ExplicitMPC
