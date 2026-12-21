/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Elliptic.Galerkin
public import OptimizationDynamics.Dynamics.OptimalControl.LinearQuadratic

/-! # Actual projected control optimization through Galerkin weak state solves -/

@[expose] public section
noncomputable section
open Set OptimizationDynamics.PDE.Elliptic
namespace OptimizationDynamics.OptimalControl.Elliptic
variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Actual projected optimization iterates for the original reduced Galerkin tracking cost. -/
def galerkinProjectedGradient (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a)
    (W : Submodule ℝ V) [CompleteSpace W] (B : U →L[ℝ] StrongDual ℝ V)
    (C : V →L[ℝ] H) (f : StrongDual ℝ V) (yd : H) (α : ℝ) (K : Set U) (γ : ℝ) (u₀ : U) :
    ℕ → U := trackingProjectedGradient (galerkinObservationMap a ha W B C)
      (galerkinTarget a ha W C f yd) α K γ u₀

end OptimizationDynamics.OptimalControl.Elliptic
