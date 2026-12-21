/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.LinearQuadratic
public import OptimizationDynamics.Dynamics.Splitting.Basic

/-! # Actual projected optimization of quadratic tracking controls -/

@[expose] public section
noncomputable section
open Set
namespace OptimizationDynamics.OptimalControl
variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The actual projected-gradient iteration for the computed quadratic tracking gradient. -/
def trackingProjectedGradient (T : U →L[ℝ] H) (d : H) (α : ℝ) (K : Set U) (γ : ℝ) (u₀ : U) :
    ℕ → U := Splitting.projectedGradientIterate γ (trackingGradient T d α) (metricProjection K) u₀

/-- The actual control optimization starts at its prescribed input. -/
@[simp]
theorem trackingProjectedGradient_zero (T : U →L[ℝ] H) (d : H) (α : ℝ)
    (K : Set U) (γ : ℝ) (u₀ : U) : trackingProjectedGradient T d α K γ u₀ 0 = u₀ := rfl

/-- The actual successor is projection of the computed tracking-gradient step. -/
theorem trackingProjectedGradient_succ (T : U →L[ℝ] H) (d : H) (α : ℝ)
    (K : Set U) (γ : ℝ) (u₀ : U) (n : ℕ) :
    trackingProjectedGradient T d α K γ u₀ (n + 1) = metricProjection K
      (trackingProjectedGradient T d α K γ u₀ n -
        γ • trackingGradient T d α (trackingProjectedGradient T d α K γ u₀ n)) := by
  change (Splitting.projectedGradientStep γ (trackingGradient T d α) (metricProjection K))^[n + 1]
    u₀ = _
  rw [Function.iterate_succ_apply']
  rfl

end OptimizationDynamics.OptimalControl
