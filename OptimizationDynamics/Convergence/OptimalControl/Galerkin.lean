/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalControl.Galerkin
public import OptimizationDynamics.Dynamics.ProjectedGradient
import OptimizationDynamics.Convergence.OptimalControl.LinearQuadratic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Uniform optimization of actual weak Galerkin control problems -/

@[expose] public section
noncomputable section
open Set Filter Topology OptimizationDynamics.PDE.Elliptic
namespace OptimizationDynamics.OptimalControl.Elliptic
variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (a : V →L[ℝ] V →L[ℝ] ℝ) (ha : IsCoercive a) (W : Submodule ℝ V) [CompleteSpace W]
  (B : U →L[ℝ] StrongDual ℝ V) (C : V →L[ℝ] H)

/-- Original coercivity, forcing, observation and regularization data give the
same geometric optimization estimate on every complete Galerkin trial subspace.
The actual discrete optimum and iterates are outputs; both rate and prefactor
have no trial-space dependence. -/
@[main_result, folklore,
  convergence (problem := convexOptimization) (algorithm := projectedGradient) (mode := lastIterate)
    (rate := "Uniform geometric control error over Galerkin trial spaces")]
theorem galerkinProjectedGradient_uniform_convergence {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (f : StrongDual ℝ V) (yd : H)
    {K : Set U} (hK : IsClosed K) (hconv : Convex ℝ K)
    {u₀ v : U} (hu₀ : u₀ ∈ K) (hv : v ∈ K) {α : ℝ} (hα : 0 < α)
    {γ : ℝ} (hγ : 0 < γ) (hstep : γ * (galerkinGradientLipschitz B C c α : ℝ) ^ 2 < 2 * α) :
    let x := galerkinProjectedGradient a ha W B C f yd α K γ u₀
    ∃ p, p ∈ K ∧ IsMinOn (galerkinReducedObjective a ha W B C f yd α) K p ∧
      Tendsto x atTop (𝓝 p) ∧ ∀ n : ℕ,
        ‖x n - p‖ ≤ (projectedGradientFactor α (galerkinGradientLipschitz B C c α) γ : ℝ) ^ n *
          galerkinControlErrorBound B C f yd c α u₀ v := by
  have hL : (‖C‖ * ‖B‖ / c) ^ 2 + α ≤ galerkinGradientLipschitz B C c α := by
    rw [galerkinGradientLipschitz, Real.coe_toNNReal _ (by positivity)]
  exact trackingProjectedGradient_uniform_convergence _ _ _ hK hconv hu₀ hv hα
    (galerkinObservationMap_norm_le a ha W B C hc hco) (galerkinTarget_norm_le a ha W C hc hco f yd)
    hL hγ hstep

end OptimizationDynamics.OptimalControl.Elliptic
