/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.OptimalControl.LinearQuadratic
public import OptimizationDynamics.Dynamics.ProjectedGradient
import OptimizationDynamics.Convergence.ProjectedGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Uniform projected-gradient tracking-control optimization -/

@[expose] public section
noncomputable section
open Set Filter Topology
namespace OptimizationDynamics.OptimalControl
variable {U H : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (T : U →L[ℝ] H) (d : H) (α : ℝ)

private theorem tracking_convergence {K : Set U} (hK : IsClosed K) (hc : Convex ℝ K)
    {u₀ : U} (hu₀ : u₀ ∈ K) (hα : 0 < α) {L : NNReal} (hL : ‖T‖ ^ 2 + α ≤ L)
    {γ : ℝ} (hγ : 0 < γ) (hstep : γ * (L : ℝ) ^ 2 < 2 * α) :
    let x := Splitting.projectedGradientIterate γ (trackingGradient T d α) (metricProjection K) u₀
    ∃ p, p ∈ K ∧ IsMinOn (trackingObjective T d α) K p ∧ Tendsto x atTop (𝓝 p) ∧
      ∀ n : ℕ, ‖x n - p‖ ≤ (projectedGradientFactor α L γ : ℝ) ^ n * ‖u₀ - p‖ := by
  obtain ⟨p, hp, ht, hr⟩ := Splitting.projectedGradient_linear_convergence_of_strong_monotonicity
    hK hc hu₀ ((trackingGradient_strongly_monotone T d α).mono (subset_univ K))
    (lipschitzWith_trackingGradient T d α hα.le hL).lipschitzOnWith hγ hstep
  exact ⟨p, hp.1, (isMinOn_trackingObjective_iff T d α hc hα.le hp.1).mpr hp, ht, hr⟩

/-- Original operator and target bounds give a common geometric convergence factor
and initial-error bound for actual tracking-control optimization. Both the minimum
and path are constructed, with constraints and positive regularization retained. -/
@[main_result, folklore,
  convergence (problem := convexOptimization) (algorithm := projectedGradient) (mode := lastIterate)
    (rate := "Geometric control error with a common anchor-data bound")]
theorem trackingProjectedGradient_uniform_convergence
    {K : Set U} (hK : IsClosed K) (hc : Convex ℝ K)
    {u₀ v : U} (hu₀ : u₀ ∈ K) (hv : v ∈ K) (hα : 0 < α)
    {M D : ℝ} (hT : ‖T‖ ≤ M) (hd : ‖d‖ ≤ D)
    {L : NNReal} (hL : M ^ 2 + α ≤ L)
    {γ : ℝ} (hγ : 0 < γ) (hstep : γ * (L : ℝ) ^ 2 < 2 * α) :
    let x := trackingProjectedGradient T d α K γ u₀
    ∃ p, p ∈ K ∧ IsMinOn (trackingObjective T d α) K p ∧ Tendsto x atTop (𝓝 p) ∧
      ∀ n : ℕ, ‖x n - p‖ ≤ (projectedGradientFactor α L γ : ℝ) ^ n *
        (‖u₀ - v‖ + α⁻¹ * (M * (M * ‖v‖ + D) + α * ‖v‖)) := by
  have hnorm : ‖T‖ ^ 2 + α ≤ L :=
    (add_le_add (pow_le_pow_left₀ (norm_nonneg T) hT 2) (le_refl α)).trans hL
  obtain ⟨p, hp, hmin, ht, hr⟩ := tracking_convergence T d α hK hc hu₀ hα hnorm hγ hstep
  have hb : ‖u₀ - p‖ ≤ ‖u₀ - v‖ + α⁻¹ * (M * (M * ‖v‖ + D) + α * ‖v‖) := by
    apply (norm_sub_le_norm_sub_add_norm_sub u₀ v p).trans
    apply add_le_add le_rfl
    exact (tracking_minimizer_anchor_error T d α hc hp hv hα hmin).trans
      (mul_le_mul_of_nonneg_left (trackingGradient_norm_le T d α hα.le hT hd v) (by positivity))
  exact ⟨p, hp, hmin, ht, fun n ↦ (hr n).trans (mul_le_mul_of_nonneg_left hb (by positivity))⟩

end OptimizationDynamics.OptimalControl
