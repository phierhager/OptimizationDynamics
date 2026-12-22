/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Inertial.Bregman
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Objective rate of the Bregman Lagrangian flow

Ideal scaling makes the Bregman Lagrangian energy nonincreasing. The
nonnegative divergence term then bounds the objective error by the initial
energy divided by the exponential time weight.
-/

public section

open Set

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ψ : BregmanRegularizer E} {f : E → ℝ} {F : E → StrongDual ℝ E}
  {α β b : ℝ → ℝ} {x z : ℝ → E}

/-- The Bregman Lagrangian flow under ideal scaling has objective error
bounded by its initial energy divided by `exp (β t)`. This is the
Lyapunov rate of [wibisono2016] in a real normed space. -/
@[main_result, cite wibisono2016 "Objective rate under ideal scaling" (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := acceleratedGradientFlow)
    (mode := lastIterate) (rate := "Objective gap ≤ E(0) exp(-β(t))")]
theorem bregmanLagrangianFlow_objective_gap_le_of_ideal_scaling
    (h : IsBregmanLagrangianFlowOn ψ F α β (Ici 0) x z)
    (hψ : ∀ u, HasFDerivAt ψ.potential (ψ.gradient u) u)
    (hf : ConvexOn ℝ univ f) (hF : ∀ u, HasFDerivAt f (F u) u)
    (hβ : ∀ s ≥ 0, HasDerivWithinAt β (b s) (Ici 0) s)
    (hscale : ∀ s ≥ 0, b s ≤ Real.exp (α s)) {p : E} (hp : IsMinOn f univ p)
    {t : ℝ} (ht : 0 ≤ t) :
    f (x t) - f p ≤ bregmanLagrangianEnergy ψ f β x z p 0 / Real.exp (β t) := by
  let G := bregmanLagrangianEnergy ψ f β x z p
  let D (s : ℝ) :=
    Real.exp (β s) * (b s * (f (x s) - f p) + Real.exp (α s) * F (x s) (p - x s))
  have hd (s : ℝ) (hs : 0 ≤ s) : HasDerivWithinAt G (D s) (Ici 0) s :=
    h.energy_dissipation hψ hF p hs (hβ s hs)
  have hc : ContinuousOn G (Ici 0) := fun s hs ↦ (hd s hs).continuousWithinAt
  have hnonpos (s : ℝ) (hs : 0 ≤ s) : D s ≤ 0 := by
    have hg : 0 ≤ f (x s) - f p := sub_nonneg.mpr (hp (mem_univ _))
    have hlin := hf.fderiv_apply_sub_le (mem_univ (x s)) (mem_univ p) (hF (x s))
    apply mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
    linarith only [mul_le_mul_of_nonneg_right (hscale s hs) hg,
      mul_le_mul_of_nonneg_left hlin (Real.exp_nonneg (α s))]
  have hanti : AntitoneOn G (Ici 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := D) (convex_Ici 0) hc
    · intro s hs
      exact (hd s (interior_subset hs)).mono interior_subset
    · intro s hs
      exact hnonpos s (interior_subset hs)
  apply (le_div_iff₀ (Real.exp_pos _)).mpr
  have hh := hanti (show (0 : ℝ) ∈ Ici 0 from le_rfl) ht ht
  change ψ.divergence p (z t) + Real.exp (β t) * (f (x t) - f p) ≤ _ at hh
  linarith only [hh, ψ.divergence_nonneg p (z t)]

@[deprecated (since := "2026-12-13")]
alias bregmanLagrangianFlow_objective_sub_le :=
  OptimizationDynamics.bregmanLagrangianFlow_objective_gap_le_of_ideal_scaling

@[deprecated (since := "2026-12-13")]
alias bregmanLagrangianFlow_objectiveGap_le_of_idealScaling :=
  OptimizationDynamics.bregmanLagrangianFlow_objective_gap_le_of_ideal_scaling

end OptimizationDynamics
