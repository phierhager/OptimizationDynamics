/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation.Interpolation
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Asymptotic pseudo-trajectories of stochastic approximation

The finite-window Grönwall estimate gives uniform tracking of the forward
flow on every bounded horizon under vanishing mesh lag and noise oscillation.
-/

public section

open Filter Set Topology

namespace OptimizationDynamics.IsStochasticApproximationInterpolation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → E} {η : ℕ → ℝ} {ξ u : ℕ → E} {x w : ℝ → E}

/-- Vanishing lag and cumulative-noise oscillations on windows of length T imply
uniform forward tracking of the mean flow on that horizon. This is the deterministic
conclusion of the ODE method in [benaim1999], specialized to a globally Lipschitz mean
field with a supplied forward flow and explicit vanishing error budgets. -/
@[main_result, cite benaim1999 "Proposition 4.1, asymptotic pseudotrajectories"
  (relation := specializes),
  convergence (problem := general) (algorithm := robbinsMonro) (mode := flowTracking)
    (rate := "vanishing tracking error, uniformly on bounded forward horizons")]
theorem asymptotic_flow_tracking (h : IsStochasticApproximationInterpolation F η ξ u x w)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    {K : NNReal} (hF : LipschitzWith K F)
    (hx : ContinuousOn x (Ici 0)) (hw : ContinuousOn w (Ici 0))
    (φ : E → ℝ → E) (hφ₀ : ∀ p, φ p 0 = p)
    (hφ : ∀ p s, 0 ≤ s → HasDerivWithinAt (φ p) (-F (φ p s)) (Ici 0) s)
    (T : ℝ) {ε δ : ℝ → ℝ} (hε₀ : Tendsto ε atTop (𝓝 0)) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hε : ∀ a, 0 ≤ a → 0 ≤ ε a) (hδ : ∀ a, 0 ≤ a → 0 ≤ δ a)
    (hlag : ∀ a n s, 0 ≤ a → s ∈ Ico a (a + T) →
      s ∈ Ico (stochasticApproximationTime η n) (stochasticApproximationTime η (n + 1)) →
      η n * ‖F (u n) + ξ n‖ ≤ ε a)
    (hnoise : ∀ a, 0 ≤ a → ∀ s ∈ Icc a (a + T), ‖w s - w a‖ ≤ δ a)
    {r : ℝ} (hr : 0 < r) :
    ∀ᶠ a : ℝ in atTop, ∀ s ∈ Icc 0 T, dist (x (a + s)) (φ (x a) s) < r := by
  have hlim : Tendsto (fun a ↦ δ a + gronwallBound 0 K (K * (ε a + δ a)) T) atTop (𝓝 0) := by
    have hsmall := (hε₀.add hδ₀).const_mul (K : ℝ)
    simpa only [add_zero, mul_zero, gronwallBound_ε0_δ0, Function.comp_def] using
      hδ₀.add ((gronwallBound_continuous_ε 0 K T).continuousAt.tendsto.comp hsmall)
  filter_upwards [eventually_ge_atTop (0 : ℝ), hlim.eventually (gt_mem_nhds hr)] with a ha hsmall
  intro s hs
  let g := fun t ↦ φ (x a) (t - a)
  have hc : ContinuousOn g (Icc a (a + T)) := by
    have hcont : ContinuousOn (φ (x a)) (Ici 0) :=
      fun z hz ↦ (hφ _ z hz).continuousWithinAt
    exact hcont.comp (continuous_id.sub continuous_const).continuousOn
      (fun z hz ↦ show 0 ≤ z - a from sub_nonneg.mpr hz.1)
  have hd (t : ℝ) (ht : t ∈ Ico a (a + T)) : HasDerivWithinAt g (-F (g t)) (Ici t) t := by
    have hsub := ((hasDerivAt_id' t).sub_const a).hasDerivWithinAt (s := Ici t)
    have hcomp := (hφ (x a) (t - a) (sub_nonneg.mpr ht.1)).scomp t hsub
      (fun z hz ↦ show 0 ≤ z - a from sub_nonneg.mpr (ht.1.trans hz))
    have heq : g = φ (x a) ∘ (fun z ↦ z - a) := rfl
    rw [heq]
    simpa only [one_smul, Function.comp_apply] using hcomp
  have hmem : a + s ∈ Icc a (a + T) :=
    ⟨le_add_of_nonneg_right hs.1, add_le_add_right hs.2 _⟩
  have hdist := h.finite_window_flow_tracking_bound hinf hF ha
    (hx.mono (fun _ hz ↦ ha.trans hz.1)) (hw.mono (fun _ hz ↦ ha.trans hz.1))
    (fun n t ht hc ↦ hlag a n t ha ht hc) (hnoise a ha) hc hd (by simp [g, hφ₀]) hmem
  simp only [g, add_sub_cancel_left] at hdist
  have hmono := gronwallBound_mono (δ := 0) le_rfl
    (mul_nonneg K.coe_nonneg (add_nonneg (hε a ha) (hδ a ha))) K.coe_nonneg hs.2
  exact hdist.trans_lt ((add_le_add_right hmono (δ a)).trans_lt hsmall)

end OptimizationDynamics.IsStochasticApproximationInterpolation

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias IsStochasticApproximationInterpolation.eventually_uniformly_dist_flow_le :=
  OptimizationDynamics.IsStochasticApproximationInterpolation.asymptotic_flow_tracking

@[deprecated (since := "2026-12-13")]
alias IsStochasticApproximationInterpolation.asymptoticFlowTracking :=
  OptimizationDynamics.IsStochasticApproximationInterpolation.asymptotic_flow_tracking

end OptimizationDynamics
