/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MirrorProx.Basic
import OptimizationDynamics.Dynamics.MirrorProx.Residual
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent

/-!
# Last-iterate convergence of Mirror-Prox

At a Minty solution the Bregman distances decrease, and a strict predictor step-size bound
makes the predictor displacement vanish. On a compact feasible set, a norm cluster point
solves the VI. Monotonicity then gives Bregman–Fejér monotonicity at that cluster point,
so the entire sequence converges.

## References

* [mertikopoulos2019], Theorem 4.1, for exact-gradient extra-gradient mirror descent.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : ProxOracle E}
  {F : E → StrongDual ℝ E} {η a b c : ℝ} {x₀ z : E}

/-- **Vanishing predictor displacement.** With a Minty solution, quadratic Bregman coercivity,
and `η a < 1` and `η b ≤ 1`, the distance from each last iterate to its predictor tends to zero.
The summable-movement estimate differs from the proof of [mertikopoulos2019], Theorem 4.1, by
using relative Lipschitzness on the feasible set. -/
@[cite mertikopoulos2019 "Theorem 4.1 (proof)" (relation := adapted),
  convergence (problem := minty) (algorithm := mirrorProx) (mode := lastIterate)]
theorem mirrorProx_predictor_displacement_vanishes (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible)
    (hz : IsMintySolution F P.feasible z) (hη : 0 ≤ η) (ha : η * a < 1) (hb : η * b ≤ 1)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn P.feasible c 2) :
    Tendsto (fun t ↦ ‖mirrorProxPredictor P F (fun _ ↦ η) x₀ t -
      mirrorProx P F (fun _ ↦ η) x₀ t‖) atTop (𝓝 0) := by
  let x := mirrorProx P F (fun _ ↦ η) x₀
  let p := mirrorProxPredictor P F (fun _ ↦ η) x₀
  have hdiv : Tendsto (fun t ↦ P.regularizer.divergence (p t) (x t)) atTop (𝓝 0) := by
    refine tendsto_zero_of_le_sub_mul (sub_pos.mpr ha)
      (V := fun t ↦ P.regularizer.divergence z (x t))
      (fun _ ↦ P.regularizer.divergence_nonneg _ _) (fun _ ↦ P.regularizer.divergence_nonneg _ _) ?_
    intro t
    have h := mirrorProxOn_descent_of_isMintySolution (P := P.toOn) (η := fun _ ↦ η) (t := t)
      hP.toOn hx₀ hF.toOn hz hη (le_refl (η * a)) hb
    simp only [mirrorProxOn_toOn, mirrorProxPredictorOn_toOn, sub_self, zero_mul, add_zero] at h
    change P.regularizer.divergence z (x (t + 1)) +
      (1 - η * a) * P.regularizer.divergence (p t) (x t) ≤ P.regularizer.divergence z (x t) at h
    linarith
  have hsq : Tendsto (fun t ↦ ‖p t - x t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (by simpa using hdiv.div_const c)
    rw [le_div_iff₀ hc, mul_comm, ← Real.rpow_two]
    exact hD (mirrorProxPredictor_mem hx₀ t) (mirrorProx_mem hx₀ t)
  simpa using hsq.sqrt

/-- **Last-iterate norm convergence on a compact feasible set.** Let `F` be monotone, Lipschitz,
and relatively Lipschitz. Assume the regularizer has quadratic coercivity and Lipschitz
gradient, and the VI has a solution. With constant `η > 0`, `η a < 1`, and `η b ≤ 1`, Mirror-Prox
converges to a VI solution. This differs from [mertikopoulos2019], Theorem 4.1, by using monotone
VIs, relative Lipschitz bounds, and a Lipschitz gradient of the regularizer on the feasible set. -/
@[main_result, cite mertikopoulos2019 "Theorem 4.1" (relation := adapted),
  convergence (problem := monotone) (algorithm := mirrorProx) (mode := lastIterate)]
theorem mirrorProx_last_iterate_convergence_of_compact (hP : P.FirstOrderOptimal)
    (hx₀ : x₀ ∈ P.feasible)
    (hs : IsCompact P.feasible) (hmono : IsMonotoneOn F P.feasible)
    (hF : IsRelativelyLipschitzOn P.regularizer a b F P.feasible) {L LJ : ℝ≥0}
    (hFL : LipschitzOnWith L F P.feasible)
    (hψ : LipschitzOnWith LJ P.regularizer.gradient P.feasible)
    (hz : IsVISolution F P.feasible z) (hη : 0 < η) (ha : η * a < 1) (hb : η * b ≤ 1)
    (hc : 0 < c) (hD : P.regularizer.CoercivePowerOn P.feasible c 2) :
    ∃ u, IsVISolution F P.feasible u ∧ Tendsto (mirrorProx P F (fun _ ↦ η) x₀) atTop (𝓝 u) := by
  let x := mirrorProx P F (fun _ ↦ η) x₀
  let p := mirrorProxPredictor P F (fun _ ↦ η) x₀
  have hx t : x t ∈ P.feasible := mirrorProx_mem hx₀ t
  have hp t : p t ∈ P.feasible := mirrorProxPredictor_mem hx₀ t
  obtain ⟨u, hu, φ, hφ, hlim⟩ := hs.isSeqCompact hx
  have hd := mirrorProx_predictor_displacement_vanishes hP hx₀ hF (hz.isMintySolution hmono)
    hη.le ha hb hc hD
  have hp_lim : Tendsto (p ∘ φ) atTop (𝓝 u) := by
    have hdiff : Tendsto (fun t ↦ p (φ t) - x (φ t)) atTop (𝓝 0) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      simpa [Function.comp_def] using hd.comp hφ.tendsto_atTop
    simpa [Function.comp_def] using hlim.add hdiff
  have hr : Tendsto (fun t ↦ P.graphResidual F η (x (φ t))) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ ProxOracle.graphResidual_nonneg hη.le) (fun t ↦
      ProxOracle.graphResidual_le hFL hψ (hx (φ t)) hη) ?_
    change Tendsto (fun t ↦ (η * (L : ℝ) + LJ) / η * ‖p (φ t) - x (φ t)‖) atTop (𝓝 0)
    simpa using (hd.comp hφ.tendsto_atTop).const_mul ((η * L + LJ) / η)
  have huvi : IsVISolution F P.feasible u := by
    refine ⟨hu, fun v hv ↦ ?_⟩
    have hdv : Tendsto (fun t ↦ ‖v - p (φ t)‖) atTop (𝓝 ‖v - u‖) :=
      (tendsto_const_nhds.sub hp_lim).norm
    have hlow : Tendsto (fun t ↦ -(P.graphResidual F η (x (φ t)) * ‖v - p (φ t)‖)) atTop (𝓝 0) :=
      by simpa using (hr.mul hdv).neg
    have hcont : ContinuousWithinAt (fun w ↦ F w (v - w)) P.feasible u :=
      (hFL.continuousOn u hu).clm_apply (continuousWithinAt_const.sub continuousWithinAt_id)
    have hval : Tendsto (fun t ↦ F (p (φ t)) (v - p (φ t))) atTop (𝓝 (F u (v - u))) :=
      hcont.tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hp_lim, Eventually.of_forall fun t ↦ hp (φ t)⟩)
    exact le_of_tendsto_of_tendsto hlow hval (Eventually.of_forall fun t ↦
      ProxOracle.neg_mul_le_apply_extrapolate hP (hx (φ t)) hη hv)
  let D := P.regularizer.divergence
  have hanti : Antitone fun t ↦ D u (x t) := by
    have h := antitone_divergence_mirrorProxOn (P := P.toOn)
      (η := fun _ ↦ η) hP.toOn hx₀ hF.toOn (huvi.isMintySolution hmono)
      (fun _ ↦ hη.le) (fun _ ↦ ha.le) (fun _ ↦ hb)
    simp only [mirrorProxOn_toOn] at h
    exact h
  have hDlim := tendsto_atTop_ciInf hanti
    ⟨0, by rintro _ ⟨t, rfl⟩; exact P.regularizer.divergence_nonneg _ _⟩
  have hDsub : Tendsto (fun t ↦ D u (x (φ t))) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun t ↦ (LJ : ℝ) * ‖u - x (φ t)‖ ^ 2)
      (fun _ ↦ P.regularizer.divergence_nonneg _ _) (fun t ↦ ?_) ?_
    · have hswap := P.regularizer.divergence_add_divergence_swap u (x (φ t))
      have hbound := ((le_abs_self _).trans ((P.regularizer.gradient u -
        P.regularizer.gradient (x (φ t))).le_opNorm (u - x (φ t)))).trans
          (mul_le_mul_of_nonneg_right (hψ.norm_sub_le hu (hx (φ t))) (norm_nonneg _))
      nlinarith [P.regularizer.divergence_nonneg (x (φ t)) u]
    · simpa using ((tendsto_const_nhds (x := u)).sub hlim).norm.pow 2 |>.const_mul (LJ : ℝ)
  rw [tendsto_nhds_unique (hDlim.comp hφ.tendsto_atTop) hDsub] at hDlim
  refine ⟨u, huvi, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm : Tendsto (fun t ↦ ‖x t - u‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ sq_nonneg _) (fun t ↦ ?_) (by simpa using hDlim.div_const c)
    rw [norm_sub_rev, le_div_iff₀ hc, mul_comm, ← Real.rpow_two]
    exact hD hu (hx t)
  simpa using hnorm.sqrt

@[deprecated (since := "2026-12-13")]
alias tendsto_norm_mirrorProxPredictor_sub :=
  OptimizationDynamics.mirrorProx_predictor_displacement_vanishes

@[deprecated (since := "2026-12-13")]
alias mirrorProx_tendsto_of_isCompact :=
  OptimizationDynamics.mirrorProx_last_iterate_convergence_of_compact

@[deprecated (since := "2026-12-13")]
alias mirrorProx_lastIterateConvergence_of_compact :=
  OptimizationDynamics.mirrorProx_last_iterate_convergence_of_compact

@[deprecated (since := "2026-12-13")]
alias mirrorProx_predictorDisplacement_vanishes :=
  OptimizationDynamics.mirrorProx_predictor_displacement_vanishes

end OptimizationDynamics
