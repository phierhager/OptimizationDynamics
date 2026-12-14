/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.StochasticApproximation
public import Mathlib.Analysis.ODE.Gronwall
import OptimizationDynamics.Meta.Provenance

/-!
# Finite-window ODE tracking of affine stochastic approximation

The polygonal path follows the negative drift and the sampled error within each
stepsize interval. Adding the affine interpolation of the accumulated error
cancels the possibly large pointwise error. Grönwall's inequality then depends
only on the oscillation of the accumulated error and the lag of the frozen
drift across a time cell.
-/

@[expose] public section

open Filter Finset Set Topology

namespace OptimizationDynamics

/-- Elapsed algorithmic time before query n. -/
def stochasticApproximationTime (η : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ j ∈ range n, η j

theorem stochasticApproximationTime_succ (η : ℕ → ℝ) (n : ℕ) :
    stochasticApproximationTime η (n + 1) = stochasticApproximationTime η n + η n :=
  sum_range_succ _ _

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On each closed grid cell, x is the affine iterate path and w is the affine
interpolation of the signed noise primitive. -/
structure IsStochasticApproximationInterpolation (F : E → E) (η : ℕ → ℝ) (ξ u : ℕ → E)
    (x w : ℝ → E) : Prop where
  position : ∀ n t, t ∈ Icc (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1)) →
    x t = u n - (t - stochasticApproximationTime η n) • (F (u n) + ξ n)
  noise : ∀ n t, t ∈ Icc (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1)) →
    w t = (∑ j ∈ range n, η j • ξ j) + (t - stochasticApproximationTime η n) • ξ n

namespace IsStochasticApproximationInterpolation

variable {F : E → E} {η : ℕ → ℝ} {ξ u : ℕ → E} {x w : ℝ → E}

/-- The adjacent affine cells meet at their common iterate, which obeys the
Robbins–Monro recursion. -/
theorem eq_robbinsMonro (h : IsStochasticApproximationInterpolation F η ξ u x w)
    (hη : ∀ n, 0 ≤ η n) (n : ℕ) :
    u n = robbinsMonro F η (fun n (_ : Unit) ↦ ξ n) (fun _ ↦ u 0) n () := by
  have hle (n : ℕ) : stochasticApproximationTime η n ≤ stochasticApproximationTime η (n + 1) := by
    rw [stochasticApproximationTime_succ]
    exact le_add_of_nonneg_right (hη n)
  induction n with
  | zero => rfl
  | succ n ih =>
    have hright := h.position n _ ⟨hle n, le_rfl⟩
    have hleft := h.position (n + 1) _ ⟨le_rfl, hle (n + 1)⟩
    simp only [sub_self, zero_smul, sub_zero] at hleft
    rw [hleft, stochasticApproximationTime_succ, add_sub_cancel_left, ih,
      ← robbinsMonro_succ] at hright
    exact hright

/-- At a half-open grid cell, the compensated affine path has right derivative
equal to the frozen mean drift. -/
theorem hasDerivWithinAt_compensated (h : IsStochasticApproximationInterpolation F η ξ u x w)
    (a : ℝ) {n : ℕ} {t : ℝ} (ht : t ∈ Ico (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1))) :
    HasDerivWithinAt (fun s ↦ x s + (w s - w a)) (-F (u n)) (Ici t) t := by
  let θ := stochasticApproximationTime η n
  let θ' := stochasticApproximationTime η (n + 1)
  have heq : ∀ s ∈ Icc θ θ', x s + (w s - w a) =
      (u n + (∑ j ∈ range n, η j • ξ j) - w a) + (s - θ) • (-F (u n)) := by
    intro s hs
    rw [h.position n s hs, h.noise n s hs]
    simp only [smul_add, smul_neg]
    abel
  have hd : HasDerivAt
      (fun s ↦ (u n + (∑ j ∈ range n, η j • ξ j) - w a) + (s - θ) • (-F (u n))) (-F (u n)) t := by
    simpa only [one_smul] using
      (((hasDerivAt_id' t).sub_const θ).smul_const (-F (u n))).const_add
        (u n + (∑ j ∈ range n, η j • ξ j) - w a)
  exact (hd.hasDerivWithinAt.congr_of_mem heq (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (Icc_mem_nhdsGE_of_mem ht)

/-- Every nonnegative time is in a half-open cell of a stepsize grid tending to infinity. -/
theorem exists_mem_timeCell (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    {t : ℝ} (ht : 0 ≤ t) :
    ∃ n, t ∈ Ico (stochasticApproximationTime η n) (stochasticApproximationTime η (n + 1)) := by
  have hex : ∃ n, t < stochasticApproximationTime η (n + 1) := by
    obtain ⟨j, hj⟩ := eventually_atTop.mp (hinf.eventually (eventually_gt_atTop t))
    exact ⟨j, hj _ (Nat.le_succ j)⟩
  classical
  refine ⟨Nat.find hex, ⟨?_, Nat.find_spec hex⟩⟩
  by_cases hn : Nat.find hex = 0
  · rw [hn, stochasticApproximationTime, range_zero, sum_empty]
    exact ht
  · obtain ⟨n, heq⟩ := Nat.exists_eq_succ_of_ne_zero hn
    have hlt : n < Nat.find hex := by rw [heq]; exact Nat.lt_succ_self n
    rw [heq]
    exact le_of_not_gt (Nat.find_min hex hlt)

/-- Within its cell the position is at distance at most the step length times
the norm of its actual sampled step direction. -/
theorem dist_iterate_le (h : IsStochasticApproximationInterpolation F η ξ u x w)
    {n : ℕ} {t : ℝ} (ht : t ∈ Icc (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1))) :
    dist (x t) (u n) ≤ η n * ‖F (u n) + ξ n‖ := by
  have hup := ht.2
  rw [stochasticApproximationTime_succ] at hup
  rw [dist_eq_norm, h.position n t ht, sub_sub_cancel_left, norm_neg, norm_smul,
    Real.norm_of_nonneg (sub_nonneg.mpr ht.1)]
  exact mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr (by simpa only [add_comm] using hup))
    (norm_nonneg _)

/-- Finite-window ODE tracking for the affine interpolation. This differs from [benaim1999]
by giving an explicit Grönwall bound in terms of the two error budgets on one interval. The
noise bound concerns the cumulative signed sampling errors, so it permits large individual
oracle errors. -/
@[main_result, cite benaim1999 "Proposition 4.1, the affine interpolation and ODE tracking"
  (relation := adapted)]
theorem finite_window_flow_tracking_bound (h : IsStochasticApproximationInterpolation F η ξ u x w)
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop)
    {K : NNReal} (hF : LipschitzWith K F) {a b ε δ : ℝ} (ha : 0 ≤ a)
    (hx : ContinuousOn x (Icc a b)) (hw : ContinuousOn w (Icc a b))
    (hlag : ∀ n s, s ∈ Ico a b → s ∈ Ico (stochasticApproximationTime η n)
      (stochasticApproximationTime η (n + 1)) → η n * ‖F (u n) + ξ n‖ ≤ ε)
    (hnoise : ∀ s ∈ Icc a b, ‖w s - w a‖ ≤ δ)
    {g : ℝ → E} (hg : ContinuousOn g (Icc a b))
    (hg' : ∀ s ∈ Ico a b, HasDerivWithinAt g (-F (g s)) (Ici s) s) (hinit : g a = x a)
    {t : ℝ} (ht : t ∈ Icc a b) :
    dist (x t) (g t) ≤ δ + gronwallBound 0 K (K * (ε + δ)) (t - a) := by
  classical
  let z := fun s ↦ x s + (w s - w a)
  have hc (s : ℝ) (hs : s ∈ Ico a b) :=
    exists_mem_timeCell hinf (ha.trans hs.1)
  let d := fun s : ℝ ↦ if hs : s ∈ Ico a b then -F (u (Classical.choose (hc s hs))) else 0
  have hd (s : ℝ) (hs : s ∈ Ico a b) : HasDerivWithinAt z (d s) (Ici s) s := by
    rw [show d s = -F (u (Classical.choose (hc s hs))) from dite_eq_left hs]
    exact h.hasDerivWithinAt_compensated a (Classical.choose_spec (hc s hs))
  have hz (s : ℝ) (hs : s ∈ Icc a b) : dist (x s) (z s) ≤ δ := by
    rw [dist_eq_norm, show x s - z s = -(w s - w a) by dsimp [z]; abel, norm_neg]
    exact hnoise s hs
  have he (s : ℝ) (hs : s ∈ Ico a b) : dist (d s) (-F (z s)) ≤ (K : ℝ) * (ε + δ) := by
    let n := Classical.choose (hc s hs)
    have hn : s ∈ Ico (stochasticApproximationTime η n) (stochasticApproximationTime η (n + 1)) :=
      Classical.choose_spec (hc s hs)
    rw [show d s = -F (u n) from dite_eq_left hs, dist_neg_neg]
    apply (hF.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ K.coe_nonneg
    exact (dist_triangle (u n) (x s) (z s)).trans
      (add_le_add ((dist_comm _ _).trans_le ((h.dist_iterate_le (Ico_subset_Icc_self hn)).trans
        (hlag n s hs hn))) (hz s (Ico_subset_Icc_self hs)))
  have hz0 : dist (z a) (g a) ≤ 0 := by simp [z, hinit]
  have htrack := dist_le_of_approx_trajectories_ODE (v := fun _ p ↦ -F p) (K := K)
    (fun _ ↦ hF.neg) (hx.add (hw.sub continuousOn_const)) hd he hg hg'
    (fun s _ ↦ le_of_eq (dist_self (-F (g s)))) hz0 t ht
  have htot := add_le_add (hz t ht) htrack
  rw [add_zero] at htot
  exact (dist_triangle _ (z t) _).trans htot

end IsStochasticApproximationInterpolation

@[deprecated (since := "2026-12-13")]
alias IsStochasticApproximationInterpolation.dist_flow_le :=
  OptimizationDynamics.IsStochasticApproximationInterpolation.finite_window_flow_tracking_bound

@[deprecated (since := "2026-12-13")]
alias IsStochasticApproximationInterpolation.finiteWindowFlowTrackingBound :=
  OptimizationDynamics.IsStochasticApproximationInterpolation.finite_window_flow_tracking_bound

end OptimizationDynamics
