/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.ProjectedPopov
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Sequences.Recurrence
import OptimizationDynamics.VI.NaturalResidual

/-!
# Last-iterate convergence of projected Popov

The two projections give the sufficient decrease estimate for past extragradient.
On a proper Hilbert space, a convergent subsequence and descent to every solution
give norm convergence of both the anchors and the extrapolated queries.
-/

public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.VI

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {s : Set H} {η μ : ℝ} {F P : H → H} {L : NNReal} {x₀ u : H}

private theorem projectedPopovStep_iterate_mem (hP : IsMetricProjection s P) (hx₀ : x₀ ∈ s)
    (n : ℕ) :
    ((projectedPopovStep η P F)^[n] (x₀, x₀)).1 ∈ s ∧
      ((projectedPopovStep η P F)^[n] (x₀, x₀)).2 ∈ s := by
  cases n with
  | zero => exact ⟨hx₀, hx₀⟩
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact ⟨hP.mem _, hP.mem _⟩

/-- **Projected Popov, last iterates.** With a monotone Lipschitz field, a solution
and a positive constant step with `η L ≤ 1/8`, both the anchor and query converge
in norm. This differs from [wei2021] by using its Euclidean descent argument
for a qualitative convergence result on a proper inner-product space. -/
@[main_result, cite wei2021 "Equation (2) and Lemma 1, Euclidean OGDA" (relation := adapted),
  convergence (problem := monotone) (algorithm := popov) (mode := lastIterate)
    (rate := "Norm convergence of anchors and queries")]
theorem projectedPopov_last_iterate_convergence [ProperSpace H] (hs : IsClosed s)
    (hP : IsMetricProjection s P) (hL : LipschitzOnWith L F s)
    (hmono : IsMonotoneOn (fun x ↦ innerSL ℝ (F x)) s)
    (hη : 0 < η) (hstep : η * L ≤ 1 / 8) (hx₀ : x₀ ∈ s)
    (hu : IsVISolution (fun x ↦ innerSL ℝ (F x)) s u) :
    let w := fun n ↦ (projectedPopovStep η P F)^[n] (x₀, x₀)
    ∃ p, IsVISolution (fun x ↦ innerSL ℝ (F x)) s p ∧
      Tendsto (fun n ↦ (w n).1) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ projectedPopovQuery η P F (w n)) atTop (𝓝 p) := by
  dsimp only
  let w := fun n ↦ (projectedPopovStep η P F)^[n] (x₀, x₀)
  let x := fun n ↦ (w n).1
  let z := fun n ↦ projectedPopovQuery η P F (w n)
  let V := fun p n ↦ projectedPopovEnergy p (w n)
  let D := fun n ↦ ‖x n - z n‖ ^ 2 + ‖x (n + 1) - z n‖ ^ 2
  have hw (n : ℕ) : w (n + 1) = projectedPopovStep η P F (w n) :=
    Function.iterate_succ_apply' ..
  have hxmem (n : ℕ) : x n ∈ s := (projectedPopovStep_iterate_mem hP hx₀ n).1
  have hzmem (n : ℕ) : z n ∈ s := hP.mem _
  have hnonneg (p : H) (n : ℕ) : 0 ≤ V p n := by unfold V projectedPopovEnergy; positivity
  have hdist (p : H) (n : ℕ) : ‖x n - p‖ ^ 2 ≤ V p n := by
    change _ ≤ ‖x n - p‖ ^ 2 + ‖x n - (w n).2‖ ^ 2 / 8
    exact le_add_of_nonneg_right (by positivity)
  have hdec {p : H} (hp : IsVISolution (fun x ↦ innerSL ℝ (F x)) s p) (n : ℕ) :
      V p (n + 1) ≤ V p n - 5 / 8 * D n := by
    have h := projectedPopovEnergy_descent hP hL hη.le hstep hp.1 (w n)
      (projectedPopovStep_iterate_mem hP hx₀ n).2
    have hpair : 0 ≤ ⟪F (z n), z n - p⟫_ℝ := (hp.isMintySolution hmono).2 (hzmem n)
    dsimp only at h
    rw [← hw] at h
    change V p (n + 1) + 5 / 8 * D n + 2 * η * ⟪F (z n), z n - p⟫_ℝ ≤ V p n at h
    linarith only [h, mul_nonneg (show 0 ≤ 2 * η by positivity) hpair]
  have hD (n : ℕ) : 0 ≤ D n := by dsimp [D]; positivity
  have hD0 := tendsto_zero_of_le_sub_mul (by norm_num : (0 : ℝ) < 5 / 8)
    (hnonneg u) hD (hdec hu)
  have hr (q : ℕ → H) (hq : ∀ n, ‖q n‖ ^ 2 ≤ D n) : Tendsto q atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hSq := squeeze_zero (fun n ↦ sq_nonneg ‖q n‖) hq hD0
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hSq.sqrt
  have hra : Tendsto (fun n ↦ x n - z n) atTop (𝓝 0) :=
    hr _ (fun n ↦ le_add_of_nonneg_right (sq_nonneg ‖x (n + 1) - z n‖))
  have hrb : Tendsto (fun n ↦ x (n + 1) - z n) atTop (𝓝 0) :=
    hr _ (fun n ↦ le_add_of_nonneg_left (sq_nonneg ‖x n - z n‖))
  have hanti {p : H} (hp : IsVISolution (fun x ↦ innerSL ℝ (F x)) s p) : Antitone (V p) :=
    antitone_of_le_sub_mul (by norm_num) hD (hdec hp)
  have hball (n : ℕ) : x n ∈ Metric.closedBall u (Real.sqrt (V u 0)) := by
    rw [Metric.mem_closedBall, dist_eq_norm, Real.le_sqrt (norm_nonneg _) (hnonneg u 0)]
    exact (hdist u n).trans (hanti hu (Nat.zero_le n))
  obtain ⟨p, _, φ, hφ, hφx⟩ := (isCompact_closedBall _ _).tendsto_subseq hball
  have hxp : Tendsto (fun n ↦ x (φ n)) atTop (𝓝 p) := hφx
  have hzp : Tendsto (fun n ↦ z (φ n)) atTop (𝓝 p) := by
    simpa only [Function.comp_apply, sub_sub_cancel, sub_zero] using
      hxp.sub (hra.comp hφ.tendsto_atTop)
  have hx'p : Tendsto (fun n ↦ x (φ n + 1)) atTop (𝓝 p) := by
    simpa only [Function.comp_apply, sub_add_cancel, zero_add] using
      (hrb.comp hφ.tendsto_atTop).add hzp
  have hp : p ∈ s := hs.mem_of_tendsto hzp (.of_forall fun n ↦ hzmem (φ n))
  have hFp := (hL.continuousOn p hp).tendsto.comp
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hzp
      (.of_forall fun n ↦ hzmem (φ n)))
  have hproj := (hP.lipschitzWith_one.continuous.continuousAt (x := p - η • F p)).tendsto.comp
    (hxp.sub (hFp.const_smul η))
  have hform (n : ℕ) : x (φ n + 1) = P (x (φ n) - η • F (z (φ n))) := by
    change (w (φ n + 1)).1 = _
    rw [hw]
    rfl
  have hfix : P (p - η • F p) = p := by
    exact tendsto_nhds_unique (hproj.congr (fun n ↦ (hform n).symm)) hx'p
  have hsol : IsVISolution (fun x ↦ innerSL ℝ (F x)) s p :=
    (naturalResidual_eq_zero_iff hP hη).mp (by simp [naturalResidual, hfix])
  have hlim := tendsto_atTop_ciInf (hanti hsol)
    (show BddBelow (range (V p)) from ⟨0, by rintro _ ⟨n, rfl⟩; exact hnonneg p n⟩)
  have hseq : Tendsto (fun n ↦ V p (φ n + 1)) atTop (𝓝 0) := by
    have ha := ((hx'p.sub_const p).norm.pow 2)
    have hb := ((hrb.comp hφ.tendsto_atTop).norm.pow 2).div_const 8
    have hEq (n : ℕ) : V p (φ n + 1) =
        ‖x (φ n + 1) - p‖ ^ 2 + ‖x (φ n + 1) - z (φ n)‖ ^ 2 / 8 := by
      unfold V projectedPopovEnergy
      rw [show (w (φ n + 1)).2 = z (φ n) by rw [hw]; rfl]
    simpa only [hEq, Function.comp_apply, sub_self, norm_zero, zero_pow two_ne_zero,
      zero_div, add_zero] using (ha.add hb)
  have hφ' : Tendsto (fun n ↦ φ n + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop
  have hzero := tendsto_nhds_unique (hlim.comp hφ') hseq
  have hV0 : Tendsto (V p) atTop (𝓝 0) := hzero ▸ hlim
  have hx0 : Tendsto x atTop (𝓝 p) := by
    have hnorm := (squeeze_zero (fun n ↦ sq_nonneg ‖x n - p‖) (hdist p) hV0).sqrt
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    simpa [Real.sqrt_sq_eq_abs, abs_of_nonneg (norm_nonneg _)] using hnorm
  refine ⟨p, hsol, hx0, ?_⟩
  simpa only [sub_sub_cancel, sub_zero] using (hx0.sub hra)

/-- **Geometric projected Popov rate.** Strong monotonicity gives a linear
last-iterate bound for the anchor energy. This differs from [wei2021], Theorem 8,
by using strong monotonicity directly in the comparator pairing and estimating
the anchor energy with an explicit contraction factor. -/
@[main_result, cite wei2021 "Theorem 8, linear regime" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := popov) (mode := lastIterate)
    (rate := "Geometric anchor energy for η L ≤ 1/8")]
theorem projectedPopov_linear_energy_bound
    (hP : IsMetricProjection s P) (hL : LipschitzOnWith L F s)
    (hmono : IsStronglyMonotoneOn μ (fun x ↦ innerSL ℝ (F x)) s) (hμ : 0 < μ)
    (hη : 0 < η) (hstep : η * L ≤ 1 / 8) (hx₀ : x₀ ∈ s)
    (hu : IsVISolution (fun x ↦ innerSL ℝ (F x)) s u) (n : ℕ) :
    projectedPopovEnergy u (projectedPopovIterate η P F (x₀, x₀) n) ≤
      (1 / (1 + min (η * μ) (5 / 17))) ^ n * projectedPopovEnergy u (x₀, x₀) := by
  let w := fun n ↦ (projectedPopovStep η P F)^[n] (x₀, x₀)
  let c := min (η * μ) (5 / 17)
  have hc : 0 < c := lt_min (mul_pos hη hμ) (by norm_num)
  have hrec (k : ℕ) : projectedPopovEnergy u (w (k + 1)) ≤
      (1 / (1 + c)) * projectedPopovEnergy u (w k) := by
    let z := projectedPopovQuery η P F (w k)
    let y := (projectedPopovStep η P F (w k)).1
    have hz : z ∈ s := hP.mem _
    have hw : w (k + 1) = projectedPopovStep η P F (w k) :=
      Function.iterate_succ_apply' ..
    have h := projectedPopovEnergy_descent hP hL hη.le hstep hu.1 (w k)
      (projectedPopovStep_iterate_mem hP hx₀ k).2
    have hm := hmono hz hu.1
    have hp := hu.2 hz
    rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply] at hm
    rw [innerSL_apply_apply] at hp
    have hstrong : μ * ‖z - u‖ ^ 2 ≤ ⟪F z, z - u⟫_ℝ := by linarith
    have hx : ‖y - u‖ ^ 2 ≤ 2 * ‖z - u‖ ^ 2 + 2 * ‖y - z‖ ^ 2 := by
      have htri : ‖y - u‖ ≤ ‖y - z‖ + ‖z - u‖ := by
        rw [show y - u = (y - z) + (z - u) by abel]
        exact norm_add_le _ _
      nlinarith only [pow_le_pow_left₀ (norm_nonneg _) htri 2,
        sq_nonneg (‖y - z‖ - ‖z - u‖)]
    have hc1 : c ≤ η * μ := min_le_left _ _
    have hc2 : c ≤ 5 / 17 := min_le_right _ _
    change (‖y - u‖ ^ 2 + ‖y - z‖ ^ 2 / 8) +
      5 / 8 * (‖(w k).1 - z‖ ^ 2 + ‖y - z‖ ^ 2) + 2 * η * ⟪F z, z - u⟫_ℝ ≤
        projectedPopovEnergy u (w k) at h
    rw [hw, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by linarith)]
    change (‖y - u‖ ^ 2 + ‖y - z‖ ^ 2 / 8) * (1 + c) ≤ projectedPopovEnergy u (w k)
    nlinarith only [h, mul_le_mul_of_nonneg_left hx hc.le,
      mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖z - u‖),
      mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖y - z‖),
      mul_le_mul_of_nonneg_left hstrong (show 0 ≤ 2 * η by positivity),
      sq_nonneg ‖(w k).1 - z‖]
  have hfac : 0 ≤ 1 / (1 + c) := by positivity
  exact le_pow_mul_of_le_mul (u := fun k ↦ projectedPopovEnergy u (w k)) hfac hrec n

end OptimizationDynamics.VI

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias projectedPopov_tendsto := VI.projectedPopov_last_iterate_convergence

@[deprecated (since := "2026-12-13")]
alias projectedPopovEnergy_le_pow := VI.projectedPopov_linear_energy_bound

alias VI.projectedPastExtragradient_converges := VI.projectedPopov_last_iterate_convergence

alias VI.projectedPastExtragradient_linearEnergyBound :=
  VI.projectedPopov_linear_energy_bound

@[deprecated (since := "2026-12-13")]
alias VI.projectedPopov_iterate_tendsto :=
  OptimizationDynamics.VI.projectedPopov_last_iterate_convergence

@[deprecated (since := "2026-12-13")]
alias VI.projectedPopov_energy_le_pow_of_stronglyMonotone :=
  OptimizationDynamics.VI.projectedPopov_linear_energy_bound

@[deprecated (since := "2026-12-13")]
alias VI.projectedPopov_lastIterateConvergence :=
  OptimizationDynamics.VI.projectedPopov_last_iterate_convergence

@[deprecated (since := "2026-12-13")]
alias VI.projectedPopov_linearEnergyBound :=
  OptimizationDynamics.VI.projectedPopov_linear_energy_bound

end OptimizationDynamics
