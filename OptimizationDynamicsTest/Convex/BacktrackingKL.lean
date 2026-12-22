/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalGradient.BacktrackingKL
import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKLNorm
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Semicontinuity.Basic

/-!
# Constructed proximal KL convergence without supplied paths or energy limits

The norm starts away from criticality and converges to zero. A nonconvex disconnected
effective domain has an extended-real discontinuous penalty. Both construct their own
backtracking paths and critical limits without energy-continuity hypotheses.
-/

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace
open OptimizationDynamics OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.BacktrackingKL

private lemma zero_derivative (r : ℝ) :
    HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) r := by
  simpa only [map_zero] using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) r

private lemma zero_lipschitz : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  simp

-- An actual nonstationary start; no trial points, subgradients, path, or limit are supplied.
example : ∃ x : ℕ → ℝ, ∃ j : ℕ → ℕ, x 0 = 3 ∧
    (∀ n, Splitting.IsProximalGradientBacktrackingUpdate
      (fun _ ↦ 0) (fun _ ↦ 0) (fun r ↦ (‖r‖ : EReal))
      (1 / 2) (1 / 2) 1 (x n) (j n) (x (n + 1))) ∧
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧ Tendsto x atTop (𝓝 0) := by
  have hK : IsCompact {r : ℝ | (‖r‖ : EReal) + ((0 : ℝ) : EReal) ≤
      (‖(3 : ℝ)‖ : EReal) + ((0 : ℝ) : EReal)} := by
    convert isCompact_closedBall (0 : ℝ) 3 using 1
    ext r
    simp only [EReal.coe_zero, add_zero, EReal.coe_le_coe_iff,
      Metric.mem_closedBall, dist_zero_right]
    norm_num
  obtain ⟨x, j, hx, hupdate, hsum, z, _, hlim, hzero, _⟩ :=
    proximalGradient_backtracking_trajectory_tendsto_of_compact_sublevel
      (h := fun _ : ℝ ↦ 0) (F := fun _ : ℝ ↦ 0) (g := fun r ↦ (‖r‖ : EReal))
      (δ := 1 / 2) (ρ := 1 / 2) (initial := 1) (L := 0) (3 : ℝ)
      (by norm_num) (by norm_num) one_pos
      (fun r ↦ EReal.coe_ne_bot _) (EReal.coe_ne_top _)
      (continuous_coe_real_ereal.comp continuous_norm).lowerSemicontinuous
      ⟨0, fun r ↦ by exact_mod_cast norm_nonneg r⟩ zero_derivative zero_lipschitz hK
      (fun r _ ↦ by
        simpa only [EReal.coe_zero, add_zero] using hasLocalSubdiffKLAt_norm r)
  have hz : z = 0 := by
    by_contra hne
    have hh := one_le_norm_of_mem_limitingSubdiff_norm hne
      (by simpa only [EReal.coe_zero, add_zero] using hzero)
    norm_num at hh
  exact ⟨x, j, hx, hupdate, hsum, hz ▸ hlim⟩

private def feasible : Set ℝ := {0, 1}
private def penalty : ℝ → EReal := feasibleᶜ.indicator (fun _ ↦ ⊤)
private def energy (r : ℝ) : EReal := penalty r + (r ^ 2 : ℝ)

private lemma penalty_lsc : LowerSemicontinuous penalty :=
  (show IsCompact feasible from isCompact_singleton.insert (0 : ℝ)).isClosed.isOpen_compl
    |>.lowerSemicontinuous_indicator (le_top : (0 : EReal) ≤ ⊤)

private lemma feasible_of_finite {r : ℝ} (hr : energy r ≠ ⊤) : r ∈ feasible := by
  by_contra hnot
  have hp : penalty r = ⊤ := by simp [penalty, hnot]
  exact hr (by rw [energy, hp, EReal.top_add_coe])

private lemma energy_kl (r : ℝ) (hr : r ∈ feasible) : HasLocalSubdiffKLAt energy r := by
  have hpen : penalty r = 0 := by simp [penalty, hr]
  refine ⟨by rw [energy, hpen, zero_add]; exact EReal.coe_ne_bot _,
    by rw [energy, hpen, zero_add]; exact EReal.coe_ne_top _,
    univ, univ_mem, 1 / 2, id, isDesingularizingOn_id (by norm_num),
    fun w _ _ hw hval _ _ ↦ ?_⟩
  have hww := feasible_of_finite hw
  simp only [feasible, mem_insert_iff, mem_singleton_iff] at hr hww
  rcases hr with rfl | rfl <;> rcases hww with rfl | rfl <;>
    norm_num [energy, penalty, feasible] at hval

private lemma quadratic_derivative (r : ℝ) :
    HasFDerivAt (fun t : ℝ ↦ t ^ 2) (innerSL ℝ (2 * r)) r := by
  convert! ((hasDerivAt_id r).pow 2).hasFDerivAt using 1
  ext
  simp [innerSL_apply_apply]

private lemma twice_lipschitz : LipschitzWith 2 (fun r : ℝ ↦ 2 * r) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  simp only [Real.dist_eq]
  rw [show 2 * r - 2 * s = 2 * (r - s) by ring, abs_mul]
  norm_num

-- A disconnected nonconvex domain: the penalty is infinite at its midpoint.
example : penalty 0 = 0 ∧ penalty 1 = 0 ∧ penalty (1 / 2) = ⊤ := by
  norm_num [penalty, feasible]

-- Discontinuity is proved, so the example cannot silently require a continuous penalty.
example : ¬ Continuous penalty := by
  intro hcont
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
  have hu : Tendsto u atTop (𝓝 0) := by
    have hh := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
      (tendsto_add_atTop_nat 1)
    change Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 0) at hh
    convert hh using 1
    funext n
    simp only [u, Nat.cast_add, Nat.cast_one]
    congr 1
    ring
  have hg : ∀ n, penalty (u n) = ⊤ := by
    intro n
    have hp : 0 < u n := by dsimp [u]; positivity
    have hlt : u n < 1 := by
      dsimp [u]
      rw [div_lt_one (by positivity : 0 < (n : ℝ) + 2)]
      linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    have hn : u n ∉ feasible := by
      simp only [feasible, mem_insert_iff, mem_singleton_iff, not_or]
      exact ⟨hp.ne', hlt.ne⟩
    simp [penalty, hn]
  have hlim : Tendsto (fun n ↦ penalty (u n)) atTop (𝓝 (0 : EReal)) := by
    have hh := hcont.continuousAt.tendsto.comp hu
    change Tendsto (fun n ↦ penalty (u n)) atTop (𝓝 (penalty 0)) at hh
    simpa only [show penalty 0 = 0 by norm_num [penalty, feasible]] using
      hh
  have htop : Tendsto (fun n ↦ penalty (u n)) atTop (𝓝 (⊤ : EReal)) :=
    tendsto_const_nhds.congr fun n ↦ (hg n).symm
  exact EReal.coe_ne_top (0 : ℝ) (tendsto_nhds_unique hlim htop)

-- Lower semicontinuity suffices; no continuity of this extended-real objective is passed.
example : ∃ x : ℕ → ℝ, ∃ j : ℕ → ℕ, x 0 = 1 ∧
    (∀ n, Splitting.IsProximalGradientBacktrackingUpdate
      (fun r ↦ r ^ 2) (fun r ↦ 2 * r) penalty
      (1 / 2) (1 / 2) 2 (x n) (j n) (x (n + 1))) ∧
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
    ∃ z ∈ feasible, Tendsto x atTop (𝓝 z) ∧
      (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff energy z := by
  classical
  have hK_eq : {r | energy r ≤ energy 1} = feasible := by
    ext r
    constructor
    · intro hr
      change energy r ≤ energy 1 at hr
      apply feasible_of_finite
      intro ht
      rw [ht] at hr
      norm_num [energy, penalty, feasible] at hr
      exact EReal.coe_ne_top (1 : ℝ) hr
    · intro hr
      simp only [feasible, mem_insert_iff, mem_singleton_iff] at hr
      rcases hr with rfl | rfl <;> norm_num [energy, penalty, feasible]
  have hK : IsCompact {r | energy r ≤ energy 1} := by
    rw [hK_eq]
    exact isCompact_singleton.insert (0 : ℝ)
  obtain ⟨x, j, hx, hupdate, hsum, z, hz, hlim, hzero, _⟩ :=
    proximalGradient_backtracking_trajectory_tendsto_of_compact_sublevel
      (h := fun r : ℝ ↦ r ^ 2) (F := fun r : ℝ ↦ 2 * r) (g := penalty)
      (δ := 1 / 2) (ρ := 1 / 2) (initial := 2) (L := 2) (1 : ℝ)
      (by norm_num) (by norm_num) (by norm_num)
      (fun r ↦ by by_cases hr : r ∈ feasible <;> simp [penalty, hr])
      (by norm_num [penalty, feasible]) penalty_lsc
      ⟨0, fun r ↦ by by_cases hr : r ∈ feasible <;> simp [penalty, hr]⟩
      quadratic_derivative twice_lipschitz hK
      (fun r hcrit ↦ energy_kl r (feasible_of_finite hcrit.2.1))
  exact ⟨x, j, hx, hupdate, hsum, z, hK_eq ▸ hz, hlim, hzero⟩

end OptimizationDynamicsTest.BacktrackingKL
