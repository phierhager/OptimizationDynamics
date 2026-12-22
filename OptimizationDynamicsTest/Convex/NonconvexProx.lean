/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.ProximalGradient.Backtracking
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Nonconvex proximal witnesses and actual backtracking paths

A two-well objective has two proximal minimizers and a stationary point that is not a
proximal minimizer. A reciprocal-square barrier has a nonclosed effective domain and an
infinite value at the center. Actual backtracking shrinks an oversized initial parameter.
Zero parameters and objectives without a real lower bound can have empty proximal fibers.
-/

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace
open OptimizationDynamics OptimizationDynamics.Prox OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.NonconvexProx

private def well (r : ℝ) : ℝ := r ^ 4 - r ^ 2
private def wellE (r : ℝ) : EReal := (well r : ℝ)

private lemma well_objective (r : ℝ) :
    proximalObjective 1 well 0 r = (r ^ 2 - 1 / 4) ^ 2 - 1 / 16 := by
  simp only [proximalObjective, well, inv_one, one_mul, sub_zero, Real.norm_eq_abs, sq_abs]
  ring

private lemma well_proximalPoints :
    proximalPoints 1 well univ 0 = ({-1 / 2, 1 / 2} : Set ℝ) := by
  ext r
  simp only [mem_insert_iff, mem_singleton_iff]
  constructor
  · intro hr
    have hh := hr.2 (mem_univ (1 / 2 : ℝ))
    change proximalObjective 1 well 0 r ≤ proximalObjective 1 well 0 (1 / 2) at hh
    rw [well_objective, well_objective] at hh
    norm_num at hh
    have hz : r ^ 2 - 1 / 4 = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (r ^ 2 - 1 / 4)])
    have hfac : (r + 1 / 2) * (r - 1 / 2) = 0 := by nlinarith only [hz]
    rcases mul_eq_zero.mp hfac with hneg | hpos
    · left; linarith
    · right; linarith
  · intro hr
    refine ⟨mem_univ r, fun z _ ↦ ?_⟩
    change proximalObjective 1 well 0 r ≤ proximalObjective 1 well 0 z
    rw [well_objective, well_objective]
    rcases hr with rfl | rfl <;> norm_num <;> nlinarith [sq_nonneg (z ^ 2 - 1 / 4)]

-- The nonconvex fiber is genuinely nonunique.
example : (1 / 2 : ℝ) ∈ proximalPoints 1 well univ 0 ∧
    (-1 / 2 : ℝ) ∈ proximalPoints 1 well univ 0 ∧ (1 / 2 : ℝ) ≠ -1 / 2 := by
  rw [well_proximalPoints]
  norm_num

private lemma well_derivative (r : ℝ) : HasDerivAt well (4 * r ^ 3 - 2 * r) r := by
  convert! ((hasDerivAt_id r).pow 4).sub ((hasDerivAt_id r).pow 2) using 1
  simp

-- A limiting stationary point need not globally minimize the nonconvex proximal objective.
example : (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff wellE 0 ∧
    (0 : ℝ) ∉ proximalPoints 1 well univ 0 := by
  refine ⟨?_, by rw [well_proximalPoints]; norm_num⟩
  change (0 : ℝ →L[ℝ] ℝ) ∈ limitingSubdiff (fun r ↦ (well r : EReal)) 0
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (g := well) (by unfold well; fun_prop)]
  have hd : HasFDerivAt well (0 : ℝ →L[ℝ] ℝ) 0 := by
    convert! (well_derivative 0).hasFDerivAt using 1
    simp
  simp only [mem_singleton_iff, hd.fderiv]

private lemma well_bdd : ∃ m : ℝ, ∀ r, (m : EReal) ≤ wellE r := by
  refine ⟨-1 / 4, fun r ↦ ?_⟩
  change ((-1 / 4 : ℝ) : EReal) ≤ (well r : EReal)
  rw [EReal.coe_le_coe_iff]
  dsimp [well]
  nlinarith [sq_nonneg (r ^ 2 - 1 / 2)]

private lemma well_lsc : LowerSemicontinuous wellE :=
  (continuous_coe_real_ereal.comp (by unfold well; fun_prop : Continuous well)).lowerSemicontinuous

private lemma well_proximalPoints_toReal :
    proximalPoints 1 (fun r ↦ (wellE r).toReal) {r | wellE r ≠ ⊤} 0 =
      proximalPoints 1 well univ 0 := by
  have hf : (fun r ↦ (wellE r).toReal) = well := by
    funext r
    exact EReal.toReal_coe (well r)
  have hs : {r | wellE r ≠ ⊤} = univ := by
    exact eq_univ_of_forall fun r ↦ EReal.coe_ne_top (well r)
  rw [hf, hs]

private lemma zero_derivative (r : ℝ) :
    HasFDerivAt (fun _ : ℝ ↦ (0 : ℝ)) (innerSL ℝ (0 : ℝ)) r := by
  simpa only [map_zero] using hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) r

private lemma zero_lipschitz : LipschitzWith 0 (fun _ : ℝ ↦ (0 : ℝ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro r s
  simp

-- No proximal selector or trajectory is supplied. The first iterate leaves a stationary point.
example : ∃ x : ℕ → ℝ, x 0 = 0 ∧ x 1 ∈ ({-1 / 2, 1 / 2} : Set ℝ) ∧
    ∃ j : ℕ → ℕ, ∀ n, Splitting.IsProximalGradientBacktrackingUpdate
      (fun _ ↦ 0) (fun _ ↦ 0) wellE (1 / 2) (1 / 2) 1 (x n) (j n) (x (n + 1)) := by
  obtain ⟨x, hx, j, _, hdata⟩ := proximalGradient_backtracking_trajectory_residual_le
    (h := fun _ : ℝ ↦ 0) (F := fun _ : ℝ ↦ 0) (g := wellE)
    (δ := 1 / 2) (ρ := 1 / 2) (initial := 1) (L := 0) (0 : ℝ)
    (by norm_num) (by norm_num) one_pos
    (fun r ↦ EReal.coe_ne_bot (well r)) ⟨0, EReal.coe_ne_top (well 0)⟩ well_lsc well_bdd
    zero_derivative zero_lipschitz
  have hb := (hdata 0).2.1
  have hγ : (1 / 2 : ℝ) ^ j 0 * 1 = 1 :=
    le_antisymm hb.2 (by simpa using hb.1)
  have hp := (hdata 0).1.1
  rw [hγ, hx] at hp
  simp only [smul_zero, sub_zero] at hp
  rw [well_proximalPoints_toReal, well_proximalPoints] at hp
  exact ⟨x, hx, hp, j, fun n ↦ (hdata n).1⟩

private def barrier (r : ℝ) : EReal := ((ENNReal.ofReal (r ^ 2))⁻¹ : ENNReal)

private lemma barrier_finite {r : ℝ} (hr : r ≠ 0) : barrier r ≠ ⊤ := by
  intro htop
  exact ENNReal.inv_ne_top.mpr (ENNReal.ofReal_ne_zero_iff.mpr (sq_pos_iff.mpr hr))
    (EReal.coe_ennreal_eq_top_iff.mp htop)

private lemma barrier_continuous : Continuous barrier :=
  continuous_coe_ennreal_ereal.comp
    (continuous_inv.comp (ENNReal.continuous_ofReal.comp (continuous_id.pow 2)))

-- The effective domain is not closed; the center has infinite energy, and the minimizer is finite.
example : ¬ IsClosed {r : ℝ | barrier r ≠ ⊤} ∧
    ∃ y ∈ proximalPoints 1 (fun r ↦ (barrier r).toReal) {r | barrier r ≠ ⊤} 0, y ≠ 0 := by
  refine ⟨?_, ?_⟩
  · intro hclosed
    have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    have hh := hclosed.mem_of_tendsto hlim (Eventually.of_forall fun n ↦
      barrier_finite (by positivity : (1 : ℝ) / (n + 1) ≠ 0))
    norm_num [barrier] at hh
  · obtain ⟨y, hy⟩ := nonempty_proximalPoints_toReal_of_lowerSemicontinuous
      (g := barrier) one_pos (fun r ↦ EReal.coe_ennreal_ne_bot _)
      ⟨1, barrier_finite one_ne_zero⟩ barrier_continuous.lowerSemicontinuous
      ⟨0, fun r ↦ by
        change (0 : EReal) ≤ ((ENNReal.ofReal (r ^ 2))⁻¹ : ENNReal)
        exact EReal.coe_ennreal_nonneg _⟩ (0 : ℝ)
    refine ⟨y, hy, fun hzero ↦ ?_⟩
    have hh := hy.1
    norm_num [barrier, hzero] at hh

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

private lemma zero_prox_eq {γ z y : ℝ} (hγ : 0 < γ)
    (hy : y ∈ proximalPoints γ (fun _ : ℝ ↦ (0 : EReal).toReal)
      {_r : ℝ | (0 : EReal) ≠ ⊤} z) : y = z := by
  have hh := hy.2 (show z ∈ {r : ℝ | (0 : EReal) ≠ ⊤} from EReal.zero_ne_top)
  change proximalObjective γ (fun _ : ℝ ↦ 0) z y ≤
    proximalObjective γ (fun _ : ℝ ↦ 0) z z at hh
  simp only [proximalObjective, zero_add, sub_self, norm_zero, zero_pow two_ne_zero,
    mul_zero, zero_div] at hh
  have hsq : ‖y - z‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right
    (show γ⁻¹ * ‖y - z‖ ^ 2 ≤ 0 by linarith only [hh]) (inv_pos.mpr hγ)
  have hn := sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg ‖y - z‖))
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

-- An oversized initial parameter forces at least two actual backtracking reductions.
example : ∃ j ≥ 2, ∃ y : ℝ, Splitting.IsProximalGradientBacktrackingUpdate
    (fun r ↦ r ^ 2) (fun r ↦ 2 * r) (fun _ ↦ 0) (1 / 2) (1 / 2) 2 1 j y := by
  obtain ⟨j, y, hupdate, _, _, _, _, _⟩ := proximalGradient_backtracking_residual_le
    (h := fun r : ℝ ↦ r ^ 2) (F := fun r : ℝ ↦ 2 * r) (g := fun _ : ℝ ↦ 0)
    (δ := 1 / 2) (ρ := 1 / 2) (initial := 2) (L := 2) (1 : ℝ)
    (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ EReal.zero_ne_bot) ⟨0, EReal.zero_ne_top⟩ lowerSemicontinuous_const
    ⟨0, fun _ ↦ le_rfl⟩ quadratic_derivative twice_lipschitz
  have hy : y = 1 - ((1 / 2 : ℝ) ^ j * 2) * 2 := by
    simpa only [smul_eq_mul, mul_one] using
      zero_prox_eq (mul_pos (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) j) (by norm_num)) hupdate.1
  have hacc := hupdate.2
  simp only [add_zero, ← EReal.coe_add, EReal.coe_le_coe_iff, one_pow] at hacc
  rw [hy] at hacc
  have hj0 : j ≠ 0 := by intro hz; rw [hz] at hacc; norm_num [Real.norm_eq_abs] at hacc
  have hj1 : j ≠ 1 := by intro hz; rw [hz] at hacc; norm_num [Real.norm_eq_abs] at hacc
  exact ⟨j, by omega, y, hupdate⟩

-- Positive parameters are essential even for a continuous real-bounded-below function.
example : proximalPoints 0 Real.exp univ (0 : ℝ) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hh := hy.2 (mem_univ (y - 1))
  change proximalObjective 0 Real.exp 0 y ≤ proximalObjective 0 Real.exp 0 (y - 1) at hh
  simp only [proximalObjective, inv_zero, zero_mul, zero_div, add_zero] at hh
  exact (Real.exp_lt_exp.mpr (by linarith : y - 1 < y)).not_ge hh

-- A smooth proper objective without a real lower bound can have no proximal minimizer.
example : proximalPoints 1 (fun r : ℝ ↦ -r ^ 4) univ 0 = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro y hy
  have hmin : IsLocalMin (fun r : ℝ ↦ -r ^ 4 + r ^ 2 / 2) y := by
    refine Eventually.of_forall fun r ↦ ?_
    have hh := hy.2 (mem_univ r)
    change proximalObjective 1 (fun r : ℝ ↦ -r ^ 4) 0 y ≤
      proximalObjective 1 (fun r : ℝ ↦ -r ^ 4) 0 r at hh
    simpa only [proximalObjective, inv_one, one_mul, sub_zero, Real.norm_eq_abs, sq_abs] using hh
  have hd : HasDerivAt (fun r : ℝ ↦ -r ^ 4 + r ^ 2 / 2) (-4 * y ^ 3 + y) y := by
    convert! ((hasDerivAt_id y).pow 4).neg.add (((hasDerivAt_id y).pow 2).div_const 2) using 1
    simp
  have heq := hmin.hasDerivAt_eq_zero hd
  have heqmul := congrArg (fun r : ℝ ↦ r * y) heq
  have hnonneg : 0 ≤ -y ^ 4 + y ^ 2 / 2 := by nlinarith [sq_nonneg y]
  have hh := hy.2 (mem_univ (2 : ℝ))
  change proximalObjective 1 (fun r : ℝ ↦ -r ^ 4) 0 y ≤
    proximalObjective 1 (fun r : ℝ ↦ -r ^ 4) 0 2 at hh
  norm_num [proximalObjective, Real.norm_eq_abs, sq_abs] at hh
  linarith

end OptimizationDynamicsTest.NonconvexProx
