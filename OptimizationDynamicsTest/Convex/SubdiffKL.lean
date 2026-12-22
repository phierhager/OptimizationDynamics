/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Descent.KLRate
import OptimizationDynamics.Convergence.Descent.CompactKL
import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKLNorm
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Intrinsic KL, nonempty gradients, and actual critical convergence

Infinite energies and zero horizons are rejected. Norm subgradients are constructed in
infinite dimension. Two separated constant-level points produce one tubular inequality.
A nonstationary geometric descent for a quadratic exercises the positive-gap branch and
converges to an actual critical point through the full local-to-uniform-to-trajectory API.
-/

noncomputable section

open Filter Set Topology
open OptimizationDynamics OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.SubdiffKL

example {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : E) :
    ¬ HasLocalSubdiffKLAt (fun _ : E ↦ (⊤ : EReal)) x ∧
      ¬ HasLocalSubdiffKLAt (fun _ : E ↦ (⊥ : EReal)) x := by
  exact ⟨fun h ↦ h.2.1 rfl, fun h ↦ h.1 rfl⟩

example (ψ : ℝ → ℝ) : ¬ IsDesingularizingOn 0 ψ := fun h ↦ (lt_irrefl 0) h.eta_pos

example : IsDesingularizingOn 3 (lojasiewiczProfile 2 (1 / 2)) ∧
    deriv (lojasiewiczProfile 2 (1 / 2)) 1 = 2 := by
  exact ⟨isDesingularizingOn_lojasiewiczProfile (by norm_num) (by norm_num) (by norm_num),
    by rw [deriv_lojasiewiczProfile (by norm_num) (by norm_num)]; norm_num⟩

example : ¬ IsDesingularizingOn 1 (lojasiewiczProfile 1 1) := by
  intro h
  have hz : lojasiewiczProfile 1 1 = fun _ : ℝ ↦ 0 := by
    funext r
    simp [lojasiewiczProfile]
  have hp := h.deriv_pos (r := 1 / 2) (by norm_num)
  rw [hz, deriv_const] at hp
  exact (lt_irrefl 0) hp

-- Actual continuous-dual subgradients exist in infinite dimension, including at zero.
private abbrev E := lp (fun _ : ℕ ↦ ℝ) 1

example (x : E) (hx : x ≠ 0) :
    ∃ ξ ∈ limitingSubdiff (fun y : E ↦ (‖y‖ : EReal)) x, 1 ≤ ‖ξ‖ := by
  obtain ⟨ξ, hξ⟩ := nonempty_limitingSubdiff_norm x
  exact ⟨ξ, hξ, one_le_norm_of_mem_limitingSubdiff_norm hx hξ⟩

example : (0 : StrongDual ℝ E) ∈ limitingSubdiff (fun y : E ↦ (‖y‖ : EReal)) 0 ∧
    HasLocalSubdiffKLAt (fun y : E ↦ (‖y‖ : EReal)) 0 := by
  exact ⟨by rw [limitingSubdiff_norm_zero]; simp, hasLocalSubdiffKLAt_norm 0⟩

-- The local-to-uniform theorem handles a disconnected compact constant level set.
example : ∃ ε > (0 : ℝ), ∃ η ψ,
    SatisfiesSubdiffKLOn (fun r : ℝ ↦ (‖r‖ : EReal))
      {r | Metric.infDist r ({-1, 1} : Set ℝ) < ε} 1 η ψ := by
  apply exists_uniform_subdiffKL_of_isCompact (isCompact_singleton.insert (-1)) (by simp)
  · intro r hr
    rcases mem_insert_iff.mp hr with rfl | hr
    · norm_num
    · rw [mem_singleton_iff.mp hr]
      norm_num
  · exact fun r _ ↦ hasLocalSubdiffKLAt_norm r

private def dilateTwo : ℝ ≃L[ℝ] ℝ :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) (by norm_num))

-- A nonisometric equivalence retains the intrinsic property after dual-norm rescaling.
example : IsSubdiffKLFun ((fun r : ℝ ↦ (‖r‖ : EReal)) ∘ dilateTwo) := by
  apply (isSubdiffKLFun_comp_continuousLinearEquiv dilateTwo).mpr
  exact fun r _ ↦ hasLocalSubdiffKLAt_norm r

private def quad (r : ℝ) : EReal := (r ^ 2 : ℝ)
private def quadGrad (r : ℝ) : StrongDual ℝ ℝ := (2 * r) • ContinuousLinearMap.id ℝ ℝ

private lemma square_strict_derivative (r : ℝ) :
    HasStrictFDerivAt (fun t : ℝ ↦ t ^ 2) (quadGrad r) r := by
  convert! ((hasStrictDerivAt_id r).pow 2).hasStrictFDerivAt using 1
  ext
  simp [quadGrad]

private lemma quadGrad_mem (r : ℝ) : quadGrad r ∈ limitingSubdiff quad r := by
  apply frechetSubdiff_subset_limitingSubdiff
  apply mem_frechetSubdiff_of_subgradient
    (by exact EReal.coe_ne_bot _) (by exact EReal.coe_ne_top _)
  intro t
  simp only [quad, EReal.toReal_coe, quadGrad, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, EReal.coe_le_coe_iff]
  nlinarith [sq_nonneg (t - r)]

private lemma quad_power_kl :
    SatisfiesSubdiffKLOn quad univ 0 1 (lojasiewiczProfile 1 (1 / 2)) := by
  refine ⟨isDesingularizingOn_lojasiewiczProfile one_pos one_pos (by norm_num),
    fun r _ _ _ hr ξ hξ ↦ ?_⟩
  have hξcl := limitingSubdiff_coe_subset_clarkeSubdiff (fun t : ℝ ↦ t ^ 2) r hξ
  rw [(square_strict_derivative r).clarkeSubdiff_eq_singleton, mem_singleton_iff] at hξcl
  subst ξ
  have hrpos : 0 < r ^ 2 := by
    simpa only [quad, EReal.toReal_coe] using hr.1
  have hrne : r ≠ 0 := by rintro rfl; norm_num at hrpos
  simp only [quad, EReal.toReal_coe, sub_zero]
  rw [deriv_lojasiewiczProfile (by norm_num) hrpos, one_mul,
    Real.rpow_neg (sq_nonneg r), ← Real.sqrt_eq_rpow, Real.sqrt_sq_eq_abs]
  simp only [quadGrad, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ContinuousLinearMap.norm_id, mul_one]
  have habs : |r| ≠ 0 := abs_ne_zero.mpr hrne
  field_simp
  norm_num

private lemma quad_kl : HasLocalSubdiffKLAt quad 0 := by
  refine ⟨by norm_num [quad], by norm_num [quad], univ, univ_mem,
    1, lojasiewiczProfile 1 (1 / 2), ?_⟩
  simpa only [quad, EReal.toReal_coe, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using quad_power_kl

private def iter (n : ℕ) : ℝ := (1 / 2) ^ n

private lemma iter_pos (n : ℕ) : 0 < iter n := by dsimp [iter]; positivity
private lemma iter_succ (n : ℕ) : iter (n + 1) = iter n / 2 := by
  simp [iter, pow_succ, div_eq_mul_inv]
private lemma iter_lim : Tendsto iter atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private lemma quad_decrease (n : ℕ) :
    (1 : ℝ) * dist (iter n) (iter (n + 1)) ^ 2 ≤
      (quad (iter n)).toReal - (quad (iter (n + 1))).toReal := by
  rw [iter_succ]
  simp only [quad, EReal.toReal_coe, one_mul, Real.dist_eq, sq_abs]
  nlinarith [sq_nonneg (iter n)]

private lemma quad_relative_error (n : ℕ) :
    ‖quadGrad (iter (n + 1))‖ ≤ 2 * dist (iter n) (iter (n + 1)) := by
  rw [iter_succ]
  simp only [quadGrad, norm_smul, Real.norm_eq_abs, ContinuousLinearMap.norm_id, mul_one,
    Real.dist_eq]
  rw [abs_of_pos (by linarith [iter_pos n] : 0 < 2 * (iter n / 2)),
    abs_of_pos (by linarith [iter_pos n] : 0 < iter n - iter n / 2)]
  linarith

private lemma iter_attracted :
    Tendsto (fun n ↦ Metric.infDist (iter n) ({0} : Set ℝ)) atTop (𝓝 0) := by
  simpa only [Metric.infDist_singleton, dist_zero_right, norm_zero] using iter_lim.norm

private lemma quad_energy_lim : Tendsto (fun n ↦ (quad (iter n)).toReal) atTop (𝓝 0) := by
  simpa only [quad, EReal.toReal_coe, zero_pow (by norm_num : (2 : ℕ) ≠ 0)] using iter_lim.pow 2

-- Every iterate has positive objective gap; the conclusion constructs the limit and criticality.
example :
    (∀ n, 0 < (quad (iter n)).toReal) ∧
    Summable (fun n ↦ dist (iter n) (iter (n + 1))) ∧
    ∃ z ∈ ({0} : Set ℝ), Tendsto iter atTop (𝓝 z) ∧
      (0 : StrongDual ℝ ℝ) ∈ limitingSubdiff quad z := by
  refine ⟨fun n ↦ by simpa only [quad, EReal.toReal_coe] using sq_pos_of_pos (iter_pos n), ?_⟩
  apply subdiffKL_critical_convergence_of_local_compact (φ := quad) (C := {0}) (c := 0)
    (a := 1) (b := 2) (ξ := fun n ↦ quadGrad (iter n))
    (isCompact_singleton) (singleton_nonempty 0)
  · intro z hz
    rw [mem_singleton_iff.mp hz]
    norm_num [quad]
  · intro z hz
    simpa only [mem_singleton_iff.mp hz] using quad_kl
  · exact one_pos
  · norm_num
  · exact fun n ↦ quadGrad_mem (iter n)
  · exact quad_decrease
  · exact quad_relative_error
  · exact iter_attracted
  · exact quad_energy_lim

-- The power property constructs the critical limit before supplying the geometric envelope.
example : ∃ q ∈ Ioo (0 : ℝ) 1, ∃ K > (0 : ℝ), ∃ N,
    ∀ n, dist (iter (N + n)) 0 ≤ K * q ^ n := by
  obtain ⟨_, z, hz, _, _, _, hgeom, _⟩ :=
    subdiffKL_critical_rate_trichotomy_of_local_compact (φ := quad) (C := {0}) (c := 0)
      (a := 1) (b := 2) (θ := 1 / 2) (ξ := fun n ↦ quadGrad (iter n))
      isCompact_singleton (singleton_nonempty 0)
      (fun z hz ↦ by rw [mem_singleton_iff.mp hz]; norm_num [quad]) (by norm_num)
      (fun _ _ ↦ ⟨univ, univ_mem, 1, 1, one_pos, quad_power_kl⟩)
      one_pos (by norm_num) (fun n ↦ quadGrad_mem (iter n))
      quad_decrease quad_relative_error iter_attracted quad_energy_lim
  simpa only [mem_singleton_iff.mp hz] using hgeom (by norm_num)

-- Compact containment constructs the common cluster level; none is supplied here.
example : Summable (fun n ↦ dist (iter n) (iter (n + 1))) ∧
    ∃ z ∈ trajectoryLimitSet atTop iter, Tendsto iter atTop (𝓝 z) ∧
      (0 : StrongDual ℝ ℝ) ∈ limitingSubdiff quad z := by
  obtain ⟨_, _, hsum, hlimit⟩ := subdiffKL_critical_convergence_of_compact_descent
    (φ := quad) (K := Icc (0 : ℝ) 1) (a := 1) (b := 2)
    (ξ := fun n ↦ quadGrad (iter n)) isCompact_Icc
    (Eventually.of_forall fun n ↦ ⟨(iter_pos n).le,
      pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)⟩)
    one_pos (by norm_num) (fun n ↦ quadGrad_mem (iter n))
    quad_decrease quad_relative_error
    (fun z σ _ hlim ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, by
      simpa only [quad, EReal.toReal_coe, Function.comp_apply] using hlim.pow 2⟩)
    (fun z hzero ↦ by
      have hh := limitingSubdiff_coe_subset_clarkeSubdiff (fun t : ℝ ↦ t ^ 2) z hzero
      rw [(square_strict_derivative z).clarkeSubdiff_eq_singleton, mem_singleton_iff] at hh
      have heq := congrArg (fun ξ : StrongDual ℝ ℝ ↦ ξ 1) hh
      simp only [zero_apply, quadGrad, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, mul_one] at heq
      have hz : z = 0 := by linarith only [heq]
      simpa only [hz] using quad_kl)
  exact ⟨hsum, hlimit⟩

-- The metric-attraction bridge works along a neighborhood filter, not just atTop on ℕ.
example : Tendsto (fun r : ℝ ↦ Metric.infDist r
    (trajectoryLimitSet (𝓝 (0 : ℝ)) (fun r : ℝ ↦ r))) (𝓝 0) (𝓝 0) := by
  exact trajectoryLimitSet_inf_dist_tendsto (isCompact_closedBall (0 : ℝ) 1)
    (Metric.closedBall_mem_nhds (0 : ℝ) one_pos)

end OptimizationDynamicsTest.SubdiffKL
