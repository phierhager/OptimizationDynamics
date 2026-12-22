/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.BlockCoordinate.CyclicKL
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Constructed polynomial rates for exact minimization of a coupled quartic -/

noncomputable section

open Filter Set Topology OptimizationDynamics
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.CyclicKLQuartic

private abbrev V := Fin 2 → ℝ
private def W (p : V) : ℝ := (p 0 - p 1) ^ 2 + p 1 ^ 4
private def P (i : Fin 2) : V →L[ℝ] ℝ := ContinuousLinearMap.proj i
private def D (p : V) : V →L[ℝ] ℝ :=
  (2 * (p 0 - p 1)) • P 0 + (-2 * (p 0 - p 1) + 4 * p 1 ^ 3) • P 1

private lemma W_derivative (p : V) : HasFDerivAt W (D p) p := by
  have hx := (P 0).hasFDerivAt (x := p)
  have hy := (P 1).hasFDerivAt (x := p)
  convert! ((hx.sub hy).pow 2).add (hy.pow 4) using 1
  ext v
  simp [D, P]
  ring

private lemma W_diff : Differentiable ℝ W := fun p ↦ (W_derivative p).differentiableAt

private lemma W_smooth (p : V) : ContDiffAt ℝ 1 W p := by unfold W; fun_prop

private lemma W_strong (p : V) (i : Fin 2) :
    StrongConvexOn univ 2 (fun u ↦ W (Function.update p i u)) := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  obtain rfl := eq_sub_of_add_eq hab
  fin_cases i
  · apply le_of_eq
    dsimp [W, Function.update]
    simp only [sq_abs]
    ring
  · have hfour := (Even.convexOn_pow (𝕜 := ℝ) (show Even 4 by decide)).2
      (mem_univ u) (mem_univ v) ha hb (by ring : (1 - b) + b = 1)
    dsimp [W, Function.update]
    simp only [sq_abs]
    simp only [smul_eq_mul] at hfour
    nlinarith only [hfour]

private lemma critical_zero {p : V} (hp : fderiv ℝ W p = 0) : p = 0 := by
  rw [(W_derivative p).fderiv] at hp
  have hx := congrArg (fun ξ : V →L[ℝ] ℝ ↦ ξ (Pi.single 0 1)) hp
  have hy := congrArg (fun ξ : V →L[ℝ] ℝ ↦ ξ (Pi.single 1 1)) hp
  simp [D, P] at hx hy
  have hcube : p 1 ^ 3 = 0 := by linarith
  have h₁ : p 1 = 0 := (pow_eq_zero_iff (by norm_num : (3 : ℕ) ≠ 0)).mp hcube
  ext i
  fin_cases i
  · change p 0 = 0; linarith
  · exact h₁

private lemma compact_initial : IsCompact {p : V | W p ≤ W ![1, 1]} := by
  apply (isCompact_closedBall (0 : V) 2).of_isClosed_subset
    (isClosed_le W_diff.continuous continuous_const)
  intro p hp
  change W p ≤ W ![1, 1] at hp
  norm_num [W] at hp
  have hy : |p 1| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    nlinarith only [hp, sq_nonneg (p 0 - p 1), sq_nonneg (p 1 ^ 2 - 1)])
  have hd : |p 0 - p 1| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    nlinarith only [hp, sq_nonneg (p 1 ^ 2)])
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  fin_cases i
  · change |p 0| ≤ 2
    calc |p 0| = |p 0 - p 1 + p 1| := by congr 1; ring
      _ ≤ |p 0 - p 1| + |p 1| := abs_add_le _ _
      _ ≤ 2 := by linarith
  · change |p 1| ≤ 2; linarith

-- Smoothness supplies only the bound on the actual compact initial sublevel.
private lemma W_local_lipschitz : ∃ L : ℝ, 0 ≤ L ∧
    ∀ p ∈ {z | W z ≤ W ![1, 1]}, ∀ q ∈ {z | W z ≤ W ![1, 1]},
      ‖fderiv ℝ W p - fderiv ℝ W q‖ ≤ L * ‖p - q‖ := by
  have hs : ContDiff ℝ 1 D := by unfold D; fun_prop
  obtain ⟨L, hL⟩ := hs.locallyLipschitz.locallyLipschitzOn.exists_lipschitzOnWith_of_compact
    compact_initial
  refine ⟨L, L.coe_nonneg, fun p hp q hq ↦ ?_⟩
  rw [(W_derivative p).fderiv, (W_derivative q).fderiv]
  simpa only [dist_eq_norm] using hL.dist_le_mul p hp q hq

private lemma W_gradient_bound (p : V) (hp : W p < 1) :
    W p ^ (3 / 4 : ℝ) ≤ ‖D p‖ := by
  have hx := (D p).le_opNorm (Pi.single 0 1)
  have hy := (D p).le_opNorm (fun _ ↦ 1)
  have hv₀ : (D p) (Pi.single 0 1) = 2 * (p 0 - p 1) := by simp [D, P]
  have hv₁ : (D p) (fun _ ↦ 1) = 4 * p 1 ^ 3 := by simp [D, P]
  rw [hv₀, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one, abs_mul] at hx
  rw [hv₁, Real.norm_eq_abs, pi_norm_const, norm_one, mul_one, abs_mul, abs_pow] at hy
  norm_num at hx hy
  have hd : |p 0 - p 1| ≤ 1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by
    rw [sq_abs]
    dsimp only [W] at hp
    nlinarith only [hp, sq_nonneg (p 1 ^ 2)])
  have hsq : ((p 0 - p 1) ^ 2 : ℝ) ^ (3 / 4 : ℝ) =
      |p 0 - p 1| ^ (3 / 2 : ℝ) := by
    rw [← sq_abs, ← Real.rpow_natCast_mul (abs_nonneg _) 2 (3 / 4)]
    norm_num
  have hfour : (p 1 ^ 4 : ℝ) ^ (3 / 4 : ℝ) = |p 1| ^ 3 := by
    have heq : |p 1| ^ 4 = p 1 ^ 4 := by
      calc |p 1| ^ 4 = (|p 1| ^ 2) ^ 2 := by ring
        _ = (p 1 ^ 2) ^ 2 := by rw [sq_abs]
        _ = p 1 ^ 4 := by ring
    rw [← heq, ← Real.rpow_natCast_mul (abs_nonneg _) 4 (3 / 4)]
    norm_num
  have hr : |p 0 - p 1| ^ (3 / 2 : ℝ) ≤ |p 0 - p 1| :=
    Real.rpow_le_self_of_le_one (abs_nonneg _) hd (by norm_num)
  calc
    _ ≤ ((p 0 - p 1) ^ 2 : ℝ) ^ (3 / 4 : ℝ) + (p 1 ^ 4 : ℝ) ^ (3 / 4 : ℝ) :=
      Real.rpow_add_le_add_rpow (sq_nonneg _) (by positivity) (by norm_num) (by norm_num)
    _ = |p 0 - p 1| ^ (3 / 2 : ℝ) + |p 1| ^ 3 := by rw [hsq, hfour]
    _ ≤ |p 0 - p 1| + |p 1| ^ 3 := add_le_add hr le_rfl
    _ ≤ ‖D p‖ := by linarith only [hx, hy, norm_nonneg (D p)]

private lemma W_power : SatisfiesSubdiffKLOn (fun p ↦ (W p : EReal)) univ 0 1
    (lojasiewiczProfile 1 (3 / 4)) := by
  refine ⟨isDesingularizingOn_lojasiewiczProfile one_pos one_pos (by norm_num),
    fun p _ _ _ hp ξ hξ ↦ ?_⟩
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (W_smooth p), mem_singleton_iff,
    (W_derivative p).fderiv] at hξ
  subst ξ
  have hpos : 0 < W p := by simpa only [EReal.toReal_coe] using hp.1
  have hlt : W p < 1 := by simpa only [EReal.toReal_coe, zero_add] using hp.2
  simp only [EReal.toReal_coe, sub_zero]
  rw [deriv_lojasiewiczProfile (by norm_num) hpos, one_mul, Real.rpow_neg hpos.le,
    inv_mul_eq_div]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos _)).mpr
    (by simpa only [one_mul] using W_gradient_bound p hlt)

private lemma W_power_at_critical (z : V)
    (hz : (0 : V →L[ℝ] ℝ) ∈ limitingSubdiff (fun p ↦ (W p : EReal)) z) :
    ∃ U ∈ 𝓝 z, ∃ η A, 0 < A ∧ SatisfiesSubdiffKLOn
      (fun p ↦ (W p : EReal)) U (W z) η (lojasiewiczProfile A (3 / 4)) := by
  rw [limitingSubdiff_coe_eq_singleton_of_contDiffAt (W_smooth z), mem_singleton_iff] at hz
  have hz0 := critical_zero hz.symm
  subst z
  exact ⟨univ, univ_mem, 1, 1, one_pos, by simpa [W] using W_power⟩

private lemma first_min_eq {p : V} {u : ℝ}
    (hu : IsMinOn (fun y ↦ (W (Function.update p 0 y) : EReal)) univ u) : u = p 1 := by
  have hh := hu (mem_univ (p 1))
  change (W (Function.update p 0 u) : EReal) ≤ W (Function.update p 0 (p 1)) at hh
  rw [EReal.coe_le_coe_iff] at hh
  have hsq : (u - p 1) ^ 2 ≤ 0 := by simpa [W, Function.update] using hh
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))

private lemma second_min_eq {p : V} {u : ℝ}
    (hu : IsMinOn (fun y ↦ (W (Function.update p 1 y) : EReal)) univ u) :
    u + 2 * u ^ 3 = p 0 := by
  have hmin : IsLocalMin (fun y ↦ (p 0 - y) ^ 2 + y ^ 4) u := by
    apply Eventually.of_forall
    intro v
    have hh := hu (mem_univ v)
    change (W (Function.update p 1 u) : EReal) ≤ W (Function.update p 1 v) at hh
    simpa [W, Function.update] using EReal.coe_le_coe_iff.mp hh
  have hd : HasDerivAt (fun y ↦ (p 0 - y) ^ 2 + y ^ 4)
      (-2 * (p 0 - u) + 4 * u ^ 3) u := by
    convert! (((hasDerivAt_const u (p 0)).sub (hasDerivAt_id u)).pow 2).add
      ((hasDerivAt_id u).pow 4) using 1
    dsimp
    ring
  have hzero := hmin.hasDerivAt_eq_zero hd
  linarith

-- No iterate or critical limit is supplied. The actual path stays positive forever.
example : ∃ x : ℕ → V, x 0 = ![1, 1] ∧
    IsCyclicBlockCoordinateSequence (fun _ ↦ univ) (fun p ↦ (W p : EReal)) x ∧
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧ Tendsto x atTop (𝓝 0) ∧
    (∀ n, 0 < x n 1) ∧
    (∃ K > (0 : ℝ), ∃ N, ∀ n, W (x (N + n)) ≤ K * ((n : ℝ) + 1) ^ (-2 : ℝ)) ∧
    (∃ K > (0 : ℝ), ∃ N, ∀ n, dist (x (N + n)) 0 ≤
      K * ((n : ℝ) + 1) ^ (-(1 / 2) : ℝ)) := by
  obtain ⟨L, hL, hLip⟩ := W_local_lipschitz
  obtain ⟨x, hx, hseq, hsum, z, _, hlim, hcrit, _, _, hpoly⟩ :=
    cyclicBlockCoordinate_trajectory_rate_trichotomy W_diff ![1, 1] compact_initial
      (μ := 2) (by norm_num) W_strong hL hLip (by norm_num) W_power_at_critical
  have hz := critical_zero hcrit
  subst z
  obtain ⟨hobj, hdist⟩ := hpoly (by norm_num)
  refine ⟨x, hx, hseq, hsum, hlim, ?_, by norm_num [W] at hobj ⊢; exact hobj,
    by norm_num at hdist ⊢; exact hdist⟩
  intro n
  induction n with
  | zero => simp [hx]
  | succ n ih =>
    have h₀ := first_min_eq (hseq.isMinOn_step n 0)
    have h₁ := second_min_eq (hseq.isMinOn_step n 1)
    norm_num [cyclicBlockPrefix] at h₀ h₁
    change 0 < x (n + 1) 1
    by_contra hn
    have hy := le_of_not_gt hn
    have hc := mul_nonpos_of_nonpos_of_nonneg hy (sq_nonneg (x (n + 1) 1))
    nlinarith only [h₀, h₁, ih, hy, hc]

end OptimizationDynamicsTest.CyclicKLQuartic
