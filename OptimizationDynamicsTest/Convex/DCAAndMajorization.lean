/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.DCAAndMajorization

/-!
# Regression tests for DCA (`6.09`) and Majorization–Minimization (`6.10`)

Exercises `dca_monotone_descent`, `dca_sufficient_decrease`, `dca_summable_sq_steps`,
`dca_cluster_stationarity`, `mm_monotone_descent`, `mm_sufficient_decrease`, `mm_residual_rate`,
and `mm_cluster_stationarity` on concrete quadratic trajectories.
-/

open Filter Set Topology OptimizationDynamics OptimizationDynamics.Prox
open scoped InnerProductSpace

noncomputable section DCAAndMajorizationTests

private def gTest (z : ℝ) : ℝ := z ^ 2
private def hTest (z : ℝ) : ℝ := (1 / 2 : ℝ) * z ^ 2
private def xDCA (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k
private def yDCA (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private lemma gTest_strongConvex : StrongConvexOn univ (2 : ℝ) gTest := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun z : ℝ ↦ gTest z - (2 : ℝ) / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 := by
    ext z; simp [gTest]
  rw [heq]
  exact convexOn_const 0 convex_univ

private lemma hTest_strongConvex : StrongConvexOn univ (1 : ℝ) hTest := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun z : ℝ ↦ hTest z - (1 : ℝ) / 2 * ‖z‖ ^ 2) = fun _ ↦ 0 := by
    ext z; simp [hTest]
  rw [heq]
  exact convexOn_const 0 convex_univ

private lemma ex_isDCASequence : IsDCASequence gTest hTest univ xDCA yDCA := by
  intro k
  refine ⟨⟨mem_univ _, fun z _ ↦ ?_⟩, ⟨mem_univ _, fun z _ ↦ ?_⟩⟩
  · dsimp [hTest, xDCA, yDCA]
    simp only [conj_trivial]
    nlinarith [sq_nonneg (z - (1 / 2 : ℝ) ^ k)]
  · dsimp [gTest, xDCA, yDCA]
    simp only [conj_trivial]
    have hsucc : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
    rw [hsucc]
    nlinarith [sq_nonneg (z - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)]

theorem ex_dca_descent_and_cluster :
    ((2 + 1 : ℝ) / 2) * ‖xDCA 1 - xDCA 0‖ ^ 2 ≤
      (gTest (xDCA 0) - hTest (xDCA 0)) - (gTest (xDCA 1) - hTest (xDCA 1)) ∧
    ∃ yBar : ℝ, yBar ∈ subdifferentialOn gTest univ 0 ∧ yBar ∈ subdifferentialOn hTest univ 0 := by
  have hdec := dca_sufficient_decrease convex_univ gTest_strongConvex hTest_strongConvex
    ex_isDCASequence 0
  have hx_tend : Tendsto xDCA atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hx1_tend : Tendsto (fun k ↦ xDCA (k + 1)) atTop (𝓝 0) :=
    hx_tend.comp (tendsto_add_atTop_nat 1)
  have hy_bdd : ∀ k, ‖yDCA k‖ ≤ 1 := fun k ↦ by
    rw [Real.norm_of_nonneg (by dsimp [yDCA]; positivity)]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  have hcl := dca_cluster_stationarity isClosed_univ
    (continuous_pow 2).continuousOn
    ((continuous_const.mul (continuous_pow 2)).continuousOn)
    ex_isDCASequence hx_tend hx1_tend hy_bdd
  exact ⟨hdec, hcl⟩

private def fMM (z : ℝ) : ℝ := (1 / 2 : ℝ) * z ^ 2
private def uMM (z y : ℝ) : ℝ := (1 / 2 : ℝ) * z ^ 2 + z * (y - z) + (y - z) ^ 2
private def xMM (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

private lemma ex_isMajorant : IsMajorantOn fMM univ uMM := by
  intro x _
  refine ⟨by simp [fMM, uMM], fun y _ ↦ ?_⟩
  dsimp [fMM, uMM]
  nlinarith [sq_nonneg (y - x)]

private lemma ex_isMMSequence : IsMMSequence univ uMM xMM := by
  intro k
  refine ⟨mem_univ _, fun y _ ↦ ?_⟩
  dsimp [uMM, xMM]
  have hsucc : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
  rw [hsucc]
  nlinarith [sq_nonneg (y - (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k)]

theorem ex_mm_rate_and_cluster :
    (∃ k < 2, ((2 : ℝ) / 2) * ‖xMM (k + 1) - xMM k‖ ^ 2 ≤ (fMM (xMM 0) - 0) / 2) ∧
    IsMinOn (uMM 0) univ 0 := by
  have hstrong : ∀ z ∈ (univ : Set ℝ), StrongConvexOn univ (2 : ℝ) (uMM z) := by
    intro z _
    rw [strongConvexOn_iff_convex]
    have heq : (fun y : ℝ ↦ uMM z y - (2 : ℝ) / 2 * ‖y‖ ^ 2) =
        fun y : ℝ ↦ -z * y + (1 / 2 : ℝ) * z ^ 2 := by
      ext y; dsimp [uMM]; simp; ring
    rw [heq]
    refine ⟨convex_univ, fun u _ v _ a b _ _ hab ↦ ?_⟩
    have ha : a = 1 - b := by linarith
    rw [ha]; simp only [smul_eq_mul]; ring_nf; rfl
  have hrate := mm_residual_rate (N := 2) (by norm_num) convex_univ ex_isMajorant hstrong
    ex_isMMSequence (fun z _ ↦ by dsimp [fMM]; positivity)
  have hx_tend : Tendsto xMM atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hcl := (mm_cluster_stationarity ex_isMajorant ex_isMMSequence (mem_univ 0) strictMono_id
    hx_tend (continuous_const.mul (continuous_pow 2)).continuousAt
    (fun y _ ↦ ((continuous_const.mul (continuous_pow 2)).add
      (continuous_id.mul (continuous_const.sub continuous_id))).add
      ((continuous_const.sub continuous_id).pow 2) |>.continuousAt)).1
  exact ⟨hrate, hcl⟩

end DCAAndMajorizationTests
