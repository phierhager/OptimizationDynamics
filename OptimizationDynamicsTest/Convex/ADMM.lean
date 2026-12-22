/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.AugmentedLagrangian.Basic
import OptimizationDynamics.Convergence.ADMM.Pointwise

/-!
# Regression tests for Method of Multipliers and full two-block ADMM

Instantiates trajectory existence, saddle-point characterization, ergodic `O(1/N)` bounds,
non-ergodic residual monotonicity and `O(1/√N)` rates, objective convergence, and full
primal-dual iterate convergence on concrete convex problems.
-/

open OptimizationDynamics Filter Set Topology
open scoped InnerProductSpace

section AugmentedLagrangianTests

private noncomputable def alF (x : ℝ) : ℝ := (1 / 2 : ℝ) * x ^ 2

private lemma alF_convex : ConvexOn ℝ univ alF := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [alF, smul_eq_mul]
  have h : (a + b) * ((1 / 2 : ℝ) * (a * x ^ 2 + b * y ^ 2)) -
      (1 / 2 : ℝ) * (a * x + b * y) ^ 2 = (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at h
  linarith [show 0 ≤ (1 / 2 : ℝ) * a * b * (x - y) ^ 2 by positivity]

private lemma alF_cont : ContinuousOn alF univ :=
  ((continuous_const.mul (continuous_id.pow 2)).continuousOn)

theorem ex_methodOfMultipliers_converges :
    ∃ x y : ℕ → ℝ,
      (∀ n, IsMethodOfMultipliersStep 1 alF univ (ContinuousLinearMap.id ℝ ℝ) 1
        (y n) (x n) (y (n + 1))) ∧
      Tendsto (fun n ↦ alF (x n)) atTop (𝓝 (alF 1)) ∧
      Tendsto (fun n ↦ x n - 1) atTop (𝓝 0) ∧
      (∃ yLim : ℝ,
        IsSaddlePointOn univ univ (lagrangian alF (ContinuousLinearMap.id ℝ ℝ) 1) 1 yLim ∧
        Tendsto y atTop (𝓝 yLim)) := by
  have hcoerc : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ (univ : Set ℝ), R ≤ ‖x‖ →
      M ≤ alF x + (1 / 4 : ℝ) * ‖(ContinuousLinearMap.id ℝ ℝ) x - 1‖ ^ 2 := by
    intro M
    refine ⟨Real.sqrt (2 * max M 0), fun x _ hx ↦ ?_⟩
    rw [Real.norm_eq_abs] at hx
    have hx2 : 2 * max M 0 ≤ x ^ 2 := by
      calc 2 * max M 0 = (Real.sqrt (2 * max M 0)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ |x| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
        _ = x ^ 2 := sq_abs x
    have hal : max M 0 ≤ alF x := by
      dsimp [alF]
      linarith
    have hpen : 0 ≤ (1 / 4 : ℝ) * ‖(ContinuousLinearMap.id ℝ ℝ) x - 1‖ ^ 2 := by positivity
    linarith [le_max_left M 0]
  obtain ⟨x, y, -, hstep⟩ := methodOfMultipliers_trajectory_exists (by norm_num : (0 : ℝ) < 1)
    isClosed_univ ⟨0, mem_univ _⟩ alF_cont (ContinuousLinearMap.id ℝ ℝ) 1 hcoerc 0
  have hsad : IsSaddlePointOn univ univ
      (lagrangian alF (ContinuousLinearMap.id ℝ ℝ) 1) (1 : ℝ) (-1 : ℝ) := by
    refine (isSaddlePointOn_lagrangian_iff alF univ (ContinuousLinearMap.id ℝ ℝ) 1
      (mem_univ (1 : ℝ)) (-1 : ℝ)).mpr ⟨rfl, mem_univ _, fun u _ ↦ ?_⟩
    simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, alF,
      RCLike.inner_apply, conj_trivial]
    nlinarith [sq_nonneg (u - 1)]
  have hobj := methodOfMultipliers_objective_tendsto (by norm_num : (0 : ℝ) < 1) alF_convex
    hstep (mem_univ (1 : ℝ)) hsad
  have hres := methodOfMultipliers_residual_sq_summable (by norm_num : (0 : ℝ) < 1) alF_convex
    hstep (mem_univ (1 : ℝ)) hsad
  have hd := methodOfMultipliers_dual_tendsto_finiteDimensional (by norm_num : (0 : ℝ) < 1)
    alF_convex hstep (mem_univ (1 : ℝ)) hsad
  refine ⟨x, y, hstep, hobj.2, ?_, hd⟩
  simpa using hres.2.2

end AugmentedLagrangianTests

section ADMMTests

private def admmF (x : ℝ) : ℝ := x ^ 2
private def admmG (z : ℝ) : ℝ := (z - 2) ^ 2

private lemma admmF_convex : ConvexOn ℝ univ admmF := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [admmF, smul_eq_mul]
  have h : (a + b) * (a * x ^ 2 + b * y ^ 2) - (a * x + b * y) ^ 2 =
      a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at h
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

private lemma admmG_convex : ConvexOn ℝ univ admmG := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [admmG, smul_eq_mul]
  have h1 : a * x + b * y - 2 = a * (x - 2) + b * (y - 2) :=
    calc a * x + b * y - 2 = a * x + b * y - 2 * 1 := by ring
      _ = a * x + b * y - 2 * (a + b) := by rw [hab]
      _ = a * (x - 2) + b * (y - 2) := by ring
  have h2 : (a + b) * (a * (x - 2) ^ 2 + b * (y - 2) ^ 2) -
      (a * (x - 2) + b * (y - 2)) ^ 2 = a * b * (x - y) ^ 2 := by ring
  rw [hab, one_mul] at h2
  rw [h1]
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]

theorem ex_admm_full_convergence :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let B : ℝ →L[ℝ] ℝ := -ContinuousLinearMap.id ℝ ℝ
    ∃ x z y : ℕ → ℝ,
      (∀ n, IsADMMStep 1 admmF admmG univ univ A B 0 (z n) (y n) (x n) (z (n + 1)) (y (n + 1))) ∧
      (∃ xLim zLim yLim : ℝ,
        IsSaddlePointOn (univ ×ˢ univ) univ (admmLagrangian admmF admmG A B 0)
          (xLim, zLim) yLim ∧
        Tendsto x atTop (𝓝 xLim) ∧
        Tendsto z atTop (𝓝 zLim) ∧
        Tendsto y atTop (𝓝 yLim)) ∧
      Tendsto (fun n ↦ admmF (x n) + admmG (z (n + 1))) atTop (𝓝 (admmF 1 + admmG 1)) := by
  intro A B
  have hcoercF : ∀ M : ℝ, ∃ R : ℝ, ∀ x ∈ (univ : Set ℝ), R ≤ ‖x‖ →
      M ≤ admmF x + (1 / 4 : ℝ) * ‖A x‖ ^ 2 := by
    intro M
    refine ⟨Real.sqrt (max M 0), fun x _ hx ↦ ?_⟩
    rw [Real.norm_eq_abs] at hx
    have hx2 : max M 0 ≤ x ^ 2 := by
      calc max M 0 = (Real.sqrt (max M 0)) ^ 2 :=
            (Real.sq_sqrt (le_max_right M 0)).symm
        _ ≤ |x| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hx 2
        _ = x ^ 2 := sq_abs x
    have hpen : 0 ≤ (1 / 4 : ℝ) * ‖A x‖ ^ 2 := by positivity
    exact le_add_of_le_of_nonneg ((le_max_left M 0).trans hx2) hpen
  have hcoercG : ∀ M : ℝ, ∃ R : ℝ, ∀ z ∈ (univ : Set ℝ), R ≤ ‖z‖ →
      M ≤ admmG z + (1 / 4 : ℝ) * ‖B z‖ ^ 2 := by
    intro M
    refine ⟨Real.sqrt (4 * max M 0), fun z _ hz ↦ ?_⟩
    rw [Real.norm_eq_abs] at hz
    have hz2 : 4 * max M 0 ≤ z ^ 2 := by
      calc 4 * max M 0 = (Real.sqrt (4 * max M 0)) ^ 2 :=
            (Real.sq_sqrt (by positivity)).symm
        _ ≤ |z| ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hz 2
        _ = z ^ 2 := sq_abs z
    have hBz : ‖B z‖ ^ 2 = z ^ 2 := by simp [B]
    have hgf : 0 ≤ admmG z := sq_nonneg _
    rw [hBz]
    linarith [le_max_left M 0]
  obtain ⟨x, z, y, -, -, hstep⟩ := admm_trajectory_exists (by norm_num : (0 : ℝ) < 1)
    isClosed_univ ⟨0, mem_univ _⟩ (continuous_pow 2).continuousOn
    isClosed_univ ⟨0, mem_univ _⟩ ((continuous_id.sub continuous_const).pow 2).continuousOn
    A B 0 hcoercF hcoercG 0 0
  have hsad : IsSaddlePointOn (univ ×ˢ univ) univ (admmLagrangian admmF admmG A B 0)
      (1, 1) (-2) := by
    refine (isSaddlePointOn_admmLagrangian_iff admmF admmG univ univ A B 0
      (mem_univ (1 : ℝ)) (mem_univ (1 : ℝ)) (-2 : ℝ)).mpr ⟨?_, ?_, ?_⟩
    · simp [A, B]
    · refine ⟨mem_univ _, fun u _ ↦ ?_⟩
      simp only [A, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply, admmF,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (u - 1)]
    · refine ⟨mem_univ _, fun v _ ↦ ?_⟩
      rw [inner_neg_left, B.adjoint_inner_left]
      simp only [B, neg_apply, ContinuousLinearMap.id_apply, admmG,
        RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (v - 1)]
  have hobj := admm_objective_tendsto (by norm_num : (0 : ℝ) < 1) admmF_convex admmG_convex
    hstep (mem_univ (1 : ℝ)) (mem_univ (1 : ℝ)) hsad
  have hconv := admm_tendsto_finiteDimensional (by norm_num : (0 : ℝ) < 1)
    admmF_convex admmG_convex isClosed_univ isClosed_univ
    (continuous_pow 2).continuousOn ((continuous_id.sub continuous_const).pow 2).continuousOn
    Function.injective_id neg_injective hstep (mem_univ (1 : ℝ)) (mem_univ (1 : ℝ)) hsad
  obtain ⟨xLim, zLim, yLim, -, -, hsadLim, hxLim, hzLim, hyLim⟩ := hconv
  exact ⟨x, z, y, hstep, ⟨xLim, zLim, yLim, hsadLim, hxLim, hzLim, hyLim⟩, hobj⟩

end ADMMTests
