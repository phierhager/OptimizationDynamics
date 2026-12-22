/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Dynamics.ADMM
import Mathlib.Analysis.InnerProductSpace.ProdL2
import OptimizationDynamics.Convergence.ADMM.Ergodic
import OptimizationDynamics.Dynamics.FixedPoint.Fejer

/-!
# Pointwise, residual, objective, and iterate convergence of full two-block ADMM

This module establishes pointwise and non-ergodic convergence guarantees for full two-block ADMM
(`IsADMMStep ρ f g s t A B c`):

* `admm_lyapunov_succ_drop`: strict-residual Lyapunov decrease for `n ≥ 1`, yielding summability
  of both primal and dual squared residuals and vanishing residuals (`admm_residuals_summable`).
* `admm_residual_monotone` and `admm_lastIterate_residual_rate`: He–Yuan monotonicity and
  `O(1/√N)` non-ergodic convergence rate for
  `‖A (x N) + B (z (N + 1)) - c‖² + ‖B (z (N + 1)) - B (z N)‖²`.
* `admm_objective_tendsto`: convergence of objective values
  `f (x n) + g (z (n + 1)) → f xStar + g zStar`.
* `admm_tendsto_finiteDimensional`: full primal-dual iterate convergence
  `(x n, z n, y n) → (xLim, zLim, yLim)` to a saddle point in finite dimensions when `A` and `B`
  are injective and `f, g` are continuous on closed convex sets `s, t`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section ADMMPointwise

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Lyapunov decrease with both primal and dual residual drops for `n ≥ 1`.** -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem admm_lyapunov_succ_drop
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar)
    (n : ℕ) :
    admmLyapunov ρ B zStar yStar (z (n + 2)) (y (n + 2)) +
        (ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
        (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2 ≤
      admmLyapunov ρ B zStar yStar (z (n + 1)) (y (n + 1)) := by
  obtain ⟨_, hsubg1, _⟩ :=
    (isADMMStep_iff_subdifferential hρ hf hg A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1))).mp
      (hstep n)
  obtain ⟨_, hsubg2, hy2⟩ :=
    (isADMMStep_iff_subdifferential hρ hf hg A B c (z (n + 1)) (y (n + 1))
      (x (n + 1)) (z (n + 2)) (y (n + 2))).mp (hstep (n + 1))
  have hmono := isMonotone_subdifferentialOn g t hsubg1 hsubg2
  have hadj : ⟪-(B.adjoint (y (n + 1))) - -(B.adjoint (y (n + 2))), z (n + 1) - z (n + 2)⟫_ℝ =
      ⟪y (n + 2) - y (n + 1), B (z (n + 1)) - B (z (n + 2))⟫_ℝ := by
    rw [show -(B.adjoint (y (n + 1))) - -(B.adjoint (y (n + 2))) =
        B.adjoint (y (n + 2) - y (n + 1)) from by rw [map_sub]; abel,
      B.adjoint_inner_left, map_sub]
  rw [hadj] at hmono
  have hy_diff : y (n + 2) - y (n + 1) = ρ • (A (x (n + 1)) + B (z (n + 2)) - c) := by
    rw [hy2]; abel
  rw [hy_diff, inner_smul_left, RCLike.conj_to_real] at hmono
  have hcross : 0 ≤ ⟪A (x (n + 1)) + B (z (n + 2)) - c, B (z (n + 1)) - B (z (n + 2))⟫_ℝ :=
    nonneg_of_mul_nonneg_right hmono hρ
  have hsum : A (x (n + 1)) + B (z (n + 1)) - c =
      (A (x (n + 1)) + B (z (n + 2)) - c) + (B (z (n + 1)) - B (z (n + 2))) := by
    abel
  have hsq : ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 + ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2 ≤
      ‖A (x (n + 1)) + B (z (n + 1)) - c‖ ^ 2 := by
    rw [hsum, norm_add_sq_real, norm_sub_rev (B (z (n + 2))) (B (z (n + 1)))]
    linarith
  have hdrop := admm_lyapunov_drop_of_saddle hρ hf hg hstep hxStar hzStar hsad (n + 1)
  have hmul : (ρ / 2) * (‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
      ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) ≤
      (ρ / 2) * ‖A (x (n + 1)) + B (z (n + 1)) - c‖ ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- **Summability and vanishing of primal and dual ADMM residuals.** -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem admm_residuals_summable
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    (∀ N : ℕ, ∑ n ∈ range N, ((ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
          (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) ≤
        admmLyapunov ρ B zStar yStar (z 0) (y 0)) ∧
      Summable (fun n ↦ ‖A (x n) + B (z (n + 1)) - c‖ ^ 2) ∧
      Summable (fun n ↦ ‖B (z (n + 1)) - B (z n)‖ ^ 2) ∧
      Tendsto (fun n ↦ A (x n) + B (z (n + 1)) - c) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ B (z (n + 1)) - B (z n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ y (n + 1) - y n) atTop (𝓝 0) := by
  have hdrop0 : admmLyapunov ρ B zStar yStar (z 1) (y 1) ≤
      admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
    have h := admm_lyapunov_drop_of_saddle hρ hf hg hstep hxStar hzStar hsad 0
    linarith [show (0 : ℝ) ≤ (ρ / 2) * ‖A (x 0) + B (z 0) - c‖ ^ 2 from by positivity]
  have hsucc (n : ℕ) := admm_lyapunov_succ_drop hρ hf hg hstep hxStar hzStar hsad n
  have hsum_le (N : ℕ) : ∑ n ∈ range N, ((ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
        (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) ≤
      admmLyapunov ρ B zStar yStar (z 1) (y 1) -
        admmLyapunov ρ B zStar yStar (z (N + 1)) (y (N + 1)) := by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      linarith [hsucc k]
  have hbd (N : ℕ) : ∑ n ∈ range N, ((ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
        (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) ≤
      admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
    linarith [hsum_le N, hdrop0, admmLyapunov_nonneg hρ B zStar yStar (z (N + 1)) (y (N + 1))]
  have hsumm_both : Summable (fun n ↦ (ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
      (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hbd
  have hsumm_p_shift : Summable (fun n ↦ (ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ le_add_of_nonneg_right (by positivity)) hsumm_both
  have hsumm_d_shift : Summable (fun n ↦ (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun n ↦ le_add_of_nonneg_left (by positivity)) hsumm_both
  have hρ2 : ρ / 2 ≠ 0 := by positivity
  have hsumm_p : Summable (fun n ↦ ‖A (x n) + B (z (n + 1)) - c‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    have hEq : (fun n ↦ ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2) =
        fun n ↦ (ρ / 2)⁻¹ * ((ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2) :=
      funext fun n ↦ by field_simp [hρ2]
    rw [hEq]
    exact hsumm_p_shift.mul_left (ρ / 2)⁻¹
  have hsumm_d : Summable (fun n ↦ ‖B (z (n + 1)) - B (z n)‖ ^ 2) := by
    rw [← summable_nat_add_iff 1]
    have hEq : (fun n ↦ ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) =
        fun n ↦ (ρ / 2)⁻¹ * ((ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) :=
      funext fun n ↦ by field_simp [hρ2]
    rw [hEq]
    exact hsumm_d_shift.mul_left (ρ / 2)⁻¹
  have hp_tend : Tendsto (fun n ↦ A (x n) + B (z (n + 1)) - c) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsumm_p.tendsto_atTop_zero.sqrt
  have hd_tend : Tendsto (fun n ↦ B (z (n + 1)) - B (z n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsumm_d.tendsto_atTop_zero.sqrt
  have hy_tend : Tendsto (fun n ↦ y (n + 1) - y n) atTop (𝓝 0) := by
    have hEq (n : ℕ) : y (n + 1) - y n = ρ • (A (x n) + B (z (n + 1)) - c) := by
      rw [(hstep n).2.2.2.2]; abel
    simp_rw [hEq]
    simpa using (tendsto_const_nhds (x := ρ)).smul hp_tend
  exact ⟨hbd, hsumm_p, hsumm_d, hp_tend, hd_tend, hy_tend⟩

/-- **He–Yuan monotonicity of the combined squared primal and dual ADMM residuals.**
For every `n : ℕ`,
`‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 + ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2 ≤
‖A (x n) + B (z (n + 1)) - c‖ ^ 2 + ‖B (z (n + 1)) - B (z n)‖ ^ 2`.

This statement differs from [he2012] Lemma 3.1 by stating the non-increasing residual energy
explicitly in terms of the Hilbert-space primal and dual ADMM residuals. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite he2012 "Lemma 3.1, monotone decrease of ADMM residual norm" (relation := adapted)]
theorem admm_residual_monotone
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    (n : ℕ) :
    ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 + ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2 ≤
      ‖A (x n) + B (z (n + 1)) - c‖ ^ 2 + ‖B (z (n + 1)) - B (z n)‖ ^ 2 := by
  obtain ⟨hsubf0, hsubg0, hy0⟩ :=
    (isADMMStep_iff_subdifferential hρ hf hg A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1))).mp
      (hstep n)
  obtain ⟨hsubf1, hsubg1, hy1⟩ :=
    (isADMMStep_iff_subdifferential hρ hf hg A B c (z (n + 1)) (y (n + 1))
      (x (n + 1)) (z (n + 2)) (y (n + 2))).mp (hstep (n + 1))
  let r₀ : Y := A (x n) + B (z (n + 1)) - c
  let r₁ : Y := A (x (n + 1)) + B (z (n + 2)) - c
  let e₀ : Y := B (z (n + 1)) - B (z n)
  let e₁ : Y := B (z (n + 2)) - B (z (n + 1))
  let d₀ : Y := y (n + 1) - y n
  let d₁ : Y := y (n + 2) - y (n + 1)
  have hd₀ : d₀ = ρ • r₀ := by dsimp [d₀, r₀]; rw [hy0]; abel
  have hd₁ : d₁ = ρ • r₁ := by dsimp [d₁, r₁]; rw [hy1]; abel
  have hmf := isMonotone_subdifferentialOn f s hsubf0 hsubf1
  have hmg := isMonotone_subdifferentialOn g t hsubg0 hsubg1
  have hadjf : ⟪-(A.adjoint (y n + ρ • (A (x n) + B (z n) - c))) -
        -(A.adjoint (y (n + 1) + ρ • (A (x (n + 1)) + B (z (n + 1)) - c))),
        x n - x (n + 1)⟫_ℝ =
      -⟪d₁ - ρ • (e₁ - e₀), A (x (n + 1)) - A (x n)⟫_ℝ := by
    have hyT_diff : (y (n + 1) + ρ • (A (x (n + 1)) + B (z (n + 1)) - c)) -
        (y n + ρ • (A (x n) + B (z n) - c)) = d₁ - ρ • (e₁ - e₀) := by
      dsimp [d₁, e₁, e₀]
      rw [hy1, hy0]
      module
    rw [show -(A.adjoint (y n + ρ • (A (x n) + B (z n) - c))) -
        -(A.adjoint (y (n + 1) + ρ • (A (x (n + 1)) + B (z (n + 1)) - c))) =
        A.adjoint ((y (n + 1) + ρ • (A (x (n + 1)) + B (z (n + 1)) - c)) -
          (y n + ρ • (A (x n) + B (z n) - c))) from by rw [map_sub]; abel,
      A.adjoint_inner_left, hyT_diff, map_sub,
      show A (x n) - A (x (n + 1)) = -(A (x (n + 1)) - A (x n)) from by abel,
      inner_neg_right]
  have hadjg : ⟪-(B.adjoint (y (n + 1))) - -(B.adjoint (y (n + 2))),
        z (n + 1) - z (n + 2)⟫_ℝ = -⟪d₁, e₁⟫_ℝ := by
    rw [show -(B.adjoint (y (n + 1))) - -(B.adjoint (y (n + 2))) =
        B.adjoint d₁ from by dsimp [d₁]; rw [map_sub]; abel,
      B.adjoint_inner_left, map_sub,
      show B (z (n + 1)) - B (z (n + 2)) = -e₁ from by dsimp [e₁]; abel,
      inner_neg_right]
  rw [hadjf] at hmf
  rw [hadjg] at hmg
  have hAx_diff : A (x (n + 1)) - A (x n) = (r₁ - r₀) - e₁ := by
    dsimp [r₁, r₀, e₁]
    abel
  have hsum_mono : 0 ≤ -⟪d₁, r₁ - r₀⟫_ℝ + ρ * ⟪e₁ - e₀, r₁ - r₀⟫_ℝ - ρ * ⟪e₁ - e₀, e₁⟫_ℝ := by
    have hsplit : -⟪d₁ - ρ • (e₁ - e₀), A (x (n + 1)) - A (x n)⟫_ℝ + -⟪d₁, e₁⟫_ℝ =
        -⟪d₁, r₁ - r₀⟫_ℝ + ρ * ⟪e₁ - e₀, r₁ - r₀⟫_ℝ - ρ * ⟪e₁ - e₀, e₁⟫_ℝ := by
      rw [hAx_diff, inner_sub_left, inner_smul_left, RCLike.conj_to_real]
      calc -(⟪d₁, r₁ - r₀ - e₁⟫_ℝ - ρ * ⟪e₁ - e₀, r₁ - r₀ - e₁⟫_ℝ) + -⟪d₁, e₁⟫_ℝ
          = -(⟪d₁, r₁ - r₀⟫_ℝ - ⟪d₁, e₁⟫_ℝ -
              ρ * (⟪e₁ - e₀, r₁ - r₀⟫_ℝ - ⟪e₁ - e₀, e₁⟫_ℝ)) + -⟪d₁, e₁⟫_ℝ := by
            rw [inner_sub_right d₁ (r₁ - r₀) e₁, inner_sub_right (e₁ - e₀) (r₁ - r₀) e₁]
        _ = -⟪d₁, r₁ - r₀⟫_ℝ + ρ * ⟪e₁ - e₀, r₁ - r₀⟫_ℝ - ρ * ⟪e₁ - e₀, e₁⟫_ℝ := by ring
    linarith
  have hd_ip : ⟪d₁, r₁ - r₀⟫_ℝ = ρ * ⟪r₁, r₁ - r₀⟫_ℝ := by
    rw [hd₁, inner_smul_left, RCLike.conj_to_real]
  have hr_cs : 2 * ⟪e₁ - e₀, r₁ - r₀⟫_ℝ ≤ ‖r₁ - r₀‖ ^ 2 + ‖e₁ - e₀‖ ^ 2 := by
    have h0 : 0 ≤ ‖(r₁ - r₀) - (e₁ - e₀)‖ ^ 2 := sq_nonneg _
    have h1 := norm_sub_sq_real (r₁ - r₀) (e₁ - e₀)
    rw [real_inner_comm] at h1
    linarith
  have hr_sq : 2 * ⟪r₁, r₁ - r₀⟫_ℝ = ‖r₁‖ ^ 2 - ‖r₀‖ ^ 2 + ‖r₁ - r₀‖ ^ 2 := by
    have h0 := norm_sub_sq_real r₁ (r₁ - r₀)
    rw [show r₁ - (r₁ - r₀) = r₀ from by abel] at h0
    linarith
  have he_sq : 2 * ⟪e₁ - e₀, e₁⟫_ℝ = ‖e₁‖ ^ 2 - ‖e₀‖ ^ 2 + ‖e₁ - e₀‖ ^ 2 := by
    have h0 := norm_sub_sq_real e₁ (e₁ - e₀)
    rw [show e₁ - (e₁ - e₀) = e₀ from by abel, real_inner_comm] at h0
    linarith
  rw [hd_ip] at hsum_mono
  have hmul : 0 ≤ ρ * (‖r₀‖ ^ 2 + ‖e₀‖ ^ 2 - (‖r₁‖ ^ 2 + ‖e₁‖ ^ 2)) := by
    have h2 : 0 ≤ ρ * (-2 * ⟪r₁, r₁ - r₀⟫_ℝ + 2 * ⟪e₁ - e₀, r₁ - r₀⟫_ℝ - 2 * ⟪e₁ - e₀, e₁⟫_ℝ) := by
      linarith
    have h3 : -2 * ⟪r₁, r₁ - r₀⟫_ℝ + 2 * ⟪e₁ - e₀, r₁ - r₀⟫_ℝ - 2 * ⟪e₁ - e₀, e₁⟫_ℝ ≤
        ‖r₀‖ ^ 2 + ‖e₀‖ ^ 2 - (‖r₁‖ ^ 2 + ‖e₁‖ ^ 2) := by
      linarith
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hρ.le)
  have hdiff := nonneg_of_mul_nonneg_right hmul hρ
  change ‖r₁‖ ^ 2 + ‖e₁‖ ^ 2 ≤ ‖r₀‖ ^ 2 + ‖e₀‖ ^ 2
  linarith

/-- **He–Yuan `O(1/√N)` last-iterate residual convergence rate for two-block ADMM** ([he2012],
Theorem 4.1). For every `N ≥ 1`,
`‖A (x N) + B (z (N + 1)) - c‖ ^ 2 + ‖B (z (N + 1)) - B (z N)‖ ^ 2 ≤
2 * admmLyapunov ρ B zStar yStar (z 0) (y 0) / (ρ * N)`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite he2012 "Theorem 4.1, O(1/√N) non-ergodic convergence rate of ADMM" (relation := exact)]
theorem admm_last_iterate_residual_rate
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar)
    {N : ℕ} (hN : 1 ≤ N) :
    ‖A (x N) + B (z (N + 1)) - c‖ ^ 2 + ‖B (z (N + 1)) - B (z N)‖ ^ 2 ≤
      2 * admmLyapunov ρ B zStar yStar (z 0) (y 0) / (ρ * N) := by
  let R : ℕ → ℝ := fun n ↦
    ‖A (x n) + B (z (n + 1)) - c‖ ^ 2 + ‖B (z (n + 1)) - B (z n)‖ ^ 2
  have hanti : Antitone R :=
    antitone_nat_of_succ_le (admm_residual_monotone hρ hf hg hstep)
  have hsum_bd := (admm_residuals_summable hρ hf hg hstep hxStar hzStar hsad).1 N
  have hterm : (N : ℝ) * ((ρ / 2) * R N) ≤
      ∑ n ∈ range N, ((ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
        (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2) := by
    have hle : ∀ n ∈ range N, (ρ / 2) * R N ≤
        (ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
          (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2 := by
      intro n hn
      rw [Finset.mem_range] at hn
      have hRn : R N ≤ R (n + 1) := hanti (Nat.succ_le_of_lt hn)
      have hEq : (ρ / 2) * R (n + 1) =
          (ρ / 2) * ‖A (x (n + 1)) + B (z (n + 2)) - c‖ ^ 2 +
            (ρ / 2) * ‖B (z (n + 2)) - B (z (n + 1))‖ ^ 2 := by
        dsimp [R]; ring
      rw [← hEq]
      exact mul_le_mul_of_nonneg_left hRn (by positivity)
    simpa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using Finset.sum_le_sum hle
  have hcomb : (N : ℝ) * (ρ / 2) * R N ≤ admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
    linarith [hterm.trans hsum_bd]
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- Search alias for `admm_last_iterate_residual_rate`. -/
alias admm_lastIterate_residual_rate := admm_last_iterate_residual_rate

/-- **Objective value convergence for two-block ADMM** ([boyd2011], Section 3.2).
Under `IsADMMStep`, `f (x n) + g (z (n + 1)) → f xStar + g zStar` for any saddle point
`(xStar, zStar, yStar)`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite boyd2011 "Section 3.2, objective convergence of ADMM" (relation := exact)]
theorem admm_objective_tendsto
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    Tendsto (fun n ↦ f (x n) + g (z (n + 1))) atTop (𝓝 (f xStar + g zStar)) := by
  obtain ⟨hfeas, hsubf, hsubg⟩ :=
    (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxStar hzStar yStar).mp hsad
  have hV_bd (n : ℕ) : admmLyapunov ρ B zStar yStar (z n) (y n) ≤
      admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
    have hdrop (k : ℕ) : admmLyapunov ρ B zStar yStar (z (k + 1)) (y (k + 1)) ≤
        admmLyapunov ρ B zStar yStar (z k) (y k) := by
      have h := admm_lyapunov_drop_of_saddle hρ hf hg hstep hxStar hzStar hsad k
      linarith [show (0 : ℝ) ≤ (ρ / 2) * ‖A (x k) + B (z k) - c‖ ^ 2 from by positivity]
    exact Nat.rec le_rfl (fun k ih ↦ (hdrop k).trans ih) n
  let V0 : ℝ := admmLyapunov ρ B zStar yStar (z 0) (y 0)
  let Cy : ℝ := ‖yStar‖ + Real.sqrt (2 * ρ * V0)
  let CB : ℝ := Real.sqrt (2 * ρ⁻¹ * V0)
  have hV0_nonneg : 0 ≤ V0 := admmLyapunov_nonneg hρ B zStar yStar (z 0) (y 0)
  have hy_bd (n : ℕ) : ‖y n‖ ≤ Cy := by
    have h1 : (2 * ρ)⁻¹ * ‖y n - yStar‖ ^ 2 ≤ V0 := by
      have h2 : (2 * ρ)⁻¹ * ‖y n - yStar‖ ^ 2 ≤ admmLyapunov ρ B zStar yStar (z n) (y n) := by
        dsimp [admmLyapunov]
        linarith [show (0 : ℝ) ≤ (ρ / 2) * ‖B (z n) - B zStar‖ ^ 2 from by positivity]
      exact h2.trans (hV_bd n)
    have hsq : ‖y n - yStar‖ ^ 2 ≤ 2 * ρ * V0 := by
      have h2ρ : 2 * ρ ≠ 0 := by positivity
      have hmul : (2 * ρ) * ((2 * ρ)⁻¹ * ‖y n - yStar‖ ^ 2) ≤ (2 * ρ) * V0 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      rwa [← mul_assoc, mul_inv_cancel₀ h2ρ, one_mul] at hmul
    have hnorm : ‖y n - yStar‖ ≤ Real.sqrt (2 * ρ * V0) := by
      rw [← Real.sqrt_sq (norm_nonneg (y n - yStar))]
      exact Real.sqrt_le_sqrt hsq
    calc ‖y n‖ = ‖(y n - yStar) + yStar‖ := by abel_nf
      _ ≤ ‖y n - yStar‖ + ‖yStar‖ := norm_add_le _ _
      _ ≤ Cy := by dsimp [Cy]; linarith
  have hB_bd (n : ℕ) : ‖B (z n) - B zStar‖ ≤ CB := by
    have h1 : (ρ / 2) * ‖B (z n) - B zStar‖ ^ 2 ≤ V0 := by
      have h2 : (ρ / 2) * ‖B (z n) - B zStar‖ ^ 2 ≤ admmLyapunov ρ B zStar yStar (z n) (y n) := by
        dsimp [admmLyapunov]
        linarith [show (0 : ℝ) ≤ (2 * ρ)⁻¹ * ‖y n - yStar‖ ^ 2 from by positivity]
      exact h2.trans (hV_bd n)
    have hsq : ‖B (z n) - B zStar‖ ^ 2 ≤ 2 * ρ⁻¹ * V0 := by
      have h2ρ : 2 * ρ⁻¹ * (ρ / 2) = 1 := by field_simp [hρ.ne']
      have hmul : (2 * ρ⁻¹) * ((ρ / 2) * ‖B (z n) - B zStar‖ ^ 2) ≤ (2 * ρ⁻¹) * V0 :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      rwa [← mul_assoc, h2ρ, one_mul] at hmul
    rw [← Real.sqrt_sq (norm_nonneg (B (z n) - B zStar))]
    exact Real.sqrt_le_sqrt hsq
  have hlow (n : ℕ) :
      -(‖yStar‖ * ‖A (x n) + B (z (n + 1)) - c‖) ≤
        (f (x n) + g (z (n + 1))) - (f xStar + g zStar) := by
    have hf1 := hsubf.2 (x n) (hstep n).1
    have hg1 := hsubg.2 (z (n + 1)) (hstep n).2.2.1
    have hadjf : ⟪-(A.adjoint yStar), x n - xStar⟫_ℝ = -⟪yStar, A (x n) - A xStar⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hadjg : ⟪-(B.adjoint yStar), z (n + 1) - zStar⟫_ℝ =
        -⟪yStar, B (z (n + 1)) - B zStar⟫_ℝ := by
      rw [inner_neg_left, B.adjoint_inner_left, map_sub]
    have hsplit : A (x n) + B (z (n + 1)) - c =
        (A (x n) - A xStar) + (B (z (n + 1)) - B zStar) := by
      calc A (x n) + B (z (n + 1)) - c =
            A (x n) + B (z (n + 1)) - (A xStar + B zStar) := by rw [hfeas]
        _ = (A (x n) - A xStar) + (B (z (n + 1)) - B zStar) := by abel
    have hlow_ip : -⟪yStar, A (x n) + B (z (n + 1)) - c⟫_ℝ ≤
        f (x n) + g (z (n + 1)) - (f xStar + g zStar) := by
      rw [hsplit, inner_add_right]
      linarith
    have hcs : -⟪yStar, A (x n) + B (z (n + 1)) - c⟫_ℝ ≥
        -(‖yStar‖ * ‖A (x n) + B (z (n + 1)) - c‖) := by
      linarith [real_inner_le_norm yStar (A (x n) + B (z (n + 1)) - c)]
    linarith
  have hup (n : ℕ) :
      (f (x n) + g (z (n + 1))) - (f xStar + g zStar) ≤
        (Cy + ρ * ‖B (z (n + 1)) - B (z n)‖) * ‖A (x n) + B (z (n + 1)) - c‖ +
          (ρ * CB) * ‖B (z (n + 1)) - B (z n)‖ := by
    obtain ⟨hsubfn, hsubgn, hy'⟩ :=
      (isADMMStep_iff_subdifferential hρ hf hg A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1))).mp
        (hstep n)
    let r' : Y := A (x n) + B (z (n + 1)) - c
    let dBz : Y := B (z n) - B (z (n + 1))
    let yTilde : Y := y (n + 1) + ρ • dBz
    have hyT : y n + ρ • (A (x n) + B (z n) - c) = yTilde := by
      dsimp [yTilde, dBz]
      rw [hy']
      module
    have hf1 := hsubfn.2 xStar hxStar
    have hg1 := hsubgn.2 zStar hzStar
    have hadjf : ⟪-(A.adjoint yTilde), xStar - x n⟫_ℝ = -⟪yTilde, A xStar - A (x n)⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hadjg : ⟪-(B.adjoint (y (n + 1))), zStar - z (n + 1)⟫_ℝ =
        -⟪y (n + 1), B zStar - B (z (n + 1))⟫_ℝ := by
      rw [inner_neg_left, B.adjoint_inner_left, map_sub]
    have hAx_diff : A xStar - A (x n) = (B (z (n + 1)) - B zStar) - r' := by
      dsimp [r']
      calc A xStar - A (x n) = (c - B zStar) - A (x n) := by
            rw [show c - B zStar = A xStar from by rw [← hfeas]; abel]
        _ = (B (z (n + 1)) - B zStar) - (A (x n) + B (z (n + 1)) - c) := by abel
    have hsum_AB : (A xStar - A (x n)) + (B zStar - B (z (n + 1))) = -r' := by
      rw [hAx_diff]; abel
    rw [hyT] at hf1
    have hobj_ip : f (x n) + g (z (n + 1)) - (f xStar + g zStar) ≤
        -⟪yTilde, r'⟫_ℝ + ρ * ⟪dBz, B (z (n + 1)) - B zStar⟫_ℝ := by
      have hsplit : ⟪yTilde, A xStar - A (x n)⟫_ℝ + ⟪y (n + 1), B zStar - B (z (n + 1))⟫_ℝ =
          -⟪yTilde, r'⟫_ℝ + ρ * ⟪dBz, B (z (n + 1)) - B zStar⟫_ℝ := by
        calc ⟪yTilde, A xStar - A (x n)⟫_ℝ + ⟪y (n + 1), B zStar - B (z (n + 1))⟫_ℝ
            = ⟪y (n + 1), (A xStar - A (x n)) + (B zStar - B (z (n + 1)))⟫_ℝ +
                ρ * ⟪dBz, A xStar - A (x n)⟫_ℝ := by
              rw [show yTilde = y (n + 1) + ρ • dBz from rfl, inner_add_left,
                inner_smul_left, RCLike.conj_to_real, inner_add_right]; ring
          _ = -⟪y (n + 1), r'⟫_ℝ + ρ * ⟪dBz, B (z (n + 1)) - B zStar - r'⟫_ℝ := by
              rw [hsum_AB, inner_neg_right, hAx_diff]
          _ = -⟪yTilde, r'⟫_ℝ + ρ * ⟪dBz, B (z (n + 1)) - B zStar⟫_ℝ := by
              rw [show yTilde = y (n + 1) + ρ • dBz from rfl, inner_add_left,
                inner_smul_left, RCLike.conj_to_real, inner_sub_right dBz]; ring
      linarith
    have hyT_norm : ‖yTilde‖ ≤ Cy + ρ * ‖B (z (n + 1)) - B (z n)‖ := by
      calc ‖yTilde‖ ≤ ‖y (n + 1)‖ + ‖ρ • dBz‖ := norm_add_le _ _
        _ ≤ Cy + ρ * ‖B (z (n + 1)) - B (z n)‖ := by
            rw [norm_smul, Real.norm_of_nonneg hρ.le, norm_sub_rev]
            exact add_le_add (hy_bd (n + 1)) le_rfl
    have hcs1 : -⟪yTilde, r'⟫_ℝ ≤ (Cy + ρ * ‖B (z (n + 1)) - B (z n)‖) * ‖r'‖ := by
      have h1 : -⟪yTilde, r'⟫_ℝ ≤ ‖yTilde‖ * ‖r'‖ := by
        simpa [inner_neg_left, norm_neg] using real_inner_le_norm (-yTilde) r'
      exact h1.trans (mul_le_mul_of_nonneg_right hyT_norm (norm_nonneg _))
    have hcs2 : ρ * ⟪dBz, B (z (n + 1)) - B zStar⟫_ℝ ≤ (ρ * CB) * ‖B (z (n + 1)) - B (z n)‖ := by
      have h1 : ⟪dBz, B (z (n + 1)) - B zStar⟫_ℝ ≤ ‖dBz‖ * ‖B (z (n + 1)) - B zStar‖ :=
        real_inner_le_norm _ _
      have h2 : ‖dBz‖ * ‖B (z (n + 1)) - B zStar‖ ≤ CB * ‖B (z (n + 1)) - B (z n)‖ := by
        rw [norm_sub_rev (B (z (n + 1))) (B (z n)), mul_comm]
        exact mul_le_mul_of_nonneg_right (hB_bd (n + 1)) (norm_nonneg _)
      nlinarith
    exact hobj_ip.trans (add_le_add hcs1 hcs2)
  have hres := admm_residuals_summable hρ hf hg hstep hxStar hzStar hsad
  have hp_norm : Tendsto (fun n ↦ ‖A (x n) + B (z (n + 1)) - c‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hres.2.2.2.1
  have hd_norm : Tendsto (fun n ↦ ‖B (z (n + 1)) - B (z n)‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mp hres.2.2.2.2.1
  have hlow_t : Tendsto (fun n ↦ (f xStar + g zStar) +
      -(‖yStar‖ * ‖A (x n) + B (z (n + 1)) - c‖)) atTop (𝓝 (f xStar + g zStar)) := by
    simpa using ((tendsto_const_nhds (x := ‖yStar‖)).mul hp_norm).neg.const_add
      (f xStar + g zStar)
  have hup_t : Tendsto (fun n ↦ (f xStar + g zStar) +
      ((Cy + ρ * ‖B (z (n + 1)) - B (z n)‖) * ‖A (x n) + B (z (n + 1)) - c‖ +
        (ρ * CB) * ‖B (z (n + 1)) - B (z n)‖)) atTop (𝓝 (f xStar + g zStar)) := by
    have h1 : Tendsto (fun n ↦ (Cy + ρ * ‖B (z (n + 1)) - B (z n)‖) *
        ‖A (x n) + B (z (n + 1)) - c‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := Cy) |>.add
        ((tendsto_const_nhds (x := ρ)).mul hd_norm)).mul hp_norm
    have h2 : Tendsto (fun n ↦ (ρ * CB) * ‖B (z (n + 1)) - B (z n)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := ρ * CB)).mul hd_norm
    simpa using (h1.add h2).const_add (f xStar + g zStar)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow_t hup_t
    (fun n ↦ by linarith [hlow n]) (fun n ↦ by linarith [hup n])

private theorem exists_coercive_bound_of_injective {U V : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : U →L[ℝ] V) (hL : Function.Injective L) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ u : U, δ * ‖u‖ ≤ ‖L u‖ := by
  by_cases hU : Subsingleton U
  · refine ⟨1, zero_lt_one, fun u ↦ ?_⟩
    rw [Subsingleton.elim u 0, norm_zero, mul_zero, map_zero, norm_zero]
  have hne : ∃ u₀ : U, u₀ ≠ 0 := by
    by_contra! h
    exact hU ⟨fun a b ↦ by rw [h a, h b]⟩
  obtain ⟨u₀, hu₀⟩ := hne
  have hS_ne : (Metric.sphere (0 : U) 1).Nonempty := by
    refine ⟨‖u₀‖⁻¹ • u₀, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu₀)]
  obtain ⟨w₀, hw₀_mem, hw₀_min⟩ :=
    (isCompact_sphere (0 : U) 1).exists_isMinOn hS_ne L.continuous.norm.continuousOn
  have hδ : 0 < ‖L w₀‖ := by
    rw [norm_pos_iff]
    intro h0
    have hw₀ : w₀ = 0 := hL (h0.trans (map_zero L).symm)
    rw [Metric.mem_sphere, dist_zero_right, hw₀, norm_zero] at hw₀_mem
    norm_num at hw₀_mem
  refine ⟨‖L w₀‖, hδ, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · simp [hu]
  · have hun : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hmem : (‖u‖⁻¹ • u) ∈ Metric.sphere (0 : U) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ hun.ne']
    have hmin := hw₀_min hmem
    change ‖L w₀‖ ≤ ‖L (‖u‖⁻¹ • u)‖ at hmin
    rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hun] at hmin
    exact hmin

/-- **Full primal-dual iterate convergence for finite-dimensional two-block ADMM.**
When `X, Z, Y` are finite-dimensional, `s, t` are closed convex sets, `f, g` are continuous on
`s, t`, and `A, B` are injective, any ADMM trajectory starting from arbitrary `(z 0, y 0)`
converges to a saddle point `(xLim, zLim, yLim)` of `admmLagrangian f g A B c`:
`x n → xLim`, `z n → zLim`, and `y n → yLim`.

This theorem differs from [eckstein1992] Theorem 8 by deducing full convergence of `(x n, z n, y n)`
directly in the primal-dual ADMM coordinates under injectivity of `A` and `B`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate),
  cite eckstein1992 "Theorem 8, full iterate convergence of ADMM" (relation := adapted)]
theorem admm_tendsto_finite_dimensional
    [FiniteDimensional ℝ X] [FiniteDimensional ℝ Z] [FiniteDimensional ℝ Y]
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    (hs_closed : IsClosed s) (ht_closed : IsClosed t)
    (hf_cont : ContinuousOn f s) (hg_cont : ContinuousOn g t)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} (hA : Function.Injective A) (hB : Function.Injective B)
    {c : Y} {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar) :
    ∃ (xLim : X) (zLim : Z) (yLim : Y),
      xLim ∈ s ∧ zLim ∈ t ∧
      IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xLim, zLim) yLim ∧
      Tendsto x atTop (𝓝 xLim) ∧ Tendsto z atTop (𝓝 zLim) ∧ Tendsto y atTop (𝓝 yLim) := by
  obtain ⟨cA, hcA_pos, hcA⟩ := exists_coercive_bound_of_injective A hA
  obtain ⟨cB, hcB_pos, hcB⟩ := exists_coercive_bound_of_injective B hB
  let α : ℝ := Real.sqrt (ρ / 2)
  let β : ℝ := (Real.sqrt (2 * ρ))⁻¹
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hβ_pos : 0 < β := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hα_sq : α ^ 2 = ρ / 2 := Real.sq_sqrt (by positivity)
  have hβ_sq : β ^ 2 = (2 * ρ)⁻¹ := by rw [inv_pow, Real.sq_sqrt (by positivity)]
  let emb : Z → Y → WithLp 2 (Y × Y) := fun z₀ y₀ ↦ WithLp.toLp 2 (α • B z₀, β • y₀)
  let w : ℕ → WithLp 2 (Y × Y) := fun n ↦ emb (z n) (y n)
  let S : Set (WithLp 2 (Y × Y)) :=
    {p | ∃ (u : X) (v : Z) (q : Y), u ∈ s ∧ v ∈ t ∧
      IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (u, v) q ∧
      p = emb v q}
  have hdist_eq (v : Z) (q : Y) (z₀ : Z) (y₀ : Y) :
      ‖emb z₀ y₀ - emb v q‖ ^ 2 = admmLyapunov ρ B v q z₀ y₀ := by
    have hsub : emb z₀ y₀ - emb v q = WithLp.toLp 2 (α • (B z₀ - B v), β • (y₀ - q)) := by
      apply WithLp.ofLp_injective
      ext <;> simp [emb, smul_sub]
    rw [hsub, WithLp.prod_norm_sq_eq_of_L2]
    simp [norm_smul, Real.norm_of_nonneg hα_pos.le,
      Real.norm_of_nonneg hβ_pos.le, mul_pow, hα_sq, hβ_sq, admmLyapunov]
    ring
  have hfejer : FejerMonotone w S := by
    rintro p ⟨u, v, q, hu, hv, hp_sad, rfl⟩ n
    have hdrop := admm_lyapunov_drop_of_saddle hρ hf hg hstep hu hv hp_sad n
    have hle : ‖w (n + 1) - emb v q‖ ^ 2 ≤ ‖w n - emb v q‖ ^ 2 := by
      rw [hdist_eq, hdist_eq]
      linarith [show (0 : ℝ) ≤ (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 from by positivity]
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hle
  have hS_ne : S.Nonempty := ⟨emb zStar yStar, xStar, zStar, yStar, hxStar, hzStar, hsad, rfl⟩
  have hres := admm_residuals_summable hρ hf hg hstep hxStar hzStar hsad
  have hp_tend := hres.2.2.2.1
  have hd_tend := hres.2.2.2.2.1
  have hy_tend := hres.2.2.2.2.2
  have hz_step_tend : Tendsto (fun n ↦ z (n + 1) - z n) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hd_norm : Tendsto (fun n ↦ cB⁻¹ * ‖B (z (n + 1)) - B (z n)‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := cB⁻¹)).mul
        (tendsto_zero_iff_norm_tendsto_zero.mp hd_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hd_norm
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hle := hcB (z (n + 1) - z n)
    rw [map_sub] at hle
    exact (le_inv_mul_iff₀ hcB_pos).mpr hle
  have hbd_w : Bornology.IsBounded (range w) := hfejer.isBounded_range hS_ne
  have hw_weak_conv : ∃ pLim ∈ S,
      Tendsto (fun n ↦ toWeakSpace ℝ (WithLp 2 (Y × Y)) (w n)) atTop
        (𝓝 (toWeakSpace ℝ (WithLp 2 (Y × Y)) pLim)) := by
    refine hfejer.weak_convergence hS_ne fun φ hφ pLim hpLim ↦ ?_
    have hpLim_norm : Tendsto (fun k ↦ w (φ k)) atTop (𝓝 pLim) :=
      (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hpLim
    have hz_bd : ∃ Rz : ℝ, ∀ n, ‖z n‖ ≤ Rz := by
      obtain ⟨Rw, hRw⟩ := hbd_w.subset_closedBall (emb zStar yStar)
      refine ⟨‖zStar‖ + (cB * α)⁻¹ * Rw, fun n ↦ ?_⟩
      have hn : ‖w n - emb zStar yStar‖ ≤ Rw := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hRw (Set.mem_range_self n)
      have hB_le : α * ‖B (z n - zStar)‖ ≤ Rw := by
        have hsq : (α * ‖B (z n - zStar)‖) ^ 2 ≤ ‖w n - emb zStar yStar‖ ^ 2 := by
          rw [show w n = emb (z n) (y n) from rfl, hdist_eq, admmLyapunov, map_sub]
          rw [mul_pow, hα_sq]
          linarith [show (0 : ℝ) ≤ (2 * ρ)⁻¹ * ‖y n - yStar‖ ^ 2 from by positivity]
        have h1 : α * ‖B (z n - zStar)‖ ≤ ‖w n - emb zStar yStar‖ :=
          (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hsq
        exact h1.trans hn
      have hzn : cB * α * ‖z n - zStar‖ ≤ Rw := by
        have h1 := mul_le_mul_of_nonneg_left (hcB (z n - zStar)) hα_pos.le
        linarith
      have hzn' : ‖z n - zStar‖ ≤ (cB * α)⁻¹ * Rw :=
        (le_inv_mul_iff₀ (mul_pos hcB_pos hα_pos)).mpr hzn
      calc ‖z n‖ = ‖(z n - zStar) + zStar‖ := by abel_nf
        _ ≤ ‖z n - zStar‖ + ‖zStar‖ := norm_add_le _ _
        _ ≤ ‖zStar‖ + (cB * α)⁻¹ * Rw := by linarith
    have hx_bd : ∃ Rx : ℝ, ∀ n, ‖x n‖ ≤ Rx := by
      obtain ⟨Rz, hRz⟩ := hz_bd
      have hp_bd : ∃ Rp : ℝ, ∀ n, ‖A (x n) + B (z (n + 1)) - c‖ ≤ Rp :=
        ((tendsto_zero_iff_norm_tendsto_zero.mp hp_tend).cauchySeq.isBounded_range).exists_norm_le
          |>.imp fun Rp hRp n ↦ by
            simpa [Real.norm_of_nonneg (norm_nonneg _)] using hRp _ (Set.mem_range_self n)
      obtain ⟨Rp, hRp⟩ := hp_bd
      refine ⟨cA⁻¹ * (Rp + ‖B‖ * Rz + ‖c‖), fun n ↦ ?_⟩
      have hAx : ‖A (x n)‖ ≤ Rp + ‖B‖ * Rz + ‖c‖ := by
        have htri : A (x n) = (A (x n) + B (z (n + 1)) - c) - B (z (n + 1)) + c := by abel
        have h1 : ‖A (x n)‖ ≤ ‖A (x n) + B (z (n + 1)) - c‖ + ‖B (z (n + 1))‖ + ‖c‖ :=
          calc ‖A (x n)‖
              = ‖(A (x n) + B (z (n + 1)) - c) - B (z (n + 1)) + c‖ := by rw [← htri]
            _ ≤ ‖A (x n) + B (z (n + 1)) - c - B (z (n + 1))‖ + ‖c‖ := norm_add_le _ _
            _ ≤ ‖A (x n) + B (z (n + 1)) - c‖ + ‖B (z (n + 1))‖ + ‖c‖ :=
              add_le_add (norm_sub_le (A (x n) + B (z (n + 1)) - c) (B (z (n + 1)))) le_rfl
        have h2 : ‖B (z (n + 1))‖ ≤ ‖B‖ * Rz :=
          (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hRz (n + 1)) (norm_nonneg _))
        linarith [hRp n]
      exact (le_inv_mul_iff₀ hcA_pos).mpr ((hcA (x n)).trans hAx)
    obtain ⟨Rx, hRx⟩ := hx_bd
    obtain ⟨Rz, hRz⟩ := hz_bd
    obtain ⟨xLim, _, ψ₁, hψ₁, hxψ⟩ :=
      (isCompact_closedBall (0 : X) Rx).isSeqCompact fun k ↦
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hRx (φ k))
    obtain ⟨zLim, _, ψ₂, hψ₂, hzψ⟩ :=
      (isCompact_closedBall (0 : Z) Rz).isSeqCompact fun k ↦
        Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact hRz (φ (ψ₁ k)))
    let σ : ℕ → ℕ := fun k ↦ φ (ψ₁ (ψ₂ k))
    have hσ : StrictMono σ := hφ.comp (hψ₁.comp hψ₂)
    have hx_sub : Tendsto (fun k ↦ x (σ k)) atTop (𝓝 xLim) := hxψ.comp hψ₂.tendsto_atTop
    have hz_sub : Tendsto (fun k ↦ z (σ k)) atTop (𝓝 zLim) := hzψ
    have hz1_sub : Tendsto (fun k ↦ z (σ k + 1)) atTop (𝓝 zLim) := by
      have heq : (fun k ↦ z (σ k + 1)) = (fun k ↦ z (σ k) + (z (σ k + 1) - z (σ k))) :=
        funext fun k ↦ by abel
      rw [heq]
      simpa using hz_sub.add (hz_step_tend.comp hσ.tendsto_atTop)
    let yLim : Y := β⁻¹ • (WithLp.ofLp pLim).2
    have hy_sub : Tendsto (fun k ↦ y (σ k)) atTop (𝓝 yLim) := by
      have hp_sub : Tendsto (fun k ↦ w (σ k)) atTop (𝓝 pLim) :=
        hpLim_norm.comp (hψ₁.comp hψ₂).tendsto_atTop
      have hsnd : Tendsto (fun k ↦ β • y (σ k)) atTop (𝓝 (WithLp.ofLp pLim).2) := by
        exact (WithLp.sndL 2 ℝ Y Y).continuous.continuousAt.tendsto.comp hp_sub
      have hscale := (tendsto_const_nhds (x := β⁻¹)).smul hsnd
      have hEq (k : ℕ) : β⁻¹ • (β • y (σ k)) = y (σ k) := by
        rw [smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
      simpa [hEq, yLim] using hscale
    have hy1_sub : Tendsto (fun k ↦ y (σ k + 1)) atTop (𝓝 yLim) := by
      have heq : (fun k ↦ y (σ k + 1)) = (fun k ↦ y (σ k) + (y (σ k + 1) - y (σ k))) :=
        funext fun k ↦ by abel
      rw [heq]
      simpa using hy_sub.add (hy_tend.comp hσ.tendsto_atTop)
    have hyT_sub : Tendsto (fun k ↦ y (σ k) + ρ • (A (x (σ k)) + B (z (σ k)) - c))
        atTop (𝓝 yLim) := by
      have hr0_tend : Tendsto (fun k ↦ A (x (σ k)) + B (z (σ k)) - c) atTop (𝓝 0) := by
        have heq (k : ℕ) : A (x (σ k)) + B (z (σ k)) - c =
            (A (x (σ k)) + B (z (σ k + 1)) - c) - (B (z (σ k + 1)) - B (z (σ k))) := by abel
        simp_rw [heq]
        simpa using (hp_tend.comp hσ.tendsto_atTop).sub (hd_tend.comp hσ.tendsto_atTop)
      simpa using hy_sub.add ((tendsto_const_nhds (x := ρ)).smul hr0_tend)
    have hxLim_mem : xLim ∈ s := hs_closed.mem_of_tendsto hx_sub (Eventually.of_forall fun k ↦
      (hstep (σ k)).1)
    have hzLim_mem : zLim ∈ t := ht_closed.mem_of_tendsto hz1_sub (Eventually.of_forall fun k ↦
      (hstep (σ k)).2.2.1)
    have hfeasLim : A xLim + B zLim = c := by
      have hres_lim : Tendsto (fun k ↦ A (x (σ k)) + B (z (σ k + 1)) - c) atTop
          (𝓝 (A xLim + B zLim - c)) :=
        ((A.continuous.continuousAt.tendsto.comp hx_sub).add
          (B.continuous.continuousAt.tendsto.comp hz1_sub)).sub_const c
      exact sub_eq_zero.mp (tendsto_nhds_unique hres_lim (hp_tend.comp hσ.tendsto_atTop))
    have hsubfLim : -(A.adjoint yLim) ∈ subdifferentialOn f s xLim := by
      refine ⟨hxLim_mem, fun u hu ↦ ?_⟩
      have hle_k (k : ℕ) : f (x (σ k)) +
          ⟪-(A.adjoint (y (σ k) + ρ • (A (x (σ k)) + B (z (σ k)) - c))),
            u - x (σ k)⟫_ℝ ≤ f u := by
        obtain ⟨hsubf, _, _⟩ :=
          (isADMMStep_iff_subdifferential hρ hf hg A B c (z (σ k)) (y (σ k))
            (x (σ k)) (z (σ k + 1)) (y (σ k + 1))).mp (hstep (σ k))
        exact hsubf.2 u hu
      have hf_lim : Tendsto (fun k ↦ f (x (σ k))) atTop (𝓝 (f xLim)) :=
        (hf_cont xLim hxLim_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_sub
            (Eventually.of_forall fun k ↦ (hstep (σ k)).1))
      have hip_lim : Tendsto (fun k ↦
          ⟪-(A.adjoint (y (σ k) + ρ • (A (x (σ k)) + B (z (σ k)) - c))),
            u - x (σ k)⟫_ℝ) atTop (𝓝 ⟪-(A.adjoint yLim), u - xLim⟫_ℝ) :=
        ((A.adjoint.continuous.continuousAt.tendsto.comp hyT_sub).neg).inner
          (tendsto_const_nhds.sub hx_sub)
      exact le_of_tendsto (hf_lim.add hip_lim) (Eventually.of_forall hle_k)
    have hsubgLim : -(B.adjoint yLim) ∈ subdifferentialOn g t zLim := by
      refine ⟨hzLim_mem, fun v hv ↦ ?_⟩
      have hle_k (k : ℕ) :
          g (z (σ k + 1)) + ⟪-(B.adjoint (y (σ k + 1))), v - z (σ k + 1)⟫_ℝ ≤ g v := by
        obtain ⟨_, hsubg, _⟩ :=
          (isADMMStep_iff_subdifferential hρ hf hg A B c (z (σ k)) (y (σ k))
            (x (σ k)) (z (σ k + 1)) (y (σ k + 1))).mp (hstep (σ k))
        exact hsubg.2 v hv
      have hg_lim : Tendsto (fun k ↦ g (z (σ k + 1))) atTop (𝓝 (g zLim)) :=
        (hg_cont zLim hzLim_mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hz1_sub
            (Eventually.of_forall fun k ↦ (hstep (σ k)).2.2.1))
      have hip_lim : Tendsto (fun k ↦
          ⟪-(B.adjoint (y (σ k + 1))), v - z (σ k + 1)⟫_ℝ) atTop
          (𝓝 ⟪-(B.adjoint yLim), v - zLim⟫_ℝ) :=
        ((B.adjoint.continuous.continuousAt.tendsto.comp hy1_sub).neg).inner
          (tendsto_const_nhds.sub hz1_sub)
      exact le_of_tendsto (hg_lim.add hip_lim) (Eventually.of_forall hle_k)
    have hsadLim : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c)
        (xLim, zLim) yLim :=
      (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxLim_mem hzLim_mem yLim).mpr
        ⟨hfeasLim, hsubfLim, hsubgLim⟩
    have hpLim_eq : pLim = emb zLim yLim := by
      have hB_sub : Tendsto (fun k ↦ w (σ k)) atTop (𝓝 (emb zLim yLim)) := by
        rw [tendsto_iff_norm_sub_tendsto_zero]
        have hlyap_tend :
            Tendsto (fun k ↦ admmLyapunov ρ B zLim yLim (z (σ k)) (y (σ k))) atTop (𝓝 0) := by
          have hBz : Tendsto (fun k ↦ ‖B (z (σ k)) - B zLim‖ ^ 2) atTop (𝓝 0) := by
            have h1 := ((B.continuous.continuousAt.tendsto.comp hz_sub).sub_const (B zLim)).norm
            simpa using h1.pow 2
          have hy_norm : Tendsto (fun k ↦ ‖y (σ k) - yLim‖ ^ 2) atTop (𝓝 0) := by
            have h1 := (hy_sub.sub_const yLim).norm
            simpa using h1.pow 2
          simpa [admmLyapunov] using
            ((tendsto_const_nhds (x := (2 * ρ)⁻¹)).mul hy_norm).add
              ((tendsto_const_nhds (x := ρ / 2)).mul hBz)
        have heq : (fun k ↦ ‖w (σ k) - emb zLim yLim‖) =
            (fun k ↦ Real.sqrt (admmLyapunov ρ B zLim yLim (z (σ k)) (y (σ k)))) := by
          ext k
          rw [← hdist_eq zLim yLim (z (σ k)) (y (σ k)), Real.sqrt_sq (norm_nonneg _)]
        rw [heq]
        simpa using hlyap_tend.sqrt
      exact tendsto_nhds_unique (hpLim_norm.comp (hψ₁.comp hψ₂).tendsto_atTop) hB_sub
    exact ⟨xLim, zLim, yLim, hxLim_mem, hzLim_mem, hsadLim, hpLim_eq⟩
  obtain ⟨pLim, ⟨xLim, zLim, yLim, hxLim, hzLim, hsadLim, rfl⟩, hw_weak⟩ := hw_weak_conv
  have hw_tend : Tendsto w atTop (𝓝 (emb zLim yLim)) :=
    (tendsto_toWeakSpace_iff_of_finiteDimensional).mp hw_weak
  have hy_tend_lim : Tendsto y atTop (𝓝 yLim) := by
    have hsnd : Tendsto (fun n ↦ β • y n) atTop (𝓝 (β • yLim)) := by
      exact (WithLp.sndL 2 ℝ Y Y).continuous.continuousAt.tendsto.comp hw_tend
    have hscale := (tendsto_const_nhds (x := β⁻¹)).smul hsnd
    have hEq (n : ℕ) : β⁻¹ • (β • y n) = y n := by
      rw [smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
    have hEq_lim : β⁻¹ • (β • yLim) = yLim := by
      rw [smul_smul, inv_mul_cancel₀ hβ_pos.ne', one_smul]
    simpa [hEq, hEq_lim] using hscale
  have hBz_tend_lim : Tendsto (fun n ↦ B (z n)) atTop (𝓝 (B zLim)) := by
    have hfst : Tendsto (fun n ↦ α • B (z n)) atTop (𝓝 (α • B zLim)) := by
      exact (WithLp.fstL 2 ℝ Y Y).continuous.continuousAt.tendsto.comp hw_tend
    have hscale := (tendsto_const_nhds (x := α⁻¹)).smul hfst
    have hEq (n : ℕ) : α⁻¹ • (α • B (z n)) = B (z n) := by
      rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    have hEq_lim : α⁻¹ • (α • B zLim) = B zLim := by
      rw [smul_smul, inv_mul_cancel₀ hα_pos.ne', one_smul]
    simpa [hEq, hEq_lim] using hscale
  have hz_tend_lim : Tendsto z atTop (𝓝 zLim) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : Tendsto (fun n ↦ cB⁻¹ * ‖B (z n) - B zLim‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := cB⁻¹)).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hBz_tend_lim)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hle := hcB (z n - zLim)
    rw [map_sub] at hle
    exact (le_inv_mul_iff₀ hcB_pos).mpr hle
  have hx_tend_lim : Tendsto x atTop (𝓝 xLim) := by
    have hfeasLim :=
      (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxLim hzLim yLim).mp hsadLim |>.1
    have hAx_tend : Tendsto (fun n ↦ A (x n)) atTop (𝓝 (A xLim)) := by
      have h1 : Tendsto (fun n ↦ (A (x n) + B (z (n + 1)) - c) - (B (z (n + 1)) - B zLim))
          atTop (𝓝 (0 - 0)) :=
        hp_tend.sub (by
          simpa using (B.continuous.continuousAt.tendsto.comp
            (hz_tend_lim.comp (tendsto_add_atTop_nat 1))).sub_const (B zLim))
      have heq (n : ℕ) : (A (x n) + B (z (n + 1)) - c) - (B (z (n + 1)) - B zLim) =
          A (x n) - A xLim := by
        calc (A (x n) + B (z (n + 1)) - c) - (B (z (n + 1)) - B zLim)
            = A (x n) + B zLim - c := by abel
          _ = A (x n) - A xLim := by rw [← hfeasLim]; abel
      simp_rw [heq] at h1
      simpa using h1.add_const (A xLim)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hnorm : Tendsto (fun n ↦ cA⁻¹ * ‖A (x n) - A xLim‖) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := cA⁻¹)).mul
        (tendsto_iff_norm_sub_tendsto_zero.mp hAx_tend)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hnorm
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    have hle := hcA (x n - xLim)
    rw [map_sub] at hle
    exact (le_inv_mul_iff₀ hcA_pos).mpr hle
  exact ⟨xLim, zLim, yLim, hxLim, hzLim, hsadLim, hx_tend_lim, hz_tend_lim, hy_tend_lim⟩

/-- Search alias for `admm_tendsto_finite_dimensional`. -/
alias admm_tendsto_finiteDimensional := admm_tendsto_finite_dimensional

end ADMMPointwise

end OptimizationDynamics
