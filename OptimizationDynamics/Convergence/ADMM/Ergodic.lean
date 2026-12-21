/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.ADMM
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Ergodic `O(1/N)` convergence rates for full two-block ADMM

This module proves non-asymptotic ergodic `O(1/N)` convergence guarantees for full two-block ADMM
(`IsADMMStep ρ f g s t A B c`) on `min { f x + g z | x ∈ s, z ∈ t, A x + B z = c }` in real
Hilbert spaces:

* `admm_oneStep_saddle_bound`: one-step Lyapunov-coupled variational inequality for all `n ≥ 0`.
* `admm_lyapunov_drop_of_saddle`: monotone Lyapunov decrease along any saddle point for all `n ≥ 0`.
* `admm_ergodic_rates`: `O(1/N)` ergodic saddle-point gap, `O(1/N)` primal feasibility residual,
  and two-sided `O(1/N)` objective value error bounds for the Cesàro averages `(xBar N, zBar N)`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section ADMMErgodic

variable {X Z Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **One-step Lyapunov-coupled saddle inequality for two-block ADMM.**
For every `n : ℕ`, any feasible `(u, v) ∈ s ×ˢ t` with `A u + B v = c`, and any dual probe
`yHat : Y`,
`f (x n) + g (z (n + 1)) - (f u + g v) + ⟪yHat, A (x n) + B (z (n + 1)) - c⟫ +
admmLyapunov ρ B v yHat (z (n + 1)) (y (n + 1)) + (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2
≤ admmLyapunov ρ B v yHat (z n) (y n)`. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem admm_one_step_saddle_bound
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {u : X} (hu : u ∈ s) {v : Z} (hv : v ∈ t) (huv : A u + B v = c)
    (yHat : Y) (n : ℕ) :
    f (x n) + g (z (n + 1)) - (f u + g v) + ⟪yHat, A (x n) + B (z (n + 1)) - c⟫_ℝ +
        admmLyapunov ρ B v yHat (z (n + 1)) (y (n + 1)) +
        (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 ≤
      admmLyapunov ρ B v yHat (z n) (y n) := by
  obtain ⟨hsubf, hsubg, hy'⟩ :=
    (isADMMStep_iff_subdifferential hρ hf hg A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1))).mp
      (hstep n)
  let r' : Y := A (x n) + B (z (n + 1)) - c
  let dBz : Y := B (z n) - B (z (n + 1))
  let yTilde : Y := y n + ρ • (A (x n) + B (z n) - c)
  have hyT_eq : yTilde = y (n + 1) + ρ • dBz := by
    dsimp [yTilde, dBz]
    rw [hy']
    module
  have h1 := hsubf.2 u hu
  have h2 := hsubg.2 v hv
  have hadjf : ⟪-(A.adjoint yTilde), u - x n⟫_ℝ = -⟪yTilde, A u - A (x n)⟫_ℝ := by
    rw [inner_neg_left, A.adjoint_inner_left, map_sub]
  have hadjg : ⟪-(B.adjoint (y (n + 1))), v - z (n + 1)⟫_ℝ =
      -⟪y (n + 1), B v - B (z (n + 1))⟫_ℝ := by
    rw [inner_neg_left, B.adjoint_inner_left, map_sub]
  have hAx_diff : A u - A (x n) = (B (z (n + 1)) - B v) - r' := by
    dsimp [r']
    calc A u - A (x n) = (c - B v) - A (x n) := by
          rw [show c - B v = A u from by rw [← huv]; abel]
      _ = (B (z (n + 1)) - B v) - (A (x n) + B (z (n + 1)) - c) := by abel
  have hsum_AB : (A u - A (x n)) + (B v - B (z (n + 1))) = -r' := by
    rw [hAx_diff]
    abel
  have hf_le : f (x n) - f u ≤ ⟪yTilde, A u - A (x n)⟫_ℝ := by linarith
  have hg_le : g (z (n + 1)) - g v ≤ ⟪y (n + 1), B v - B (z (n + 1))⟫_ℝ := by linarith
  have hobj_le : f (x n) + g (z (n + 1)) - (f u + g v) ≤
      -⟪y (n + 1), r'⟫_ℝ + ρ * ⟪dBz, B (z (n + 1)) - B v⟫_ℝ - ρ * ⟪dBz, r'⟫_ℝ := by
    have hsplit : ⟪yTilde, A u - A (x n)⟫_ℝ + ⟪y (n + 1), B v - B (z (n + 1))⟫_ℝ =
        -⟪y (n + 1), r'⟫_ℝ + ρ * ⟪dBz, B (z (n + 1)) - B v⟫_ℝ - ρ * ⟪dBz, r'⟫_ℝ := by
      rw [hyT_eq, inner_add_left, inner_smul_left, RCLike.conj_to_real]
      calc (⟪y (n + 1), A u - A (x n)⟫_ℝ + ρ * ⟪dBz, A u - A (x n)⟫_ℝ) +
              ⟪y (n + 1), B v - B (z (n + 1))⟫_ℝ
          = ⟪y (n + 1), (A u - A (x n)) + (B v - B (z (n + 1)))⟫_ℝ +
              ρ * ⟪dBz, A u - A (x n)⟫_ℝ := by
            rw [inner_add_right]; ring
        _ = -⟪y (n + 1), r'⟫_ℝ + ρ * ⟪dBz, B (z (n + 1)) - B v⟫_ℝ - ρ * ⟪dBz, r'⟫_ℝ := by
            rw [hsum_AB, inner_neg_right, hAx_diff, inner_sub_right dBz, mul_sub]; ring
    linarith
  have hy_step : y (n + 1) - y n = ρ • r' := by
    dsimp [r']
    rw [hy']
    abel
  have hy_id : -⟪y (n + 1) - yHat, r'⟫_ℝ =
      (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 - (2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 -
        (ρ / 2) * ‖r'‖ ^ 2 := by
    have h0 : ‖y n - yHat‖ ^ 2 =
        ‖y (n + 1) - yHat‖ ^ 2 - 2 * ⟪y (n + 1) - yHat, y (n + 1) - y n⟫_ℝ +
          ‖y (n + 1) - y n‖ ^ 2 := by
      have hsub3 : y n - yHat = (y (n + 1) - yHat) - (y (n + 1) - y n) := by abel
      rw [hsub3, norm_sub_sq_real]
    rw [hy_step, inner_smul_right, norm_smul, Real.norm_of_nonneg hρ.le, mul_pow] at h0
    have h2ρ : 2 * ρ ≠ 0 := by positivity
    calc -⟪y (n + 1) - yHat, r'⟫_ℝ
        = (2 * ρ)⁻¹ * (-2 * (ρ * ⟪y (n + 1) - yHat, r'⟫_ℝ)) := by field_simp [h2ρ]
      _ = (2 * ρ)⁻¹ * (‖y n - yHat‖ ^ 2 - ‖y (n + 1) - yHat‖ ^ 2 - ρ ^ 2 * ‖r'‖ ^ 2) := by
            congr 1; linarith
      _ = (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 - (2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 -
            (ρ / 2) * ‖r'‖ ^ 2 := by
            field_simp [h2ρ]
  have hz_id : ρ * ⟪dBz, B (z (n + 1)) - B v⟫_ℝ =
      (ρ / 2) * ‖B (z n) - B v‖ ^ 2 - (ρ / 2) * ‖B (z (n + 1)) - B v‖ ^ 2 -
        (ρ / 2) * ‖dBz‖ ^ 2 := by
    have h0 : ‖B (z n) - B v‖ ^ 2 =
        ‖B (z (n + 1)) - B v‖ ^ 2 + 2 * ⟪B (z (n + 1)) - B v, dBz⟫_ℝ + ‖dBz‖ ^ 2 := by
      have hadd : B (z n) - B v = (B (z (n + 1)) - B v) + dBz := by
        dsimp [dBz]
        abel
      rw [hadd, norm_add_sq_real]
    rw [real_inner_comm] at h0
    have h1 : ρ * ‖B (z n) - B v‖ ^ 2 =
        ρ * ‖B (z (n + 1)) - B v‖ ^ 2 + 2 * (ρ * ⟪dBz, B (z (n + 1)) - B v⟫_ℝ) + ρ * ‖dBz‖ ^ 2 := by
      rw [h0]
      ring
    linarith
  have hr_sum : r' + dBz = A (x n) + B (z n) - c := by
    dsimp [r', dBz]
    abel
  have hr_sq : (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 =
      (ρ / 2) * ‖r'‖ ^ 2 + ρ * ⟪dBz, r'⟫_ℝ + (ρ / 2) * ‖dBz‖ ^ 2 := by
    have h0 : ‖A (x n) + B (z n) - c‖ ^ 2 = ‖r'‖ ^ 2 + 2 * ⟪dBz, r'⟫_ℝ + ‖dBz‖ ^ 2 := by
      rw [← hr_sum, norm_add_sq_real, real_inner_comm r' dBz]
    rw [h0]
    ring
  have hyHat_split : -⟪y (n + 1), r'⟫_ℝ = -⟪yHat, r'⟫_ℝ - ⟪y (n + 1) - yHat, r'⟫_ℝ := by
    rw [inner_sub_left]; abel
  dsimp [admmLyapunov]
  change f (x n) + g (z (n + 1)) - (f u + g v) + ⟪yHat, r'⟫_ℝ +
      ((2 * ρ)⁻¹ * ‖y (n + 1) - yHat‖ ^ 2 + (ρ / 2) * ‖B (z (n + 1)) - B v‖ ^ 2) +
      (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 ≤
    (2 * ρ)⁻¹ * ‖y n - yHat‖ ^ 2 + (ρ / 2) * ‖B (z n) - B v‖ ^ 2
  linarith

/-- Search alias for `admm_one_step_saddle_bound`. -/
alias admm_oneStep_saddle_bound := admm_one_step_saddle_bound

/-- **Global Lyapunov decrease along any Lagrangian saddle point** for two-block ADMM
(valid for every `n ≥ 0`, without shifting to `n ≥ 1`):
`admmLyapunov ρ B zStar yStar (z (n + 1)) (y (n + 1)) + (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2
≤ admmLyapunov ρ B zStar yStar (z n) (y n)`. -/
@[convergence (problem := convexOptimization) (algorithm := admm) (mode := lastIterate), folklore]
theorem admm_lyapunov_drop_of_saddle
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar)
    (n : ℕ) :
    admmLyapunov ρ B zStar yStar (z (n + 1)) (y (n + 1)) +
        (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 ≤
      admmLyapunov ρ B zStar yStar (z n) (y n) := by
  obtain ⟨hfeas, hsubf, hsubg⟩ :=
    (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxStar hzStar yStar).mp hsad
  have hone := admm_oneStep_saddle_bound hρ hf hg hstep hxStar hzStar hfeas yStar n
  have hxn : x n ∈ s := (hstep n).1
  have hzn1 : z (n + 1) ∈ t := (hstep n).2.2.1
  have hf1 := hsubf.2 (x n) hxn
  have hg1 := hsubg.2 (z (n + 1)) hzn1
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
  have hnonneg : 0 ≤ f (x n) + g (z (n + 1)) - (f xStar + g zStar) +
      ⟪yStar, A (x n) + B (z (n + 1)) - c⟫_ℝ := by
    rw [hsplit, inner_add_right]
    linarith
  linarith

/-- **`O(1/N)` ergodic convergence rates for full two-block ADMM.**
For `N ≥ 1`, let `xBar N := (N : ℝ)⁻¹ • ∑ n ∈ range N, x n` and
`zBar N := (N : ℝ)⁻¹ • ∑ n ∈ range N, z (n + 1)`. Then:
1. Feasibility of averages: `xBar N ∈ s` and `zBar N ∈ t`.
2. `O(1/N)` primal coupling residual:
   `‖A (xBar N) + B (zBar N) - c‖ ≤ (2 * ‖y 0 - yStar‖ + ρ * ‖B (z 0) - B zStar‖) / (ρ * N)`.
3. `O(1/N)` variational saddle gap: for every dual probe `yHat : Y`,
   `f (xBar N) + g (zBar N) - (f xStar + g zStar) + ⟪yHat, A (xBar N) + B (zBar N) - c⟫ ≤
   admmLyapunov ρ B zStar yHat (z 0) (y 0) / N`.
4. `O(1/N)` two-sided objective error:
   `-‖yStar‖ * ((2 * ‖y 0 - yStar‖ + ρ * ‖B (z 0) - B zStar‖) / (ρ * N)) ≤
   f (xBar N) + g (zBar N) - (f xStar + g zStar) ≤
   admmLyapunov ρ B zStar 0 (z 0) (y 0) / N`.

This theorem differs from [he2012] Section 3 by establishing explicit `O(1/N)` feasibility,
saddle-gap, and two-sided objective bounds in arbitrary real Hilbert spaces directly from the
step-0 variational inequality `admm_oneStep_saddle_bound`. -/
@[main_result,
  convergence (problem := convexOptimization) (algorithm := admm) (mode := ergodic),
  cite he2012 "Theorem 3.1, O(1/N) ergodic convergence rate of ADMM" (relation := adapted)]
theorem admm_ergodic_rates
    {ρ : ℝ} (hρ : 0 < ρ) {f : X → ℝ} {g : Z → ℝ} {s : Set X} {t : Set Z}
    (hf : ConvexOn ℝ s f) (hg : ConvexOn ℝ t g)
    {A : X →L[ℝ] Y} {B : Z →L[ℝ] Y} {c : Y}
    {x : ℕ → X} {z : ℕ → Z} {y : ℕ → Y}
    (hstep : ∀ n, IsADMMStep ρ f g s t A B c (z n) (y n) (x n) (z (n + 1)) (y (n + 1)))
    {xStar : X} (hxStar : xStar ∈ s) {zStar : Z} (hzStar : zStar ∈ t) {yStar : Y}
    (hsad : IsSaddlePointOn (s ×ˢ t) Set.univ (admmLagrangian f g A B c) (xStar, zStar) yStar)
    {N : ℕ} (hN : 1 ≤ N) :
    let xBar : X := (N : ℝ)⁻¹ • ∑ n ∈ range N, x n
    let zBar : Z := (N : ℝ)⁻¹ • ∑ n ∈ range N, z (n + 1)
    let C_feas : ℝ := 2 * ‖y 0 - yStar‖ + ρ * ‖B (z 0) - B zStar‖
    xBar ∈ s ∧ zBar ∈ t ∧
      ‖A xBar + B zBar - c‖ ≤ C_feas / (ρ * N) ∧
      (∀ yHat : Y, f xBar + g zBar - (f xStar + g zStar) +
          ⟪yHat, A xBar + B zBar - c⟫_ℝ ≤
        admmLyapunov ρ B zStar yHat (z 0) (y 0) / N) ∧
      (-(‖yStar‖ * (C_feas / (ρ * N))) ≤ f xBar + g zBar - (f xStar + g zStar) ∧
        f xBar + g zBar - (f xStar + g zStar) ≤
          admmLyapunov ρ B zStar 0 (z 0) (y 0) / N) := by
  intro xBar zBar C_feas
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
  have hx_mem (n : ℕ) : x n ∈ s := (hstep n).1
  have hz_mem (n : ℕ) : z (n + 1) ∈ t := (hstep n).2.2.1
  have hw_nonneg : ∀ n ∈ range N, (0 : ℝ) ≤ (N : ℝ)⁻¹ := fun _ _ ↦ inv_nonneg.mpr hN_pos.le
  have hw_sum : ∑ _ ∈ range N, (N : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_inv_cancel₀ hN_ne]
  have hxBar_mem : xBar ∈ s := by
    dsimp [xBar]
    rw [Finset.smul_sum]
    exact hf.1.sum_mem hw_nonneg hw_sum (fun n _ ↦ hx_mem n)
  have hzBar_mem : zBar ∈ t := by
    dsimp [zBar]
    rw [Finset.smul_sum]
    exact hg.1.sum_mem hw_nonneg hw_sum (fun n _ ↦ hz_mem n)
  have hf_jens : f xBar ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, f (x n) := by
    simpa [xBar, Finset.smul_sum, smul_eq_mul, ← Finset.mul_sum] using
      hf.map_sum_le hw_nonneg hw_sum (fun n _ ↦ hx_mem n)
  have hg_jens : g zBar ≤ (N : ℝ)⁻¹ * ∑ n ∈ range N, g (z (n + 1)) := by
    simpa [zBar, Finset.smul_sum, smul_eq_mul, ← Finset.mul_sum] using
      hg.map_sum_le hw_nonneg hw_sum (fun n _ ↦ hz_mem n)
  have hres_bar : A xBar + B zBar - c =
      (N : ℝ)⁻¹ • ∑ n ∈ range N, (A (x n) + B (z (n + 1)) - c) := by
    dsimp [xBar, zBar]
    rw [map_smul, map_smul, map_sum, map_sum, ← smul_add]
    calc (N : ℝ)⁻¹ • (∑ n ∈ range N, A (x n) + ∑ n ∈ range N, B (z (n + 1))) - c
        = (N : ℝ)⁻¹ • ((∑ n ∈ range N, A (x n) + ∑ n ∈ range N, B (z (n + 1))) -
            (N : ℝ) • c) := by
          rw [smul_sub, smul_smul, inv_mul_cancel₀ hN_ne, one_smul]
      _ = (N : ℝ)⁻¹ • ∑ n ∈ range N, (A (x n) + B (z (n + 1)) - c) := by
          congr 1
          rw [← Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_range, Nat.cast_smul_eq_nsmul]
  have hy_tele : ∑ n ∈ range N, (A (x n) + B (z (n + 1)) - c) = ρ⁻¹ • (y N - y 0) := by
    have hterm (n : ℕ) : A (x n) + B (z (n + 1)) - c = ρ⁻¹ • (y (n + 1) - y n) := by
      rw [(hstep n).2.2.2.2, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul]
    rw [Finset.sum_congr rfl fun n _ ↦ hterm n, ← Finset.smul_sum, Finset.sum_range_sub y N]
  have hlyap_N : admmLyapunov ρ B zStar yStar (z N) (y N) ≤
      admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
    have hdrop (n : ℕ) : admmLyapunov ρ B zStar yStar (z (n + 1)) (y (n + 1)) ≤
        admmLyapunov ρ B zStar yStar (z n) (y n) := by
      have h := admm_lyapunov_drop_of_saddle hρ hf hg hstep hxStar hzStar hsad n
      linarith [show (0 : ℝ) ≤ (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 from by positivity]
    have hlyap_le (k : ℕ) : admmLyapunov ρ B zStar yStar (z k) (y k) ≤
        admmLyapunov ρ B zStar yStar (z 0) (y 0) :=
      Nat.rec le_rfl (fun m ih ↦ (hdrop m).trans ih) k
    exact hlyap_le N
  have hyN_bd : ‖y N - yStar‖ ≤ ‖y 0 - yStar‖ + ρ * ‖B (z 0) - B zStar‖ := by
    have hV : (2 * ρ)⁻¹ * ‖y N - yStar‖ ^ 2 ≤ admmLyapunov ρ B zStar yStar (z 0) (y 0) := by
      have h1 : (2 * ρ)⁻¹ * ‖y N - yStar‖ ^ 2 ≤
          admmLyapunov ρ B zStar yStar (z N) (y N) := by
        dsimp [admmLyapunov]
        linarith [show (0 : ℝ) ≤ (ρ / 2) * ‖B (z N) - B zStar‖ ^ 2 from by positivity]
      exact h1.trans hlyap_N
    have hsq : ‖y N - yStar‖ ^ 2 ≤ (‖y 0 - yStar‖ + ρ * ‖B (z 0) - B zStar‖) ^ 2 := by
      have hmul : (2 * ρ) * ((2 * ρ)⁻¹ * ‖y N - yStar‖ ^ 2) ≤
          (2 * ρ) * admmLyapunov ρ B zStar yStar (z 0) (y 0) :=
        mul_le_mul_of_nonneg_left hV (by positivity)
      dsimp [admmLyapunov] at hmul
      have h2ρ : 2 * ρ ≠ 0 := by positivity
      have hlhs : (2 * ρ) * ((2 * ρ)⁻¹ * ‖y N - yStar‖ ^ 2) = ‖y N - yStar‖ ^ 2 := by
        field_simp [h2ρ]
      have hrhs : (2 * ρ) * ((2 * ρ)⁻¹ * ‖y 0 - yStar‖ ^ 2 + (ρ / 2) * ‖B (z 0) - B zStar‖ ^ 2) =
          ‖y 0 - yStar‖ ^ 2 + ρ ^ 2 * ‖B (z 0) - B zStar‖ ^ 2 := by
        field_simp [h2ρ]
      rw [hlhs, hrhs] at hmul
      nlinarith [mul_nonneg hρ.le (mul_nonneg (norm_nonneg (y 0 - yStar))
        (norm_nonneg (B (z 0) - B zStar)))]
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  have hfeas_norm : ‖A xBar + B zBar - c‖ ≤ C_feas / (ρ * N) := by
    rw [hres_bar, hy_tele, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hN_pos.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hρ.le)]
    have hdiff : ‖y N - y 0‖ ≤ C_feas := by
      calc ‖y N - y 0‖ = ‖(y N - yStar) - (y 0 - yStar)‖ := by abel_nf
        _ ≤ ‖y N - yStar‖ + ‖y 0 - yStar‖ := norm_sub_le _ _
        _ ≤ (‖y 0 - yStar‖ + ρ * ‖B (z 0) - B zStar‖) + ‖y 0 - yStar‖ :=
            add_le_add_left hyN_bd _
        _ = C_feas := by dsimp [C_feas]; ring
    calc (N : ℝ)⁻¹ * (ρ⁻¹ * ‖y N - y 0‖) ≤ (N : ℝ)⁻¹ * (ρ⁻¹ * C_feas) := by gcongr
      _ = C_feas / (ρ * N) := by ring
  obtain ⟨hfeas, hsubf, hsubg⟩ :=
    (isSaddlePointOn_admmLagrangian_iff f g s t A B c hxStar hzStar yStar).mp hsad
  have hsad_gap (yHat : Y) :
      f xBar + g zBar - (f xStar + g zStar) + ⟪yHat, A xBar + B zBar - c⟫_ℝ ≤
        admmLyapunov ρ B zStar yHat (z 0) (y 0) / N := by
    have hone (n : ℕ) :=
      admm_oneStep_saddle_bound hρ hf hg hstep hxStar hzStar hfeas yHat n
    have hsum_le : ∑ n ∈ range N, (f (x n) + g (z (n + 1)) - (f xStar + g zStar) +
          ⟪yHat, A (x n) + B (z (n + 1)) - c⟫_ℝ) ≤
        admmLyapunov ρ B zStar yHat (z 0) (y 0) := by
      have htele : ∑ n ∈ range N, (admmLyapunov ρ B zStar yHat (z n) (y n) -
          admmLyapunov ρ B zStar yHat (z (n + 1)) (y (n + 1))) =
          admmLyapunov ρ B zStar yHat (z 0) (y 0) -
            admmLyapunov ρ B zStar yHat (z N) (y N) :=
        Finset.sum_range_sub' (fun n ↦ admmLyapunov ρ B zStar yHat (z n) (y n)) N
      have hle_term : ∀ n ∈ range N,
          f (x n) + g (z (n + 1)) - (f xStar + g zStar) +
            ⟪yHat, A (x n) + B (z (n + 1)) - c⟫_ℝ ≤
          admmLyapunov ρ B zStar yHat (z n) (y n) -
            admmLyapunov ρ B zStar yHat (z (n + 1)) (y (n + 1)) := by
        intro n _
        linarith [hone n,
          show (0 : ℝ) ≤ (ρ / 2) * ‖A (x n) + B (z n) - c‖ ^ 2 from by positivity]
      have hsum_tele := (Finset.sum_le_sum hle_term).trans_eq htele
      linarith [admmLyapunov_nonneg hρ B zStar yHat (z N) (y N)]
    have havg : (N : ℝ)⁻¹ * ∑ n ∈ range N, (f (x n) + g (z (n + 1)) - (f xStar + g zStar) +
          ⟪yHat, A (x n) + B (z (n + 1)) - c⟫_ℝ) =
        ((N : ℝ)⁻¹ * ∑ n ∈ range N, f (x n)) + ((N : ℝ)⁻¹ * ∑ n ∈ range N, g (z (n + 1))) -
          (f xStar + g zStar) + ⟪yHat, A xBar + B zBar - c⟫_ℝ := by
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, ← inner_sum, hres_bar, inner_smul_right]
      have hcancel : (N : ℝ)⁻¹ * ((N : ℝ) * (f xStar + g zStar)) = f xStar + g zStar := by
        field_simp [hN_ne]
      linarith
    calc f xBar + g zBar - (f xStar + g zStar) + ⟪yHat, A xBar + B zBar - c⟫_ℝ
        ≤ ((N : ℝ)⁻¹ * ∑ n ∈ range N, f (x n)) + ((N : ℝ)⁻¹ * ∑ n ∈ range N, g (z (n + 1))) -
            (f xStar + g zStar) + ⟪yHat, A xBar + B zBar - c⟫_ℝ := by
          linarith
      _ = (N : ℝ)⁻¹ * ∑ n ∈ range N, (f (x n) + g (z (n + 1)) - (f xStar + g zStar) +
            ⟪yHat, A (x n) + B (z (n + 1)) - c⟫_ℝ) := havg.symm
      _ ≤ (N : ℝ)⁻¹ * admmLyapunov ρ B zStar yHat (z 0) (y 0) := by gcongr
      _ = admmLyapunov ρ B zStar yHat (z 0) (y 0) / N := by rw [div_eq_inv_mul]
  have hobj_low : -(‖yStar‖ * (C_feas / (ρ * N))) ≤
      f xBar + g zBar - (f xStar + g zStar) := by
    have hf1 := hsubf.2 xBar hxBar_mem
    have hg1 := hsubg.2 zBar hzBar_mem
    have hadjf : ⟪-(A.adjoint yStar), xBar - xStar⟫_ℝ = -⟪yStar, A xBar - A xStar⟫_ℝ := by
      rw [inner_neg_left, A.adjoint_inner_left, map_sub]
    have hadjg : ⟪-(B.adjoint yStar), zBar - zStar⟫_ℝ = -⟪yStar, B zBar - B zStar⟫_ℝ := by
      rw [inner_neg_left, B.adjoint_inner_left, map_sub]
    have hsplit : A xBar + B zBar - c = (A xBar - A xStar) + (B zBar - B zStar) := by
      calc A xBar + B zBar - c = A xBar + B zBar - (A xStar + B zStar) := by rw [hfeas]
        _ = (A xBar - A xStar) + (B zBar - B zStar) := by abel
    have hlow_ip : -⟪yStar, A xBar + B zBar - c⟫_ℝ ≤ f xBar + g zBar - (f xStar + g zStar) := by
      rw [hsplit, inner_add_right]
      linarith
    have hcs : -⟪yStar, A xBar + B zBar - c⟫_ℝ ≥ -(‖yStar‖ * ‖A xBar + B zBar - c‖) := by
      linarith [real_inner_le_norm yStar (A xBar + B zBar - c)]
    have hmul : ‖yStar‖ * ‖A xBar + B zBar - c‖ ≤ ‖yStar‖ * (C_feas / (ρ * N)) :=
      mul_le_mul_of_nonneg_left hfeas_norm (norm_nonneg _)
    linarith
  have hobj_up : f xBar + g zBar - (f xStar + g zStar) ≤
      admmLyapunov ρ B zStar 0 (z 0) (y 0) / N := by
    simpa using hsad_gap 0
  exact ⟨hxBar_mem, hzBar_mem, hfeas_norm, hsad_gap, hobj_low, hobj_up⟩

end ADMMErgodic

end OptimizationDynamics
