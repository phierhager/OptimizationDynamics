/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Distributed.GradientDescent
import OptimizationDynamics.Convergence.Distributed.GradientTracking
import OptimizationDynamics.Convergence.Distributed.Extra
import OptimizationDynamics.Convergence.Distributed.ExactDiffusion
import Mathlib.Analysis.PSeries

/-!
# Tests for Distributed First-Order Optimization Algorithms (`21.08`–`21.11`)

Concrete 2-agent `K_2` quadratic problem instantiating all five main convergence results:
DGD constant-step neighborhood rate, DGD diminishing-step exact convergence, Gradient Tracking,
EXTRA, and Exact Diffusion with genuine local gradient heterogeneity (`f_0(x) = (x - 1)^2 / 2`,
`f_1(x) = (x + 1)^2 / 2`, global optimum `xStar = 0`, `F 0 0 = -1 ≠ 0`).
-/

namespace OptimizationDynamicsTest.DistributedOptimization

open Filter OptimizationDynamics OptimizationDynamics.Distributed
open OptimizationDynamics.Convergence.Distributed Matrix
open scoped Topology InnerProductSpace

noncomputable section

private def W : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]

private lemma W_gap : HasSpectralMixingGap W (1 / 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, fun y hy ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  · ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct] <;> norm_num
  · have hy1 : y 1 = -y 0 := by
      have hsum : y 0 + y 1 = 0 := by simpa [Fin.sum_univ_two] using hy
      linarith
    simp only [W, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy1]
    ring_nf
    linarith

private def center (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def f (i : Fin 2) (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - center i) ^ 2

private def F (i : Fin 2) (x : ℝ) : ℝ := x - center i

private lemma f_strongConvex (i : Fin 2) : StrongConvexOn Set.univ 1 (f i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hident :
      (1 / 2 : ℝ) * (a * x + b * y - center i) ^ 2 =
        a * ((1 / 2 : ℝ) * (x - center i) ^ 2) + b * ((1 / 2 : ℝ) * (y - center i) ^ 2) -
          (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
    rw [hb_eq]; ring
  simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  linarith

private lemma f_hasFDeriv (i : Fin 2) (x : ℝ) : HasFDerivAt (f i) (innerSL ℝ (F i x)) x := by
  have h1 : HasDerivAt (f i) (F i x) x := by
    have hs : HasDerivAt (fun t : ℝ ↦ t - center i) 1 x := (hasDerivAt_id x).sub_const (center i)
    have hpow : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (t - center i) ^ 2) (x - center i) x := by
      simpa [one_mul, mul_comm, mul_assoc] using (hs.pow 2).const_mul (1 / 2 : ℝ)
    exact hpow
  refine h1.hasFDerivAt.congr_fderiv ?_
  ext
  simp [F, mul_comm]

private lemma F_lipschitz (i : Fin 2) : LipschitzWith 1 (F i) := by
  intro x y
  simp [F, edist_dist, dist_eq_norm]

private lemma FAvg_zero : FAvg F (0 : ℝ) = 0 := by
  simp [FAvg, avgVec, F, center, Fin.sum_univ_two]

/-- DGD with constant stepsize `α = 1 / 32 ≤ 3 / 64` hits the exact neighborhood rate. -/
example (x₀ : Fin 2 → ℝ) (k : ℕ) :
    let α : ℝ := 1 / 32
    let x := dgdTrajectory W F (fun _ ↦ α) x₀
    let M₀ := 12 * (1 : ℝ) ^ 2 * α / (1 * (1 - (1 / 2 : ℝ) ^ 2))
    let V0 := ‖avgVec x₀ - 0‖ ^ 2 + M₀ * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy x₀)
    let σSq := (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ‖F i 0‖ ^ 2
    ‖avgVec (x k) - 0‖ ^ 2 + M₀ * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy (x k)) ≤
      (1 - α * 1 / 4) ^ k * V0 +
        (1 - (1 - α * 1 / 4) ^ k) *
          (192 * (1 : ℝ) ^ 2 * α ^ 2 / (1 ^ 2 * (1 - (1 / 2 : ℝ) ^ 2) ^ 2) * σSq) :=
  dgd_constant_step_neighborhood_rate W_gap f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero (by norm_num) (by norm_num) x₀ k

/-- DGD with diminishing stepsizes `α k = 1 / (32 * (k + 1))` converges to `0`. -/
example (x₀ : Fin 2 → ℝ) :
    Tendsto (fun k ↦ ∑ i : Fin 2,
      ‖dgdTrajectory W F (fun m ↦ 1 / (32 * ((m : ℝ) + 1))) x₀ k i - 0‖ ^ 2) atTop (𝓝 0) := by
  let α : ℕ → ℝ := fun m ↦ 1 / (32 * ((m : ℝ) + 1))
  have hpos : ∀ m, 0 < α m := fun m ↦ by dsimp [α]; positivity
  have hub : ∀ m, α m ≤ 1 * (1 - (1 / 2 : ℝ) ^ 2) / (16 * (1 : ℝ) ^ 2) := fun m ↦ by
    dsimp [α]
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    have hle : 1 / (32 * ((m : ℝ) + 1)) ≤ 1 / 32 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    linarith
  have hlim : Tendsto α atTop (𝓝 0) := by
    have heq : α = fun m : ℕ ↦ (1 / 32 : ℝ) * ((m : ℝ) + 1)⁻¹ := by
      ext m; dsimp [α]; field_simp
    have hinv : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
    rw [heq]
    simpa only [mul_zero] using hinv.const_mul (1 / 32 : ℝ)
  have hsum : Tendsto (fun N ↦ ∑ m ∈ Finset.range N, α m) atTop atTop := by
    have heq : (fun N ↦ ∑ m ∈ Finset.range N, α m) =
        fun N ↦ (1 / 32 : ℝ) * ∑ m ∈ Finset.range N, (1 : ℝ) / ((m : ℝ) + 1) := by
      ext N
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp [α]; field_simp
    rw [heq]
    exact Filter.Tendsto.const_mul_atTop (by norm_num)
      Real.tendsto_sum_range_one_div_nat_succ_atTop
  exact dgd_diminishing_step_convergence W_gap f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero hpos hub hlim hsum x₀

/-- Gradient Tracking achieves exact linear convergence with `α = 1 / 128 ≤ 9 / 1024`. -/
example (x₀ : Fin 2 → ℝ) (k : ℕ) :
    let α : ℝ := 1 / 128
    let δ : ℝ := 1 - (1 / 2 : ℝ) ^ 2
    let β := 16 * (1 : ℝ) ^ 2 * α / (1 * δ)
    let γ := 128 * (1 : ℝ) ^ 2 * α ^ 3 / (1 * δ ^ 3)
    let x := fun n ↦ (gradientTrackingTrajectory W F α x₀ n).1
    let y := fun n ↦ (gradientTrackingTrajectory W F α x₀ n).2
    let V0 := ‖avgVec x₀ - 0‖ ^ 2 +
      β * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy x₀) +
      γ * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy (fun i ↦ F i (x₀ i)))
    ‖avgVec (x k) - 0‖ ^ 2 +
        β * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy (x k)) +
        γ * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy (y k)) ≤
      (1 - α * 1 / 4) ^ k * V0 ∧
    ∑ i : Fin 2, ‖x k i - 0‖ ^ 2 ≤
      (1 - α * 1 / 4) ^ k * ((Fintype.card (Fin 2) : ℝ) * max 1 β⁻¹ * V0) :=
  gradient_tracking_linear_convergence W_gap f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero (by norm_num) (by norm_num) x₀ k

/-- EXTRA achieves exact linear convergence with `α = 1 / 16 = (1 - 1 / 2) / (4 * (1 + 1))`. -/
example (x₀ : Fin 2 → ℝ) :
    let α : ℝ := 1 / 16
    let mMin := (1 - (1 / 2 : ℝ)) / 2
    let sMin := (1 - (1 / 2 : ℝ)) / 2
    let cX := 2 * α * 1 * (1 : ℝ) / ((1 : ℝ) + 1)
    let cQ := mMin * sMin / 4
    let r := min cX (cQ / (1 + cQ))
    ∃ qStar : Fin 2 → ℝ, (∑ i : Fin 2, qStar i = 0) ∧
      ∀ k : ℕ, ∑ i : Fin 2, ‖extraTrajectory W F α x₀ k i - 0‖ ^ 2 ≤
        (1 - r) ^ k * (mMin⁻¹ * ((∑ i : Fin 2, ⟪x₀ i - 0,
            mixVec (wTilde W) (fun j ↦ x₀ j - 0) i⟫_ℝ) +
          (1 + cQ) * ∑ i : Fin 2,
            ‖mixVec (spectralMatrix W W_gap.1 (fun t ↦ Real.sqrt ((1 - t) / 2))) x₀ i -
              qStar i‖ ^ 2)) :=
  extra_linear_convergence W_gap f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero (by norm_num) (by norm_num) x₀

/-- Exact Diffusion achieves exact linear convergence with `α = 1 / 4 = 1 / (2 * (1 + 1))`. -/
example (x₀ : Fin 2 → ℝ) :
    let α : ℝ := 1 / 4
    let sMin := (1 - (1 / 2 : ℝ)) / (1 + 1 / 2)
    let cX := 2 * α * 1 * (1 : ℝ) / ((1 : ℝ) + 1)
    let cQ := sMin / 4
    let r := min cX (cQ / (1 + cQ))
    ∃ qStar : Fin 2 → ℝ, (∑ i : Fin 2, qStar i = 0) ∧
      ∀ k : ℕ, ∑ i : Fin 2, ‖exactDiffusionTrajectory W F α x₀ k i - 0‖ ^ 2 ≤
        (1 - r) ^ k * ((∑ i : Fin 2, ‖x₀ i - 0‖ ^ 2) +
          (1 + cQ) * ∑ i : Fin 2, ‖qStar i‖ ^ 2) :=
  exact_diffusion_linear_convergence W_gap f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero (by norm_num) (by norm_num) x₀

end

end OptimizationDynamicsTest.DistributedOptimization
