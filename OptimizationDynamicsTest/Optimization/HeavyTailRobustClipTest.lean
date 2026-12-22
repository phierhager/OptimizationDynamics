/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.StochasticOptimization.HeavyTailClippedSGD
import OptimizationDynamics.Convergence.StochasticOptimization.RobustGradientEstimation
import OptimizationDynamics.Convergence.StochasticOptimization.GeneralizedSmoothClipping

/-!
# Verification tests for heavy-tailed clipped SGD, robust estimation, and `(L₀, L₁)`-smoothness
(`8.10`, `8.11`, `8.12`)

Concrete non-vacuous witnesses and `#print axioms` checks for all 13 `@[main_result]` theorems in
`HeavyTailClippedSGD`, `RobustGradientEstimation`, and `GeneralizedSmoothClipping`.
-/

open Finset MeasureTheory ProbabilityTheory OptimizationDynamics.StochasticOptimization

namespace OptimizationDynamicsTest.HeavyTailRobustClipTest

/-- Concrete 3-point noncollinear configuration on `EuclideanSpace ℝ (Fin 2)` verifying existence
and uniqueness of the geometric median via `geomMedian_exists_of_hilbert` and
`geomMedian_unique_of_noncollinear`. -/
lemma test_geomMedian_exists_unique_2d :
    let e0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
    let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
    let e2 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
    let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e0, e1, e2]
    ∃! m : EuclideanSpace ℝ (Fin 2), IsGeomMedian z m := by
  let e0 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![1, 0]
  let e2 : EuclideanSpace ℝ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℝ)).symm ![0, 1]
  let z : Fin 3 → EuclideanSpace ℝ (Fin 2) := ![e0, e1, e2]
  obtain ⟨m, hm⟩ := geomMedian_exists_of_hilbert (K := 3) (by decide) z
  refine ⟨m, hm, fun m' hm' ↦ geomMedian_unique_of_noncollinear hm' hm ?_⟩
  rintro ⟨a, b, hall⟩
  obtain ⟨t0, ht0⟩ := hall 0
  obtain ⟨t1, ht1⟩ := hall 1
  obtain ⟨t2, ht2⟩ := hall 2
  have h10 : e1 - e0 = (t1 - t0) • b := by
    have h0 : e0 = a + t0 • b := ht0
    have h1 : e1 = a + t1 • b := ht1
    rw [h0, h1]; module
  have h20 : e2 - e0 = (t2 - t0) • b := by
    have h0 : e0 = a + t0 • b := ht0
    have h2 : e2 = a + t2 • b := ht2
    rw [h0, h2]; module
  have h10_0 : (t1 - t0) * b 0 = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h10
    simpa [e0, e1] using this.symm
  have h10_1 : (t1 - t0) * b 1 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h10
    simpa [e0, e1] using this.symm
  have h20_0 : (t2 - t0) * b 0 = 0 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h20
    simpa [e0, e2] using this.symm
  have h20_1 : (t2 - t0) * b 1 = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) h20
    simpa [e0, e2] using this.symm
  have hb0_ne : b 0 ≠ 0 := right_ne_zero_of_mul (by linarith : (t1 - t0) * b 0 ≠ 0)
  have ht20 : t2 - t0 = 0 := (mul_eq_zero.mp h20_0).resolve_right hb0_ne
  rw [ht20, zero_mul] at h20_1
  norm_num at h20_1

/-- Concrete geometric-median majority-ball test on `EuclideanSpace ℝ (Fin 2)`:
3 points in `closedBall 0 1` and 1 arbitrary outlier `(100, 0)` force `‖m‖ ≤ 3 / (2 √2)`. -/
lemma test_geomMedian_outlier_robustness :
    ∀ (z : Fin 4 → EuclideanSpace ℝ (Fin 2)) (m : EuclideanSpace ℝ (Fin 2)),
      (∀ j : Fin 3, ‖z j.castSucc‖ ≤ 1) →
      IsGeomMedian z m →
      ‖m‖ ≤ ((3 / 4 : ℝ) / Real.sqrt (1 / 2 : ℝ)) * 1 := by
  intro z m hgood hm
  have hcard : (1 - (1 / 4 : ℝ)) * (4 : ℝ) ≤
      ((univ.filter fun j : Fin 4 ↦ ‖z j - 0‖ ≤ 1).card : ℝ) := by
    have hsub : (univ.image (Fin.castSucc : Fin 3 → Fin 4)) ⊆
        univ.filter fun j : Fin 4 ↦ ‖z j - 0‖ ≤ 1 := by
      intro j hj
      obtain ⟨i, _, rfl⟩ := mem_image.mp hj
      simp [hgood i]
    have hc : 3 ≤ (univ.filter fun j : Fin 4 ↦ ‖z j - 0‖ ≤ 1).card := by
      have hle := card_le_card hsub
      have hcard_im : (univ.image (Fin.castSucc : Fin 3 → Fin 4)).card = 3 := by
        rw [card_image_of_injective _ (Fin.castSucc_injective 3), card_univ, Fintype.card_fin]
      linarith
    have hc' : (3 : ℝ) ≤ ((univ.filter fun j : Fin 4 ↦ ‖z j - 0‖ ≤ 1).card : ℝ) := by
      exact_mod_cast hc
    linarith
  have h := geom_median_majority_ball_bound_hilbert (K := 4) (c := 0) (r := 1) (α := 1 / 4)
    (by decide) zero_le_one (by norm_num) (by norm_num) hm hcard
  simpa [sub_zero] using (by norm_num at h ⊢; exact h)

/-- Concrete `(L₀, L₁)`-smoothness witness on `ℝ`: `f(x) = x⁴` satisfies `IsL0L1Smooth` globally
with `(216, 2)`, and unclipped GD diverges from `x₀ = 1` with `η = 1`. -/
lemma test_quartic_l0l1_separation :
    let f : ℝ → ℝ := fun x ↦ x ^ 4
    let F : ℝ → ℝ := fun x ↦ 4 * x ^ 3
    IsL0L1Smooth f F 216 2 ∧
    ∀ B : ℝ, ∃ k : ℕ, B < |(Nat.rec (1 : ℝ) (fun _ xk ↦ xk - 1 * F xk) k)| := by
  obtain ⟨hf, hF, hbd, hdiv⟩ := unclipped_gd_fails_on_l0l1_smooth
  refine ⟨?_, hdiv 1 1 zero_lt_one (by norm_num)⟩
  have h := l0l1_of_hessian_bound (E := ℝ) (f := fun x : ℝ ↦ x ^ 4) (F := fun x : ℝ ↦ 4 * x ^ 3)
    (H := fun x : ℝ ↦ (12 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ) (L₀ := 108) (L₁ := 1)
    (fun x ↦ by
      have hd := hf x
      convert hd.hasFDerivAt using 1
      apply ContinuousLinearMap.ext; intro y; simp [innerSL_apply_apply, mul_comm])
    (fun x ↦ by
      have hd := hF x
      convert hd.hasFDerivAt using 1
      apply ContinuousLinearMap.ext; intro y; simp [mul_comm])
    (by norm_num) zero_le_one
    (fun x ↦ by
      have hnorm : ‖(12 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ‖ ≤ |12 * x ^ 2| := by
        calc ‖(12 * x ^ 2) • ContinuousLinearMap.id ℝ ℝ‖
            = ‖12 * x ^ 2‖ * ‖ContinuousLinearMap.id ℝ ℝ‖ := norm_smul _ _
          _ ≤ |12 * x ^ 2| * 1 := by
              rw [Real.norm_eq_abs]
              exact mul_le_mul_of_nonneg_left ContinuousLinearMap.norm_id_le (abs_nonneg _)
          _ = |12 * x ^ 2| := mul_one _
      exact hnorm.trans (by simpa [Real.norm_eq_abs] using hbd x))
  norm_num at h
  exact h

/-- Concrete clipped GD descent check on `f(x) = x⁴` from `x₀ = 2` with `M = 1`, `η = 1 / 250`. -/
lemma test_quartic_clipped_gd_descent :
    let f : ℝ → ℝ := fun x ↦ x ^ 4
    let F : ℝ → ℝ := fun x ↦ 4 * x ^ 3
    f (2 - (1 / 250 : ℝ) * normClip 1 (F 2)) ≤
      f 2 - (1 / 500 : ℝ) * min (‖F 2‖ ^ 2) (1 * ‖F 2‖) := by
  have hsmooth := test_quartic_l0l1_separation.1
  have h := clipped_gd_l0l1_smooth_descent hsmooth (η := 1 / 250) (M := 1)
    (by norm_num) zero_lt_one (by norm_num) (by norm_num) (2 : ℝ)
  simpa [smul_eq_mul] using (by norm_num at h ⊢; exact h)

-- Axiom audit for all 13 `@[main_result]` declarations.
#print axioms heavy_tailed_clipped_sgd_nonconvex_expected_le
#print axioms heavy_tailed_clipped_sgd_nonconvex_high_prob_le
#print axioms heavy_tailed_clipped_sgd_nonconvex_optimal_rate
#print axioms heavy_tailed_clipped_sgd_convex_expected_le
#print axioms heavy_tailed_clipped_sgd_strongly_convex_expected_le
#print axioms geom_median_majority_ball_bound_hilbert
#print axioms mom_geom_median_subgaussian_bound
#print axioms mom_geom_median_heavy_tailed_bound
#print axioms mom_scalar_subgaussian_bound
#print axioms clipped_gd_l0l1_smooth_descent
#print axioms clipped_gd_l0l1_smooth_iteration_complexity
#print axioms clipped_sgd_l0l1_smooth_nonconvex_le
#print axioms unclipped_gd_fails_on_l0l1_smooth

end OptimizationDynamicsTest.HeavyTailRobustClipTest
