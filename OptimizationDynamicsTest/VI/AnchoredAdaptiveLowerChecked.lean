/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Extragradient.AnchoredRates
import OptimizationDynamics.Convergence.Extragradient.AdaptiveGRAAL
import OptimizationDynamics.LowerBound.MonotoneVILowerBound

/-! # Smoke tests and axiom audit for `7.21`, `7.22`, and `7.23` -/

open Filter Real Topology
open scoped InnerProductSpace NNReal
open OptimizationDynamics

namespace OptimizationDynamicsTest

-- 7.21: Halpern on T(x) = -x (1-Lipschitz, fixed point 0) on ℝ
example (k : ℕ) :
    let xk := halpern (fun x : ℝ ↦ -x) (fun j ↦ 1 / ((j : ℝ) + 2)) 1 k
    ‖xk - (-xk)‖ ≤ 2 * ‖(1 : ℝ) - 0‖ / ((k : ℝ) + 1) := by
  have hT : LipschitzWith 1 (fun x : ℝ ↦ -x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm,
      show -x - -y = -(x - y) by ring, norm_neg]
  exact halpern_residual_le_two_div_succ hT (by simp) 1 k

-- 7.21: EAG-C on 2D skew-rotation F(x, y) = (-y, x) (monotone, 1-Lipschitz, zero 0)
example (k : ℕ) :
    let H := EuclideanSpace ℝ (Fin 2)
    let G : H → H := fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then -(v 1) else v 0)
    ‖G (eagCIter G (1 / 2)
      (WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0)) k)‖ ^ 2 ≤
      5 * Real.exp 4 *
        ‖(WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (1 : ℝ) else 0) : H) - (0 : H)‖ ^ 2 /
          ((1 / 2 : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2) := by
  intro H G
  have hsub : ∀ (a b : H) (i : Fin 2), (a - b).ofLp i = a.ofLp i - b.ofLp i := fun _ _ _ ↦ rfl
  have hmono : ∀ x y : H, 0 ≤ ⟪G x - G y, x - y⟫_ℝ := fun x y ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, Fin.sum_univ_two, hsub, G,
      ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    linarith
  have hlip : LipschitzWith 1 G := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm]
    have hsq : ‖G x - G y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, hsub, G,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      ring
    nlinarith [norm_nonneg (G x - G y), norm_nonneg (x - y), hsq]
  have hzero : G 0 = 0 := by
    ext i; fin_cases i <;> simp [G]
  exact eag_c_operator_norm_sq_le hmono hlip hzero (by norm_num) (by norm_num) _ k

-- 7.22: Backtracking extragradient on F(x) = x (monotone, 1-Lipschitz, zero 0) on ℝ
example :
    ∃ j : ℕ,
      AdaptiveEGAccepted (fun x : ℝ ↦ x) (1 / 2) 1 (2 * (1 / 2 : ℝ) ^ j) ∧
      min (2 : ℝ) ((1 / 2) * (1 / 2) / 1) ≤ 2 * (1 / 2 : ℝ) ^ j := by
  obtain ⟨j, hacc, hlb⟩ := adaptive_eg_backtracking_exists
    (LipschitzWith.id : LipschitzWith 1 (fun x : ℝ ↦ x))
    (by norm_num : (0 : ℝ) < 2) (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (1 : ℝ)
  exact ⟨j, hacc, hlb (by norm_num)⟩

example :
    Tendsto (fun k ↦ ‖(fun x : ℝ ↦ x) (adaptiveEGSeq (fun x : ℝ ↦ x) 2 (1 / 2) (1 / 2) 1 k)‖)
      atTop (𝓝 0) := by
  have hmono : ∀ x y : ℝ, 0 ≤ ⟪x - y, x - y⟫_ℝ := fun x y ↦ real_inner_self_nonneg
  exact adaptive_eg_residual_convergence hmono LipschitzWith.id rfl
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1

-- 7.22: Golden Ratio adaptive step-size floor with constant step growth r_k = 1
example (k : ℕ) :
    min (1 : ℝ) (goldenRatio / (4 * 2)) ≤ (fun _ : ℕ ↦ (1 : ℝ)) k :=
  graal_step_lower_bound (L := 2) (lam := fun _ ↦ 1) (rs := fun _ ↦ 1)
    (by norm_num) (by norm_num) (fun _ ↦ le_rfl)
    (fun _ ↦ by simp) k

-- 7.23: Ouyang–Xu lower bound instantiated at T = 2 (d = 3), L = 2, R = 1
example (z : ℕ → BilinearSpace 3) (hz : IsLinearSpanTrajectory (hardBilinearOp 3 2 1) z) :
    (2 : ℝ) * 1 / (2 * (3 : ℝ)) ≤ ‖hardBilinearOp 3 2 1 (z 2)‖ ∧
    (2 : ℝ) ^ 2 * 1 ^ 2 / (4 * (3 : ℝ) ^ 2) ≤ ‖hardBilinearOp 3 2 1 (z 2)‖ ^ 2 := by
  have h1 := (vi_linear_span_operator_norm_lower_bound 2 (L := 2) (R := 1)
    (by norm_num) (by norm_num)).2.2.2.2 z hz |>.2
  have h2 := vi_linear_span_operator_norm_sq_lower_bound 2 (L := 2) (R := 1)
    (by norm_num) (by norm_num) z hz
  exact ⟨by simpa using h1, by simpa using h2⟩

-- Axiom audit for all 9 classified theorems
#print axioms OptimizationDynamics.halpern_residual_le_two_div_succ
#print axioms OptimizationDynamics.halpern_residual_sq_le_four_div_succ_sq
#print axioms OptimizationDynamics.eag_c_operator_norm_sq_le
#print axioms OptimizationDynamics.adaptive_eg_backtracking_exists
#print axioms OptimizationDynamics.adaptive_eg_residual_sum_sq_le
#print axioms OptimizationDynamics.adaptive_eg_residual_convergence
#print axioms OptimizationDynamics.graal_step_lower_bound
#print axioms OptimizationDynamics.vi_linear_span_operator_norm_lower_bound
#print axioms OptimizationDynamics.vi_linear_span_operator_norm_sq_lower_bound

end OptimizationDynamicsTest
