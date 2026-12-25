/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzAndDonsker

/-! # Tests for Chernoff Product Formula and Ethier–Kurtz Markov Approximation

Instantiates:
1. `chernoff_contraction_bound` and `poissonExp_scalar` on `V x = (1 / 2) * x`, yielding the
   exact sharp bound `|(1 / 2)^n * x - exp(-n / 2) * x| ≤ √n * |x| / 2`.
2. `ethierKurtz_floor_step_bound` on backward Euler `P_h x = (1 + h)⁻¹ * x` approximating
   `S(t) x = exp(-t) * x`.
3. `symRandomWalk_taylor_consistency` on `f(x) = cos(x)` (`|f''''(y)| ≤ 1`), giving the exact
   `O(h)` consistency bound `≤ h / 24`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic.EthierKurtzAndDonsker
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.OptimalControl.EthierKurtzAndDonsker

/-- Concrete Chernoff (1968) bound for the scalar contraction `V(x) = (1 / 2) * x`:
`|(1 / 2)^n * x - exp(-n / 2) * x| ≤ √n * (|x| / 2)`. -/
theorem chernoff_half_contraction (n : ℕ) (x : ℝ) :
    |(1 / 2 : ℝ) ^ n * x - Real.exp (-(n : ℝ) / 2) * x| ≤ Real.sqrt (n : ℝ) * (|x| / 2) := by
  let V : ℝ →L[ℝ] ℝ := (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hV : ‖V‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    simp [V, Real.norm_eq_abs]; linarith [abs_nonneg y]
  have h := chernoff_contraction_bound hV n x
  have hpow : (V ^ n) x = (1 / 2 : ℝ) ^ n * x := by
    clear h
    induction n with
    | zero => simp
    | succ m ih =>
      rw [pow_succ']; change V ((V ^ m) x) = _
      rw [ih]; simp [V, pow_succ]; ring
  have hexp : poissonExp V (n : ℝ) x = Real.exp (-(n : ℝ) / 2) * x := by
    dsimp only [V]
    rw [poissonExp_scalar]
    congr 2; ring
  have hdiff : ‖V x - x‖ = |x| / 2 := by
    change |(1 / 2 : ℝ) * x - x| = |x| / 2
    rw [show (1 / 2 : ℝ) * x - x = -(x / 2) by ring, abs_neg, abs_div]
    norm_num
  simpa [hpow, hexp, hdiff, Real.norm_eq_abs] using h

/-- Exact `O(h)` consistency of the symmetric random walk with `½ d²/dx²` on `cos`. -/
theorem symRandomWalk_cos_consistency {h : ℝ} (hh : 0 < h) (x : ℝ) :
    |((Real.cos (x + Real.sqrt h) + Real.cos (x - Real.sqrt h)) / 2 - Real.cos x) / h -
        (1 / 2 : ℝ) * (-Real.cos x)| ≤ h / 24 := by
  have hd1 : iteratedDeriv 1 Real.cos = fun y ↦ -Real.sin y := by
    ext y; rw [iteratedDeriv_one, Real.deriv_cos]
  have hd2 : iteratedDeriv 2 Real.cos = fun y ↦ -Real.cos y := by
    ext y; rw [iteratedDeriv_succ, hd1]; simp [Real.deriv_sin]
  have hd3 : iteratedDeriv 3 Real.cos = fun y ↦ Real.sin y := by
    ext y; rw [iteratedDeriv_succ, hd2]; simp [Real.deriv_cos]
  have hd4 : iteratedDeriv 4 Real.cos = fun y ↦ Real.cos y := by
    ext y; rw [iteratedDeriv_succ, hd3, Real.deriv_sin]
  have h := symRandomWalk_taylor_consistency (f := Real.cos) (M₄ := 1) hh
    Real.contDiff_cos
    (fun y ↦ by rw [hd4]; exact Real.abs_cos_le_one y) x
  simpa [hd2] using h

/-- Concrete Ethier–Kurtz error bound for backward Euler `P_h(x) = (1 + h)⁻¹ * x`
against `S(t)(x) = exp(-t) * x`. -/
theorem ethierKurtz_euler_decay_bound {t h : ℝ} (ht : 0 ≤ t) (hh : 0 < h) (x : ℝ) :
    let P : ℝ →L[ℝ] ℝ := (1 + h)⁻¹ • ContinuousLinearMap.id ℝ ℝ
    let S : C0Semigroup ℝ ℝ :=
      { op := fun s ↦ Real.exp (-max s 0) • ContinuousLinearMap.id ℝ ℝ
        op_zero := by ext; simp
        op_add := fun s r hs hr ↦ by
          apply ContinuousLinearMap.ext; intro y
          change Real.exp (-max (s + r) 0) * y = Real.exp (-max s 0) * (Real.exp (-max r 0) * y)
          rw [max_eq_left (add_nonneg hs hr), max_eq_left hs, max_eq_left hr,
            ← mul_assoc, ← Real.exp_add]
          congr 2; ring
        strong_continuous := fun y ↦
          (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-max s 0) * y).continuousOn }
    ‖(P ^ Nat.floor (t / h)) x - S.op t x‖ ≤
      Real.sqrt (t / h) * ‖P x - x‖ + ‖P x - x‖ +
      ‖poissonExp P (t / h) x - S.op t x‖ := by
  intro P S
  have hP : ‖P‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y ↦ ?_
    simp only [P, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_of_pos (by linarith : 0 < 1 + h), one_mul]
    exact mul_le_of_le_one_left (abs_nonneg y) (inv_le_one_of_one_le₀ (by linarith))
  refine ethierKurtz_floor_step_bound hP S ht hh x fun s r _ _ ↦ ?_
  dsimp only [P]
  rw [poissonExp_scalar, poissonExp_scalar, poissonExp_scalar, ← mul_assoc, ← Real.exp_add]
  congr 2; ring

end OptimizationDynamicsTest.OptimalControl.EthierKurtzAndDonsker
