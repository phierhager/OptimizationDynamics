/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.StochasticOptimization.SVRG
import OptimizationDynamics.Convergence.StochasticOptimization.SAGA
import OptimizationDynamics.Convergence.StochasticOptimization.SARAHAndSPIDER

/-! # Verification tests for Sections `8.17`–`8.20`

Concrete instantiations on `E = ℝ` with a 2-component finite sum `f_0(x) = (x - 1)² / 2`,
`f_1(x) = (x + 1)² / 2` (average `f(x) = x² / 2 + 1 / 2`, `L = 1`, `μ_sc = 1`, `x* = 0`), covering:
* `8.17` (`SVRG`): exact variance bound `svrg_avg_sq_norm_convex_le` and multi-epoch contraction
  `svrg_strongly_convex_linear_rate` (`η = 1/10`, `m = 20`, `ρ = 1/2`).
* `8.18` (`SAGA`): exact table Bregman potential recursion `saga_table_bregman_avg` and variance
  bound `saga_avg_sq_norm_convex_le`.
* `8.19` (`SARAH`): multi-epoch strongly convex geometric decay `sarah_strongly_convex_linear_rate`.
* `8.20` (`SPIDER`): exact normalized step bound `norm_spiderNormalizedStep_sub_le`.
* `#print axioms` on all 10 `@[main_result]` declarations.
-/

open Finset OptimizationDynamics.StochasticOptimization
open OptimizationDynamics.StochasticOptimization.FiniteSumProblem

namespace OptimizationDynamicsTest.VarianceReductionChecked

/-- Concrete 2-component `1`-smooth, `1`-strongly convex finite-sum problem on `ℝ`:
`f_0(x) = (x - 1)² / 2`, `f_1(x) = (x + 1)² / 2`, average `f(x) = (x² + 1) / 2`. -/
noncomputable def twoQuad : FiniteSumProblem 2 ℝ where
  f i x := if i = 0 then (x - 1) ^ 2 / 2 else (x + 1) ^ 2 / 2
  F i x := if i = 0 then x - 1 else x + 1
  L := 1
  hL_pos := by norm_num
  hasFDeriv i x := by
    fin_cases i
    · have h : HasDerivAt (fun z : ℝ ↦ (z - 1) ^ 2 / 2) (x - 1) x := by
        have h1 := (((hasDerivAt_id x).sub_const 1).pow 2).div_const 2
        refine h1.congr_deriv ?_; simp
      exact h.hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
    · have h : HasDerivAt (fun z : ℝ ↦ (z + 1) ^ 2 / 2) (x + 1) x := by
        have h1 := (((hasDerivAt_id x).add_const 1).pow 2).div_const 2
        refine h1.congr_deriv ?_; simp
      exact h.hasFDerivAt.congr_fderiv (by ext; simp [mul_comm])
  lip i := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    fin_cases i <;> simp [Real.dist_eq]

lemma twoQuad_convex (i : Fin 2) : ConvexOn ℝ Set.univ (twoQuad.f i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, smul_eq_mul, twoQuad, ↓reduceIte]
    have hdiff : a * ((x - 1) ^ 2 / 2) + b * ((y - 1) ^ 2 / 2) -
        (a * x + b * y - 1) ^ 2 / 2 = a * b * (x - y) ^ 2 / 2 := by
      rw [show a = 1 - b by linarith]; ring
    linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]
  · simp only [Fin.mk_one, Fin.isValue, smul_eq_mul, twoQuad, one_ne_zero, ↓reduceIte]
    have hdiff : a * ((x + 1) ^ 2 / 2) + b * ((y + 1) ^ 2 / 2) -
        (a * x + b * y + 1) ^ 2 / 2 = a * b * (x - y) ^ 2 / 2 := by
      rw [show a = 1 - b by linarith]; ring
    linarith [show 0 ≤ a * b * (x - y) ^ 2 / 2 by positivity]

lemma twoQuad_opt : twoQuad.avgGrad 0 = 0 := by
  simp [FiniteSumProblem.avgGrad, twoQuad, Fin.sum_univ_two]

/-- Concrete `8.17` SVRG test: convex variance bound at `x = 2, x̃ = 1`. -/
example :
    (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖twoQuad.svrgGrad 2 1 i‖ ^ 2 ≤
      4 * (twoQuad.L : ℝ) * (twoQuad.avgObj 2 - twoQuad.avgObj 0) +
        4 * (twoQuad.L : ℝ) * (twoQuad.avgObj 1 - twoQuad.avgObj 0) :=
  twoQuad.svrg_avg_sq_norm_convex_le twoQuad_convex twoQuad_opt 2 1

/-- Concrete `8.17` SVRG test: multi-epoch geometric decay with `η = 1 / 10`, `m = 20`. -/
example (gap : ℕ → ℝ) (hnn : ∀ s, 0 ≤ gap s)
    (hepoch : ∀ s, gap (s + 1) ≤ (1 / 2 : ℝ) * gap s) (S : ℕ) :
    gap S ≤ ((1 * (1 / 10 : ℝ) * (1 - 2 * 1 * (1 / 10 : ℝ)) * (20 : ℝ))⁻¹ +
      2 * 1 * (1 / 10 : ℝ) / (1 - 2 * 1 * (1 / 10 : ℝ))) ^ S * gap 0 := by
  refine svrg_strongly_convex_linear_rate (μ_sc := 1) (L := 1) (η := 1 / 10) (m := 20)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hnn ?_ S
  intro s
  calc gap (s + 1) ≤ (1 / 2 : ℝ) * gap s := hepoch s
    _ ≤ _ * gap s := mul_le_mul_of_nonneg_right (by norm_num) (hnn s)

/-- Concrete `8.18` SAGA test: exact table Bregman potential average identity. -/
example (x : ℝ) (φ : Fin 2 → ℝ) :
    (2 : ℝ)⁻¹ * ∑ i : Fin 2, twoQuad.sagaBregmanPot (sagaTableUpdate φ x i) 0 =
      (1 - (2 : ℝ)⁻¹) * twoQuad.sagaBregmanPot φ 0 + (2 : ℝ)⁻¹ * twoQuad.avgBregman x 0 :=
  twoQuad.saga_table_bregman_avg x φ 0

/-- Concrete `8.18` SAGA test: convex variance bound against table potential. -/
example (x : ℝ) (φ : Fin 2 → ℝ) :
    (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖twoQuad.sagaGrad x φ i‖ ^ 2 ≤
      4 * (twoQuad.L : ℝ) * (twoQuad.avgObj x - twoQuad.avgObj 0) +
        4 * (twoQuad.L : ℝ) * twoQuad.sagaBregmanPot φ 0 :=
  twoQuad.saga_avg_sq_norm_convex_le twoQuad_convex twoQuad_opt x φ

/-- Concrete `8.19` SARAH test: multi-epoch strongly convex geometric decay. -/
example (gradSq gap : ℕ → ℝ) (hnn : ∀ s, 0 ≤ gradSq s)
    (hpl : ∀ s, 2 * (1 : ℝ) * gap s ≤ gradSq s)
    (hepoch : ∀ s, gradSq (s + 1) ≤ (2 / ((1 / 2 : ℝ) * (8 : ℝ))) * gap s) (S : ℕ) :
    gradSq S ≤ ((1 : ℝ) * (1 / 2 : ℝ) * (8 : ℝ))⁻¹ ^ S * gradSq 0 :=
  sarah_strongly_convex_linear_rate (by norm_num) (by norm_num) (by norm_num) hnn hpl hepoch S

/-- Concrete `8.20` SPIDER test: normalized step enforces `‖x_{t+1} - x_t‖ ≤ ε / L` everywhere. -/
example (x v : ℝ) : ‖twoQuad.spiderNormalizedStep (1 / 4) x v - x‖ ≤ 1 / 4 := by
  simpa [twoQuad] using twoQuad.norm_spiderNormalizedStep_sub_le (ε := 1 / 4) (by norm_num) x v

/-! ### Axiom checks for all 10 `@[main_result]` declarations -/

#print axioms svrg_strongly_convex_epoch_linear
#print axioms svrg_strongly_convex_linear_rate
#print axioms svrg_nonconvex_expected_gradient_sq_le
#print axioms saga_strongly_convex_linear_rate
#print axioms saga_nonconvex_expected_gradient_sq_le
#print axioms sarah_cond_exp_error_sq
#print axioms sarah_nonconvex_expected_gradient_sq_le
#print axioms sarah_strongly_convex_linear_rate
#print axioms spider_minibatch_variance_recursion
#print axioms spider_nonconvex_expected_gradient_sq_le

end OptimizationDynamicsTest.VarianceReductionChecked
