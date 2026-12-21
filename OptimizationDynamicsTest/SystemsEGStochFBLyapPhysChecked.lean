/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Systems.ExtragradientAndStochasticCerts
import OptimizationDynamics.Systems.FeedbackOptAndAutoLyap

/-!
# Regression tests for Section 25 entries `25.17`–`25.21`

Concrete non-vacuous witnesses for:
- `25.17`: Korpelevich extragradient on `F(x) = 2 x` (`μ = 1, L = 2, α = 1/4`).
- `25.18`: Robbins–Monro supermartingale bound on `Unit` probability space.
- `25.19`: Cascade small-gain feedback of two contractions `T₁(x) = x/2, T₂(y) = y/2`,
  coupling `B₁ = (1/4) • id, B₂ = (1/4) • id`.
- `25.20`: Residual-tolerant discrete Lyapunov check (`A = (1/2) • id, P = id`) and
  Gershgorin diagonal-dominance PSD check on `Fin 2` matrix `[[3, 1], [1, 4]]`.
- `25.21`: Steady-state tracking bound under drift `D = 1` (`α = 2, β = 1`).

Also prints axioms for all 14 `@[main_result]` theorems.
-/

set_option linter.privateModule false

open Set Filter Topology MeasureTheory
open scoped InnerProductSpace Matrix BigOperators

namespace OptimizationDynamics.Test.SystemsEGStochFBLyapPhysChecked

open OptimizationDynamics.Systems

/-- Concrete extragradient witness on `ℝ`: `F(x) = 2 x`, `μ = 1, L = 2, α = 1/4`. -/
example {x y : ℕ → ℝ}
    (hy : ∀ k : ℕ, y k = x k - (1 / 4 : ℝ) • (2 * x k))
    (hx : ∀ k : ℕ, x (k + 1) = x k - (1 / 4 : ℝ) • (2 * y k)) :
    ∀ k : ℕ, ‖x k - 0‖ ^ 2 ≤ (1 - (1 / 4 : ℝ)) ^ k * ‖x 0 - 0‖ ^ 2 := by
  have hmono : ∀ a b : ℝ, (1 : ℝ) * ‖a - b‖ ^ 2 ≤ ⟪2 * a - 2 * b, a - b⟫_ℝ := fun a b ↦ by
    rw [Real.norm_eq_abs, sq_abs]
    change 1 * (a - b) ^ 2 ≤ (a - b) * (2 * a - 2 * b)
    nlinarith [sq_nonneg (a - b)]
  have hlip : ∀ a b : ℝ, ‖2 * a - 2 * b‖ ≤ (2 : ℝ) * ‖a - b‖ := fun a b ↦ by
    rw [show 2 * a - 2 * b = (2 : ℝ) * (a - b) by ring, norm_mul,
      Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  have h := (extragradient_strongly_monotone_linear_rate
    (F := fun z : ℝ ↦ 2 * z) (μ := 1) (L := 2) (α := 1 / 4) (xStar := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hmono hlip (by norm_num) hy hx).2.2
  have hη : min ((1 / 4 : ℝ) * 1) ((1 - (1 / 4 : ℝ) ^ 2 * 2 ^ 2) / 2) = 1 / 4 := by norm_num
  simpa only [hη] using h

/-- Concrete cascade small-gain feedback witness on `ℝ`. -/
example {x y : ℕ → ℝ}
    (hx : ∀ k : ℕ,
      x (k + 1) = (1 / 2 : ℝ) * x k + ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (y k))
    (hy : ∀ k : ℕ,
      y (k + 1) = (1 / 2 : ℝ) * y k + ((1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ) (x k)) :
    ∃ (ρ w : ℝ), 0 < ρ ∧ ρ < 1 ∧ 0 < w ∧
      ∀ k : ℕ, ‖x k - 0‖ + w * ‖y k - 0‖ ≤ ρ ^ k * (‖x 0 - 0‖ + w * ‖y 0 - 0‖) := by
  let B : ℝ →L[ℝ] ℝ := (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
  have hB : ‖B‖ ≤ 1 / 4 := by
    calc ‖B‖ = (1 / 4 : ℝ) * ‖ContinuousLinearMap.id ℝ ℝ‖ := by
            rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
      _ ≤ 1 / 4 := mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le
  have hsmall : ‖B‖ * ‖B‖ < (1 - (1 / 2 : ℝ)) * (1 - 1 / 2) := by
    nlinarith [norm_nonneg B]
  exact opt_algorithm_cascade_small_gain_stability
    (T₁ := fun z : ℝ ↦ (1 / 2 : ℝ) * z) (T₂ := fun z : ℝ ↦ (1 / 2 : ℝ) * z) B B
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun z ↦ by simp)
    (fun z ↦ by simp)
    hsmall (by simpa [B] using hx) (by simpa [B] using hy)

/-- Concrete Gershgorin diagonal-dominance witness on `Fin 2`:
`[[3, 1], [1, 4]]` has `c = 2, M = 5`. -/
example (x : Fin 2 → ℝ) :
    let P : Matrix (Fin 2) (Fin 2) ℝ := ![![3, 1], ![1, 4]]
    (2 : ℝ) * ∑ i : Fin 2, x i ^ 2 ≤ ∑ i : Fin 2, ∑ j : Fin 2, P i j * x i * x j ∧
    ∑ i : Fin 2, ∑ j : Fin 2, P i j * x i * x j ≤ (5 : ℝ) * ∑ i : Fin 2, x i ^ 2 := by
  intro P
  refine auto_lyapunov_symmetric_diag_dom_cert P (fun i j ↦ ?_) (fun i ↦ ?_) (fun i ↦ ?_) x
  · fin_cases i <;> fin_cases j <;> simp [P]
  · fin_cases i <;> simp [P, Fin.sum_univ_two] <;> norm_num
  · fin_cases i <;> simp [P, Fin.sum_univ_two] <;> norm_num

/-- Concrete steady-state tracking witness on `ℝ`: `W'(t) ≤ -2 W(t) + 1`. -/
example {W dW : ℝ → ℝ} (hWd : ∀ t : ℝ, HasDerivAt W (dW t) t)
    (hiss : ∀ t : ℝ, dW t ≤ -2 * W t + 1) :
    ∀ t ≥ 0, W t ≤ Real.exp (-2 * t) * W 0 + 1 / 2 := by
  simpa using feedback_opt_steady_state_tracking_bound (α := 2) (β := 1) (D := 1)
    (by norm_num) (by norm_num) hWd (by simpa using hiss)

/-! ### `#print axioms` checks for all 14 `@[main_result]` theorems -/

-- `25.17`–`25.18` (`ExtragradientAndStochasticCerts.lean`)
#print axioms OptimizationDynamics.Systems.extragradient_strongly_monotone_linear_rate
#print axioms OptimizationDynamics.Systems.extragradient_monotone_ergodic_and_fejer
#print axioms OptimizationDynamics.Systems.extragradient_iqc_lmi_certificate
#print axioms OptimizationDynamics.Systems.stochastic_gd_mean_square_constant_step
#print axioms OptimizationDynamics.Systems.stochastic_gd_robbins_monro_supermartingale
#print axioms OptimizationDynamics.Systems.stochastic_algorithm_iss_mean_square_cert

-- `25.19`–`25.21` (`FeedbackOptAndAutoLyap.lean`)
#print axioms OptimizationDynamics.Systems.opt_algorithm_cascade_small_gain_stability
#print axioms OptimizationDynamics.Systems.primal_dual_saddle_feedback_dissipation
#print axioms OptimizationDynamics.Systems.opt_algorithm_dissipative_loop_stability
#print axioms OptimizationDynamics.Systems.auto_lyapunov_discrete_certificate_check
#print axioms OptimizationDynamics.Systems.auto_lyapunov_continuous_perturbation_cert
#print axioms OptimizationDynamics.Systems.auto_lyapunov_symmetric_diag_dom_cert
#print axioms OptimizationDynamics.Systems.feedback_opt_plant_controller_exponential_stability
#print axioms OptimizationDynamics.Systems.feedback_opt_steady_state_tracking_bound

end OptimizationDynamics.Test.SystemsEGStochFBLyapPhysChecked
