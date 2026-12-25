/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.SQPAndTrustRegion

/-!
# Regression tests for trust-region global convergence and SQP quadratic decay

Exercises `cauchy_point_decrease`, `trust_region_liminf_grad_zero`, and `sqp_r_quadratic_decay`.
-/

open OptimizationDynamics.Dynamics.SQPTrustRegion

section SQPAndTrustRegionTests

/-- Cauchy decrease on `m(s) = 1 + 2 s + (1 / 2) s²` with `Δ = 1`. -/
example :
    let B := ContinuousLinearMap.id ℝ ℝ
    let α := min (1 / ‖(2 : ℝ)‖) (1 / (1 + ‖B‖))
    ‖(-α) • (2 : ℝ)‖ ≤ 1 ∧
    (1 / 2 : ℝ) * ‖(2 : ℝ)‖ * min 1 (‖(2 : ℝ)‖ / (1 + ‖B‖)) ≤
      trModel 1 2 B 0 - trModel 1 2 B ((-α) • 2) :=
  cauchy_point_decrease 1 (ContinuousLinearMap.id ℝ ℝ) one_pos (by norm_num)

/-- Quadratic decay `e_{k+1} ≤ e_k²` with `e_0 = 1/2` gives `e_3 ≤ (1/2)^8`. -/
example {e : ℕ → ℝ} (he : ∀ k, 0 ≤ e k) (h0 : e 0 = 1 / 2)
    (hrec : ∀ k, e (k + 1) ≤ 1 * (e k) ^ 2) :
    e 3 ≤ (1 / 2 : ℝ) ^ 8 := by
  have h := sqp_r_quadratic_decay one_pos.le he hrec 3
  rw [h0] at h
  norm_num at h ⊢
  exact h

end SQPAndTrustRegionTests
