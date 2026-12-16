/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Precision.Certificates

/-!
# Precision lost by scalarizing orthogonal errors

For a deterministic transient of length `1 - 2⁻²ᵏ` and one orthogonal error
channel of radius `2⁻ᵇ`, the exact squared error needs precisely `k` bits.
The triangle bound needs precisely `2 * k` bits. Thus the loss in required
precision is unbounded even with two coordinates and one scalar error.

These are inequalities for the squared Euclidean norm and its triangle bound.
The computational note supplies their vector realization. This elementary
family was derived for the project; mathematical priority has not been checked.
-/

public section

namespace OptimizationDynamics.Precision

/-- Exact precision frontiers for an orthogonal transient and one error channel.
The first pair characterizes the least feasible precision for the squared
Euclidean error. The second pair characterizes the triangle-bound budget. -/
theorem scalarization_precision_gap (k : ℕ) :
    ((1 - bitScale (2 * k)) ^ 2 + bitScale k ^ 2 ≤ 1 ∧
      ∀ b < k, 1 < (1 - bitScale (2 * k)) ^ 2 + bitScale b ^ 2) ∧
    ((1 - bitScale (2 * k)) + bitScale (2 * k) ≤ 1 ∧
      ∀ b < 2 * k, 1 < (1 - bitScale (2 * k)) + bitScale b) := by
  have hs : bitScale (2 * k) = bitScale k ^ 2 := by
    rw [two_mul, bitScale_add]
    ring
  have hpos := bitScale_pos (2 * k)
  have hle : bitScale (2 * k) ≤ 1 := by
    have h := bitScale_strictAnti.antitone (Nat.zero_le (2 * k))
    simpa [bitScale] using h
  refine ⟨⟨?_, ?_⟩, ⟨by linarith, ?_⟩⟩
  · nlinarith [mul_nonneg hpos.le (sub_nonneg.mpr hle)]
  · intro b hb
    have hstep := bitScale_strictAnti.antitone (show b + 1 ≤ k by omega)
    rw [bitScale_succ] at hstep
    have hrad : 2 * bitScale k ≤ bitScale b := by linarith
    have hsq := mul_self_le_mul_self
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (bitScale_pos k).le) hrad
    nlinarith
  · intro b hb
    have h := bitScale_strictAnti hb
    linarith

end OptimizationDynamics.Precision
