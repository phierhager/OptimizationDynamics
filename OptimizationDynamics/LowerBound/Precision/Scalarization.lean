/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Complexity.Precision.Certificates
import Mathlib.Analysis.Complex.Order

/-!
# Precision lost by scalarizing orthogonal errors

For a deterministic transient of length `1 - 2⁻²ᵏ` and one orthogonal error
channel of radius `2⁻ᵇ`, the exact squared error needs precisely `k` bits.
The triangle bound needs precisely `2 * k` bits. Thus the loss in required
precision is unbounded even with two coordinates and one scalar error.

These are inequalities for the squared Euclidean norm and its triangle bound.
The computational note supplies their vector realization. This elementary
family was derived for the project; mathematical priority has not been checked.
The two-channel example also separates linear directional certificates from
a stronger squared-error certificate for integer precision.
-/

public section

open scoped BigOperators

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

/-- Linear directional certificates cannot prove a two-bit optimum in the
orthogonal two-channel instance with tolerance `27/25`. The hypotheses on
`a` and `b` are just the scalar certificate inequalities at levels zero and
one; the conclusion holds for every finite family of unit-ball directions. -/
theorem two_channel_linear_certificate_le_one {κ : Type*} [Fintype κ]
    (x y weight : κ → ℝ) (a b : ℝ)
    (hunit : ∀ j, (x j) ^ 2 + (y j) ^ 2 ≤ 1) (hw : ∀ j, 0 ≤ weight j)
    (ha0 : a ≤ ∑ j, weight j * |x j|)
    (ha1 : a ≤ 1 + (∑ j, weight j * |x j|) / 2)
    (hb0 : b ≤ ∑ j, weight j * |y j|)
    (hb1 : b ≤ 1 + (∑ j, weight j * |y j|) / 2) :
    a + b - (27 / 25 : ℝ) * (∑ j, weight j) ≤ 1 := by
  have hdir (j : κ) : (3 / 4 : ℝ) * (|x j| + |y j|) ≤ 27 / 25 := by
    have hsq : (|x j| + |y j|) ^ 2 ≤ 2 := by
      nlinarith [hunit j, sq_nonneg (|x j| - |y j|), sq_abs (x j), sq_abs (y j)]
    nlinarith [sq_nonneg (|x j| + |y j| - (36 / 25 : ℝ))]
  have hsupport :
      (3 / 4 : ℝ) * ((∑ j, weight j * |x j|) + (∑ j, weight j * |y j|)) ≤
        (27 / 25 : ℝ) * (∑ j, weight j) := by
    calc
      _ = ∑ j, weight j * ((3 / 4 : ℝ) * (|x j| + |y j|)) := by
        rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ ≤ ∑ j, weight j * (27 / 25 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hdir j) (hw j)
      _ = _ := by rw [← Finset.sum_mul]; ring
  linarith

private theorem squared_coordinate_lower_bound (b : ℕ) :
    (4 / 3 : ℝ) ≤ (b : ℝ) + (4 / 3 : ℝ) * bitScale b ^ 2 := by
  cases b with
  | zero => norm_num [bitScale]
  | succ b =>
    cases b with
    | zero => norm_num [bitScale]
    | succ b =>
      have hb : (2 : ℝ) ≤ ((b + 1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show 2 ≤ b + 1 + 1 by omega)
      change (4 / 3 : ℝ) ≤ ((b + 1 + 1 : ℕ) : ℝ) +
        (4 / 3 : ℝ) * bitScale (b + 1 + 1) ^ 2
      nlinarith [sq_nonneg (bitScale (b + 1 + 1))]

/-- A squared-error certificate proves the two-bit lower bound that all the
linear directional certificates above miss. Its rational dual value is
`2084/1875 > 1`; the schedule `(1,1)` is feasible. -/
theorem two_channel_squared_certificate_cost_lower_bound (b c : ℕ)
    (herror : bitScale b ^ 2 + bitScale c ^ 2 ≤ (27 / 25 : ℝ) ^ 2) : 2 ≤ b + c := by
  have hreal : (1 : ℝ) < (b : ℝ) + (c : ℝ) := by
    nlinarith [squared_coordinate_lower_bound b, squared_coordinate_lower_bound c]
  have hnat : 1 < b + c := by exact_mod_cast hreal
  omega

end OptimizationDynamics.Precision
