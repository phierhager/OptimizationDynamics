/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring.RingNF

/-!
# Comparing two constant time meshes

The discrete comparison principle is used for resolvent iterations and metric
minimizing movements. Its comparison function separates the difference in
elapsed times from the mesh error.
-/

public section

namespace OptimizationDynamics

/-- A two-parameter squared-distance recurrence is bounded by the squared
difference in elapsed times plus the sum of the time-step variances. -/
theorem le_sq_elapsedTime_add_meshError {D : ℕ → ℕ → ℝ} {M h k : ℝ}
    (hM : 0 ≤ M) (hh : 0 < h) (hk : 0 < k)
    (hleft : ∀ i, D i 0 ≤ M * ((i : ℝ) * h) ^ 2)
    (hright : ∀ j, D 0 j ≤ M * ((j : ℝ) * k) ^ 2)
    (hstep : ∀ i j, (h + k) * D (i + 1) (j + 1) ≤ k * D i (j + 1) + h * D (i + 1) j)
    (i j : ℕ) :
    D i j ≤ M * (((i : ℝ) * h - (j : ℝ) * k) ^ 2 + (i : ℝ) * h ^ 2 + (j : ℝ) * k ^ 2) := by
  let Q : ℕ → ℕ → ℝ := fun m n ↦
    (((m : ℝ) * h - (n : ℝ) * k) ^ 2 + (m : ℝ) * h ^ 2 + (n : ℝ) * k ^ 2)
  change _ ≤ M * Q i j
  have hextra (a : ℝ) (n : ℕ) : M * ((n : ℝ) * a) ^ 2 ≤
      M * (((n : ℝ) * a) ^ 2 + (n : ℝ) * a ^ 2) :=
    mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _))) hM
  induction i generalizing j with
  | zero => simpa [Q] using (hright j).trans (hextra k j)
  | succ i hi =>
    induction j with
    | zero => simpa [Q] using (hleft (i + 1)).trans (hextra h (i + 1))
    | succ j hj =>
      have hrec : k * Q i (j + 1) + h * Q (i + 1) j = (h + k) * Q (i + 1) (j + 1) := by
        simp only [Q, Nat.cast_add, Nat.cast_one]
        ring
      apply le_of_mul_le_mul_left _ (add_pos hh hk)
      calc
        _ ≤ k * D i (j + 1) + h * D (i + 1) j := hstep i j
        _ ≤ k * (M * Q i (j + 1)) + h * (M * Q (i + 1) j) :=
          add_le_add (mul_le_mul_of_nonneg_left (hi _) hk.le) (mul_le_mul_of_nonneg_left hj hh.le)
        _ = _ := by
          rw [show k * (M * Q i (j + 1)) + h * (M * Q (i + 1) j) =
            M * (k * Q i (j + 1) + h * Q (i + 1) j) by ring, hrec]
          ring

end OptimizationDynamics
