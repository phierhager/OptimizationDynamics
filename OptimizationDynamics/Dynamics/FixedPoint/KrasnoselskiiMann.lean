/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Krasnosel'skiĭ–Mann iteration

The next point is the segment combination `(1 - θ n) • x n + θ n • T (x n)`. In a Hilbert space,
the decrease in squared distance to a fixed point controls the squared fixed-point residual.

## References

* [bauschke2017], Krasnosel'skiĭ–Mann iteration.
-/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Krasnosel'skiĭ–Mann iteration of `T` from `x₀` with relaxation sequence `θ`. -/
def krasnoselskiiMann (T : H → H) (θ : ℕ → ℝ) (x₀ : H) : ℕ → H
  | 0 => x₀
  | n + 1 => (1 - θ n) • krasnoselskiiMann T θ x₀ n + θ n • T (krasnoselskiiMann T θ x₀ n)

variable {T : H → H} {θ : ℕ → ℝ} {x₀ x p : H} {a : ℝ}

@[simp]
theorem krasnoselskiiMann_zero : krasnoselskiiMann T θ x₀ 0 = x₀ := rfl

theorem krasnoselskiiMann_succ (n : ℕ) :
    krasnoselskiiMann T θ x₀ (n + 1) =
      (1 - θ n) • krasnoselskiiMann T θ x₀ n + θ n • T (krasnoselskiiMann T θ x₀ n) := rfl

/-- Full relaxation is Picard iteration. -/
theorem krasnoselskiiMann_one (n : ℕ) : krasnoselskiiMann T (fun _ ↦ 1) x₀ n = T^[n] x₀ := by
  induction n with
  | zero => rfl
  | succ n ih => simp [krasnoselskiiMann_succ, ih, Function.iterate_succ_apply']

/-- The one-step Fejér inequality for a Mann relaxation of a nonexpansive map. -/
theorem norm_mannStep_sub_sq_add_le (hT : LipschitzWith 1 T) (hp : T p = p)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ‖(1 - a) • x + a • T x - p‖ ^ 2 + a * (1 - a) * ‖x - T x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
  have hlip : ‖T x - p‖ ≤ ‖x - p‖ := by simpa [dist_eq_norm, hp] using hT.dist_le_mul x p
  let d := x - p
  let e := T x - p
  have h₁ : (1 - a) • x + a • T x - p = (1 - a) • d + a • e := by dsimp [d, e]; module
  have h₂ : x - T x = d - e := by dsimp [d, e]; abel
  rw [h₁, h₂, norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg (sub_nonneg.mpr ha'), Real.norm_of_nonneg ha]
  change _ ≤ ‖d‖ ^ 2
  have h := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hlip
  change ‖e‖ ^ 2 ≤ ‖d‖ ^ 2 at h
  nlinarith [mul_le_mul_of_nonneg_left h ha]

/-- The fixed-point residual does not increase in a Mann step. -/
theorem norm_mannStep_sub_apply_le (hT : LipschitzWith 1 T) (ha : 0 ≤ a) (ha' : a ≤ 1) :
    let y := (1 - a) • x + a • T x
    ‖y - T y‖ ≤ ‖x - T x‖ := by
  dsimp only
  set y := (1 - a) • x + a • T x
  have hlip : ‖T x - T y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hT.dist_le_mul x y
  have h₁ : y - T x = (1 - a) • (x - T x) := by dsimp [y]; module
  have h₂ : x - y = a • (x - T x) := by dsimp [y]; module
  calc
    ‖y - T y‖ = ‖(y - T x) + (T x - T y)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖y - T x‖ + ‖T x - T y‖ := norm_add_le _ _
    _ ≤ ‖y - T x‖ + ‖x - y‖ := add_le_add (le_refl _) hlip
    _ = ‖x - T x‖ := by
      rw [h₁, h₂, norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha'),
        Real.norm_of_nonneg ha]
      ring

end OptimizationDynamics
