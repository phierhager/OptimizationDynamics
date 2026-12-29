/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.GeneralCrandallIshii

/-!
Smoke test for the full Crandall–Ishii–Lions Theorem 3.2 (`crandall_ishii_theorem_general`)
on a **bounded, genuinely non-semiconvex AND non-`C¹`** pair on `ℝ¹`:
- `u(x) := max (-1) (-|x₀|)` (bounded `|u| ≤ 1`, continuous hence u.s.c., **NOT** semiconvex —
  has a strict downward corner at `x₀ = 0`!).
- `v(y) := min 1 |y₀|` (bounded `|v| ≤ 1`, continuous hence l.s.c., **NOT** semiconcave —
  has a strict upward corner at `y₀ = 0`!).
Neither `CrandallIshiiLemma.lean` (`C^{1,1}`) nor `AlexandrovCrandallIshii.lean` (semiconvex)
can apply directly to `(u, v)`!
-/

open OptimizationDynamics.PDE.Viscosity

example :
    ∃ (X Y : Matrix (Fin 1) (Fin 1) ℝ),
      memSuperjet2Closure (fun x : Fin 1 → ℝ ↦ max (-1) (-|x 0|)) 0 0 X ∧
      memSubjet2Closure (fun y : Fin 1 → ℝ ↦ min 1 |y 0|) 0 0 Y ∧
      (Matrix.fromBlocks ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) (-((3 : ℝ) • 1))
          (-((3 : ℝ) • 1)) ((3 : ℝ) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (X + (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef ∧
      ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) - Y).PosSemidef ∧
      (Y - X).PosSemidef := by
  have hu_bd : ∀ x : Fin 1 → ℝ, |max (-1 : ℝ) (-|x 0|)| ≤ 1 := fun x ↦ by
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num) (by linarith [abs_nonneg (x 0)])
  have hv_bd : ∀ y : Fin 1 → ℝ, |min (1 : ℝ) (|y 0|)| ≤ 1 := fun y ↦ by
    rw [abs_le]; constructor
    · exact (by norm_num : (-1 : ℝ) ≤ 0).trans (le_min (by norm_num) (abs_nonneg _))
    · exact min_le_left _ _
  have hu_c : Continuous (fun x : Fin 1 → ℝ ↦ max (-1 : ℝ) (-|x 0|)) :=
    continuous_const.max (continuous_abs.comp (continuous_apply 0)).neg
  have hv_c : Continuous (fun y : Fin 1 → ℝ ↦ min (1 : ℝ) |y 0|) :=
    continuous_const.min (continuous_abs.comp (continuous_apply 0))
  have hmax : ∀ x y : Fin 1 → ℝ,
      max (-1 : ℝ) (-|x 0|) - min (1 : ℝ) |y 0| - (1 / 2 : ℝ) * euclSq (x - y) ≤
      max (-1 : ℝ) (-|(0 : Fin 1 → ℝ) 0|) - min (1 : ℝ) |(0 : Fin 1 → ℝ) 0| -
        (1 / 2 : ℝ) * euclSq ((0 : Fin 1 → ℝ) - 0) := fun x y ↦ by
    have h1 : max (-1 : ℝ) (-|x 0|) ≤ 0 := max_le (by norm_num) (by linarith [abs_nonneg (x 0)])
    have h2 : 0 ≤ min (1 : ℝ) |y 0| := le_min (by norm_num) (abs_nonneg _)
    have h0 : euclSq (0 : Fin 1 → ℝ) = 0 := by simp [euclSq]
    simp only [Pi.zero_apply, abs_zero, neg_zero, sub_self, h0, mul_zero,
      max_eq_right (by norm_num : (-1 : ℝ) ≤ 0), min_eq_right (by norm_num : (0 : ℝ) ≤ 1)]
    linarith [euclSq_nonneg (x - y)]
  obtain ⟨X, Y, h1, h2, h3, h4, h5, h6⟩ :=
    crandall_ishii_theorem_general (M := 1) (α := 1) (δ := 1)
      zero_le_one one_pos one_pos hu_bd hv_bd hu_c.upperSemicontinuous hv_c.lowerSemicontinuous hmax
  norm_num at h1 h2 h3 h4 h5 h6
  exact ⟨X, Y, h1, h2, by convert h3, by convert h4, by convert h5, h6⟩
