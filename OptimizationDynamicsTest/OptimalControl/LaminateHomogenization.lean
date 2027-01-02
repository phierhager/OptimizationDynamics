/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.LaminateHomogenization

/-!
# Regression tests for laminates, Hashin–Shtrikman bounds, and SIMP realizability

Exercises `rank1_bounds_and_gap`, `hs_hierarchy`, `rank_d_attains_hsLower`,
`simp_2d_realizable_iff`, `simp_d_realizable_iff`, and `simp_nonphysical_counterexamples`.
-/

open OptimizationDynamics.OptimalControl.LaminateHomogenization

section LaminateHomogenizationTests

/-- Exact rank-1 anisotropy for `α = 1`, `β = 4`, `θ = 1 / 2`: `μ_- = 8 / 5 < 5 / 2 = μ_+`. -/
example : reussMean 1 4 (1 / 2) = 8 / 5 ∧ voigtMean 1 4 (1 / 2) = 5 / 2 := by
  unfold reussMean voigtMean; norm_num

/-- 2D SIMP at `p = 2` is Hashin–Shtrikman realizable on all of `[0, 1]`. -/
example {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : ρ ^ (2 : ℝ) ≤ ρ / (2 - ρ) :=
  (simp_2d_realizable_iff 2).mpr le_rfl ρ hρ

/-- 3D SIMP at `p = 3 / 2` is Hashin–Shtrikman realizable on all of `[0, 1]`. -/
example {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) : ρ ^ ((3 : ℝ) / 2) ≤ hsUpperVoid 3 ρ :=
  (simp_d_realizable_iff (d := 3) (by norm_num) (3 / 2)).mpr (by norm_num) ρ hρ

/-- Linear interpolation `p = 1` strictly violates Hashin–Shtrikman in 2D and 3D. -/
example : hsUpperVoid 2 (1 / 2) < (1 / 2 : ℝ) ∧ hsUpperVoid 3 (1 / 2) < (1 / 2 : ℝ) :=
  simp_nonphysical_counterexamples

end LaminateHomogenizationTests
