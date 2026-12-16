/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Complexity.Precision.RationalOrderedProx

/-! Regression checks include actual rational output and an endpoint code. -/

open OptimizationDynamics.BernoulliQuantization

example : divergence (4489 / 40210 : ℝ) (169 / 1538) ≤ 1 / 4096 := by
  have h := divergence_squareOdds_le (u := (67 / 256 : ℝ)) (w := (13 / 50 : ℝ))
    (h := (1 / 256 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inr (Or.inr (by norm_num)))
  norm_num [squareOdds] at h
  exact h

example : divergence (0 : ℝ) (1 / 16769026) ≤ 1 / 262144 := by
  have h := divergence_squareOdds_le (u := (0 : ℝ)) (w := (1 / 4096 : ℝ))
    (h := (1 / 2048 : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (Or.inl rfl)
  norm_num [squareOdds] at h
  exact h
