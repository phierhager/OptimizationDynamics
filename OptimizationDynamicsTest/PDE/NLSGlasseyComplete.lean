/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyComplete
import OptimizationDynamics.Meta.Provenance

/-! # Tests for end-to-end focusing NLS Glassey–Kavian blow-up on star-shaped boxes -/

open OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyComplete

-- 2D & 3D cubic NLS (`p = 3`): high-amplitude profile with `G = 1, P = 1` has `E(A φ) < 0`
-- whenever `A > √2` (exact threshold `((3 + 1) * 1 / (2 * 1))^(1 / 2) = √2`).
example {A : ℝ} (hA : Real.sqrt 2 < A) :
    (1 / 2 : ℝ) * (A ^ 2 * 1) - (1 / ((3 : ℝ) + 1)) * (A ^ ((3 : ℝ) + 1) * 1) < 0 := by
  have hA_pos : 0 < A := lt_trans (Real.sqrt_pos.mpr (by norm_num)) hA
  refine nls_negative_energy_high_amplitude (p := 3) (G := 1) (P := 1)
    (by norm_num) (by norm_num) (by norm_num) hA_pos ?_
  have hthr : (((3 : ℝ) + 1) * 1 / (2 * 1)) ^ (1 / ((3 : ℝ) - 1)) = Real.sqrt 2 := by
    rw [Real.sqrt_eq_rpow]; norm_num
  rwa [hthr]

-- Quintic NLS (`p = 5`): exact negative-energy threshold `A > 3^(1/4)` for `G = 1, P = 1`.
example {A : ℝ} (hA : (3 : ℝ) ^ (1 / 4 : ℝ) < A) :
    (1 / 2 : ℝ) * (A ^ 2 * 1) - (1 / ((5 : ℝ) + 1)) * (A ^ ((5 : ℝ) + 1) * 1) < 0 := by
  have hA_pos : 0 < A := lt_trans (Real.rpow_pos_of_pos (by norm_num) _) hA
  refine nls_negative_energy_high_amplitude (p := 5) (G := 1) (P := 1)
    (by norm_num) (by norm_num) (by norm_num) hA_pos ?_
  have hthr : (((5 : ℝ) + 1) * 1 / (2 * 1)) ^ (1 / ((5 : ℝ) - 1)) = (3 : ℝ) ^ (1 / 4 : ℝ) := by
    norm_num
  rwa [hthr]
