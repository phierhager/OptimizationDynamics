/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial
import OptimizationDynamics.Meta.Provenance

/-! # Tests for focusing NLS Glassey virial identity and finite-time blow-up -/

open OptimizationDynamics.PDE.Hyperbolic.NLSGlasseyVirial

-- 2D mass-critical cubic NLS (`d = 2, p = 3`): virial defect vanishes identically!
example {s : ℝ} (hs : 0 ≤ s) :
    (2 : ℝ) * s ^ (((3 : ℝ) - 1) / 2) * s -
      ((2 : ℝ) + 2) * ((2 / ((3 : ℝ) + 1)) * s ^ (((3 : ℝ) + 1) / 2)) = 0 := by
  have h := nls_power_virial_defect (d := 2) (p := 3) (by norm_num) hs
  norm_num at h ⊢
  exact h

-- 3D mass-supercritical cubic NLS / Gross–Pitaevskii (`d = 3, p = 3`): defect = `½ s² ≥ 0`!
example {s : ℝ} (hs : 0 ≤ s) :
    (3 : ℝ) * s ^ (((3 : ℝ) - 1) / 2) * s -
      ((3 : ℝ) + 2) * ((2 / ((3 : ℝ) + 1)) * s ^ (((3 : ℝ) + 1) / 2)) =
      (1 / 2 : ℝ) * s ^ (2 : ℝ) := by
  have h := nls_power_virial_defect (d := 3) (p := 3) (by norm_num) hs
  norm_num at h ⊢
  exact h

-- Exact Glassey sharp blow-up time check: `V₀ = 1, V₀' = 0, E₀ = -1/8` ⇒ `T* = 1`.
example :
    ((0 : ℝ) + Real.sqrt ((0 : ℝ) ^ 2 - 32 * (-1 / 8 : ℝ) * 1)) /
      (16 * (-(-1 / 8 : ℝ))) = 1 := by
  have h4 : (0 : ℝ) ^ 2 - 32 * (-1 / 8 : ℝ) * 1 = (2 : ℝ) ^ 2 := by norm_num
  rw [h4, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num
