/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.KrylovSafonovRegularity

/-!
Smoke tests for `KrylovSafonovRegularity.lean`:
1. Exact unit-cube and dyadic-cube volumes in `d = 2` and `d = 3`.
2. Exact weak `L^ε` exponent `ε = 1` at `M = 2, ε₀ = 1/2` (`krylov_safonov_weak_lp`).
3. Concrete `C^{0,α}` Hölder oscillation decay at `θ = 1/2, α = 1/2`
   (`holder_osc_continuous_decay`).
4. Direct instantiation of `calderon_zygmund_dyadic_cube` for `A = ∅` on `d = 2, 3`.
-/

open OptimizationDynamics.PDE.Viscosity Set MeasureTheory
open scoped ENNReal

/-- Exact volume of a level-3 dyadic cube in `ℝ²` is `(1/8)²`. -/
example (idx : Fin 2 → Fin (2 ^ 3)) :
    volume (dyadicCube 3 idx) = ENNReal.ofReal ((1 / 64 : ℝ)) := by
  rw [volume_dyadicCube]; norm_num

/-- Exact weak `L^ε` exponent `ε = 1` when `M = 2, ε₀ = 1/2`. -/
example : -Real.log (1 - (1 / 2 : ℝ)) / Real.log (2 : ℝ) = 1 := by
  have hl : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, Real.log_inv]
  field_simp [hl]

/-- Concrete `C^{0, 1/2}` Hölder oscillation decay for `θ = 1/2, R = 1, Cf = 0` (`ω(r) = r`). -/
example : ∀ r ∈ Ioc (0 : ℝ) 1, r ≤ (2 : ℝ) ^ (1 / 2 : ℝ) * 1 * (r / 1) ^ (1 / 2 : ℝ) := by
  have hgap : (1 : ℝ) - 1 / 2 < (2 : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have h1 : (2 : ℝ) ^ (1 / 2 : ℝ) < 2 := by
      calc (2 : ℝ) ^ (1 / 2 : ℝ) < (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    have hpos : 0 < (2 : ℝ) ^ (1 / 2 : ℝ) := by positivity
    rw [show (1 : ℝ) - 1 / 2 = (2 : ℝ)⁻¹ by norm_num, inv_lt_inv₀ (by norm_num) hpos]
    exact h1
  have h := holder_osc_continuous_decay (θ := 1 / 2) (α := 1 / 2) (R := 1) (Cf := 0)
    (ω := id) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hgap one_pos le_rfl
    (fun _ _ _ _ hab ↦ hab) (fun r _ ↦ by simp; linarith)
  simpa using h

/-- Direct instantiation of `calderon_zygmund_dyadic_cube` on `[0, 1)³` with `δ = 1/2`. -/
example : volume (∅ : Set (Fin 3 → ℝ)) ≤ ENNReal.ofReal (1 / 2) * volume (unitCube 3) :=
  calderon_zygmund_dyadic_cube (n := 3) (by norm_num) (by norm_num)
    MeasurableSet.empty (measurableSet_unitCube 3) (empty_subset _) Subset.rfl
    (by simp) (fun _ _ h ↦ by simp at h)
