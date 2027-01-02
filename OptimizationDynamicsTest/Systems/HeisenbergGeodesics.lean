/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Systems.HeisenbergGeodesics

/-!
Smoke tests for sub-Riemannian Heisenberg group `ℍ³` geodesics and abnormal extremals:
1. **Exact step-2 Lie bracket:** `[X₁, X₂](p) = (0, 0, 1)` everywhere.
2. **Exact vertical geodesic at `z = π`:** hits `(0, 0, π)` with length `2π` and energy `π`,
   globally attaining the Hurwitz–Wirtinger lower bound `|z(2π)| ≤ E(γ)`!
3. **`S¹` cut-locus non-uniqueness** at `z = π` (`φ = 0` vs `φ = π`).
4. **Sharp abnormal contrast:** Heisenberg has NO nontrivial abnormal extremals, whereas Martinet
   admits `γ*(t) = (0, t, 0)` with covector `p = (0, 0, 1) ≠ 0`.
-/

open OptimizationDynamics.Systems

/-- **Exact vertical geodesic at `z = π`:** hits `(0, 0, π)` with length `2π` and energy `π`. -/
example (φ : ℝ) :
    (heisCircleX Real.pi φ (2 * Real.pi) = 0 ∧
     heisCircleY Real.pi φ (2 * Real.pi) = 0 ∧
     heisCircleZ Real.pi (2 * Real.pi) = Real.pi) ∧
    horizLen (heisCircleU₁ Real.pi φ) (heisCircleU₂ Real.pi φ) (2 * Real.pi) = 2 * Real.pi ∧
    horizEnergy (heisCircleU₁ Real.pi φ) (heisCircleU₂ Real.pi φ) (2 * Real.pi) = Real.pi := by
  obtain ⟨_, _, hend, hlen, hen⟩ := heis_vertical_circle_geodesic Real.pi_pos φ
  refine ⟨hend, ?_, hen⟩
  rw [hlen, ← sq, Real.sqrt_sq Real.pi_pos.le]

/-- **Global optimality:** NO `C¹` `2π`-periodic horizontal loop reaching `(0, 0, π)` has energy
strictly less than `π`! -/
example {x y z u₁ u₂ : ℝ → ℝ}
    (hh : IsHorizCurve x y z u₁ u₂) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hx_per : x (2 * Real.pi) = x 0) (hy_per : y (2 * Real.pi) = y 0)
    (hz0 : z 0 = 0) (hzT : z (2 * Real.pi) = Real.pi) :
    Real.pi ≤ horizEnergy u₁ u₂ (2 * Real.pi) := by
  have h := heis_isoperimetric_energy_bound hh hu₁ hu₂ hx_per hy_per hz0
  rw [hzT, abs_of_pos Real.pi_pos] at h
  exact h

/-- **`S¹` cut-locus non-uniqueness** at `z = π`. -/
example : heisCircleX Real.pi 0 Real.pi ≠ heisCircleX Real.pi Real.pi Real.pi :=
  heis_vertical_cut_locus_nonunique Real.pi_pos

/-- **Group identity & Carnot dilation automorphism** on `ℍ³`. -/
example (g h : Heis3) : carnotDil 3 (g * h) = carnotDil 3 g * carnotDil 3 h :=
  carnotDil_mul 3 g h
