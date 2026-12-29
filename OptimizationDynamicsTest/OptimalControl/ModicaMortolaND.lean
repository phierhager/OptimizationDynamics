/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.ModicaMortolaND

/-!
# Regression tests for multidimensional Modica–Mortola Γ-convergence

Instantiates `ModicaMortolaND` on concrete 2D and 3D boxes:
1. Unit square `[0, 1]²` with vertical interface `{x₀ = 1/2}` → limit `4 / 3`,
2. Rectangle `[0, 2] × [0, 3]` with horizontal interface `{x₁ = 1}` → limit `8 / 3`,
3. Unit cube `[0, 1]³` with planar interface `{x₂ = 1/2}` → limit `4 / 3` + exact
   exponential gap bound `≤ 8 * exp(-1 / ε)`.
-/

open Set Filter
open scoped Topology
open OptimizationDynamics.OptimalControl.ModicaMortola1D
open OptimizationDynamics.OptimalControl.ModicaMortolaND

section ModicaMortolaNDTests

/-- Unit square `[0, 1]²`, interface `{x₀ = 1/2}`: exact energy limit `4 / 3`. -/
example {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ mmEnergyND (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) (ε k)
      (tanhPlanarND 0 (1 / 2) (ε k))) atTop (𝓝 (4 / 3)) := by
  have h := mm_planar_energy_tendsto_nd (n := 1) (a := fun _ ↦ 0) (b := fun _ ↦ 1)
    (fun _ ↦ by norm_num) 0 (x₀ := 1 / 2) (by norm_num) hε_pos hε_lim
  have hA : mmSliceArea (fun _ : Fin 2 ↦ (0 : ℝ)) (fun _ ↦ 1) 0 = 1 := by
    unfold mmSliceArea; simp
  simpa [hA, mmSurfaceTension] using h

/-- Rectangle `[0, 2] × [0, 3]`, interface `{x₁ = 1}`: exact energy limit `8 / 3`. -/
example {ε : ℕ → ℝ} (hε_pos : ∀ k, 0 < ε k) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun k ↦ mmEnergyND (fun _ : Fin 2 ↦ (0 : ℝ)) ![2, 3] (ε k)
      (tanhPlanarND 1 1 (ε k))) atTop (𝓝 (8 / 3)) := by
  have h := mm_planar_energy_tendsto_nd (n := 1) (a := fun _ ↦ 0) (b := ![2, 3])
    (fun j ↦ by fin_cases j <;> norm_num) 1 (x₀ := 1) (by norm_num) hε_pos hε_lim
  have hA : mmSliceArea (fun _ : Fin 2 ↦ (0 : ℝ)) ![2, 3] 1 = 2 := by
    unfold mmSliceArea; simp [Fin.succAbove]
  rw [hA, mmSurfaceTension] at h
  norm_num at h ⊢
  exact h

/-- Unit cube `[0, 1]³`, interface `{x₂ = 1/2}`: exact exponential gap `≤ 8 * exp(-1 / ε)`. -/
example {ε : ℝ} (hε : 0 < ε) :
    (4 / 3 : ℝ) - mmEnergyND (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) ε
      (tanhPlanarND 2 (1 / 2) ε) ≤ 8 * Real.exp (-1 / ε) := by
  have h := mm_planar_energy_gap_le_nd (n := 2) (a := fun _ ↦ 0) (b := fun _ ↦ 1)
    (fun _ ↦ by norm_num) 2 (x₀ := 1 / 2) (by norm_num) hε
  have hA : mmSliceArea (fun _ : Fin 3 ↦ (0 : ℝ)) (fun _ ↦ 1) 2 = 1 := by
    unfold mmSliceArea; simp
  rw [hA, mmSurfaceTension] at h
  norm_num at h ⊢
  exact h

end ModicaMortolaNDTests
