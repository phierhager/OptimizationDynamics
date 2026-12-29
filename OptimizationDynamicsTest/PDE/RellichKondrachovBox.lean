/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox
import OptimizationDynamics.Meta.Provenance

/-! # Tests for non-periodic `d`-D box Rellich–Kondrachov compactness and compact resolvent -/

open OptimizationDynamics.PDE.Elliptic.RellichKondrachovBox

example : boxDirichletEig (fun _ : Fin 2 ↦ (1 : ℝ)) 0 = 2 * Real.pi ^ 2 := by
  unfold boxDirichletEig; norm_num; ring

example : boxDirichletEig (fun _ : Fin 3 ↦ (1 : ℝ)) 0 = 3 * Real.pi ^ 2 := by
  unfold boxDirichletEig; norm_num; ring

example : IsCompactOperator (diagMulL2
    (fun k : Fin 2 → ℕ ↦ (Real.sqrt (1 + boxDirichletEig (fun _ ↦ 1) k))⁻¹)
    zero_le_one fun k ↦ by
      rw [abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      exact inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr
        (by linarith [boxDirichletEig_nonneg (fun _ : Fin 2 ↦ (1 : ℝ)) k]))) :=
  rellich_kondrachov_dirichlet_box (fun _ : Fin 2 ↦ (1 : ℝ)) fun _ ↦ zero_lt_one

example : IsCompactOperator (diagMulL2
    (fun k : Fin 3 → ℕ ↦ (1 + boxDirichletEig (fun _ ↦ 1) k)⁻¹)
    (inv_nonneg.mpr zero_le_one) fun k ↦ by
      have hnn := boxDirichletEig_nonneg (fun _ : Fin 3 ↦ (1 : ℝ)) k
      rw [abs_of_nonneg (inv_nonneg.mpr (by linarith))]
      exact inv_anti₀ zero_lt_one (by linarith)) :=
  compact_resolvent_dirichlet_box (fun _ : Fin 3 ↦ (1 : ℝ)) (fun _ ↦ zero_lt_one) zero_lt_one
