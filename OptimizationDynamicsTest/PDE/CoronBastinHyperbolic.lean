/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.CoronBastinHyperbolic
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Bastin–Coron hyperbolic boundary stabilization (`CoronBastinHyperbolic`) -/

open OptimizationDynamics.PDE.Hyperbolic.CoronBastinHyperbolic

example :
    henryHaleMatrix * henryHaleMatrix = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
    ¬ IsDissipativeMatrix henryHaleMatrix :=
  henryHaleMatrix_spectral_lt_one_not_dissipative

/-- Arbitrarily large strictly upper-triangular cascade coupling is still dissipative. -/
example : IsDissipativeMatrix (![![(0 : ℝ), 1000, -500], ![0, 0, 2000], ![0, 0, 0]]) :=
  isDissipativeMatrix_of_strictUpperTriangular fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

example :
    (Matrix.of ![![(0 : ℝ), 1000, -500], ![0, 0, 2000], ![0, 0, 0]]) ^ 3 = 0 :=
  strictUpperTriangular_pow_eq_zero fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all

example : IsDissipativeMatrix (![![(1 / 4 : ℝ), 1 / 4], ![-(1 / 4), 1 / 4]]) :=
  isDissipativeMatrix_of_frobenius_lt_one (by
    simp [Fin.sum_univ_two]; norm_num)
