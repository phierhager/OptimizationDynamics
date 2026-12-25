/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.Carleman1D
import OptimizationDynamics.Meta.Provenance

/-! # Tests for 1D parabolic Carleman estimate (`Carleman1D`) -/

open Set OptimizationDynamics.PDE.Parabolic.Carleman1D

example (s φ φt φx φxx u ut ux uxx : ℝ) :
    Real.exp (s * φ) * (ut + uxx) =
      carlemanPs s φt φx (Real.exp (s * φ) * u)
        (Real.exp (s * φ) * (uxx + 2 * s * φx * ux + s * φxx * u + s ^ 2 * φx ^ 2 * u)) +
      carlemanPa s φx φxx (Real.exp (s * φ) * u)
        (Real.exp (s * φ) * (ut + s * φt * u))
        (Real.exp (s * φ) * (ux + s * φx * u)) :=
  carleman1D_conjugation_eq s φ φt φx φxx u ut ux uxx

example :
    (3 : ℝ) * 2 ^ 3 * 1 ^ 4 * Real.exp (3 * 1 * (1 / 2)) ≤
      carlemanBulkCoeff 2 (1 * Real.exp (1 * (1 / 2))) (1 ^ 2 * Real.exp (1 * (1 / 2)))
        (1 ^ 4 * Real.exp (1 * (1 / 2))) 0 0 :=
  carleman1D_exp_weight_positivity (by norm_num) (by norm_num) (by norm_num)

example {v : ℝ → ℝ → ℝ}
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ContinuousOn (fun x ↦ v t x) (Icc 0 1))
    (hI : ContinuousOn (fun t ↦ ∫ x in (0 : ℝ)..1,
      3 * (1 : ℝ) ^ 3 * 1 ^ 4 * Real.exp (3 * 1 * x) * v t x ^ 2) (Icc 0 1))
    (hb : ∫ t in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1,
      3 * (1 : ℝ) ^ 3 * 1 ^ 4 * Real.exp (3 * 1 * x) * v t x ^ 2 ≤ 0) :
    v (1 / 2) (1 / 2) = 0 :=
  carleman1D_unique_continuation_zero zero_lt_one zero_lt_one zero_lt_one hv hI hb
    (1 / 2) (by norm_num) (1 / 2) (by norm_num)
