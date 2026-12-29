/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D
import OptimizationDynamics.Meta.Provenance

/-! # Tests for global 2D Faedo–Galerkin existence and convection limit passage -/

open Set OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D

example (u : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (fourierTriadB u u) u = 0 :=
  fourierTriadB_skew u

example (y₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
      y 0 = y₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 10,
        HasDerivAt y ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin t, Real.cos t, 0] -
          y t - fourierTriadB (y t) (y t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 10,
        ‖y t‖ ^ 2 + (∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2) ≤
          ‖y₀‖ ^ 2 + (∫ s in (0 : ℝ)..t,
            ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin s, Real.cos s, 0]‖ ^ 2)) :=
  fourier_triad_global_exists y₀

example (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (radialRetract 2 x) (radialRetract 2 y) ≤ 1 * dist x y :=
  (radialRetract_lipschitz (by norm_num)).dist_le_mul x y
