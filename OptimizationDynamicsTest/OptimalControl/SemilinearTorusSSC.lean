/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.SemilinearTorusSSC
import OptimizationDynamics.Meta.Provenance

/-! # Tests for multidimensional `𝕋^d` semilinear elliptic control and critical-cone SSC -/

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusSSC

example (u : TorusHs 2 2) :
    Summable (fun k : Fin 2 → ℤ ↦ ‖torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 2) u k‖) :=
  (torusH2_l1_embedding_2d u).1

example (u : TorusHs 3 2) :
    Summable (fun k : Fin 3 → ℤ ↦ ‖torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2) u k‖) :=
  (torusH2_l1_embedding_3d u).1

example :
    ∃ e : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
      (e : TorusHs 3 2 →L[ℝ] TorusHs 3 0) = torusEllipticOp 3 (fun _ ↦ 1) 2 0 ∧
      ‖(e.symm : TorusHs 3 0 →L[ℝ] TorusHs 3 2)‖ ≤ (min (2 : ℝ) 1)⁻¹ :=
  torus_h2_elliptic_isom 3 (by norm_num)
