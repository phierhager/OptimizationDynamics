/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.SemilinearTorusAdjoint
import OptimizationDynamics.Meta.Provenance

/-! # Tests for 2nd derivative, Neumann invertibility, and adjoint on `𝕋^d` (`d ≤ 3`) -/

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusCubic
open OptimizationDynamics.OptimalControl.SemilinearTorusAdjoint

example (y : TorusHs 2 2) :
    HasFDerivAt (torusCubeFDeriv 2 (by norm_num)) (torusCubeFDeriv2 2 (by norm_num) y) y :=
  hasFDerivAt_torusCubeFDeriv 2 (by norm_num) y

example (y : TorusHs 3 2) :
    HasFDerivAt (torusCubeFDeriv 3 (by norm_num)) (torusCubeFDeriv2 3 (by norm_num) y) y :=
  hasFDerivAt_torusCubeFDeriv 3 (by norm_num) y

example :
    ∃ L_isom : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0,
      (L_isom : TorusHs 2 2 →L[ℝ] TorusHs 2 0) =
        torusEllipticOp 2 (fun _ ↦ 1) 1 0 + torusCubeFDeriv 2 (by norm_num) 0 :=
  torus_cubic_linearized_isom_2d zero_lt_one 0 (by simp)

example :
    ∃ L_isom : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
      (L_isom : TorusHs 3 2 →L[ℝ] TorusHs 3 0) =
        torusEllipticOp 3 (fun _ ↦ 1) 1 0 + torusCubeFDeriv 3 (by norm_num) 0 :=
  torus_cubic_linearized_isom_3d zero_lt_one 0 (by simp)
