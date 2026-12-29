/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.SemilinearTorusCubic
import OptimizationDynamics.Meta.Provenance

/-! # Tests for concrete cubic semilinear elliptic control on `𝕋^d` (`d ≤ 3`) -/

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusCubic

example (y : TorusHs 2 2) :
    HasFDerivAt (torusCube 2 (by norm_num)) (torusCubeFDeriv 2 (by norm_num) y) y :=
  hasFDerivAt_torusCube 2 (by norm_num) y

example (y : TorusHs 3 2) :
    HasFDerivAt (torusCube 3 (by norm_num)) (torusCubeFDeriv 3 (by norm_num) y) y :=
  hasFDerivAt_torusCube 3 (by norm_num) y

example (f g : TorusL1 3) :
    ‖torusConvL1 3 f g‖ ≤ ‖f‖ * ‖g‖ :=
  torusConvL1_norm_le f g
