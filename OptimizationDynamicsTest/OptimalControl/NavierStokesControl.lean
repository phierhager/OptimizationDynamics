/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.NavierStokesControl
import OptimizationDynamics.Meta.Provenance

/-! # Tests for optimal control of evolutionary 2D Navier–Stokes equations -/

open OptimizationDynamics.OptimalControl.NavierStokesControl

example :
    let δy : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![1, 0]
    let p : EuclideanSpace ℝ (Fin 2) := WithLp.equiv 2 (Fin 2 → ℝ) |>.symm ![0, 2]
    ‖δy‖ ^ 2 + (1 : ℝ) * ‖δy‖ ^ 2 - 2 * galerkin2DConvection.form δy δy p < 0 :=
  ns_ssc_nonconvex_counterexample (α := 1) (M := 2) (by norm_num)

example (u v : EuclideanSpace ℝ (Fin 2)) :
    galerkin2DConvection.form u v v = 0 :=
  galerkin2DConvection.self_zero u v
