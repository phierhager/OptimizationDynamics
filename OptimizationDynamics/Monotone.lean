/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module -- shake: keep-all

public import OptimizationDynamics.Operator.Minty
public import OptimizationDynamics.Operator.NormalCone
public import OptimizationDynamics.Operator.Yosida
public import OptimizationDynamics.Operator.GraphClosedness
public import OptimizationDynamics.Operator.MaximalSum
public import OptimizationDynamics.Prox.Existence
public import OptimizationDynamics.Convergence.FixedPoint.Halpern
public import OptimizationDynamics.Convergence.FixedPoint.KrasnoselskiiMann
public import OptimizationDynamics.Convergence.ProximalPoint.Basic
public import OptimizationDynamics.Convergence.Splitting.DavisYin
public import OptimizationDynamics.Convergence.Splitting.DouglasRachford
public import OptimizationDynamics.Convergence.Splitting.ForwardBackward
public import OptimizationDynamics.Convergence.Splitting.ForwardBackwardForward

/-! # Monotone inclusions, resolvents, fixed-point iterations, and splitting -/
