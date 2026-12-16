/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module -- shake: keep-all

public import OptimizationDynamics.VI.KKT
public import OptimizationDynamics.Convergence.FrankWolfe.Basic
public import OptimizationDynamics.Convergence.FrankWolfe.Inexact
public import OptimizationDynamics.Convergence.FrankWolfe.LineSearch
public import OptimizationDynamics.Convergence.FrankWolfe.ShortStep
public import OptimizationDynamics.Convergence.GradientDescent.OptimalStep
public import OptimizationDynamics.Convergence.GradientDescent.Performance
public import OptimizationDynamics.Convergence.GradientFlow.Constructed
public import OptimizationDynamics.Convergence.ProximalGradient.AcceleratedStrong
public import OptimizationDynamics.Convergence.ProximalGradient.Basic
public import OptimizationDynamics.Convergence.ProximalGradient.FISTA
public import OptimizationDynamics.Convergence.ProximalGradient.Strong
public import OptimizationDynamics.Convergence.Subgradient.Basic

/-! # Convex optimality conditions and first-order convergence certificates -/
