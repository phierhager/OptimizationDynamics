/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module -- shake: keep-all

public import OptimizationDynamics.Complexity.Interpolation.Gram
public import OptimizationDynamics.Complexity.Interpolation.Smooth
public import OptimizationDynamics.Complexity.Interpolation.StronglyConvex
public import OptimizationDynamics.Convergence.GradientDescent.OneStep
public import OptimizationDynamics.Convergence.GradientDescent.OptimalStep
public import OptimizationDynamics.Convergence.GradientDescent.Performance
public import OptimizationDynamics.LowerBound.OneQuery
public import OptimizationDynamics.LowerBound.QuadraticChain
public import OptimizationDynamics.Oracle.LinearSpan

/-!
# Optimization complexity

Finite smooth value-and-gradient interpolation, Gram and performance estimation certificates,
exact gradient descent worst cases, and first-order oracle models and lower bounds.
-/
