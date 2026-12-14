/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module  -- shake: keep-all --deprecated_module: ignore

public import OptimizationDynamics.Dynamics.MirrorDescent.On
public import OptimizationDynamics.Dynamics.MirrorProx.Basic
public import OptimizationDynamics.Geometry.Bregman
public import OptimizationDynamics.Geometry.BregmanOn
public import OptimizationDynamics.Geometry.Simplex.Basic
public import OptimizationDynamics.Operator.Basic
public import OptimizationDynamics.Operator.Nonexpansive
public import OptimizationDynamics.Operator.NormalCone
public import OptimizationDynamics.Operator.Resolvent
public import OptimizationDynamics.Operator.SetValued
public import OptimizationDynamics.Probability.MartingaleDifference
public import OptimizationDynamics.Prox.Basic
public import OptimizationDynamics.Prox.Euclidean
public import OptimizationDynamics.Prox.Subgradient
public import OptimizationDynamics.Prox.WellPosed
public import OptimizationDynamics.Sequences.Contraction
public import OptimizationDynamics.Sequences.Descent
public import OptimizationDynamics.Sequences.Recurrence
public import OptimizationDynamics.VI.Basic
public import OptimizationDynamics.VI.Gap
public import OptimizationDynamics.VI.NaturalResidual

/-!
# Optimization Dynamics

The default API provides operator, variational inequality, and proximal foundations,
along with the mirror descent and Mirror-Prox iterations.
-/
