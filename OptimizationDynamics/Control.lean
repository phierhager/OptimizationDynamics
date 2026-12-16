/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module -- shake: keep-all

public import OptimizationDynamics.Convergence.Feedback.Quadratic
public import OptimizationDynamics.Dynamics.Feedback
public import OptimizationDynamics.ForMathlib.Analysis.ODE.Caratheodory.WellPosed

/-!
# Control-theoretic analysis of optimization algorithms

State-space feedback models and quadratic Lyapunov certificates from pointwise quadratic
constraints. The certificates cover the memoryless case of IQC analysis and additive disturbances.
Measurable-time ODE foundations construct forward and backward Carathéodory paths from
integrable Lipschitz field data, including Hilbert linear adjoints and duality identities.
-/
