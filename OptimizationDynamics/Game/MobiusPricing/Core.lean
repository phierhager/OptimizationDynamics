/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module -- shake: keep-all

public import OptimizationDynamics.Game.MobiusPricing.Equilibrium
public import OptimizationDynamics.Dynamics.MobiusPricing.MetricFlow

/-!
# The Möbius pricing model and metric solution interface

This entry point provides coefficients, feasibility, payoff and equilibrium concepts,
and the singular viscosity solution predicate for typewise gradient play.
-/
