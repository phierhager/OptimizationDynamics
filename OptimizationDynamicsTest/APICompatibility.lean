/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module --deprecated_module: ignore

import OptimizationDynamics.VI.NormalCone
import OptimizationDynamics.Operator.SmoothInterpolation
import OptimizationDynamics.Operator.StrongSmoothInterpolation
import OptimizationDynamics.Operator.InterpolationGram
import OptimizationDynamics.Complexity
import OptimizationDynamics.Control
import OptimizationDynamics.DistributedOptimization
import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Dynamics.Popov
import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Operator.Minty
import OptimizationDynamics.Convergence.PDHG.Accelerated
import OptimizationDynamics.Convergence.Popov.Projected
import OptimizationDynamics.Convergence.ProximalGradient.Basic
import OptimizationDynamics.Convergence.Splitting.DavisYin
import OptimizationDynamics.Convergence.Splitting.DouglasRachford

/-! Compatibility checks for the old import and the pre-migration declarations. -/

open OptimizationDynamics

-- The compatibility names are deliberately exercised here.
set_option linter.deprecated false

example (s : Set ℝ) (x : ℝ) : normalCone s x = VI.normalCone s x := rfl

example {F : ℝ → StrongDual ℝ ℝ} {s : Set ℝ} {x : ℝ} (h : IsVISolution F s x) : x ∈ s :=
  OptimizationDynamics.IsVISolution.mem h

example (f : ℝ → ℝ) (s : Set ℝ) :
    subdifferentialOn f s = Prox.subdifferentialOn f s := rfl

example (γ : ℝ) (F J : ℝ → ℝ) : forwardBackward γ F J = Splitting.forwardBackwardStep γ F J := rfl

example (γ : ℝ) (JA JB C : ℝ → ℝ) : davisYin γ JA JB C = Splitting.davisYinStep γ JA JB C := rfl

example : @proximalGradient_sub_le_div = @proximalGradient_objective_gap_le := rfl

example : @Splitting.proximalGradient_objective_sub_le_div = @proximalGradient_objective_gap_le :=
  rfl

example : @Splitting.davisYin_iterate_tendsto_weak = @davisYin_weak_convergence := rfl

example : @Splitting.douglasRachford_iterate_tendsto_weak = @douglasRachford_weak_convergence := rfl

example : @acceleratedChambollePock_primalRate = @acceleratedPDHG_primal_rate := rfl

example : @pastExtragradientStep = @popovStep := rfl

example : @ogdaStep = @optimisticGradientStep := rfl

example : @smoothStronglyConvex_interpolation_iff = @exists_stronglyConvex_smooth_interpolant_iff :=
  rfl

example : @pointwiseIQC_quadratic_lyapunov_certificate = @quadraticEnergy_feedback_le := rfl

example : @deGroot_geometricConsensus = @consensus_distance_to_average_le_geometric := rfl

example : @proximalGradient_objectiveGap_le = @proximalGradient_objective_gap_le := rfl

example : @VI.projectedPopov_lastIterateConvergence = @VI.projectedPopov_last_iterate_convergence :=
  rfl

example : @VI.projectedPastExtragradient_converges = @VI.projectedPopov_last_iterate_convergence :=
  rfl

example : @SetValuedOperator.mintySurjectivityTheorem = @SetValuedOperator.minty_surjectivity :=
  rfl
