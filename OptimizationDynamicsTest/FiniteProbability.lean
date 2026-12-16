/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MarkovChain.Mixing
import OptimizationDynamics.Convergence.MarkovChain.Ergodic
import OptimizationDynamics.Probability.FiniteKernelInvariant
import Mathlib.Tactic.NormNum

/-! Independent finite-chain checks: periodic invariance, a sharp mixing factor, and an
explicit centered Poisson solution. All equalities are checked by the Lean kernel. -/

open Finset OptimizationDynamics OptimizationDynamics.FiniteProbability

namespace OptimizationDynamicsTest.FiniteProbability

private noncomputable def half : Bool → ℝ := fun _ ↦ 1 / 2

private theorem half_mem : half ∈ simplex Bool := by
  norm_num [simplex, half, Bool.forall_bool]

private def periodic (s t : Bool) : ℝ := if t = !s then 1 else 0

example : IsInvariant periodic half := by
  refine ⟨half_mem, ?_⟩
  funext t
  cases t <;> norm_num [mix, periodic, half]

example : (fun p ↦ mix p periodic)^[2] (Pi.single false 1) = Pi.single false 1 := by
  funext s
  cases s <;> norm_num [Function.iterate_succ_apply', mix, periodic, Pi.single_apply]

private noncomputable def lazy (s t : Bool) : ℝ := if s = t then 3 / 4 else 1 / 4

private theorem lazy_mem (s : Bool) : lazy s ∈ simplex Bool := by
  cases s <;> norm_num [simplex, lazy, Bool.forall_bool]

private theorem lazy_invariant : IsInvariant lazy half := by
  refine ⟨half_mem, ?_⟩
  funext t
  cases t <;> norm_num [mix, lazy, half]

example : (toKernel lazy_mem).Invariant (toPMF half_mem).toMeasure :=
  (toKernel_invariant_iff half_mem lazy_mem).2 lazy_invariant

private theorem lazy_minor (s t : Bool) : (1 / 2 : ℝ) * half t ≤ lazy s t := by
  cases s <;> cases t <;> norm_num [half, lazy]

example : l1Distance (mix (Pi.single false 1) lazy) half =
    (1 / 2 : ℝ) * l1Distance (Pi.single false 1) half := by
  norm_num [l1Distance, mix, lazy, half, Pi.single_apply]

private def observable (s : Bool) : ℝ := if s then 1 else -1
private def bias (s : Bool) : ℝ := if s then 2 else -2

private theorem bias_centered : expectation half bias = 0 := by
  norm_num [expectation, half, bias]

private theorem bias_equation : bias - markovOperator lazy bias =
    observable - fun _ ↦ expectation half observable := by
  funext s
  cases s <;> norm_num [markovOperator, expectation, lazy, bias, observable, half]

example : poissonBias lazy half observable = bias := by
  apply poisson_solution_unique lazy_mem half_mem (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) lazy_minor lazy_invariant
    (poissonBias_equation lazy_mem half_mem (by norm_num) (by norm_num) lazy_minor
      lazy_invariant observable) bias_equation
    (expectation_poissonBias lazy_mem half_mem (by norm_num) (by norm_num) lazy_minor
      lazy_invariant observable) bias_centered

end OptimizationDynamicsTest.FiniteProbability
