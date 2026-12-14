/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.StochasticApproximation

/-! # An exact Robbins–Monro trajectory for the identity field and zero noise -/

open Filter OptimizationDynamics
open scoped Topology

namespace OptimizationDynamicsExamples

private noncomputable def halfStepIterate (x₀ : ℝ) (n : ℕ) : ℝ :=
  robbinsMonroIterate id (fun _ ↦ 1 / 2) (fun _ (_ : Unit) ↦ 0) (fun _ ↦ x₀) n ()

private theorem halfStepIterate_eq (x₀ : ℝ) (n : ℕ) :
    halfStepIterate x₀ n = (1 / 2 : ℝ) ^ n * x₀ := by
  induction n with
  | zero => simp [halfStepIterate]
  | succ n ih =>
    have h : halfStepIterate x₀ (n + 1) =
        halfStepIterate x₀ n - (1 / 2) * halfStepIterate x₀ n := by
      simp only [halfStepIterate, robbinsMonroIterate, robbinsMonro_succ, id_eq, add_zero,
        smul_eq_mul]
    rw [h, ih, pow_succ]
    ring

example (x₀ : ℝ) : Tendsto (halfStepIterate x₀) atTop (𝓝 0) := by
  rw [funext (halfStepIterate_eq x₀)]
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  simpa only [zero_mul] using h.mul_const x₀

end OptimizationDynamicsExamples
