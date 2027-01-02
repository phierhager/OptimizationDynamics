/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Dynamics.OptimalTransport.JKOFokkerPlanckContinuum

/-!
# Tests for `JKOFokkerPlanckContinuum`

Exercises:
1. `hasDerivAt_det_one_add_smul` and `hasDerivAt_log_det_one_add_smul` on a non-diagonal `2 × 2`
   matrix with trace `5`.
2. `abs_integral_sub_le_mul_dist_w2` on two distinct Dirac measures in `ℝ`.
3. `tendsto_right_riemann_sum'` on `f(s) = s` over `[0, 2]`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set Matrix
open OptimizationDynamics.JKOFokkerPlanckContinuum

example :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 7], ![-3, 3]]
    HasDerivAt (fun ε : ℝ ↦ (1 + ε • A).det) 5 0 ∧
    HasDerivAt (fun ε : ℝ ↦ Real.log (1 + ε • A).det) 5 0 := by
  intro A
  have htr : Matrix.trace A = 5 := by
    simp [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    norm_num
  exact ⟨htr ▸ hasDerivAt_det_one_add_smul A, htr ▸ hasDerivAt_log_det_one_add_smul A⟩

example :
    let μ := ProbabilityTheory.WassersteinTwoProbability.dirac (0 : ℝ) 1
    let ν := ProbabilityTheory.WassersteinTwoProbability.dirac (0 : ℝ) 4
    |(∫ x : ℝ, (2 * x) ∂(μ.toProbabilityMeasure : Measure ℝ)) -
      (∫ y : ℝ, (2 * y) ∂(ν.toProbabilityMeasure : Measure ℝ))| ≤ 2 * dist μ ν := by
  intro μ ν
  have hlip : LipschitzWith 2 (fun x : ℝ ↦ 2 * x) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq]
      exact (calc |2 * x - 2 * y| = |2 * (x - y)| := by ring_nf
        _ = 2 * |x - y| := by rw [abs_mul]; norm_num
        _ = ((2 : NNReal) : ℝ) * |x - y| := by norm_num).le
  simpa using abs_integral_sub_le_mul_dist_w2 hlip μ ν

example :
    Tendsto (fun m : ℕ ↦
      ((2 : ℝ) / ((m : ℝ) + 1)) * ∑ k ∈ Finset.range (m + 1),
        (((k + 1 : ℕ) : ℝ) * ((2 : ℝ) / ((m : ℝ) + 1))))
      atTop (𝓝 (∫ s in (0 : ℝ)..2, s)) :=
  tendsto_right_riemann_sum' (by norm_num) continuousOn_id
