/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Martingale.LindebergCLT

/-! # Regressions for the triangular-array Lindeberg–Feller martingale CLT -/

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Topology OptimizationDynamics
open scoped NNReal

namespace OptimizationDynamicsTest.LindebergCLT

-- Global exponential remainder sanity check at large argument.
example : ‖Complex.exp ((10 : ℂ) * Complex.I) -
    (1 + (10 : ℂ) * Complex.I - (10 : ℂ) ^ 2 / 2)‖ ≤ 4 * (10 : ℝ) ^ 2 := by
  simpa using norm_exp_mul_I_sub_quadratic_global 10

-- Global compensation bound holds for q = 5 > 1.
example : |Real.exp 5 * (1 - 5) - 1| ≤ 5 ^ 2 / 2 * Real.exp 5 :=
  abs_exp_mul_one_sub_sub_one_le_global (by norm_num)

-- Zero-variance triangular array converges in distribution to gaussianReal 0 0
-- on arbitrary varying filtered probability spaces.
example {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ℱ : ∀ n, Filtration ℕ (mΩ n)) (k : ℕ → ℕ) :
    TendstoInDistribution (fun n (_ω : Ω n) ↦ ∑ _j ∈ range (k n), (0 : ℝ))
      atTop (id : ℝ → ℝ) μ (gaussianReal 0 0) :=
  triangular_martingale_lindeberg_clt_of_integral μ ℱ k (fun _ _ _ ↦ 0)
    (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ MemLp.zero)
    (fun n j _ ↦ by
      change (μ n)[(0 : Ω n → ℝ) | ℱ n j] =ᵐ[μ n] 0
      simpa only [condExp_zero] using (Filter.EventuallyEq.rfl : (0 : Ω n → ℝ) =ᵐ[μ n] 0))
    0
    (fun δ hδ ↦ by simp [not_le_of_gt hδ])
    (fun ε hε ↦ by
      have hnot : (0 : ℝ) ∉ {y : ℝ | ε < |y|} := by
        change ¬ε < |(0 : ℝ)|; simp [hε.le]
      simp [Set.indicator_of_notMem hnot])

end OptimizationDynamicsTest.LindebergCLT
