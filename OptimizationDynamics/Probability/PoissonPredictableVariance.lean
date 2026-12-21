/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.MartingaleFreedman
public import OptimizationDynamics.Probability.PoissonMartingale
import OptimizationDynamics.Probability.PoissonVariance

/-! # The actual predictable variance is a sum of original Poisson row variances -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- At every horizon on almost every actual path, the native conditional second
moments sum to the row variances of the original bounded Poisson observable. -/
theorem poissonDifference_predictableVariance (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) :
    ∀ᵐ ω ∂markovTrajectoryMeasure K μ, ∀ N,
      predictableVariance (markovTrajectoryMeasure K μ) Filtration.piLE
        (poissonDifference K b) N ω =
        ∑ n ∈ range N, (markovOperator K (fun x ↦ (b x) ^ 2) (ω n) -
          (markovOperator K b (ω n)) ^ 2) := by
  filter_upwards [ae_all_iff.mpr (poissonDifference_condExp_sq K μ hb M hM)] with ω hω
  intro N
  exact sum_congr rfl fun n _ ↦ hω n

end OptimizationDynamics
