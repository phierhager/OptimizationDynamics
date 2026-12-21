/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.PoissonMartingale
import Mathlib.Probability.CondVar

/-! # Conditional variance of original Poisson innovations

The native conditional variance identity and the actual chain's conditional
transition law identify the innovation's second moment from the original rows.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- The actual innovation's conditional second moment is the original row
variance of the bounded Poisson observable. -/
theorem poissonDifference_condExp_sq (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (n : ℕ) :
    (markovTrajectoryMeasure K μ)[fun ω ↦ (poissonDifference K b n ω) ^ 2 | Filtration.piLE n]
      =ᵐ[markovTrajectoryMeasure K μ] fun ω ↦
        markovOperator K (fun x ↦ (b x) ^ 2) (ω n) - (markovOperator K b (ω n)) ^ 2 := by
  let ν := markovTrajectoryMeasure K μ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  let X : (ℕ → S) → ℝ := fun ω ↦ b (ω (n + 1))
  have hX : MemLp X 2 ν := .of_bound
    (hb.comp_measurable (measurable_pi_apply (n + 1))).aestronglyMeasurable M
    (.of_forall fun ω ↦ hM (ω (n + 1)))
  have hnext := markovTrajectoryMeasure_condExp_succ K μ hb hM n
  have hM2 (x : S) : ‖(b x) ^ 2‖ ≤ (M ^ 2 : ℝ≥0) := by
    simpa only [norm_pow, NNReal.coe_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  have hnext2 := markovTrajectoryMeasure_condExp_succ K μ (hb.pow 2) hM2 n
  have hcenter : (fun ω ↦ (poissonDifference K b n ω) ^ 2) =ᵐ[ν]
      ((X - ν[X | ℱ n]) ^ 2) := by
    filter_upwards [hnext] with ω hω
    change (b (ω (n + 1)) - markovOperator K b (ω n)) ^ 2 =
      (b (ω (n + 1)) - ν[X | ℱ n] ω) ^ 2
    rw [hω]
  have hid := (condExp_congr_ae (m := ℱ n) hcenter).trans
    (condVar_ae_eq_condExp_sq_sub_sq_condExp (ℱ.le n) hX)
  filter_upwards [hid, hnext, hnext2] with ω hω h₁ h₂
  change ν[fun ω ↦ (poissonDifference K b n ω) ^ 2 | ℱ n] ω = _ at hω ⊢
  change ν[fun ω ↦ (poissonDifference K b n ω) ^ 2 | ℱ n] ω =
    ν[fun ω ↦ (b (ω (n + 1))) ^ 2 | ℱ n] ω - (ν[X | ℱ n] ω) ^ 2 at hω
  change ν[fun ω ↦ (b (ω (n + 1))) ^ 2 | ℱ n] ω =
    markovOperator K (fun x ↦ (b x) ^ 2) (ω n) at h₂
  rw [hω, h₁, h₂]

end OptimizationDynamics
