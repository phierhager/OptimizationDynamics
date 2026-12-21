/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Probability.MartingaleSelfNormalized
import OptimizationDynamics.Probability.PoissonPredictableVariance
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Self-normalized confidence for actual Markov empirical averages

The original row-variance sum selects the confidence radius on each actual path.
The shared Poisson endpoint identity transfers the original martingale confidence
bound without a supplied variance budget or level-selection certificate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- **Variance-adaptive confidence for actual Markov averages.** The confidence
radius is computed from the accumulated original Poisson row variances. The
bound holds at all positive horizons and from every initial probability, with
no caller-supplied variance budget, level choice or martingale certificate. -/
@[main_result, folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := highProbability) (rate := "all-time self-normalized empirical confidence")]
theorem markovChain_poisson_self_normalized (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b f : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (c : ℝ)
    (hP : ∀ x, b x - markovOperator K b x = f x - c)
    (v₀ δ : ℝ≥0) (hv₀ : 0 < v₀) (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    (markovTrajectoryMeasure K μ).real {ω | ∃ N > 0,
      (2 * (M : ℝ) + selfNormalizedRadius (2 * M) v₀ δ
        (∑ n ∈ range N, (markovOperator K (fun x ↦ (b x) ^ 2) (ω n) -
          (markovOperator K b (ω n)) ^ 2))) / N ≤
        |(∑ n ∈ range N, f (ω n)) / N - c|} ≤ δ := by
  let ν := markovTrajectoryMeasure K μ
  have htail := bounded_martingale_difference_self_normalized
    (poissonDifference_stronglyMeasurable K hb)
    (poissonDifference_condExp K μ hb M hM) (2 * M)
    (fun n ↦ .of_forall (poissonDifference_bound K M hM n)) v₀ δ hv₀ hδ hδ1
  have hsub : ∀ᵐ ω ∂ν,
      (ω ∈ {ω | ∃ N > 0,
        (2 * (M : ℝ) + selfNormalizedRadius (2 * M) v₀ δ
          (∑ n ∈ range N, (markovOperator K (fun x ↦ (b x) ^ 2) (ω n) -
            (markovOperator K b (ω n)) ^ 2))) / N ≤
          |(∑ n ∈ range N, f (ω n)) / N - c|}) →
      ω ∈ {ω | ∃ N,
        selfNormalizedRadius (2 * M) v₀ δ
          (predictableVariance ν Filtration.piLE (poissonDifference K b) N ω) ≤
          |∑ n ∈ range N, poissonDifference K b n ω|} := by
    filter_upwards [poissonDifference_predictableVariance K μ hb M hM] with ω hω
    intro ⟨N, hN, hE⟩
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    let r := selfNormalizedRadius (2 * M) v₀ δ
      (∑ n ∈ range N, (markovOperator K (fun x ↦ (b x) ^ 2) (ω n) -
        (markovOperator K b (ω n)) ^ 2))
    have hE' : 2 * (M : ℝ) / N + r / N ≤ |(∑ n ∈ range N, f (ω n)) / N - c| := by
      simpa only [add_div] using hE
    have hsum := poissonDifference_empirical_event_subset K M hM c hP hN (r / N) hE'
    change (N : ℝ) * (r / N) ≤ |∑ n ∈ range N, poissonDifference K b n ω| at hsum
    refine ⟨N, ?_⟩
    change selfNormalizedRadius (2 * M) v₀ δ
      (predictableVariance (markovTrajectoryMeasure K μ) Filtration.piLE
        (poissonDifference K b) N ω) ≤ _
    rw [hω N]
    simpa only [mul_div_cancel₀ r hn] using hsum
  have hprob := (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hsub)).trans htail
  simpa only [ν, measureReal_def] using hprob

end OptimizationDynamics
