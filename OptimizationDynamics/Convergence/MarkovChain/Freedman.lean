/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Probability.PoissonPredictableVariance
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Time-uniform concentration with original Markov row-variance budgets

The actual predictable variance is identified from the original kernel and
Poisson observable. Native Ville and the derived exponential supermartingale
control simultaneous empirical deviation and a bound on this random variance.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- **Time-uniform Markov concentration with an original row-variance budget.**
For the original bounded Poisson solution, the empirical average crosses this
boundary at any positive horizon while its accumulated original row variance
remains below `v` with at most the displayed probability. Every initial law is
allowed; no deterministic variance bound or supplied martingale is required. -/
@[main_result, folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "time-uniform empirical tail with actual row-variance budget")]
theorem markovChain_poisson_freedman (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b f : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (c : ℝ)
    (hP : ∀ x, b x - markovOperator K b x = f x - c)
    (v : ℝ≥0) {r : ℝ} (hr : 0 ≤ r) :
    (markovTrajectoryMeasure K μ).real {ω | ∃ N > 0,
      (2 * (M : ℝ) + r) / N ≤ |(∑ n ∈ range N, f (ω n)) / N - c| ∧
        (∑ n ∈ range N, (markovOperator K (fun x ↦ (b x) ^ 2) (ω n) -
          (markovOperator K b (ω n)) ^ 2)) ≤ v} ≤
      2 * Real.exp (-r ^ 2 / (4 * (v : ℝ) + 4 * (M : ℝ) * r)) := by
  let ν := markovTrajectoryMeasure K μ
  have htail := bounded_martingale_difference_freedman_two_sided
    (poissonDifference_stronglyMeasurable K hb)
    (poissonDifference_condExp K μ hb M hM) (2 * M)
    (fun n ↦ .of_forall (poissonDifference_bound K M hM n)) v hr
  have hsub : ∀ᵐ ω ∂ν,
      (ω ∈ {ω | ∃ N > 0,
        (2 * (M : ℝ) + r) / N ≤ |(∑ n ∈ range N, f (ω n)) / N - c| ∧
          (∑ n ∈ range N, (markovOperator K (fun x ↦ (b x) ^ 2) (ω n) -
            (markovOperator K b (ω n)) ^ 2)) ≤ v}) →
      ω ∈ {ω | ∃ N, r ≤ |∑ n ∈ range N, poissonDifference K b n ω| ∧
        predictableVariance ν Filtration.piLE (poissonDifference K b) N ω ≤ v} := by
    filter_upwards [poissonDifference_predictableVariance K μ hb M hM] with ω hω
    intro ⟨N, hN, hE, hV⟩
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    have hE' : 2 * (M : ℝ) / N + r / N ≤ |(∑ n ∈ range N, f (ω n)) / N - c| := by
      simpa only [add_div] using hE
    have hsum := poissonDifference_empirical_event_subset K M hM c hP hN (r / N) hE'
    refine ⟨N, ?_, ?_⟩
    · change (N : ℝ) * (r / N) ≤ |∑ n ∈ range N, poissonDifference K b n ω| at hsum
      simpa only [mul_div_cancel₀ r hn] using hsum
    · change predictableVariance (markovTrajectoryMeasure K μ) Filtration.piLE
        (poissonDifference K b) N ω ≤ v
      rw [hω N]
      exact hV
  have hprob := (ENNReal.toReal_mono (measure_ne_top ν _) (measure_mono_ae hsub)).trans htail
  have hcoef : 2 * ((2 * M : ℝ≥0) : ℝ) * r = 4 * (M : ℝ) * r := by
    simp only [NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  simpa only [ν, hcoef, measureReal_def] using hprob

end OptimizationDynamics
