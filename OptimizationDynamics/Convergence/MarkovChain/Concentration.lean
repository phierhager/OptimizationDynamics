/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Probability.FiniteKernel
public import OptimizationDynamics.Probability.FiniteInvariant
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Probability.FinitePoisson
import OptimizationDynamics.Probability.PoissonMartingale
import OptimizationDynamics.Probability.MartingaleConcentration
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Concentration along actual Markov trajectories

The original bounded Poisson observable constructs centered, adapted and bounded
innovations. Azuma–Hoeffding controls their sum; the exact Poisson identity and
the two endpoint bounds control the empirical average from any initial law.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- Actual sampled empirical averages concentrate around the Poisson mean, with
an explicit endpoint correction from the original bounded solution. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "two-sided exponential sampled-average tail with endpoint correction")]
theorem markovChain_poisson_concentration (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b f : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (c : ℝ)
    (hP : ∀ x, b x - markovOperator K b x = f x - c)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure K μ).real
      {ω | 2 * (M : ℝ) / N + ε ≤ |(∑ k ∈ range N, f (ω k)) / N - c|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (8 * (M : ℝ) ^ 2)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have htail := bounded_martingale_difference_concentration
    (poissonDifference_stronglyMeasurable K hb)
    (poissonDifference_condExp K μ hb M hM) (2 * M)
    (fun n ↦ .of_forall (poissonDifference_bound K M hM n)) N
    (show 0 ≤ (N : ℝ) * ε by positivity)
  have hsub : {ω : ℕ → S | 2 * (M : ℝ) / N + ε ≤
      |(∑ k ∈ range N, f (ω k)) / N - c|} ⊆
      {ω | (N : ℝ) * ε ≤ |∑ k ∈ range N, poissonDifference K b k ω|} := by
    intro ω hω
    have htel := poissonDifference_telescope K b f c hP ω N
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at htel
    have hid : (∑ k ∈ range N, f (ω k)) / N - c =
        (b (ω 0) - b (ω N) + ∑ k ∈ range N, poissonDifference K b k ω) / N := by
      apply (eq_div_iff hn.ne').2
      nlinarith [htel, div_mul_cancel₀ (∑ k ∈ range N, f (ω k)) hn.ne']
    have hend : |b (ω 0) - b (ω N)| ≤ 2 * (M : ℝ) := by
      simpa only [Real.norm_eq_abs] using
        (norm_sub_le (b (ω 0)) (b (ω N))).trans
          (show ‖b (ω 0)‖ + ‖b (ω N)‖ ≤ 2 * (M : ℝ) by
            linarith [hM (ω 0), hM (ω N)])
    have hu : |(∑ k ∈ range N, f (ω k)) / N - c| ≤
        (2 * (M : ℝ) + |∑ k ∈ range N, poissonDifference K b k ω|) / N := by
      rw [hid, abs_div, abs_of_pos hn]
      exact div_le_div_of_nonneg_right
        ((abs_add_le _ _).trans (add_le_add hend le_rfl)) hn.le
    have hp := (le_div_iff₀ hn).mp (hω.trans hu)
    have he : (2 * (M : ℝ) / N + ε) * N = 2 * (M : ℝ) + (N : ℝ) * ε := by
      field_simp
    rw [he] at hp
    exact (add_le_add_iff_left (2 * (M : ℝ))).mp hp
  have hprob := (measureReal_mono hsub).trans htail
  convert hprob using 1
  congr 2
  simp only [NNReal.coe_mul, NNReal.coe_ofNat]
  by_cases hM0 : (M : ℝ) = 0
  · simp [hM0]
  · field_simp
    ring

end OptimizationDynamics

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Actual-path concentration for original finite Doeblin chains.** Original
stochastic rows and a positive common minorization construct the invariant mean
and give an explicit two-sided empirical-average tail from every initial law.
The Poisson solution and its bound are derived from the original rows. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "Doeblin sampled-average exponential tail with explicit bias")]
theorem markovChain_sampled_ergodic_concentration {K : S → S → ℝ}
    (hK : ∀ s, K s ∈ simplex S) {η : S → ℝ} (hη : η ∈ simplex S) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hminor : ∀ s t, δ * η t ≤ K s t) :
    ∃ π, IsInvariant K π ∧ ∀ (f : S → ℝ) (μ : ProbabilityMeasure S)
      (N : ℕ) (_hN : 0 < N) (ε : ℝ) (_hε : 0 ≤ ε),
      (markovTrajectoryMeasure (toKernel hK) (μ : Measure S)).real
        {ω | 4 * ‖f‖ / (δ * N) + ε ≤
          |(∑ k ∈ range N, f (ω k)) / N - expectation π f|} ≤
        2 * Real.exp (-(N : ℝ) * δ ^ 2 * ε ^ 2 / (32 * ‖f‖ ^ 2)) := by
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  refine ⟨π, hπ, fun f μ N hN ε hε ↦ ?_⟩
  let b := poissonBias K π f
  let M : ℝ≥0 := ⟨2 * ‖f‖ / δ, by positivity⟩
  have hb : StronglyMeasurable b := (measurable_of_countable b).stronglyMeasurable
  have hM (x : S) : ‖b x‖ ≤ M :=
    (norm_le_pi_norm b x).trans (poissonBias_norm_le hK hη hδ hδ1 hminor hπ f)
  have hP (x : S) : b x - OptimizationDynamics.markovOperator (toKernel hK) b x =
      f x - expectation π f := by
    have hx := congrFun (poissonBias_equation hK hη hδ hδ1 hminor hπ f) x
    simpa only [Pi.sub_apply, markovOperator, OptimizationDynamics.markovOperator,
      integral_toKernel] using hx
  have h := markovChain_poisson_concentration (toKernel hK) (μ : Measure S) hb M hM
    (expectation π f) hP hN hε
  have hoff : 2 * (M : ℝ) / N = 4 * ‖f‖ / (δ * N) := by
    change 2 * (2 * ‖f‖ / δ) / N = 4 * ‖f‖ / (δ * N)
    ring
  have hexp : -(N : ℝ) * ε ^ 2 / (8 * (M : ℝ) ^ 2) =
      -(N : ℝ) * δ ^ 2 * ε ^ 2 / (32 * ‖f‖ ^ 2) := by
    change -(N : ℝ) * ε ^ 2 / (8 * (2 * ‖f‖ / δ) ^ 2) = _
    by_cases hf : ‖f‖ = 0
    · simp [hf]
    · field_simp
      ring
  simpa only [hoff, hexp] using h

end OptimizationDynamics.FiniteProbability
