/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Probability.FiniteKernel
public import OptimizationDynamics.Probability.FiniteInvariant
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Probability.PoissonVariance
import OptimizationDynamics.Probability.MartingaleBernstein
import OptimizationDynamics.Probability.FinitePoisson
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Variance-sensitive concentration for actual Markov samples

Original Poisson row variances give conditional second moments of the actual
innovations. The martingale Bernstein bound and the shared exact endpoint
calculation derive empirical-average tails from every initial probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- A Bernstein bound for actual sampled averages, using the original kernel's
row variance of the original bounded Poisson solution. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := highProbability) (rate := "variance-sensitive Bernstein sampled-average tail")]
theorem markovChain_poisson_bernstein (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b f : S → ℝ} (hb : StronglyMeasurable b)
    (M : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (σ2 : ℝ≥0)
    (hv : ∀ x, markovOperator K (fun y ↦ (b y) ^ 2) x - (markovOperator K b x) ^ 2 ≤ σ2)
    (c : ℝ) (hP : ∀ x, b x - markovOperator K b x = f x - c)
    {N : ℕ} (hN : 0 < N) {ε : ℝ} (hε : 0 ≤ ε) :
    (markovTrajectoryMeasure K μ).real
      {ω | 2 * (M : ℝ) / N + ε ≤ |(∑ k ∈ range N, f (ω k)) / N - c|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (4 * (σ2 : ℝ) + 4 * (M : ℝ) * ε)) := by
  have hn : 0 < (N : ℝ) := by exact_mod_cast hN
  have hvar (n : ℕ) :
      (markovTrajectoryMeasure K μ)[fun ω ↦ (poissonDifference K b n ω) ^ 2 | Filtration.piLE n]
        ≤ᵐ[markovTrajectoryMeasure K μ] fun _ ↦ (σ2 : ℝ) :=
    (poissonDifference_condExp_sq K μ hb M hM n).trans_le (.of_forall fun ω ↦ hv (ω n))
  have htail := bounded_martingale_difference_bernstein
    (poissonDifference_stronglyMeasurable K hb)
    (poissonDifference_condExp K μ hb M hM) (2 * M)
    (fun n ↦ .of_forall (poissonDifference_bound K M hM n)) (fun _ ↦ σ2) hvar N
    (show 0 ≤ (N : ℝ) * ε by positivity)
  simp only [sum_const, card_range, nsmul_eq_mul, NNReal.coe_mul, NNReal.coe_ofNat] at htail
  have hprob := (measureReal_mono
    (poissonDifference_empirical_event_subset K M hM c hP hN ε)).trans htail
  convert hprob using 1
  congr 2
  have hden : 4 * ((N : ℝ) * σ2) + 2 * (2 * (M : ℝ)) * ((N : ℝ) * ε) =
      (N : ℝ) * (4 * (σ2 : ℝ) + 4 * (M : ℝ) * ε) := by ring
  rw [hden]
  by_cases hz : 4 * (σ2 : ℝ) + 4 * (M : ℝ) * ε = 0
  · simp [hz]
  · field_simp

end OptimizationDynamics

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Bernstein concentration for original finite Doeblin chains.** The original
stochastic rows and minorization construct the invariant law and Poisson bias.
The derived row-variance bound gives this empirical tail for every initial law. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "Doeblin Bernstein empirical tail with constructed variance bound")]
theorem markovChain_sampled_bernstein_concentration {K : S → S → ℝ}
    (hK : ∀ s, K s ∈ simplex S) {η : S → ℝ} (hη : η ∈ simplex S) {δ : ℝ}
    (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hminor : ∀ s t, δ * η t ≤ K s t) :
    ∃ π, IsInvariant K π ∧ ∀ (f : S → ℝ) (μ : ProbabilityMeasure S)
      (N : ℕ) (_hN : 0 < N) (ε : ℝ) (_hε : 0 ≤ ε),
      (markovTrajectoryMeasure (toKernel hK) (μ : Measure S)).real
        {ω | 4 * ‖f‖ / (δ * N) + ε ≤
          |(∑ k ∈ range N, f (ω k)) / N - expectation π f|} ≤
        2 * Real.exp (-(N : ℝ) * δ ^ 2 * ε ^ 2 /
          (16 * ‖f‖ ^ 2 + 8 * δ * ‖f‖ * ε)) := by
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  refine ⟨π, hπ, fun f μ N hN ε hε ↦ ?_⟩
  let b := poissonBias K π f
  let M : ℝ≥0 := ⟨2 * ‖f‖ / δ, by positivity⟩
  have hb : StronglyMeasurable b := (measurable_of_countable b).stronglyMeasurable
  have hM (x : S) : ‖b x‖ ≤ M :=
    (norm_le_pi_norm b x).trans (poissonBias_norm_le hK hη hδ hδ1 hminor hπ f)
  have hM2 (x : S) : ‖(b x) ^ 2‖ ≤ (M ^ 2 : ℝ≥0) := by
    simpa only [norm_pow, NNReal.coe_pow] using
      pow_le_pow_left₀ (norm_nonneg _) (hM x) 2
  have hv (x : S) : OptimizationDynamics.markovOperator (toKernel hK) (fun y ↦ (b y) ^ 2) x -
      (OptimizationDynamics.markovOperator (toKernel hK) b x) ^ 2 ≤ (M ^ 2 : ℝ≥0) := by
    have hnorm := markovOperator_norm_le (toKernel hK) (M ^ 2) hM2 x
    have hle := (le_abs_self
      (OptimizationDynamics.markovOperator (toKernel hK) (fun y ↦ (b y) ^ 2) x)).trans
        (by simpa only [Real.norm_eq_abs] using hnorm)
    linarith [sq_nonneg (OptimizationDynamics.markovOperator (toKernel hK) b x)]
  have hP (x : S) : b x - OptimizationDynamics.markovOperator (toKernel hK) b x =
      f x - expectation π f := by
    have hx := congrFun (poissonBias_equation hK hη hδ hδ1 hminor hπ f) x
    simpa only [Pi.sub_apply, markovOperator, OptimizationDynamics.markovOperator,
      integral_toKernel] using hx
  have h := markovChain_poisson_bernstein (toKernel hK) (μ : Measure S) hb M hM (M ^ 2)
    hv (expectation π f) hP hN hε
  have hoff : 2 * (M : ℝ) / N = 4 * ‖f‖ / (δ * N) := by
    change 2 * (2 * ‖f‖ / δ) / N = 4 * ‖f‖ / (δ * N)
    ring
  have hexp : -(N : ℝ) * ε ^ 2 / (4 * ((M ^ 2 : ℝ≥0) : ℝ) + 4 * (M : ℝ) * ε) =
      -(N : ℝ) * δ ^ 2 * ε ^ 2 / (16 * ‖f‖ ^ 2 + 8 * δ * ‖f‖ * ε) := by
    change -(N : ℝ) * ε ^ 2 / (4 * (2 * ‖f‖ / δ) ^ 2 + 4 * (2 * ‖f‖ / δ) * ε) = _
    by_cases hf : ‖f‖ = 0
    · simp [hf]
    · have hden : 0 < 16 * ‖f‖ ^ 2 + 8 * δ * ‖f‖ * ε := by positivity
      have hden' : 0 < 4 * (2 * ‖f‖ / δ) ^ 2 + 4 * (2 * ‖f‖ / δ) * ε := by positivity
      field_simp
      ring
  simpa only [hoff, hexp] using h

end OptimizationDynamics.FiniteProbability
