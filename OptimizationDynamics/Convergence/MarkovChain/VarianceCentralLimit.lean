/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Convergence.MarkovChain.Irreducible
import OptimizationDynamics.Probability.FiniteIrreduciblePoisson
import OptimizationDynamics.Probability.PoissonPredictableVariance
import OptimizationDynamics.Probability.MartingaleVarianceCentralLimit
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import OptimizationDynamics.Probability.FiniteKernelMatrix
public import OptimizationDynamics.Probability.FinitePoisson
public import OptimizationDynamics.Probability.StrongMarkov

/-! # Gaussian sampled limits with varying original row variances

The actual original row-variance average supplies the martingale variance
criterion. Finite original irreducibility constructs the unique invariant law
and centered Poisson bias, and the sampled strong law derives its averaged
variance. No common row variance is required, and periodic chains are included.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Function Topology
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- Actual convergence in probability of the original sampled row variances
and a bounded original Poisson solution derive the Gaussian limit of the
original sampled centered sums, from every initial probability. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := inDistribution) (rate := "Gaussian limit from actual averaged row variance")]
theorem markovChain_poisson_central_limit_of_variance_average
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {b f : S → ℝ} (hb : StronglyMeasurable b) (M v : ℝ≥0)
    (hM : ∀ x, ‖b x‖ ≤ M)
    (hv : TendstoInMeasure (markovTrajectoryMeasure K μ)
      (fun (n : ℕ) (ω : ℕ → S) ↦ (∑ k ∈ range n, variance b (K (ω k))) / (n : ℝ))
      atTop (fun _ ↦ (v : ℝ)))
    (c : ℝ) (hP : ∀ x, b x - markovOperator K b x = f x - c) :
    TendstoInDistribution
      (fun (n : ℕ) (ω : ℕ → S) ↦ (Real.sqrt (n : ℝ))⁻¹ *
        ((∑ k ∈ range n, f (ω k)) - (n : ℝ) * c))
      atTop (id : ℝ → ℝ) (fun _ ↦ markovTrajectoryMeasure K μ) (gaussianReal 0 v) := by
  let ν := markovTrajectoryMeasure K μ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  let d := poissonDifference K b
  have hd (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (d n) :=
    poissonDifference_stronglyMeasurable K hb n
  have hc (n : ℕ) : ν[d n | ℱ n] =ᵐ[ν] 0 := poissonDifference_condExp K μ hb M hM n
  have hD (n : ℕ) : ∀ᵐ ω ∂ν, ‖d n ω‖ ≤ (2 * M : ℝ≥0) :=
    .of_forall (poissonDifference_bound K M hM n)
  have hrow (x : S) : variance b (K x) =
      markovOperator K (fun y ↦ (b y) ^ 2) x - (markovOperator K b x) ^ 2 := by
    exact variance_eq_sub (.of_bound hb.aestronglyMeasurable M (.of_forall hM))
  have hvarae (n : ℕ) :
      (fun ω : ℕ → S ↦ (∑ k ∈ range n, variance b (K (ω k))) / (n : ℝ)) =ᵐ[ν]
        (fun ω ↦ predictableVariance ν ℱ d n ω / (n : ℝ)) := by
    filter_upwards [poissonDifference_predictableVariance K μ hb M hM] with ω hω
    change (∑ k ∈ range n, variance b (K (ω k))) / (n : ℝ) =
      predictableVariance (markovTrajectoryMeasure K μ) Filtration.piLE
        (poissonDifference K b) n ω / (n : ℝ)
    rw [hω n]
    congr 1
    exact sum_congr rfl fun k _ ↦ hrow (ω k)
  have hvar := TendstoInMeasure.congr hvarae EventuallyEq.rfl hv
  have hCLT := bounded_martingale_difference_central_limit_of_variance_average
    hd hc (2 * M) v hD hvar
  let R (n : ℕ) (ω : ℕ → S) := (Real.sqrt (n : ℝ))⁻¹ * (b (ω 0) - b (ω n))
  have hRm (n : ℕ) : StronglyMeasurable (R n) :=
    ((hb.comp_measurable (measurable_pi_apply 0)).sub
      (hb.comp_measurable (measurable_pi_apply n))).const_mul _
  have hr0 : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hR0 (ω : ℕ → S) : Tendsto (fun n ↦ R n ω) atTop (𝓝 0) := by
    have hz : Tendsto (fun n : ℕ ↦ (Real.sqrt (n : ℝ))⁻¹ * (2 * (M : ℝ))) atTop (𝓝 0) := by
      simpa using hr0.mul_const (2 * (M : ℝ))
    apply squeeze_zero_norm (fun n ↦ ?_) hz
    change ‖(Real.sqrt (n : ℝ))⁻¹ * (b (ω 0) - b (ω n))‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (norm_sub_le _ _).trans (by linarith [hM (ω 0), hM (ω n)])
  have hRmeasure : TendstoInMeasure ν R atTop (fun _ ↦ (0 : ℝ)) :=
    tendstoInMeasure_of_tendsto_ae (fun n ↦ (hRm n).aestronglyMeasurable) (.of_forall hR0)
  have hsum := hCLT.add_of_tendstoInMeasure_const hRmeasure
    (fun n ↦ (hRm n).measurable.aemeasurable)
  convert hsum using 1
  · funext n ω
    have ht := poissonDifference_telescope K b f c hP ω n
    simp only [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul] at ht
    change (Real.sqrt (n : ℝ))⁻¹ * ((∑ k ∈ range n, f (ω k)) - (n : ℝ) * c) =
      (Real.sqrt (n : ℝ))⁻¹ * (∑ k ∈ range n, d k ω) +
        (Real.sqrt (n : ℝ))⁻¹ * (b (ω 0) - b (ω n))
    rw [ht]
    ring
  · funext x
    simp

end OptimizationDynamics

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- **Gaussian sampled limits for every finite irreducible chain.**
Original stochastic rows and native graph irreducibility construct the unique
invariant law and centered original Poisson bias for every observable. Its
actual original native row variances determine the Gaussian variance through
invariant averaging, with no common-row-variance condition. The sampled strong
law derives the needed martingale variance convergence from every initial law,
including periodic chains and zero asymptotic variance. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := inDistribution) (rate := "Gaussian limit for every finite irreducible observable")]
theorem markovChain_irreducible_gaussian_limit {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧ ∀ f : S → ℝ,
      ∃ b : S → ℝ, expectation π b = 0 ∧
        b - markovOperator K b = (f - fun _ ↦ expectation π f) ∧
          ∀ μ : ProbabilityMeasure S,
            TendstoInDistribution
              (fun (n : ℕ) (ω : ℕ → S) ↦ (Real.sqrt (n : ℝ))⁻¹ *
                ((∑ k ∈ range n, f (ω k)) - (n : ℝ) * expectation π f))
              atTop (id : ℝ → ℝ) (fun _ ↦ markovTrajectoryMeasure (toKernel hK) (μ : Measure S))
              (gaussianReal 0 (expectation π (fun s ↦ variance b (toKernel hK s))).toNNReal) := by
  obtain ⟨π, hπ, hunique, _C, _hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  obtain ⟨π', hπ', _hu', hslln⟩ := markovChain_irreducible_sampled_strong_law hK hI
  have heq := hunique π' hπ'
  subst π'
  refine ⟨π, hπ, hunique, fun f ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  refine ⟨b, hb.1, hb.2.1, fun μ ↦ ?_⟩
  let q (s : S) := variance b (toKernel hK s)
  have hq : StronglyMeasurable q := (measurable_of_countable q).stronglyMeasurable
  have hq0 : 0 ≤ expectation π q :=
    sum_nonneg fun s _ ↦ mul_nonneg (hπ.1.1 s) (variance_nonneg _ _)
  have hAm (n : ℕ) : StronglyMeasurable
      (fun ω : ℕ → S ↦ (∑ k ∈ range n, q (ω k)) / (n : ℝ)) :=
    ((range n).stronglyMeasurable_fun_sum fun k _ ↦
      hq.comp_measurable (measurable_pi_apply k)).div stronglyMeasurable_const
  have havg := tendstoInMeasure_of_tendsto_ae
    (fun n ↦ (hAm n).aestronglyMeasurable) (hslln q μ)
  apply markovChain_poisson_central_limit_of_variance_average (toKernel hK) (μ : Measure S)
    (measurable_of_countable b).stronglyMeasurable ‖b‖₊ (expectation π q).toNNReal
    (norm_le_pi_norm b) (by simpa only [Real.coe_toNNReal _ hq0] using havg) (expectation π f)
  intro s
  change b s - ∫ t, b t ∂toKernel hK s = f s - expectation π f
  rw [integral_toKernel hK s b]
  exact congrFun hb.2.1 s

end OptimizationDynamics.FiniteProbability
