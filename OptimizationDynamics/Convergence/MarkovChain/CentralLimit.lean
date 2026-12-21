/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Probability.FiniteKernelMatrix
public import OptimizationDynamics.Probability.FinitePoisson
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import OptimizationDynamics.Probability.PoissonVariance
import OptimizationDynamics.Probability.FiniteIrreduciblePoisson
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import OptimizationDynamics.Probability.MartingaleCentralLimit

/-! # Gaussian limits of actual sampled Markov sums

A bounded original Poisson solution and constant native original row variance
derive the actual martingale central limit theorem. The bounded original
endpoint term vanishes after square-root normalization. Native Slutsky transfers
the Gaussian law to the original sampled sum. Original finite irreducibility
constructs the centered bias before the row-variance condition is checked.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter Function Topology
open scoped NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

/-- A bounded original Poisson solution with constant native original row
variance gives a Gaussian limit of the actual original sampled centered sums,
from every initial probability. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := inDistribution) (rate := "Gaussian limit under square-root normalization")]
theorem markovChain_poisson_central_limit (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {b f : S → ℝ} (hb : StronglyMeasurable b)
    (M v : ℝ≥0) (hM : ∀ x, ‖b x‖ ≤ M) (hv : ∀ x, variance b (K x) = (v : ℝ))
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
  have hvar (n : ℕ) : ν[fun ω ↦ (d n ω) ^ 2 | ℱ n] =ᵐ[ν] fun _ ↦ (v : ℝ) := by
    filter_upwards [poissonDifference_condExp_sq K μ hb M hM n] with ω hω
    have hbx : MemLp b 2 (K (ω n)) := .of_bound hb.aestronglyMeasurable M (.of_forall hM)
    have hx := hv (ω n)
    rw [variance_eq_sub hbx] at hx
    exact hω.trans hx
  have hCLT := bounded_martingale_difference_central_limit hd hc (2 * M) v hD hvar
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

/-- **Constructed Gaussian sampled limits under original finite irreducibility.**
Original graph data construct the unique invariant law and centered original
bias. Whenever its native original row variance is constant, the actual sampled
centered sums converge to the corresponding Gaussian law from every initial
probability, including periodic chains. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := inDistribution)
    (rate := "constructed Gaussian limit for constant original row variance")]
theorem markovChain_irreducible_central_limit {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧ ∀ f : S → ℝ,
      ∃ b : S → ℝ, expectation π b = 0 ∧
        b - markovOperator K b = (f - fun _ ↦ expectation π f) ∧
          ∀ v : ℝ≥0, (∀ s, variance b (toKernel hK s) = (v : ℝ)) →
            ∀ μ : ProbabilityMeasure S,
              TendstoInDistribution
                (fun (n : ℕ) (ω : ℕ → S) ↦ (Real.sqrt (n : ℝ))⁻¹ *
                  ((∑ k ∈ range n, f (ω k)) - (n : ℝ) * expectation π f))
                atTop (id : ℝ → ℝ) (fun _ ↦ markovTrajectoryMeasure (toKernel hK) (μ : Measure S))
                (gaussianReal 0 v) := by
  obtain ⟨π, hπ, hunique, _C, _hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  refine ⟨π, hπ, hunique, fun f ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  refine ⟨b, hb.1, hb.2.1, fun v hv μ ↦ ?_⟩
  apply markovChain_poisson_central_limit (toKernel hK) (μ : Measure S)
    (measurable_of_countable b).stronglyMeasurable ‖b‖₊ v (norm_le_pi_norm b) hv (expectation π f)
  intro s
  change b s - ∫ t, b t ∂toKernel hK s = f s - expectation π f
  rw [integral_toKernel hK s b]
  exact congrFun hb.2.1 s

end OptimizationDynamics.FiniteProbability
