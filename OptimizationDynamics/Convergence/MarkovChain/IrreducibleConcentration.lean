/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteVariance
public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Probability.MartingaleSelfNormalized
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Convergence.MarkovChain.Concentration
import OptimizationDynamics.Convergence.MarkovChain.Bernstein
import OptimizationDynamics.Convergence.MarkovChain.Freedman
import OptimizationDynamics.Convergence.MarkovChain.SelfNormalized
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import OptimizationDynamics.Probability.FiniteKernelMatrix
public import OptimizationDynamics.Probability.FinitePoisson
import OptimizationDynamics.Probability.FiniteIrreduciblePoisson

/-! # Constructed confidence for original finite irreducible chains

Original stochastic rows and native graph irreducibility construct the unique
invariant law and centered original Poisson bias. Existing actual-path tail and
confidence theorems then use the native variances of the original transition
rows. Neither a bias nor a variance certificate is supplied by the caller.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

private theorem finite_kernel_poisson {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)
    {π f b : S → ℝ} (hP : b - markovOperator K b = f - fun _ ↦ expectation π f) (s : S) :
    b s - OptimizationDynamics.markovOperator (toKernel hK) b s = f s - expectation π f := by
  change b s - ∫ t, b t ∂toKernel hK s = _
  rw [integral_toKernel hK s b]
  exact congrFun hP s

private theorem finite_kernel_variance {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)
    (b : S → ℝ) (s : S) :
    OptimizationDynamics.markovOperator (toKernel hK) (fun t ↦ (b t) ^ 2) s -
      (OptimizationDynamics.markovOperator (toKernel hK) b s) ^ 2 =
        variance b (toKernel hK s) := by
  change (∫ t, (b t) ^ 2 ∂toKernel hK s) - (∫ t, b t ∂toKernel hK s) ^ 2 = _
  rw [integral_toKernel hK s (fun t ↦ (b t) ^ 2), integral_toKernel hK s b,
    variance_toKernel hK b s]

variable [Nonempty S]

/-- **Constructed empirical tails from original finite irreducibility.** The
original rows and native graph construct the invariant mean and a positive
uniform constant. Every original sampled average has the displayed exponential
tail from every initial law, including for periodic chains. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "irreducible empirical tails with constructed bias constant")]
theorem markovChain_irreducible_sampled_concentration {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (f : S → ℝ) (μ : ProbabilityMeasure S)
        (N : ℕ) (_hN : 0 < N) (ε : ℝ) (_hε : 0 ≤ ε),
        (markovTrajectoryMeasure (toKernel hK) (μ : Measure S)).real
          {ω | 2 * (C * ‖f‖) / N + ε ≤
            |(∑ k ∈ range N, f (ω k)) / N - expectation π f|} ≤
          2 * Real.exp (-(N : ℝ) * ε ^ 2 / (8 * (C * ‖f‖) ^ 2)) := by
  obtain ⟨π, hπ, hunique, C, hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  refine ⟨π, hπ, hunique, C, hC, fun f μ N hN ε hε ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  let M : ℝ≥0 := ⟨C * ‖f‖, mul_nonneg hC.le (norm_nonneg _)⟩
  exact markovChain_poisson_concentration (toKernel hK) (μ : Measure S)
    (measurable_of_countable b).stronglyMeasurable M
    (fun s ↦ (norm_le_pi_norm b s).trans hb.2.2) (expectation π f)
    (finite_kernel_poisson hK hb.2.1) hN hε

/-- **Constructed Bernstein tails from original finite irreducibility.** The
centered original bias is constructed for every observable. Native original row
variances construct its finite maximum budget; no supplied variance bound or
one-step minorization is needed. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "constructed irreducible Bernstein tails with native row variances")]
theorem markovChain_irreducible_bernstein {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧ ∀ f : S → ℝ,
      ∃ b : S → ℝ, expectation π b = 0 ∧
        b - markovOperator K b = (f - fun _ ↦ expectation π f) ∧
          ∀ (μ : ProbabilityMeasure S) (N : ℕ) (_hN : 0 < N) (ε : ℝ) (_hε : 0 ≤ ε),
            (markovTrajectoryMeasure (toKernel hK) (μ : Measure S)).real
              {ω | 2 * ‖b‖ / N + ε ≤
                |(∑ k ∈ range N, f (ω k)) / N - expectation π f|} ≤
              2 * Real.exp (-(N : ℝ) * ε ^ 2 /
                (4 * (rowVarianceBound hK b : ℝ) + 4 * ‖b‖ * ε)) := by
  obtain ⟨π, hπ, hunique, _C, _hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  refine ⟨π, hπ, hunique, fun f ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  refine ⟨b, hb.1, hb.2.1, fun μ N hN ε hε ↦ ?_⟩
  have hv (s : S) :
      OptimizationDynamics.markovOperator (toKernel hK) (fun t ↦ (b t) ^ 2) s -
        (OptimizationDynamics.markovOperator (toKernel hK) b s) ^ 2 ≤ rowVarianceBound hK b := by
    rw [finite_kernel_variance hK b s]
    exact variance_toKernel_le_rowVarianceBound hK b s
  simpa only [coe_nnnorm] using markovChain_poisson_bernstein (toKernel hK) (μ : Measure S)
    (measurable_of_countable b).stronglyMeasurable ‖b‖₊ (norm_le_pi_norm b)
    (rowVarianceBound hK b) hv (expectation π f) (finite_kernel_poisson hK hb.2.1) hN hε

/-- **Constructed all-time Freedman bounds from original finite irreducibility.**
The constructed original bias determines the random variance sum directly from
native original row variances, simultaneously at every positive horizon and
from every initial probability. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "constructed irreducible all-time native variance-budget tail")]
theorem markovChain_irreducible_freedman {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧ ∀ f : S → ℝ,
      ∃ b : S → ℝ, expectation π b = 0 ∧
        b - markovOperator K b = (f - fun _ ↦ expectation π f) ∧
          ∀ (μ : ProbabilityMeasure S) (v : ℝ≥0) (r : ℝ) (_hr : 0 ≤ r),
            (markovTrajectoryMeasure (toKernel hK) (μ : Measure S)).real {ω | ∃ N > 0,
              (2 * ‖b‖ + r) / N ≤ |(∑ k ∈ range N, f (ω k)) / N - expectation π f| ∧
                (∑ k ∈ range N, variance b (toKernel hK (ω k))) ≤ v} ≤
              2 * Real.exp (-r ^ 2 / (4 * (v : ℝ) + 4 * ‖b‖ * r)) := by
  obtain ⟨π, hπ, hunique, _C, _hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  refine ⟨π, hπ, hunique, fun f ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  refine ⟨b, hb.1, hb.2.1, fun μ v r hr ↦ ?_⟩
  simpa only [coe_nnnorm, finite_kernel_variance hK b] using
    markovChain_poisson_freedman (toKernel hK) (μ : Measure S)
      (measurable_of_countable b).stronglyMeasurable ‖b‖₊ (norm_le_pi_norm b)
      (expectation π f) (finite_kernel_poisson hK hb.2.1) v hr

/-- **Constructed self-normalized confidence from original finite irreducibility.**
Native original row variances of the constructed centered bias select the actual
confidence radius at every positive horizon. Neither the bias nor a variance
budget or level-selection certificate is supplied by the caller. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := highProbability)
    (rate := "constructed irreducible all-time self-normalized confidence")]
theorem markovChain_irreducible_self_normalized {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧ ∀ f : S → ℝ,
      ∃ b : S → ℝ, expectation π b = 0 ∧
        b - markovOperator K b = (f - fun _ ↦ expectation π f) ∧
          ∀ (μ : ProbabilityMeasure S) (v₀ δ : ℝ≥0)
            (_hv₀ : 0 < v₀) (_hδ : 0 < δ) (_hδ1 : δ ≤ 1),
            (markovTrajectoryMeasure (toKernel hK) (μ : Measure S)).real {ω | ∃ N > 0,
              (2 * ‖b‖ + selfNormalizedRadius (2 * ‖b‖₊) v₀ δ
                (∑ k ∈ range N, variance b (toKernel hK (ω k)))) / N ≤
                  |(∑ k ∈ range N, f (ω k)) / N - expectation π f|} ≤ δ := by
  obtain ⟨π, hπ, hunique, _C, _hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  refine ⟨π, hπ, hunique, fun f ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  refine ⟨b, hb.1, hb.2.1, fun μ v₀ δ hv₀ hδ hδ1 ↦ ?_⟩
  simpa only [coe_nnnorm, finite_kernel_variance hK b] using
    markovChain_poisson_self_normalized (toKernel hK) (μ : Measure S)
      (measurable_of_countable b).stronglyMeasurable ‖b‖₊ (norm_le_pi_norm b)
      (expectation π f) (finite_kernel_poisson hK hb.2.1) v₀ δ hv₀ hδ hδ1

end OptimizationDynamics.FiniteProbability
