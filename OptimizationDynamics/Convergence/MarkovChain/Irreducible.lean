/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteKernelMatrix
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import OptimizationDynamics.Probability.FiniteInvariant
public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Convergence.MarkovChain.StrongLaw
import OptimizationDynamics.Probability.FiniteIrreduciblePoisson
import OptimizationDynamics.Probability.FinitePoissonPower

/-! # Actual sampled ergodic averages under original finite graph criteria

Original primitivity, or original irreducibility including periodic chains,
constructs the unique invariant law and the needed original Poisson solution.
The existing bounded martingale-difference strong law then applies to the
actual original trajectory law from every initial probability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset Topology

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [Nonempty S] [MeasurableSpace S]
  [MeasurableSingletonClass S]

private theorem sampled_of_finite_poisson {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) {π f b : S → ℝ}
    (hP : b - markovOperator K b = f - fun _ ↦ expectation π f)
    (μ : ProbabilityMeasure S) :
    ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hK) (μ : Measure S),
      Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ)) atTop (𝓝 (expectation π f)) := by
  have hb : StronglyMeasurable b := (measurable_of_countable b).stronglyMeasurable
  apply markovChain_poisson_strong_law (toKernel hK) (μ : Measure S) hb ‖b‖₊
    (fun x ↦ norm_le_pi_norm b x) (expectation π f)
  intro x
  have hx := congrFun hP x
  change b x - ∫ y, b y ∂toKernel hK x = f x - expectation π f
  rw [integral_toKernel hK x b]
  exact hx

/-- **Almost-sure original sampled averages for primitive finite chains.**
Native primitivity constructs the unique invariant law and a centered original
Poisson solution, then the actual original path law gives the empirical limit
from every initial probability. No one-step common component is supplied. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := almostSure) (rate := "actual sampled empirical averages under native primitivity")]
theorem markovChain_primitive_sampled_strong_law [DecidableEq S] {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hP : Matrix.IsPrimitive K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧
      ∀ (f : S → ℝ) (μ : ProbabilityMeasure S),
        ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hK) (μ : Measure S),
          Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ))
            atTop (𝓝 (expectation π f)) := by
  obtain ⟨π, hπ, hunique, _m, _hm, _δ, _hδ, _hδ1, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_primitive hK hP
  refine ⟨π, hπ, hunique, fun f μ ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  exact sampled_of_finite_poisson hK hb.2.1 μ

/-- **Almost-sure ergodic theorem from original finite irreducibility.**
Original stochastic rows and native graph irreducibility construct the unique
invariant law and its actual sampled empirical limit from every initial law.
Periodic chains are included. This differs from [norris1997], Section 1.10,
by constructing the centered original Poisson bias through lazification and a
positive transition power before invoking the native sampled-path martingale law. -/
@[main_result, cite norris1997 "Section 1.10, ergodic theorem" (relation := adapted),
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := almostSure) (rate := "actual empirical averages for every finite irreducible chain")]
theorem markovChain_irreducible_sampled_strong_law {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) :
    ∃ π, IsInvariant K π ∧ (∀ q, IsInvariant K q → q = π) ∧
      ∀ (f : S → ℝ) (μ : ProbabilityMeasure S),
        ∀ᵐ ω ∂markovTrajectoryMeasure (toKernel hK) (μ : Measure S),
          Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ))
            atTop (𝓝 (expectation π f)) := by
  obtain ⟨π, hπ, hunique, _C, _hC, hsolve⟩ :=
    exists_invariant_and_unique_poisson_solution_of_irreducible hK hI
  refine ⟨π, hπ, hunique, fun f μ ↦ ?_⟩
  obtain ⟨b, hb, _hub⟩ := hsolve f
  exact sampled_of_finite_poisson hK hb.2.1 μ

end OptimizationDynamics.FiniteProbability
