/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.MarkovMarginal
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
import OptimizationDynamics.Convergence.MarkovChain.Wasserstein

/-! # Mixing of actual sampled Markov and stationary controlled trajectories

The native coordinate law of the already constructed path equals the original
kernel-law iterate. This identifies the existing Wasserstein and weak-convergence
estimates with the actual sampled chain, including stationary controlled paths.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Set Topology OptimizationDynamics
open scoped ENNReal NNReal

namespace OptimizationDynamics

variable {S : Type*} [MeasurableSpace S] [PseudoMetricSpace S]
  [SecondCountableTopology S] [OpensMeasurableSpace S]
  (K : Kernel S S) [IsMarkovKernel K] (C : Kernel (S × S) (S × S)) [IsMarkovKernel C]

/-- The actual sampled coordinate laws obey the original coupling's geometric
Wasserstein error bound relative to an invariant probability. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := wassersteinOne) (rate := "q^n times initial cost for sampled laws")]
theorem markovTrajectory_wasserstein_error_bound
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ π : ProbabilityMeasure S) (hπ : K.Invariant (π : Measure S)) (n : ℕ) :
    wassersteinOneEDist (markovMarginal K μ n : Measure S) (π : Measure S) ≤
      (q : ℝ≥0∞) ^ n * wassersteinOneEDist (μ : Measure S) (π : Measure S) := by
  rw [markovMarginal_eq_iterate]
  exact Kernel.markovChain_wasserstein_error_bound K C hC q hD μ π hπ n

/-- Actual sampled coordinate probabilities converge weakly to the invariant
probability under the original strict coupling contraction. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "weak convergence of actual sampled coordinate laws")]
theorem markovTrajectory_weak_convergence
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2)) (q : ℝ≥0) (hq : q < 1)
    (hD : ∀ p, ∫⁻ z, edist z.1 z.2 ∂C p ≤ q * edist p.1 p.2)
    (μ π : ProbabilityMeasure S) (hπ : K.Invariant (π : Measure S))
    (hW : wassersteinOneEDist (μ : Measure S) (π : Measure S) ≠ ∞) :
    Tendsto (markovMarginal K μ) atTop (𝓝 π) := by
  change Tendsto (fun n ↦ markovMarginal K μ n) atTop (𝓝 π)
  simpa only [markovMarginal_eq_iterate] using
    Kernel.markovChain_wasserstein_weak_convergence K C hC q hq hD μ π hπ hW

namespace ControlledMarkovProcess

variable {A : Type*} [MeasurableSpace A] (P : ControlledMarkovProcess S A)

/-- The actual controlled path's sampled coordinate laws converge under a strict
coupling of the original stationary policy-induced state transition. -/
@[folklore,
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := lastIterate) (rate := "weak convergence of actual stationary controlled marginals")]
theorem stationary_trajectory_weak_convergence (π : Kernel S A) [IsMarkovKernel π]
    (D : Kernel (S × S) (S × S)) [IsMarkovKernel D]
    (hD : ∀ p, IsCoupling (D p) (P.policyTransition π p.1) (P.policyTransition π p.2))
    (q : ℝ≥0) (hq : q < 1)
    (hcontract : ∀ p, ∫⁻ z, edist z.1 z.2 ∂D p ≤ q * edist p.1 p.2)
    (μ ρ : ProbabilityMeasure S) (hρ : (P.policyTransition π).Invariant (ρ : Measure S))
    (hW : wassersteinOneEDist (μ : Measure S) (ρ : Measure S) ≠ ∞) :
    Tendsto (fun n ↦ (P.trajectoryMeasure (stationaryHistoryPolicy π)
      (μ : Measure S)).toProbabilityMeasure.map (fun ω ↦ ω n)) atTop (𝓝 ρ) := by
  have heq (n : ℕ) : (P.trajectoryMeasure (stationaryHistoryPolicy π)
      (μ : Measure S)).toProbabilityMeasure.map (fun ω ↦ ω n) =
        (Kernel.probabilityPush (P.policyTransition π))^[n] μ :=
    Subtype.ext (P.stationary_trajectory_marginal_iterate μ π n)
  simp_rw [heq]
  exact Kernel.markovChain_wasserstein_weak_convergence _ D hD q hq hcontract μ ρ hρ hW

end ControlledMarkovProcess

end OptimizationDynamics
