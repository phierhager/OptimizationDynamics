/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteInvariant
public import OptimizationDynamics.Probability.FiniteMarkovKernel
import Mathlib.Analysis.SpecificLimits.Basic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Uniform mixing of finite Markov chains

A common minorization `K(s,t) ≥ δ ν(t)`, with `0 < δ ≤ 1` and `ν` a probability vector,
contracts total variation at rate `(1-δ)^n`. Invariant-law existence is proved separately for
every finite chain; the minorization is used only for uniqueness and quantitative convergence.
The statements concern distributions of the chain, not pathwise convergence of sampled states.
-/

public section

open Filter Function Topology

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] {K : S → S → ℝ}
  (hK : ∀ s, K s ∈ simplex S) {ν : S → ℝ} (hν : ν ∈ simplex S) {δ : ℝ}
  (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hminor : ∀ s t, δ * ν t ≤ K s t)

include hK hν hδ1 hminor

/-- The distance between two evolving probability laws contracts geometrically. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "(1 - minorization mass)^n")]
theorem markovChain_l1_mixing_le {p q : S → ℝ} (hp : p ∈ simplex S) (hq : q ∈ simplex S)
    (n : ℕ) :
    l1Distance ((fun μ ↦ mix μ K)^[n] p) ((fun μ ↦ mix μ K)^[n] q) ≤
      (1 - δ) ^ n * l1Distance p q := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply']
    calc
      l1Distance (mix ((fun μ ↦ mix μ K)^[n] p) K)
          (mix ((fun μ ↦ mix μ K)^[n] q) K) ≤
          (1 - δ) * l1Distance ((fun μ ↦ mix μ K)^[n] p) ((fun μ ↦ mix μ K)^[n] q) :=
        l1Distance_mix_le_of_minorization hK hν hminor
          (iterate_mem_simplex hK hp n) (iterate_mem_simplex hK hq n)
      _ ≤ (1 - δ) * ((1 - δ) ^ n * l1Distance p q) :=
        mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ1)
      _ = _ := by ring

/-- Every initial law approaches an invariant law at the Doeblin geometric rate. -/
@[folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "(1 - minorization mass)^n times initial distance")]
theorem markovChain_l1_error_le {p q : S → ℝ} (hp : p ∈ simplex S) (hq : IsInvariant K q)
    (n : ℕ) : l1Distance ((fun μ ↦ mix μ K)^[n] p) q ≤
      (1 - δ) ^ n * l1Distance p q := by
  have hfix (n : ℕ) : (fun μ ↦ mix μ K)^[n] q = q := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, hq.2]
  simpa only [hfix] using markovChain_l1_mixing_le hK hν hδ1 hminor hp hq.1 n

include hδ

/-- Doeblin's condition gives total-variation convergence to the constructed invariant law. -/
@[main_result, folklore,
  convergence (problem := finiteMarkovChain) (algorithm := markovTransition)
    (mode := totalVariation) (rate := "uniform geometric mixing")]
theorem markovChain_total_variation_convergence [Nonempty S] :
    ∃ q, IsInvariant K q ∧ ∀ p ∈ simplex S,
      Tendsto (fun n ↦ l1Distance ((fun μ ↦ mix μ K)^[n] p) q) atTop (𝓝 0) := by
  obtain ⟨q, hq⟩ := exists_invariant_distribution hK
  refine ⟨q, hq, fun p hp ↦ ?_⟩
  apply squeeze_zero (fun _ ↦ l1Distance_nonneg _ _)
    (markovChain_l1_error_le hK hν hδ1 hminor hp hq)
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1)
      (show 1 - δ < 1 by linarith)).mul_const (l1Distance p q)

end OptimizationDynamics.FiniteProbability
