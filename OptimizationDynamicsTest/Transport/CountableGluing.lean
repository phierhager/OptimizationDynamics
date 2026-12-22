/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Probability.Wasserstein.CountableGluing
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-!
# Actual nonstationary Gaussian paths from original adjacent couplings

The unbounded-support original marginals are N(n,1). Each original pair is the
pushforward x ↦ (x,x+1) of N(n,1); native Gaussian transport verifies its exact
second marginal N(n+1,1). Actual countable gluing constructs a joint probability,
and its pair marginals force unit increments at every time almost surely.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Set Function Finset Preorder
namespace OptimizationDynamicsTest.CountableGluing

private def gaussianLaw (n : ℕ) : Measure ℝ := gaussianReal (n : ℝ) 1
private instance gaussianLaw_probability (n : ℕ) : IsProbabilityMeasure (gaussianLaw n) := by
  unfold gaussianLaw
  infer_instance
private def gaussianPair (n : ℕ) : Measure (ℝ × ℝ) :=
  (gaussianLaw n).map (fun x ↦ (x, x + 1))
private lemma gaussianPair_coupling (n : ℕ) :
    IsCoupling (gaussianPair n) (gaussianLaw n) (gaussianLaw (n + 1)) := by
  constructor
  · rw [gaussianPair, Measure.map_map measurable_fst (by fun_prop)]
    exact Measure.map_id
  · rw [gaussianPair, Measure.map_map measurable_snd (by fun_prop)]
    simpa [gaussianLaw, Function.comp_def, add_comm] using
      (gaussianReal_map_const_add (μ := (n : ℝ)) (v := 1) 1)

/-- A nonstationary unbounded-support Gaussian chain is constructed from its original
adjacent couplings, and all its sampled paths have the derived unit increments a.e. -/
example : ∃ Γ : Measure (ℕ → ℝ), IsProbabilityMeasure Γ ∧
    (∀ n, Γ.map (fun ω ↦ ω n) = gaussianReal (n : ℝ) 1) ∧
      (∀ᵐ ω ∂Γ, ∀ n : ℕ, ω (n + 1) = ω n + 1) := by
  obtain ⟨Γ, hprob, h₁, h₂⟩ :=
    exists_measure_chain_coupling gaussianLaw gaussianPair gaussianPair_coupling
  refine ⟨Γ, hprob, h₁, ?_⟩
  apply ae_all_iff.mpr
  intro n
  apply ae_iff.mpr
  have hs : MeasurableSet {p : ℝ × ℝ | p.2 ≠ p.1 + 1} :=
    (isClosed_eq continuous_snd (continuous_fst.add continuous_const)).measurableSet.compl
  change Γ ((fun ω : ℕ → ℝ ↦ (ω n, ω (n + 1))) ⁻¹' {p | p.2 ≠ p.1 + 1}) = 0
  rw [← Measure.map_apply (by fun_prop) hs, h₂ n, gaussianPair,
    Measure.map_apply (by fun_prop) hs]
  simp

end OptimizationDynamicsTest.CountableGluing
