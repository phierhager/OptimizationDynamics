/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.BestResponse
public import OptimizationDynamics.Game.CorrelatedEquilibrium
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Fictitious play and the best-response inclusion

Each player responds to the product of the other players' empirical marginals.
The continuous best-response inclusion permits any mixed best response. The
pointwise solution predicate below is for classical differentiable solutions.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] (ℓ : ι → (∀ j, A j) → ℝ)

/-- The profile of empirical marginals from the first `n` pure plays. -/
noncomputable def fictitiousBeliefs (a : ℕ → ∀ i, A i) (n : ℕ) : ∀ i, A i → ℝ :=
  fun i ↦ empiricalDistribution (fun t ↦ a t i) n

/-- Ordinary simultaneous fictitious play. The initial pure play is arbitrary and every later
    play is a pure best response to the opponents' empirical marginals. -/
def IsFictitiousPlay (a : ℕ → ∀ i, A i) : Prop :=
  ∀ n : ℕ, ∀ i, a (n + 1) i ∈ pureBestResponse ℓ i (fictitiousBeliefs a (n + 1))

/-- The beliefs after at least one observation are a feasible mixed profile. -/
theorem fictitiousBeliefs_mem_profiles (a : ℕ → ∀ i, A i) {n : ℕ} (hn : 0 < n) :
    fictitiousBeliefs a n ∈ (mixedExtension ℓ).profiles := by
  exact (mem_profiles_mixedExtension ℓ).2 fun i ↦ empiricalDistribution_mem (fun t ↦ a t i) hn

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (A i)] in
/-- After adding observation `n`, each empirical marginal is the weighted mean of its previous
    value and the newly observed action. The formula includes the first observation. -/
theorem fictitiousBeliefs_succ (a : ℕ → ∀ i, A i) (n : ℕ) (i : ι) (b : A i) :
    fictitiousBeliefs a (n + 1) i b = (n : ℝ) / (n + 1) * fictitiousBeliefs a n i b +
      (n + 1 : ℝ)⁻¹ * (Pi.single (a n i) 1 : A i → ℝ) b := by
  simp only [fictitiousBeliefs, empiricalDistribution, averageDistribution, Nat.cast_succ,
    sum_range_succ, mul_add]
  congr 1
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  field_simp

/-- Velocities in the best-response differential inclusion `x' ∈ BR(x) - x`. -/
def bestResponseVelocity (x : ∀ i, A i → ℝ) : Set (∀ i, A i → ℝ) :=
  {v | ∀ i, x i + v i ∈ (mixedExtension ℓ).bestResponse i x}

/-- Classical solutions of the best-response inclusion on a time set `s`. -/
def IsClassicalBestResponseSolution (s : Set ℝ) (x v : ℝ → ∀ i, A i → ℝ) : Prop :=
  ∀ t ∈ s, x t ∈ (mixedExtension ℓ).profiles ∧
    HasDerivWithinAt x (v t) s t ∧ v t ∈ bestResponseVelocity ℓ (x t)

end OptimizationDynamics.Game
