/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.ClassicalPopulationDynamics

/-!
# Regression tests for classical population dynamics (`11.13`–`11.16`)
-/

open Finset Set OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.ClassicalPopulationDynamics

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    {ℓ : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ}
    (hΦ : ∀ a i c, ℓ i (deviate a i c) - ℓ i a = Φ (deviate a i c) - Φ a)
    {x b : ℝ → ∀ i, A i → ℝ} (hflow : IsPotentialBestResponseFlow ℓ x b) :
    AntitoneOn (fun t ↦ multilinearPotential Φ (x t)) (Ici 0) :=
  bestResponse_potential_lyapunov_nonincreasing hΦ hflow

example {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    {ℓ : ι → (∀ j, A j) → ℝ} {Φ : (∀ j, A j) → ℝ}
    (hΦ : ∀ a i c, ℓ i (deviate a i c) - ℓ i a = Φ (deviate a i c) - Φ a)
    {x b : ℝ → ∀ i, A i → ℝ} (hflow : IsPotentialBestResponseFlow ℓ x b)
    {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Icc 0 T,
      nashGapProfile ℓ (x t) (b t) ≤
        (multilinearPotential Φ (x 0) - multilinearPotential Φ (x T)) / T :=
  bestResponse_potential_nash_gap_rate hΦ hflow hT

example (v : (Bool → ℝ) → Bool → ℝ) {p : Bool → ℝ} (hp : p ∈ simplex Bool) :
    bnnField v p = 0 ↔ IsPopulationNash v p :=
  bnn_rest_iff_is_population_nash v hp

example {v : (Bool → ℝ) → Bool → ℝ} {vDeriv x : ℝ → Bool → ℝ}
    (hst : IsPopulationODEDerivStable v (bnnField v) vDeriv x) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Icc 0 T,
      (∑ i, bnnExcess v (x t) i) * (∑ j, bnnExcess v (x t) j ^ 2) ≤
        bnnLyapunov v (x 0) / T :=
  bnn_excess_payoff_rate hst hT

example (v : (Bool → ℝ) → Bool → ℝ) {p : Bool → ℝ} (hp : p ∈ simplex Bool) :
    smithField v p = 0 ↔ IsPopulationNash v p :=
  smith_rest_iff_is_population_nash v hp

example {v : (Bool → ℝ) → Bool → ℝ} {vDeriv x : ℝ → Bool → ℝ}
    (hst : IsPopulationODEDerivStable v (smithField v) vDeriv x) {T : ℝ} (hT : 0 < T) :
    ∃ t ∈ Icc 0 T,
      (1 / 2 : ℝ) * ∑ i, ∑ k, x t k * max (v (x t) i - v (x t) k) 0 ^ 3 ≤
        smithLyapunov v (x 0) / T :=
  smith_pairwise_gap_rate hst hT

example (v : (Bool → ℝ) → Bool → ℝ)
    (hmono : (SetValuedOperator.ofFunction (simplexNegField v)).IsMonotone)
    (hv : Continuous v) {t : ℝ} (ht : 0 ≤ t) {x₀ p : Bool → ℝ}
    (hx₀ : x₀ ∈ simplex Bool) (hp : IsPopulationNash v p) :
    let e := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Bool ↦ ℝ)
    let hcont : Continuous (simplexNegField v) :=
      e.symm.continuous.comp ((hv.comp e.continuous).neg)
    let Φ := projectedEvolution nonempty_euclideanSimplex isClosed_euclideanSimplex
      convex_euclideanSimplex hmono hcont
    dist (Φ t (toEuclidean x₀)) (toEuclidean p) ≤ dist (toEuclidean x₀) (toEuclidean p) :=
  projectionDynamics_stable_contraction v hmono hv ht hx₀ hp

end OptimizationDynamicsTest.ClassicalPopulationDynamics
