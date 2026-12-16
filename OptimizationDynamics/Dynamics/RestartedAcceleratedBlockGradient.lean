/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/RestartedDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026y]).
Changes: shared actual accelerated paths with rational extrapolation, ordinary objective
acceptance, finite sums for sample offsets, and no additional restart or sampling object.
-/

module

public import OptimizationDynamics.Dynamics.AcceleratedBlockGradient
import OptimizationDynamics.Meta.Provenance

/-! # Actual monotone accelerated coordinate restarts with disjoint sample epochs -/

@[expose] public section

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, AddCommGroup (E i)] [∀ i, Module ℝ (E i)]

/-- Accelerated paths at a finite horizon use exactly the preceding samples. -/
theorem acceleratedBlockGradient_congr_prefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (p₀ : PiLp 2 E × PiLp 2 E) {ω ω' : ℕ → ι} {n : ℕ}
    (hω : ∀ k < n, ω k = ω' k) :
    acceleratedBlockGradient L g p₀ ω n = acceleratedBlockGradient L g p₀ ω' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acceleratedBlockGradient_succ, acceleratedBlockGradient_succ,
      ih (fun k hk ↦ hω k (Nat.lt_succ_of_lt hk)), hω n (Nat.lt_succ_self n)]

/-- Each actual epoch starts both accelerated states at the preceding accepted point,
uses a fresh disjoint block of samples, and accepts the candidate only if its objective
does not increase. This differs from [paperlib2026y] by reusing the shared rational
accelerated path and ordinary `if` and finite sums, without parallel restart objects. -/
@[cite paperlib2026y (relation := adapted)]
noncomputable def restartedAcceleratedBlockGradient (f : PiLp 2 E → ℝ) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (K : ℕ → ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) : ℕ → PiLp 2 E
  | 0 => x₀
  | r + 1 =>
    let x := restartedAcceleratedBlockGradient f L g K x₀ ω r
    let y := (acceleratedBlockGradient L g (x, x)
      (fun j ↦ ω ((∑ t ∈ Finset.range r, K t) + j)) (K r)).1
    if f y ≤ f x then y else x

/-- Restarted paths start at the initial point. -/
@[simp]
theorem restartedAcceleratedBlockGradient_zero (f : PiLp 2 E → ℝ) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (K : ℕ → ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) :
    restartedAcceleratedBlockGradient f L g K x₀ ω 0 = x₀ := rfl

/-- Each successor runs and accepts the actual next epoch. -/
theorem restartedAcceleratedBlockGradient_succ (f : PiLp 2 E → ℝ) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (K : ℕ → ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) (r : ℕ) :
    restartedAcceleratedBlockGradient f L g K x₀ ω (r + 1) =
      let x := restartedAcceleratedBlockGradient f L g K x₀ ω r
      let y := (acceleratedBlockGradient L g (x, x)
        (fun j ↦ ω ((∑ t ∈ Finset.range r, K t) + j)) (K r)).1
      if f y ≤ f x then y else x := rfl

/-- Acceptance makes the actual objective nonincreasing for every sample path and
every schedule, independently of any derivative or regularity hypotheses. -/
theorem restartedAcceleratedBlockGradient_antitone (f : PiLp 2 E → ℝ) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (K : ℕ → ℕ) (x₀ : PiLp 2 E) (ω : ℕ → ι) :
    Antitone (fun r ↦ f (restartedAcceleratedBlockGradient f L g K x₀ ω r)) := by
  apply antitone_nat_of_succ_le
  intro r
  rw [restartedAcceleratedBlockGradient_succ]
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- The outer path uses only the samples consumed by its completed epochs. -/
theorem restartedAcceleratedBlockGradient_congr_prefix (f : PiLp 2 E → ℝ) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (K : ℕ → ℕ) (x₀ : PiLp 2 E) {ω ω' : ℕ → ι} {r : ℕ}
    (hω : ∀ k < ∑ t ∈ Finset.range r, K t, ω k = ω' k) :
    restartedAcceleratedBlockGradient f L g K x₀ ω r =
      restartedAcceleratedBlockGradient f L g K x₀ ω' r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Finset.sum_range_succ] at hω
    have hprev := ih (fun k hk ↦ hω k (by omega))
    rw [restartedAcceleratedBlockGradient_succ, restartedAcceleratedBlockGradient_succ, hprev]
    dsimp only
    have hc := acceleratedBlockGradient_congr_prefix L g
      (restartedAcceleratedBlockGradient f L g K x₀ ω' r,
        restartedAcceleratedBlockGradient f L g K x₀ ω' r)
      (ω := fun j ↦ ω ((∑ t ∈ Finset.range r, K t) + j))
      (ω' := fun j ↦ ω' ((∑ t ∈ Finset.range r, K t) + j))
      (n := K r) (fun k hk ↦ hω _ (by omega))
    rw [hc]

end OptimizationDynamics
