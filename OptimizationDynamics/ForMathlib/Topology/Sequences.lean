/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.Defs.Sequences
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Convergence from uniqueness of subsequential limits

A sequence all of whose subsequences have convergent subsequences, and all of whose convergent
subsequences have the same limit `a`, converges to `a`. This is the standard way to upgrade
"every cluster point is a solution, and solutions are unique (or the distance to each solution
converges)" to convergence of the whole sequence. The statements use subsequences only, so they
apply in non-first-countable spaces such as the weak topology of a normed space, where cluster
points of sequences in the sense of `MapClusterPt` need not be limits of subsequences.

## Main results

* `tendsto_nhds_of_subseq_of_unique`: convergence from subsequential precompactness and a unique
  subsequential limit.
* `IsSeqCompact.tendsto_nhds_of_unique`: the same for sequences in a sequentially compact set.

Intended for upstreaming to `Mathlib.Topology.Sequences`.
-/

public section

open Filter Topology

variable {X : Type*} [TopologicalSpace X] {x : ℕ → X} {a : X} {s : Set X}

/-- **Unique subsequential limit principle.** If every subsequence of `x` has a convergent
subsequence, and every convergent subsequence of `x` converges to `a`, then `x` converges to
`a`. -/
theorem tendsto_nhds_of_subseq_of_unique
    (hsub : ∀ φ : ℕ → ℕ, StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ b, Tendsto (x ∘ φ ∘ ψ) atTop (𝓝 b))
    (huniq : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b, Tendsto (x ∘ φ) atTop (𝓝 b) → b = a) :
    Tendsto x atTop (𝓝 a) := by
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨φ₀, -, hφ₀⟩ := strictMono_subseq_of_tendsto_atTop hns
  obtain ⟨ψ, hψ, b, hb⟩ := hsub (ns ∘ φ₀) hφ₀
  obtain rfl := huniq (ns ∘ φ₀ ∘ ψ) (hφ₀.comp hψ) b hb
  exact ⟨φ₀ ∘ ψ, hb⟩

/-- A sequence in a sequentially compact set converges to `a` as soon as every convergent
subsequence converges to `a`. -/
theorem IsSeqCompact.tendsto_nhds_of_unique (hs : IsSeqCompact s) (hx : ∀ n, x n ∈ s)
    (huniq : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ b, Tendsto (x ∘ φ) atTop (𝓝 b) → b = a) :
    Tendsto x atTop (𝓝 a) := by
  refine tendsto_nhds_of_subseq_of_unique (fun φ _ ↦ ?_) huniq
  obtain ⟨b, -, ψ, hψ, hb⟩ := hs fun n ↦ hx (φ n)
  exact ⟨ψ, hψ, b, hb⟩
