/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity.Basic

/-!
# Sparse finite-flow certificates

Classical flow/cut weak duality, expressed through vertex divergence. The
application checker needs a feasible flow; it does not trust a maximum-flow
implementation or require a proof that its returned flow is maximal.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics.FiniteCut

variable {V : Type*} [Fintype V]

/-- Outgoing minus incoming flow at a vertex. -/
def divergence (flow : V → V → ℚ) (u : V) : ℚ :=
  ∑ v, (flow u v - flow v u)

/-- Capacity crossing a specified finite source side. -/
def cutCapacity [DecidableEq V] (capacity : V → V → ℚ) (side : Finset V) : ℚ :=
  ∑ u, ∑ v, if u ∈ side ∧ v ∉ side then capacity u v else 0

/-- Summation by parts for an arbitrary vertex potential. -/
@[folklore]
theorem potential_identity (flow : V → V → ℚ) (potential : V → ℚ) :
    (∑ u, potential u * divergence flow u) =
      ∑ u, ∑ v, (potential u - potential v) * flow u v := by
  unfold divergence
  simp_rw [Finset.mul_sum, mul_sub, sub_mul, Finset.sum_sub_distrib]
  congr 1
  exact Finset.sum_comm

variable [DecidableEq V]

/-- Conservation turns the indicator potential into source divergence. -/
@[folklore]
theorem source_potential (flow : V → V → ℚ) (source sink : V) (side : Finset V)
    (hs : source ∈ side) (ht : sink ∉ side)
    (hconserve : ∀ u, u ≠ source → u ≠ sink → divergence flow u = 0) :
    (∑ u, (if u ∈ side then (1 : ℚ) else 0) * divergence flow u) =
      divergence flow source := by
  calc
    _ = ∑ u, if u = source then divergence flow source else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u = source
      · subst u; simp [hs]
      · by_cases ht' : u = sink
        · subst u; simp [ht, hu]
        · simp [hu, hconserve u hu ht']
    _ = _ := by simp

/-- Any nonnegative capacity-feasible conserved flow bounds every source/sink
cut. Maximality, optimality and an integer capacity limit are not premises. -/
@[main_result, folklore]
theorem weak_duality (flow capacity : V → V → ℚ) (source sink : V)
    (side : Finset V) (hs : source ∈ side) (ht : sink ∉ side)
    (hnonneg : ∀ u v, 0 ≤ flow u v) (hcap : ∀ u v, flow u v ≤ capacity u v)
    (hconserve : ∀ u, u ≠ source → u ≠ sink → divergence flow u = 0) :
    divergence flow source ≤ cutCapacity capacity side := by
  rw [← source_potential flow source sink side hs ht hconserve, potential_identity]
  unfold cutCapacity
  apply Finset.sum_le_sum
  intro u _
  apply Finset.sum_le_sum
  intro v _
  by_cases hu : u ∈ side <;> by_cases hv : v ∈ side
  · simp [hu, hv]
  · simpa [hu, hv] using hcap u v
  · simpa [hu, hv] using neg_nonpos.mpr (hnonneg u v)
  · simp [hu, hv]

end OptimizationDynamics.FiniteCut
