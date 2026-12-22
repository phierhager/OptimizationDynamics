/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from
Mathlib/MeasureTheory/Constructions/ClosedCompactCylinders.lean
in leanprover-community/mathlib4,
commit 6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b (see [mathlib2026kolmogorov]).
Source: https://github.com/leanprover-community/mathlib4/blob/6135ffb78e8bcd3fcc8ec02f3f82ea0b0737358b/Mathlib/MeasureTheory/Constructions/ClosedCompactCylinders.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes: project import paths; Lean/mathlib v4.34.1 theorem names and measurability;
explicit nonnegative exponent facts where required by the pinned congruence tactic.
Only missing proofs are ported; existing v4.34.1 definitions are reused.
-/

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Constructions.ClosedCompactCylinders
public import Mathlib.Topology.Compactness.CompactSystem

/-! # Compact-system property of closed compact cylinders

The two missing attributed proofs reuse the native cylinder definitions.
A coordinatewise compact product gives the finite-intersection argument.
-/


@[expose] public section

open Set
namespace MeasureTheory
variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)] {t : Set (Π i, X i)}

theorem isClosed_of_mem_closedCompactCylinders (ht : t ∈ closedCompactCylinders X) :
    IsClosed t := by
  rw [closedCompactCylinders.eq_cylinder ht]
  exact (closedCompactCylinders.isClosed ht).preimage (Finset.continuous_restrict _)


variable (X) in
/-- Cylinders with compact closed bases form a compact system. -/
theorem isCompactSystem_closedCompactCylinders : IsCompactSystem (closedCompactCylinders X) := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC h_nonempty ↦ ?_
  classical
  let J n := closedCompactCylinders.finset (hC n)
  let K n := closedCompactCylinders.set (hC n)
  have hC_eq n : C n = cylinder (J n) (K n) := closedCompactCylinders.eq_cylinder (hC n)
  have hC_closed n : IsClosed (C n) := isClosed_of_mem_closedCompactCylinders (hC n)
  choose y hy using h_nonempty
  -- `T i` is the projection on coordinate `i` of the base of the first cylinder that depends on
  -- `i`. The points of the finite intersections can be modified to belong to the compact `pi T`.
  let T i : Set (X i) :=
    if h : ∃ n, i ∈ J n then (fun x ↦ x ⟨i, Nat.find_spec h⟩) '' K (Nat.find h) else {y 0 i}
  have hT_compact i : IsCompact (T i) := by
    simp only [T]
    split_ifs with h
    · exact (closedCompactCylinders.isCompact (hC _)).image (continuous_apply _)
    · exact isCompact_singleton
  have h_mem_T {i} (h : ∃ n, i ∈ J n) {x} (hx : x ∈ C (Nat.find h)) : x i ∈ T i := by
    simp only [T, h, ↓reduceDIte]
    rw [hC_eq, mem_cylinder] at hx
    exact ⟨_, hx, rfl⟩
  refine ((isCompact_univ_pi hT_compact).inter_iInter_nonempty C hC_closed fun u ↦ ?_).mono
    inter_subset_right
  obtain ⟨N, hN⟩ : ∃ N, ∀ n ∈ u, n ≤ N := ⟨u.sup id, fun n hn ↦ Finset.le_sup (f := id) hn⟩
  let z : Π i, X i := fun i ↦ if ∃ n ≤ N, i ∈ J n then y N i
    else if h : ∃ n, i ∈ J n then y (Nat.find h) i else y 0 i
  refine ⟨z, fun i _ ↦ ?_, mem_iInter₂.mpr fun n hn ↦ ?_⟩
  · simp only [z]
    split_ifs with h₁ h₂
    · obtain ⟨n, hnN, hn⟩ := h₁
      exact h_mem_T ⟨n, hn⟩ (mem_dissipate.mp (hy N) _ ((Nat.find_min' _ hn).trans hnN))
    · exact h_mem_T h₂ (mem_dissipate.mp (hy _) _ le_rfl)
    · simp [T, h₂]
  · have : (J n).restrict z = (J n).restrict (y N) := by ext; simp [z]; grind
    rw [hC_eq, mem_cylinder, this, ← mem_cylinder, ← hC_eq]
    exact mem_dissipate.mp (hy N) _ (hN n hn)


end MeasureTheory
