/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Logic.Relation
public import Mathlib.Data.Rat.Init
public import Mathlib.Tactic.Attr.Core
public import Aesop.BuiltinRules
import Mathlib.Algebra.Order.Ring.Rat

/-!
# Dominating covers for resource-label certificates

Classical forward simulation validates pruning without requiring every retained
label to be attainable. The application supplies geometric path enumeration and
checks the finite transition-cover inequalities separately. This module checks
the generic induction and the count/anchor/cost dominance arithmetic.
-/

@[expose] public section

namespace OptimizationDynamics.Dominance

/-- Every reachable object has a represented dominating object if the initial
cover and each one-step cover hold. This is ordinary simulation induction. -/
@[folklore]
theorem reachable_cover {α β : Type*} (step : α → α → Prop)
    (represented : β → Prop) (covers : α → β → Prop) {start finish : α}
    (initial : ∃ b, represented b ∧ covers start b)
    (closed : ∀ a a' b, step a a' → represented b → covers a b →
      ∃ b', represented b' ∧ covers a' b')
    (path : Relation.ReflTransGen step start finish) :
    ∃ b, represented b ∧ covers finish b := by
  induction path with
  | refl => exact initial
  | @tail a a' _ hstep ih =>
    obtain ⟨b, hb, hcover⟩ := ih
    exact closed a a' b hstep hb hcover

/-- Lower bounds on all eligible representatives transfer to every eligible
reachable object when dominance preserves eligibility and decreases cost. -/
@[main_result, folklore]
theorem reachable_lower_bound {α : Type*} (step covers : α → α → Prop)
    (represented eligible : α → Prop) (cost : α → ℚ) (lower : ℚ)
    {start finish : α} (initial : ∃ b, represented b ∧ covers start b)
    (closed : ∀ a a' b, step a a' → represented b → covers a b →
      ∃ b', represented b' ∧ covers a' b')
    (terminal : ∀ a b, covers a b → eligible a → eligible b ∧ cost b ≤ cost a)
    (bound : ∀ b, represented b → eligible b → lower ≤ cost b)
    (path : Relation.ReflTransGen step start finish) (hf : eligible finish) :
    lower ≤ cost finish := by
  obtain ⟨b, hb, hcover⟩ := reachable_cover step represented covers initial closed path
  obtain ⟨heligible, hcost⟩ := terminal finish b hcover hf
  exact (bound b hb heligible).trans hcost

/-- Count, mandatory-anchor membership and integer/rational path cost. -/
structure Label where
  /-- Optional receiver mass already enclosed. -/
  count : ℕ
  /-- Whether the mandatory anchor is already enclosed. -/
  anchored : Bool
  /-- Open-path lower edge cost. -/
  cost : ℚ

/-- A dominating label has at least the count, preserves mandatory-anchor
membership and has no larger cost. Geometry/state equality is separate. -/
def Covers (a b : Label) : Prop :=
  a.count ≤ b.count ∧ (a.anchored = true → b.anchored = true) ∧ b.cost ≤ a.cost

/-- Adding the same disjoint shell and edge preserves dominance, including
an optional saturation of the receiver count. -/
def advance (cap added : ℕ) (seen : Bool) (edge : ℚ) (a : Label) : Label where
  count := min cap (a.count + added)
  anchored := a.anchored || seen
  cost := a.cost + edge

@[folklore]
theorem Covers.advance {a b : Label} (h : Covers a b) (cap added : ℕ)
    (seen : Bool) (edge : ℚ) :
    Covers (advance cap added seen edge a) (advance cap added seen edge b) := by
  obtain ⟨hmass, hanchor, hcost⟩ := h
  change min cap (a.count + added) ≤ min cap (b.count + added) ∧
    ((a.anchored || seen) = true → (b.anchored || seen) = true) ∧
    b.cost + edge ≤ a.cost + edge
  refine ⟨min_le_min_left _ (Nat.add_le_add_right hmass _), ?_, add_le_add hcost le_rfl⟩
  simp only [Bool.or_eq_true]
  rintro (ha | hs)
  · exact Or.inl (hanchor ha)
  · exact Or.inr hs

/-- Count/anchor acceptance is upward closed under this dominance. -/
@[folklore]
theorem Covers.accepted {a b : Label} (h : Covers a b) (quota : ℕ)
    (hquota : quota ≤ a.count) (hanchor : a.anchored = true) :
    quota ≤ b.count ∧ b.anchored = true ∧ b.cost ≤ a.cost :=
  ⟨hquota.trans h.1, h.2.1 hanchor, h.2.2⟩

end OptimizationDynamics.Dominance
