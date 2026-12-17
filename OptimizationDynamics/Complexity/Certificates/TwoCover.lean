/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance

public import Mathlib.Data.Set.Operations
public import Mathlib.Order.Defs.PartialOrder
public import Aesop.BuiltinRules
import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Order.Basic

/-!
# Twofold covers and runner-up certificates

Ordinary dominance preserves a minimum but can discard every competitor to
an incumbent. A twofold cover either retains the object itself or supplies
two distinct dominating representatives. Such covers compose and survive
injective common extensions. They transfer a runner-up lower bound even
when one representative is the incumbent.

This is classical multiplicity-preserving simulation and order reasoning.
The application must prove that extensions are injective and that retained
paths represent distinct admissible objects. No new general k-best-path
theorem or complete polygon-program verification is claimed here.
-/

@[expose] public section

namespace OptimizationDynamics.Dominance

/-- Literal retention or two distinct dominating representatives. -/
def TwoCover {α : Type*} (represented : Set α) (dominates : α → α → Prop) (a : α) : Prop :=
  a ∈ represented ∨ ∃ b ∈ represented, ∃ c ∈ represented,
    b ≠ c ∧ dominates a b ∧ dominates a c

/-- Twofold dominance survives a second pruning pass. -/
@[folklore]
theorem TwoCover.trans {α : Type*} {first second : Set α} {D : α → α → Prop}
    (htrans : ∀ {x y z : α}, D x y → D y z → D x z) {a : α} (ha : TwoCover first D a)
    (hcover : ∀ b ∈ first, TwoCover second D b) : TwoCover second D a := by
  rcases ha with ha | ⟨b, hb, c, hc, hbc, hab, hac⟩
  · exact hcover a ha
  · rcases hcover b hb with hb' | ⟨u, hu, v, hv, huv, hbu, hbv⟩
    · rcases hcover c hc with hc' | ⟨u, hu, v, hv, huv, hcu, hcv⟩
      · exact Or.inr ⟨b, hb', c, hc', hbc, hab, hac⟩
      · exact Or.inr ⟨u, hu, v, hv, huv, htrans hac hcu, htrans hac hcv⟩
    · exact Or.inr ⟨u, hu, v, hv, huv, htrans hab hbu, htrans hab hbv⟩

/-- A common extension must preserve distinctness as well as dominance. -/
@[folklore]
theorem TwoCover.image {α β : Type*} {s : Set α} {D : α → α → Prop}
    {E : β → β → Prop} {a : α} (ha : TwoCover s D a) (f : α → β)
    (hf : Function.Injective f) (hD : ∀ x y, D x y → E (f x) (f y)) :
    TwoCover (f '' s) E (f a) := by
  rcases ha with ha | ⟨b, hb, c, hc, hbc, hab, hac⟩
  · exact Or.inl ⟨a, ha, rfl⟩
  · exact Or.inr ⟨f b, ⟨b, hb, rfl⟩, f c, ⟨c, hc, rfl⟩,
      fun h ↦ hbc (hf h), hD a b hab, hD a c hac⟩

/-- At least one of two distinct dominators differs from a fixed incumbent,
so a runner-up lower bound transfers to every other covered object. -/
@[main_result, folklore]
theorem TwoCover.runner_up_lower {α β : Type*} [Preorder β]
    {s : Set α} {D : α → α → Prop} {a incumbent : α} {cost : α → β} {lower : β}
    (ha : TwoCover s D a) (hne : a ≠ incumbent)
    (hcost : ∀ x y, D x y → cost y ≤ cost x)
    (hbound : ∀ b ∈ s, b ≠ incumbent → lower ≤ cost b) : lower ≤ cost a := by
  classical
  rcases ha with ha | ⟨b, hb, c, hc, hbc, hab, hac⟩
  · exact hbound a ha hne
  · by_cases hbi : b = incumbent
    · have hci : c ≠ incumbent := fun h ↦ hbc (hbi.trans h.symm)
      exact (hbound c hc hci).trans (hcost a c hac)
    · exact (hbound b hb hbi).trans (hcost a b hab)

end OptimizationDynamics.Dominance
