/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Order.Filter.Extr
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.EReal.Operations
import Mathlib.Topology.MetricSpace.Bounded

/-! # Approximate minimizers shared by oracle and equilibrium models

The existing approximate-minimum predicate and perturbation estimates are moved
from `Game.Stability`, which continues to re-export their public names.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

/-- `a` minimizes `f` over `s` up to `ε`: `f a ≤ f b + ε` for all `b ∈ s`. For losses `f` this is
an `ε`-best response. -/
def IsApproxMinOn {α : Type*} (ε : ℝ) (f : α → ℝ) (s : Set α) (a : α) : Prop :=
  ∀ b ∈ s, f a ≤ f b + ε

section ApproxMin

variable {α : Type*} {f g : α → ℝ} {s t : Set α} {a : α} {ε δ : ℝ}

theorem isApproxMinOn_zero_iff : IsApproxMinOn 0 f s a ↔ ∀ b ∈ s, f a ≤ f b := by
  simp [IsApproxMinOn]

/-- At zero tolerance the existing approximate predicate is ordinary minimization. -/
theorem isApproxMinOn_zero_iff_isMinOn : IsApproxMinOn 0 f s a ↔ IsMinOn f s a := by
  constructor
  · intro h b hb
    change f a ≤ f b
    simpa only [add_zero] using h b hb
  · intro h b hb
    have hh : f a ≤ f b := h hb
    simpa only [add_zero] using hh

/-- Ordinary minimization certifies every nonnegative tolerance. -/
theorem IsMinOn.isApproxMinOn (h : IsMinOn f s a) (hε : 0 ≤ ε) :
    IsApproxMinOn ε f s a := by
  intro b hb
  exact (h hb).trans (le_add_of_nonneg_right hε)

/-- Enlarging the error budget preserves an approximate minimum. -/
theorem IsApproxMinOn.mono_error (h : IsApproxMinOn ε f s a) (hεδ : ε ≤ δ) :
    IsApproxMinOn δ f s a := by
  intro b hb
  linarith only [h b hb, hεδ]

/-- Restricting the comparison domain preserves an approximate minimum. -/
theorem IsApproxMinOn.mono_set (h : IsApproxMinOn ε f s a) (ht : t ⊆ s) :
    IsApproxMinOn ε f t a := fun b hb ↦ h b (ht hb)

/-- **An exact best response is a `2δ`-best response after a `δ`-perturbation.** -/
theorem IsMinOn.isApproxMinOn_of_abs_sub_le (h : IsMinOn f s a) (ha : a ∈ s)
    (hfg : ∀ b ∈ s, |f b - g b| ≤ δ) : IsApproxMinOn (2 * δ) g s a := by
  intro b hb
  have h1 := abs_sub_le_iff.mp (hfg b hb)
  have h2 := abs_sub_le_iff.mp (hfg a ha)
  have h3 : f a ≤ f b := h hb
  linarith [h1.1, h1.2, h2.1, h2.2]

/-- **An `ε`-best response is an `(ε + 2δ)`-best response after a `δ`-perturbation.** -/
theorem IsApproxMinOn.of_abs_sub_le (h : IsApproxMinOn ε f s a) (ha : a ∈ s)
    (hfg : ∀ b ∈ s, |f b - g b| ≤ δ) : IsApproxMinOn (ε + 2 * δ) g s a := by
  intro b hb
  have h1 := abs_sub_le_iff.mp (hfg b hb)
  have h2 := abs_sub_le_iff.mp (hfg a ha)
  have h3 := h b hb
  linarith [h1.1, h1.2, h2.1, h2.2]

end ApproxMin

/-- Compactness constructs a feasible approximate minimum at every nonnegative
tolerance, using the attained ordinary minimum of a continuous objective. -/
theorem IsCompact.exists_isApproxMinOn {α : Type*} [TopologicalSpace α]
    {s : Set α} {f : α → ℝ} (hs : IsCompact s) (hne : s.Nonempty)
    (hf : ContinuousOn f s) {ε : ℝ} (hε : 0 ≤ ε) :
    ∃ a ∈ s, IsApproxMinOn ε f s a := by
  obtain ⟨a, ha, hmin⟩ := hs.exists_isMinOn hne hf
  exact ⟨a, ha, IsMinOn.isApproxMinOn hmin hε⟩

end OptimizationDynamics
