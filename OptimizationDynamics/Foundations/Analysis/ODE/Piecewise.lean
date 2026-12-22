/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/GlobalLipschitzODE.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026aa]).
Changes: standard integral-curve predicates, shared interval gluing and a proved
existence-based evolution constructor, without a fallback or a supplied solution.
-/

module

public import Mathlib.Analysis.ODE.Basic
import OptimizationDynamics.Meta.Provenance

/-! # Gluing integral curves on adjacent closed intervals -/

@[expose] public section

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Matching integral curves on adjacent closed intervals glue to an actual integral
curve on their union. This differs from [paperlib2026aa] by expressing both inputs
and the result with the standard `IsIntegralCurveOn` interface. -/
@[cite paperlib2026aa (relation := adapted)]
theorem IsIntegralCurveOn.piecewise_Icc {f : ℝ → E → E} {p q r : ℝ}
    (hpq : p ≤ q) (hqr : q ≤ r) {γ₁ γ₂ : ℝ → E} (hjoin : γ₁ q = γ₂ q)
    (hγ₁ : IsIntegralCurveOn γ₁ f (Set.Icc p q))
    (hγ₂ : IsIntegralCurveOn γ₂ f (Set.Icc q r)) :
    IsIntegralCurveOn (fun s ↦ if s ≤ q then γ₁ s else γ₂ s) f (Set.Icc p r) := by
  let γ : ℝ → E := fun s ↦ if s ≤ q then γ₁ s else γ₂ s
  have heq₁ : Set.EqOn γ γ₁ (Set.Icc p q) := fun s hs ↦ by
    simp only [γ, hs.2, ↓reduceIte]
  have heq₂ : Set.EqOn γ γ₂ (Set.Icc q r) := by
    intro s hs
    rcases eq_or_lt_of_le hs.1 with rfl | hgt
    · simp only [γ, le_rfl, ↓reduceIte, hjoin]
    · simp only [γ, not_le.mpr hgt, ↓reduceIte]
  intro t ht
  rcases lt_trichotomy t q with hlt | rfl | hgt
  · have hnhds : Set.Icc p q ∈ 𝓝[Set.Icc p r] t :=
      mem_nhdsWithin.mpr ⟨Set.Iio q, isOpen_Iio, hlt, fun s ⟨hs1, hs2⟩ ↦ ⟨hs2.1, le_of_lt hs1⟩⟩
    have hd : HasDerivWithinAt γ₁ (f t (γ₁ t)) (Set.Icc p r) t :=
      (hγ₁ t ⟨ht.1, hlt.le⟩).mono_of_mem_nhdsWithin hnhds
    have hval : γ t = γ₁ t := heq₁ ⟨ht.1, hlt.le⟩
    exact (hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem hnhds fun s hs ↦ heq₁ hs) hval).congr_deriv
      (congrArg (f t) hval.symm)
  · have hd₁ : HasDerivWithinAt γ (f t (γ t)) (Set.Icc p t) t :=
      ((hγ₁ t ⟨hpq, le_rfl⟩).congr heq₁ (heq₁ ⟨hpq, le_rfl⟩)).congr_deriv
        (congrArg (f t) (heq₁ ⟨hpq, le_rfl⟩).symm)
    have hd₂ : HasDerivWithinAt γ (f t (γ t)) (Set.Icc t r) t :=
      ((hγ₂ t ⟨le_rfl, hqr⟩).congr heq₂ (heq₂ ⟨le_rfl, hqr⟩)).congr_deriv
        (congrArg (f t) (heq₂ ⟨le_rfl, hqr⟩).symm)
    simpa only [Set.Icc_union_Icc_eq_Icc hpq hqr] using hd₁.union hd₂
  · have hnhds : Set.Icc q r ∈ 𝓝[Set.Icc p r] t :=
      mem_nhdsWithin.mpr ⟨Set.Ioi q, isOpen_Ioi, hgt, fun s ⟨hs1, hs2⟩ ↦ ⟨le_of_lt hs1, hs2.2⟩⟩
    have hd : HasDerivWithinAt γ₂ (f t (γ₂ t)) (Set.Icc p r) t :=
      (hγ₂ t ⟨hgt.le, ht.2⟩).mono_of_mem_nhdsWithin hnhds
    have hval : γ t = γ₂ t := heq₂ ⟨hgt.le, ht.2⟩
    exact (hd.congr_of_eventuallyEq
      (eventuallyEq_of_mem hnhds fun s hs ↦ heq₂ hs) hval).congr_deriv
      (congrArg (f t) hval.symm)
