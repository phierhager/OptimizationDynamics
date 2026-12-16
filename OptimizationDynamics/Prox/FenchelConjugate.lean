/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Meta.Provenance

/-!
# Fenchel conjugates on effective domains

The conjugate is an extended-real supremum over the existing real-valued effective-domain
representation. It records infinite values rather than using a real supremum outside the
bounded-above case. Fenchel equality is precisely the existing subgradient inequality.
-/

@[expose] public section

open Set

namespace OptimizationDynamics.ConvexDuality

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : E → ℝ} {s : Set E} {u : StrongDual ℝ E} {x : E} {r : ℝ}

/-- The Fenchel conjugate of the function with real values `f` on `s` and `+∞` elsewhere.
An empty effective domain has conjugate identically `-∞`. -/
noncomputable def fenchelConjugateOn (f : E → ℝ) (s : Set E) (u : StrongDual ℝ E) : EReal :=
  ⨆ x ∈ s, ((u x - f x : ℝ) : EReal)

/-- The defining Fenchel–Young lower bound, valid for arbitrary objectives. -/
@[main_result, folklore]
theorem apply_sub_le_fenchelConjugateOn (hx : x ∈ s) :
    ((u x - f x : ℝ) : EReal) ≤ fenchelConjugateOn f s u :=
  le_iSup_of_le x (le_iSup_of_le hx le_rfl)

/-- A finite upper bound on the conjugate is exactly a global affine minorant. -/
theorem fenchelConjugateOn_le_coe_iff :
    fenchelConjugateOn f s u ≤ (r : EReal) ↔ ∀ x ∈ s, u x - f x ≤ r := by
  simp only [fenchelConjugateOn, iSup_le_iff, EReal.coe_le_coe_iff]

/-- A proper effective-domain objective has no negative-infinite conjugate values. -/
theorem fenchelConjugateOn_ne_bot (hs : s.Nonempty) (u : StrongDual ℝ E) :
    fenchelConjugateOn f s u ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hs
  exact ((EReal.bot_lt_coe _).trans_le (apply_sub_le_fenchelConjugateOn hx)).ne'

/-- Attainment of the Fenchel–Young bound is exactly the subgradient inequality.
No convexity or continuity of the objective is needed. -/
@[main_result, folklore]
theorem fenchelConjugateOn_eq_coe_iff (hx : x ∈ s) :
    fenchelConjugateOn f s u = ((u x - f x : ℝ) : EReal) ↔
      ∀ y ∈ s, f x + u (y - x) ≤ f y := by
  constructor
  · intro heq y hy
    have h := apply_sub_le_fenchelConjugateOn (f := f) (u := u) hy
    rw [heq, EReal.coe_le_coe_iff] at h
    rw [map_sub]
    linarith
  · intro h
    apply le_antisymm ?_ (apply_sub_le_fenchelConjugateOn hx)
    apply fenchelConjugateOn_le_coe_iff.mpr
    intro y hy
    have hxy := h y hy
    rw [map_sub] at hxy
    linarith

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {f : H → ℝ} {s : Set H} {v x : H}

/-- Fenchel equality uses precisely the existing effective-domain subdifferential graph. -/
@[main_result, folklore]
theorem mem_subdifferentialOn_iff_fenchelConjugateOn_eq :
    v ∈ subdifferentialOn f s x ↔ x ∈ s ∧
      fenchelConjugateOn f s (innerSL ℝ v) = ((inner ℝ v x - f x : ℝ) : EReal) := by
  constructor
  · intro h
    refine ⟨h.1, (fenchelConjugateOn_eq_coe_iff h.1).mpr ?_⟩
    simpa only [innerSL_apply_apply] using h.2
  · rintro ⟨hx, h⟩
    refine ⟨hx, ?_⟩
    simpa only [innerSL_apply_apply] using (fenchelConjugateOn_eq_coe_iff hx).mp h

end Hilbert

end OptimizationDynamics.ConvexDuality
