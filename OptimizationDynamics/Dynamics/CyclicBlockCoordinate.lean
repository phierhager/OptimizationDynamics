/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/BlockCoordinateDescent/Convergence.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026s]).
Changes: shared trajectory limit sets, ordinary coordinate injections and set indicators,
constructed paths from compact initial sublevels, and explicit IsMinOn slice conditions.
-/

module

public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.Filter.Extr
import OptimizationDynamics.Meta.Provenance

/-! # Finite cyclic exact coordinate minimization

A sweep uses each newly updated earlier coordinate. Blocks may have different types;
the objective may take extended-real values and each coordinate has its own constraint.
All minimum statements use mathlib's IsMinOn.
-/

@[expose] public section

open Filter Set

namespace OptimizationDynamics

variable {m : ℕ} {E : Fin (m + 1) → Type*}

/-- The Gauss–Seidel intermediate vector combining the first `r` new coordinates with the
remaining old coordinates. This differs from [paperlib2026s] in namespace and integration
with the shared constrained cyclic dynamics. -/
@[cite paperlib2026s (relation := adapted)]
def cyclicBlockPrefix (xCur xNext : ∀ i, E i) (r : ℕ) : ∀ i, E i :=
  fun i ↦ if i.1 < r then xNext i else xCur i

/-- Definitional equality unfolding `OptimizationDynamics.cyclicBlockPrefix`. -/
theorem cyclicBlockPrefix_def (xCur xNext : ∀ i, E i) (r : ℕ) :
    cyclicBlockPrefix xCur xNext r = fun i ↦ if i.1 < r then xNext i else xCur i := rfl

/-- Coordinatewise evaluation of `OptimizationDynamics.cyclicBlockPrefix`. -/
@[simp, grind =]
theorem cyclicBlockPrefix_apply (xCur xNext : ∀ i, E i) (r : ℕ) (i : Fin (m + 1)) :
    cyclicBlockPrefix xCur xNext r i = if i.1 < r then xNext i else xCur i := rfl

/-- At `r = 0`, `OptimizationDynamics.cyclicBlockPrefix` reduces to `xCur`. -/
@[simp]
theorem cyclicBlockPrefix_zero (xCur xNext : ∀ i, E i) :
    cyclicBlockPrefix xCur xNext 0 = xCur := by
  ext i; simp

/-- Once `m + 1 ≤ r`, `OptimizationDynamics.cyclicBlockPrefix` equals `xNext`. -/
theorem cyclicBlockPrefix_of_le (xCur xNext : ∀ i, E i) {r : ℕ} (hr : m + 1 ≤ r) :
    cyclicBlockPrefix xCur xNext r = xNext := by
  ext i; simp [lt_of_lt_of_le i.2 hr]

/-- At `r = m + 1`, `OptimizationDynamics.cyclicBlockPrefix` equals `xNext`. -/
@[simp]
theorem cyclicBlockPrefix_succ (xCur xNext : ∀ i, E i) :
    cyclicBlockPrefix xCur xNext (m + 1) = xNext :=
  cyclicBlockPrefix_of_le xCur xNext le_rfl

/-- A coordinate strictly before the prefix boundary uses its new value. -/
theorem cyclicBlockPrefix_apply_of_lt (xCur xNext : ∀ i, E i) {r : ℕ} {i : Fin (m + 1)}
    (hi : i.1 < r) :
    cyclicBlockPrefix xCur xNext r i = xNext i := by simp [hi]

/-- A coordinate at or after the prefix boundary retains its old value. -/
theorem cyclicBlockPrefix_apply_of_le (xCur xNext : ∀ i, E i) {r : ℕ} {i : Fin (m + 1)}
    (hi : r ≤ i.1) :
    cyclicBlockPrefix xCur xNext r i = xCur i := by simp [not_lt.2 hi]

/-- Updating coordinate `i` with its new value advances the prefix to `i.1 + 1`. -/
@[simp]
theorem update_cyclicBlockPrefix (xCur xNext : ∀ i, E i) (i : Fin (m + 1)) :
    Function.update (cyclicBlockPrefix xCur xNext i.1) i (xNext i) =
      cyclicBlockPrefix xCur xNext (i.1 + 1) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · have hval : j.1 ≠ i.1 := fun h ↦ hji (Fin.ext h)
    have hlt : j.1 < i.1 + 1 ↔ j.1 < i.1 := by omega
    simp [hji, hlt]

/-- Updating coordinate `i` with its old value leaves the prefix unchanged. -/
theorem update_cyclicBlockPrefix_self (xCur xNext : ∀ i, E i) (i : Fin (m + 1)) :
    Function.update (cyclicBlockPrefix xCur xNext i.1) i (xCur i) =
      cyclicBlockPrefix xCur xNext i.1 := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

/-- `OptimizationDynamics.cyclicBlockPrefix` preserves product feasibility `Set.pi Set.univ X`. -/
theorem cyclicBlockPrefix_mem_pi {X : ∀ i, Set (E i)} {xCur xNext : ∀ i, E i}
    (hCur : xCur ∈ Set.pi Set.univ X) (hNext : xNext ∈ Set.pi Set.univ X) (r : ℕ) :
    cyclicBlockPrefix xCur xNext r ∈ Set.pi Set.univ X := fun i _ ↦ by
  by_cases hi : i.1 < r
  · simpa only [cyclicBlockPrefix_apply_of_lt _ _ hi] using hNext i (mem_univ i)
  · simpa only [cyclicBlockPrefix_apply_of_le _ _ (not_lt.1 hi)] using hCur i (mem_univ i)

/-- A sequence `x : ℕ → ∀ i, E i` is a *cyclic block coordinate descent sequence* for `Φ` on
`Set.pi Set.univ X` if every iterate is feasible and `x (k + 1) i` minimizes `Φ` on `X i` with
earlier blocks updated to `x (k + 1)` and remaining blocks held at `x k`.
This differs from [paperlib2026s] in namespace and integration with the shared cyclic prefix. -/
@[cite paperlib2026s (relation := adapted)]
def IsCyclicBlockCoordinateSequence (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal)
    (x : ℕ → ∀ i, E i) : Prop :=
  x 0 ∈ Set.pi Set.univ X ∧
    (∀ k, x (k + 1) ∈ Set.pi Set.univ X) ∧
    (∀ k (i : Fin (m + 1)),
      IsMinOn (fun y ↦ Φ (Function.update (cyclicBlockPrefix (x k) (x (k + 1)) i.1) i y))
        (X i) (x (k + 1) i))

/-- Definitional equality unfolding `OptimizationDynamics.IsCyclicBlockCoordinateSequence`. -/
theorem isCyclicBlockCoordinateSequence_def (X : ∀ i, Set (E i)) (Φ : (∀ i, E i) → EReal) (x : ℕ →
  ∀ i, E i) :
    IsCyclicBlockCoordinateSequence X Φ x =
      (x 0 ∈ Set.pi Set.univ X ∧ (∀ k, x (k + 1) ∈ Set.pi Set.univ X) ∧
        (∀ k (i : Fin (m + 1)),
          IsMinOn (fun y ↦ Φ (Function.update (cyclicBlockPrefix (x k) (x (k + 1)) i.1) i y))
            (X i) (x (k + 1) i))) := rfl

/-- Logical characterization of `OptimizationDynamics.IsCyclicBlockCoordinateSequence`. -/
@[simp, grind =]
theorem isCyclicBlockCoordinateSequence_iff {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal} {x : ℕ →
  ∀ i, E i} :
    IsCyclicBlockCoordinateSequence X Φ x ↔
      x 0 ∈ Set.pi Set.univ X ∧ (∀ k, x (k + 1) ∈ Set.pi Set.univ X) ∧
        (∀ k (i : Fin (m + 1)),
          IsMinOn (fun y ↦ Φ (Function.update (cyclicBlockPrefix (x k) (x (k + 1)) i.1) i y))
            (X i) (x (k + 1) i)) := Iff.rfl

/-- Every iterate of a cyclic BCD sequence belongs to `Set.pi Set.univ X`. -/
theorem IsCyclicBlockCoordinateSequence.mem_pi {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {x : ℕ → ∀ i, E i} (hx : IsCyclicBlockCoordinateSequence X Φ x) (k : ℕ) : x k ∈ Set.pi
      Set.univ X := by
  cases k with | zero => exact hx.1 | succ k => exact hx.2.1 k

/-- Every coordinate of a cyclic sequence stays in its own constraint set. -/
theorem IsCyclicBlockCoordinateSequence.mem_coord {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {x : ℕ → ∀ i, E i} (hx : IsCyclicBlockCoordinateSequence X Φ x) (k : ℕ) (i : Fin (m + 1)) : x
      k i ∈ X i :=
  hx.mem_pi k i (mem_univ i)

/-- Every block step of a cyclic BCD sequence minimizes the corresponding slice objective. -/
theorem IsCyclicBlockCoordinateSequence.isMinOn_step {X : ∀ i, Set (E i)} {Φ : (∀ i, E i) → EReal}
    {x : ℕ → ∀ i, E i} (hx : IsCyclicBlockCoordinateSequence X Φ x) (k : ℕ) (i : Fin (m + 1)) :
    IsMinOn (fun y ↦ Φ (Function.update (cyclicBlockPrefix (x k) (x (k + 1)) i.1) i y))
      (X i) (x (k + 1) i) := hx.2.2 k i

/-- Changing a coordinate at or after the boundary preserves the prefix. -/
theorem cyclicBlockPrefix_update_of_le (p q : ∀ i, E i) (i : Fin (m + 1))
    (u : E i) {r : ℕ} (hi : r ≤ i.val) :
    cyclicBlockPrefix p (Function.update q i u) r = cyclicBlockPrefix p q r := by
  ext j
  by_cases hj : j.val < r
  · have hji : j ≠ i := by intro h; subst h; omega
    simp [cyclicBlockPrefix, hj, Function.update_of_ne hji]
  · simp [cyclicBlockPrefix, hj]

/-- A vector agreeing with the old vector after the boundary equals its own prefix. -/
theorem cyclicBlockPrefix_eq_of_tail (p q : ∀ i, E i) {r : ℕ}
    (h : ∀ i : Fin (m + 1), r ≤ i.val → q i = p i) :
    cyclicBlockPrefix p q r = q := by
  ext i
  by_cases hi : i.val < r
  · simp [cyclicBlockPrefix, hi]
  · simp [cyclicBlockPrefix, hi, h i (not_lt.mp hi)]

end OptimizationDynamics
