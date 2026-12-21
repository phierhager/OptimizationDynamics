/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from Mathlib/Probability/Process/Filtration.lean in leanprover-community/mathlib4,
commit fc4f59e577feb1a4956671bc04ac18aaaf8cd842 (see [mathlib2026ito]).
Source: https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Process/Filtration.lean
Released under Apache-2.0; original copyright and author notices are retained below.
Changes for Lean/mathlib v4.34.1: project import paths. The complete IsComplete section is
selected from Filtration.lean; the native filtration itself is reused.
-/

/-
Copyright (c) 2021 Kexing Ying. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kexing Ying, Rémy Degenne
-/
module

public import Mathlib.Probability.Process.Filtration

/-! # Complete filtrations

The attributed native filtration-completeness section supplies null-set measurability and its
elementary consequences. The Ito integral construction does not require a complete filtration.
-/

@[expose] public section

open MeasureTheory
namespace MeasureTheory.Filtration
variable {Ω ι : Type*} {m : MeasurableSpace Ω}

section IsComplete

variable [Preorder ι] {𝓕 : Filtration ι m} {μ ν : Measure Ω}

/-- A filtration `𝓕` is complete with respect to a measure `μ` if for all `i`, `𝓕 i` contains all
the `μ`-null sets. -/
protected class IsComplete (𝓕 : Filtration ι m) (μ : Measure Ω := by volume_tac) where
  /-- For all `t`, `𝓕 t` contains all the null sets. -/
  measurableSet_of_null ⦃s : Set Ω⦄ (hs : μ s = 0) (t : ι) : MeasurableSet[𝓕 t] s

/-- If a filtration `𝓕` is complete with respect to `μ`, then the measure `μ` restricted to the
σ-algebra `𝓕 i` is complete. -/
instance [𝓕.IsComplete μ] {i : ι} : (μ.trim (𝓕.le i)).IsComplete :=
  ⟨fun _ hs ↦ IsComplete.measurableSet_of_null (measure_eq_zero_of_trim_eq_zero (𝓕.le i) hs) i⟩

variable (𝓕) in
/-- If a filtration `𝓕` on a nonempty type is complete with respect to `μ`, then `μ` is complete.

This is not an instance since `𝓕` cannot be inferred from the goal. -/
lemma IsComplete.isComplete_measure [Nonempty ι] [𝓕.IsComplete μ] : μ.IsComplete :=
  ⟨fun _ hs ↦ 𝓕.le (Classical.arbitrary ι) _ (IsComplete.measurableSet_of_null hs _)⟩

/-- A filtration that is complete with respect to `μ` is complete with respect to any measure `ν`
such that `μ ≪ ν`. -/
lemma IsComplete.of_absolutelyContinuous [𝓕.IsComplete μ] (hμν : μ ≪ ν) : 𝓕.IsComplete ν :=
  ⟨fun _ hs t ↦ IsComplete.measurableSet_of_null (hμν hs) t⟩

/-- If a filtration `𝓕` is complete with respect to `μ`, then a set that is `μ`-almost everywhere
equal to a set of `𝓕 i` belongs to `𝓕 i`. -/
lemma IsComplete.measurableSet_of_ae_eq [𝓕.IsComplete μ] {s t : Set Ω} {i : ι}
    (ht : MeasurableSet[𝓕 i] t) (hst : s =ᵐ[μ] t) :
    MeasurableSet[𝓕 i] s := by
  rw [← symmDiff_symmDiff_cancel_left t s]
  exact ht.symmDiff (IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr hst.symm) i)

end IsComplete

end MeasureTheory.Filtration
