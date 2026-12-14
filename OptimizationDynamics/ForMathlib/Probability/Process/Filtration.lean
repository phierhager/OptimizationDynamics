/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration

/-!
# Measurability for the filtration of the first coordinates

Complements to `MeasureTheory.Filtration.piLE`: the restriction `frestrictLe j` of a path to the
coordinates `≤ j`, and the coordinate `j` itself, are measurable for `piLE i` whenever `j ≤ i`.

## Main results

* `MeasureTheory.Filtration.measurable_frestrictLe_piLE`
* `MeasureTheory.Filtration.measurable_eval_piLE`
-/

@[expose] public section

open Preorder

namespace MeasureTheory.Filtration

variable {ι : Type*} [Preorder ι] [LocallyFiniteOrderBot ι] {X : ι → Type*}
  [∀ i, MeasurableSpace (X i)]

/-- The history `frestrictLe j` up to time `j ≤ i` is measurable for the history `piLE i`. -/
theorem measurable_frestrictLe_piLE {j i : ι} (hji : j ≤ i) :
    Measurable[piLE (X := X) i] (frestrictLe (π := X) j) := by
  rw [piLE_eq_comap_frestrictLe, ← frestrictLe₂_comp_frestrictLe hji]
  exact (measurable_frestrictLe₂ hji).comp (comap_measurable _)

/-- The coordinate `ω j` at a time `j ≤ i` is measurable for the history `piLE i`. -/
theorem measurable_eval_piLE {j i : ι} (hji : j ≤ i) :
    Measurable[piLE (X := X) i] fun ω : (k : ι) → X k ↦ ω j :=
  (measurable_pi_apply (⟨j, Finset.mem_Iic.2 le_rfl⟩ : Finset.Iic j)).comp
    (measurable_frestrictLe_piLE hji)

end MeasureTheory.Filtration
