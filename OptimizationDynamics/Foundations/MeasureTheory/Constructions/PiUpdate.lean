/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Resampling one coordinate of a product measure

If `s` has the product law `Measure.pi ν` and `t` is an independent draw from `ν i`, then `s` with
its `i`-th coordinate overwritten by `t` again has law `Measure.pi ν`.

## Main results

* `MeasureTheory.measurePreserving_update_prod`.
-/

public section

open Set

namespace MeasureTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : ι → Type*} [∀ i, MeasurableSpace (S i)]

/-- **Resampling one coordinate of an independent profile.** If `s` has the product law
`Measure.pi ν` and `t` is an independent draw from `ν i`, then the profile `s` with its `i`-th
coordinate replaced by `t` again has law `Measure.pi ν`. Only `ν i` needs to be a probability
measure. -/
theorem measurePreserving_update_prod (ν : ∀ j, Measure (S j)) [∀ j, SigmaFinite (ν j)] (i : ι)
    [IsProbabilityMeasure (ν i)] :
    MeasurePreserving (fun p : S i × (∀ j, S j) ↦ Function.update p.2 i p.1)
      ((ν i).prod (Measure.pi ν)) (Measure.pi ν) := by
  have hm : Measurable fun p : S i × (∀ j, S j) ↦ Function.update p.2 i p.1 :=
    measurable_update'.comp (measurable_snd.prodMk measurable_fst)
  refine ⟨hm, ?_⟩
  refine (Measure.pi_eq fun s hs ↦ ?_).symm
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : S i × (∀ j, S j) ↦ Function.update p.2 i p.1) ⁻¹' univ.pi s =
      s i ×ˢ univ.pi (Function.update s i univ) := by
    ext ⟨t, x⟩
    simp only [mem_preimage, mem_univ_pi, mem_prod]
    constructor
    · intro h
      refine ⟨by simpa using h i, fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj
        simp
      · simpa [Function.update_of_ne hj] using h j
    · rintro ⟨ht, hx⟩ j
      by_cases hj : j = i
      · subst hj
        simpa using ht
      · simpa [Function.update_of_ne hj] using hx j
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Fintype.prod_eq_mul_prod_compl i (fun j ↦ ν j (s j)),
    Fintype.prod_eq_mul_prod_compl i (fun j ↦ ν j (Function.update s i univ j)),
    Function.update_self, measure_univ, one_mul]
  refine congrArg _ (Finset.prod_congr rfl fun j hj ↦ ?_)
  rw [Finset.mem_compl, Finset.mem_singleton] at hj
  rw [Function.update_of_ne hj]

end MeasureTheory
