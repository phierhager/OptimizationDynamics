/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
/-! # Measurability of actual almost surely continuous path suprema -/

@[expose] public section

open MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace MeasureTheory

/-- **Measurability of an actual almost surely continuous path supremum.**
On compact separable time spaces, a measurable countable approximation agrees
with the full supremum almost surely. No supplied measurable supremum is needed.
-/
@[main_result, folklore]
theorem aestronglyMeasurable_iSup_of_ae_continuous {ι Ω : Type*}
    [TopologicalSpace ι] [CompactSpace ι] [SeparableSpace ι] [Nonempty ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {f : ι → Ω → ℝ}
    (hf : ∀ t, StronglyMeasurable (f t))
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω)) :
    AEStronglyMeasurable (fun ω ↦ ⨆ t, f t ω) μ := by
  let u := denseSeq ι
  let S (n : ℕ) (ω : Ω) := partialSups (fun k ↦ f (u k) ω) n
  have hSm (n : ℕ) : StronglyMeasurable (S n) := by
    have hmeas : StronglyMeasurable (partialSups (fun k ↦ f (u k)) n) := by
      induction n with
      | zero => simpa using hf (u 0)
      | succ n ih =>
        rw [show partialSups (fun k ↦ f (u k)) (n + 1) =
          partialSups (fun k ↦ f (u k)) n ⊔ f (u (n + 1)) from
            partialSups_succ (fun k ↦ f (u k)) n]
        exact ih.sup (hf (u (n + 1)))
    convert hmeas using 1
    funext ω
    exact (Pi.partialSups_apply (fun k ↦ f (u k)) n ω).symm
  let g (ω : Ω) := limUnder atTop (fun n ↦ S n ω)
  have hgm : StronglyMeasurable g := StronglyMeasurable.limUnder hSm
  have htend : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ S n ω) atTop (𝓝 (⨆ t, f t ω)) := by
    filter_upwards [hcont] with ω hω
    have hb : BddAbove (Set.range (fun t ↦ f t ω)) := (isCompact_range hω).bddAbove
    have hle (n : ℕ) : S n ω ≤ ⨆ t, f t ω :=
      partialSups_le _ _ _ (fun k _ ↦ le_ciSup hb (u k))
    apply tendsto_order.mpr
    constructor
    · intro a ha
      obtain ⟨t, ht⟩ := (lt_ciSup_iff hb).mp ha
      obtain ⟨k, hk⟩ := (denseRange_denseSeq ι).exists_mem_open
        (isOpen_Ioi.preimage hω) ⟨t, ht⟩
      filter_upwards [eventually_ge_atTop k] with n hn
      exact hk.trans_le (le_partialSups_of_le (fun k ↦ f (u k) ω) hn)
    · intro b hb
      exact Eventually.of_forall (fun n ↦ (hle n).trans_lt hb)
  have heq : g =ᵐ[μ] (fun ω ↦ ⨆ t, f t ω) := htend.mono (fun _ h ↦ h.limUnder_eq)
  exact hgm.aestronglyMeasurable.congr heq

end MeasureTheory
