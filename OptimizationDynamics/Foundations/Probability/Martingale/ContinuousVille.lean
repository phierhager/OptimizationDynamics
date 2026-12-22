/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The finite sorted-index reduction below adapts the reduction in
BrownianMotion/StochasticIntegral/DoobLp.lean, maximal_ineq_finset,
raphaelrrcoelho/brownian-motion, commit 5c2a915460b5616089741b52c1d7fe9ed1b37b23.
Source: https://github.com/raphaelrrcoelho/brownian-motion/blob/5c2a915460b5616089741b52c1d7fe9ed1b37b23/BrownianMotion/StochasticIntegral/DoobLp.lean
Released under Apache-2.0. Original notice:
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Authors: Rémy Degenne, Thomas Zhu
The argument here applies the proved supermartingale Ville bound at the original
initial index, then uses continuity from below and almost surely continuous paths.
-/

module

public import OptimizationDynamics.Foundations.Probability.BrownianMotion.Auxiliary.Filtration
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Martingale.Basic
import OptimizationDynamics.Foundations.Probability.Martingale.Ville

/-! # Ville bounds for arbitrarily sampled and continuous supermartingales

Finite collections of times can be sorted without changing their crossing event.
Continuity from below controls any countable sequence of times. Almost sure path
continuity reduces strict crossings over a separable time space to a dense sequence.
-/

@[expose] public section

open Filter ProbabilityTheory TopologicalSpace
open scoped Topology

namespace MeasureTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ι mΩ} {f : ι → Ω → ℝ}

omit [OrderBot ι] [OrderTop ι] [IsFiniteMeasure μ] in
/-- A supermartingale reindexed by any monotone clock retains its original
conditional expectation inequalities. -/
theorem Supermartingale.indexComap {ι' : Type*} [Preorder ι'] {u : ι' → ι}
    (hf : Supermartingale f ℱ μ) (hu : Monotone u) :
    Supermartingale (f ∘ u) (ℱ.indexComap hu) μ :=
  ⟨hf.stronglyAdapted.indexComap hu, fun _ _ hij ↦ hf.condExp_ae_le (hu hij),
    fun _ ↦ hf.integrable _⟩

/-- A finite collection of arbitrary observation times has the original Ville
bound, even when the collection is presented without chronological order. -/
theorem Supermartingale.ville_finset (hf : Supermartingale f ℱ μ)
    (hnonneg : ∀ t ω, 0 ≤ f t ω) {a : ℝ} (ha : 0 < a) (I : Finset ι) :
    μ.real {ω | ∃ t ∈ I, a ≤ f t ω} ≤ (∫ ω, f ⊥ ω ∂μ) / a := by
  classical
  let J := insert ⊥ I
  have hbot : (⊥ : ι) ∈ J := Finset.mem_insert_self _ _
  have hpos : 0 < J.card := Finset.card_pos.mpr ⟨⊥, hbot⟩
  let u (k : ℕ) : ι := if hk : k < J.card then J.orderEmbOfFin rfl ⟨k, hk⟩ else ⊤
  have hu : Monotone u := by
    intro k l hkl
    dsimp [u]
    split_ifs with hk hl hl
    · exact (J.orderEmbOfFin rfl).monotone hkl
    · exact le_top
    · omega
    · exact le_rfl
  have hu0 : u 0 = ⊥ := by
    dsimp [u]
    rw [dite_eq_left hpos, Finset.orderEmbOfFin_zero rfl hpos]
    exact bot_unique (Finset.min'_le J ⊥ hbot)
  have hsub : {ω | ∃ t ∈ I, a ≤ f t ω} ⊆ {ω | ∃ k ≤ J.card, a ≤ f (u k) ω} := by
    rintro ω ⟨t, ht, hω⟩
    have htJ : t ∈ J := Finset.mem_insert_of_mem ht
    have htRange : t ∈ Set.range (J.orderEmbOfFin rfl) := by
      simpa only [Finset.range_orderEmbOfFin, Finset.mem_coe] using htJ
    obtain ⟨k, hk⟩ := htRange
    refine ⟨k, k.isLt.le, ?_⟩
    simpa only [u, dite_eq_left k.isLt, hk] using hω
  have hv := (hf.indexComap hu).ville_finite_horizon (fun n ↦ hnonneg (u n)) ha J.card
  simp only [Function.comp_apply, hu0] at hv
  exact (measureReal_mono hsub).trans hv

/-- Any countable collection of observation times obeys the original Ville
bound; no monotonicity of its enumeration is required. -/
theorem Supermartingale.ville_arbitrary_sequence (hf : Supermartingale f ℱ μ)
    (hnonneg : ∀ t ω, 0 ≤ f t ω) {a : ℝ} (ha : 0 < a) (u : ℕ → ι) :
    μ.real {ω | ∃ n, a ≤ f (u n) ω} ≤ (∫ ω, f ⊥ ω ∂μ) / a := by
  classical
  let E (N : ℕ) : Set Ω := {ω | ∃ n < N, a ≤ f (u n) ω}
  have hmono : Monotone E := by
    intro N M hNM ω hω
    obtain ⟨n, hn, hcross⟩ := hω
    exact ⟨n, hn.trans_le hNM, hcross⟩
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top μ (⋃ N, E N))).comp
    (tendsto_measure_iUnion_atTop (μ := μ) hmono)
  have hbound (N : ℕ) : μ.real (E N) ≤ (∫ ω, f ⊥ ω ∂μ) / a := by
    have h := hf.ville_finset hnonneg ha ((Finset.range N).image u)
    simpa only [E, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and] using h
  have hUnion : (⋃ N, E N) = {ω | ∃ n, a ≤ f (u n) ω} := by
    ext ω
    simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_N, n, _hn, hω⟩ ↦ ⟨n, hω⟩, fun ⟨n, hω⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, hω⟩⟩
  have h := le_of_tendsto hlim (Eventually.of_forall hbound)
  simpa only [Function.comp_def, hUnion, measureReal_def] using h

/-- **Continuous-time Ville bound under almost sure path continuity.**
This differs from [brownian2026calculus] by bounding the strict crossing event of
a nonnegative supermartingale by its original initial expectation, and by needing
path continuity only almost surely. The time space need only be separable; no
right-continuity or completeness of the filtration is assumed.
-/
@[main_result, cite brownian2026calculus "DoobLp: finite sorted-index reduction"
  (relation := adapted)]
theorem Supermartingale.ville_continuous [TopologicalSpace ι] [SeparableSpace ι]
    (hf : Supermartingale f ℱ μ) (hnonneg : ∀ t ω, 0 ≤ f t ω)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω)) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ t, a < f t ω} ≤ (∫ ω, f ⊥ ω ∂μ) / a := by
  let u := denseSeq ι
  have hsub : {ω | ∃ t, a < f t ω} ≤ᵐ[μ] {ω | ∃ n, a ≤ f (u n) ω} := by
    filter_upwards [hcont] with ω hω
    rintro ⟨t, ht⟩
    have hOpen : IsOpen {s | a < f s ω} := isOpen_Ioi.preimage hω
    obtain ⟨n, hn⟩ :=
      (denseRange_denseSeq ι).exists_mem_open hOpen ⟨t, ht⟩
    exact ⟨n, hn.le⟩
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    (hf.ville_arbitrary_sequence hnonneg ha u)

/-- Closed-threshold crossings have the same bound, by approaching the threshold
from below. The uncountable event is controlled as an outer-measure event. -/
theorem Supermartingale.ville_continuous_le [TopologicalSpace ι] [SeparableSpace ι]
    (hf : Supermartingale f ℱ μ) (hnonneg : ∀ t ω, 0 ≤ f t ω)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω)) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ t, a ≤ f t ω} ≤ (∫ ω, f ⊥ ω ∂μ) / a := by
  let E := {ω | ∃ t, a ≤ f t ω}
  have hbound : ∀ᶠ b : ℝ in 𝓝[<] a, b * μ.real E ≤ ∫ ω, f ⊥ ω ∂μ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha), self_mem_nhdsWithin]
      with b hb hba
    have hsub : E ⊆ {ω | ∃ t, b < f t ω} := fun ω ⟨t, ht⟩ ↦ ⟨t, hba.trans_le ht⟩
    have h := (measureReal_mono hsub).trans (hf.ville_continuous hnonneg hcont hb)
    simpa only [mul_comm] using (le_div_iff₀ hb).mp h
  have hlim : Tendsto (fun b : ℝ ↦ b * μ.real E) (𝓝[<] a) (𝓝 (a * μ.real E)) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using le_of_tendsto hlim hbound)

end MeasureTheory
