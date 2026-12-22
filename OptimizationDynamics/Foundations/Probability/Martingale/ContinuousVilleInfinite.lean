/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
The countable and path-continuity reductions reuse ContinuousVille.lean,
whose finite reduction adapts BrownianMotion/StochasticIntegral/DoobLp.lean,
raphaelrrcoelho/brownian-motion, commit 5c2a915460b5616089741b52c1d7fe9ed1b37b23.
Source: https://github.com/raphaelrrcoelho/brownian-motion/blob/5c2a915460b5616089741b52c1d7fe9ed1b37b23/BrownianMotion/StochasticIntegral/DoobLp.lean
Released under Apache-2.0. Original notice:
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Authors: Rémy Degenne, Thomas Zhu
Finite observations here are capped at their own actual maximum before
applying that checked bound. The original time domain needs no greatest index.
The vanishing-mean attraction argument uses the resulting original tail bound.
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Foundations.Probability.Martingale.ContinuousVille

/-! # Ville tail bounds and attraction on the full original time axis

Finite caps give the Ville inequality on ordered time spaces with a least
index. Dense observations then control actual continuous crossings over
unbounded time domains. The original tail expectations imply almost-sure
whole-time convergence when a nonnegative supermartingale's means vanish.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal

namespace MeasureTheory

variable {ι Ω : Type*} [LinearOrder ι] [OrderBot ι]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ι mΩ} {f : ι → Ω → ℝ}

/-- Finite observations have the original Ville bound on a time order
with a least element. Restriction to the observations' maximum supplies
a checked finite cap without a greatest time in the original domain. -/
theorem Supermartingale.ville_finset_of_orderBot (hf : Supermartingale f ℱ μ)
    (hnonneg : ∀ t ω, 0 ≤ f t ω) {a : ℝ} (ha : 0 < a) (I : Finset ι) :
    μ.real {ω | ∃ t ∈ I, a ≤ f t ω} ≤ (∫ ω, f ⊥ ω ∂μ) / a := by
  classical
  let J := insert ⊥ I
  have hJ : J.Nonempty := ⟨⊥, Finset.mem_insert_self _ _⟩
  let T := J.max' hJ
  have hT (t : ι) (ht : t ∈ I) : t ≤ T :=
    Finset.le_max' J t (Finset.mem_insert_of_mem ht)
  let K := I.attach.image (fun t ↦ (⟨t.val, hT t.val t.property⟩ : Set.Iic T))
  have hClock : Monotone (fun t : Set.Iic T ↦ (t : ι)) := fun _ _ h ↦ h
  have hbound := (hf.indexComap hClock).ville_finset (fun t ↦ hnonneg (t : ι)) ha K
  change μ.real {ω | ∃ t ∈ K, a ≤ f (t : ι) ω} ≤ (∫ ω, f ⊥ ω ∂μ) / a at hbound
  have hsub : {ω | ∃ t ∈ I, a ≤ f t ω} ⊆ {ω | ∃ t ∈ K, a ≤ f (t : ι) ω} := by
    rintro ω ⟨t, ht, hω⟩
    exact ⟨⟨t, hT t ht⟩,
      Finset.mem_image.mpr ⟨⟨t, ht⟩, Finset.mem_attach _ _, rfl⟩, hω⟩
  exact (measureReal_mono hsub).trans hbound

/-- Any countable observations of a nonnegative original supermartingale
have the initial-expectation Ville bound, with no greatest time required. -/
theorem Supermartingale.ville_arbitrary_sequence_of_orderBot (hf : Supermartingale f ℱ μ)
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
    have h := hf.ville_finset_of_orderBot hnonneg ha ((Finset.range N).image u)
    simpa only [E, Finset.mem_image, Finset.mem_range, exists_exists_and_eq_and] using h
  have hUnion : (⋃ N, E N) = {ω | ∃ n, a ≤ f (u n) ω} := by
    ext ω
    simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_N, n, _hn, hω⟩ ↦ ⟨n, hω⟩, fun ⟨n, hω⟩ ↦ ⟨n + 1, n, Nat.lt_succ_self n, hω⟩⟩
  have h := le_of_tendsto hlim (Eventually.of_forall hbound)
  simpa only [Function.comp_def, hUnion, measureReal_def] using h

/-- Almost surely continuous paths give the original strict-crossing Ville
bound over the full separable time domain, with only a least time required. -/
theorem Supermartingale.ville_continuous_of_orderBot [TopologicalSpace ι] [SeparableSpace ι]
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
    (hf.ville_arbitrary_sequence_of_orderBot hnonneg ha u)

/-- **Continuous Ville bound without a greatest time index.**
This differs from [brownian2026calculus] by restricting each finite set of
observations to its own actual maximum, then deriving the full closed-threshold
crossing bound on separable ordered time spaces with a least index. In
particular the original time domain may be the entire nonnegative real line.
-/
@[main_result, cite brownian2026calculus "DoobLp: finite sorted-index reduction"
  (relation := adapted)]
theorem Supermartingale.ville_continuous_le_of_orderBot [TopologicalSpace ι] [SeparableSpace ι]
    (hf : Supermartingale f ℱ μ) (hnonneg : ∀ t ω, 0 ≤ f t ω)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω)) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ t, a ≤ f t ω} ≤ (∫ ω, f ⊥ ω ∂μ) / a := by
  let E := {ω | ∃ t, a ≤ f t ω}
  have hbound : ∀ᶠ b : ℝ in 𝓝[<] a, b * μ.real E ≤ ∫ ω, f ⊥ ω ∂μ := by
    filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds ha), self_mem_nhdsWithin]
      with b hb hba
    have hsub : E ⊆ {ω | ∃ t, b < f t ω} := fun ω ⟨t, ht⟩ ↦ ⟨t, hba.trans_le ht⟩
    have h := (measureReal_mono hsub).trans (hf.ville_continuous_of_orderBot hnonneg hcont hb)
    simpa only [mul_comm] using (le_div_iff₀ hb).mp h
  have hlim : Tendsto (fun b : ℝ ↦ b * μ.real E) (𝓝[<] a) (𝓝 (a * μ.real E)) :=
    (continuous_id.mul continuous_const).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  exact (le_div_iff₀ ha).mpr (by simpa only [mul_comm] using le_of_tendsto hlim hbound)

end MeasureTheory

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {f : ℝ≥0 → Ω → ℝ}

/-- The actual crossing event after any original nonnegative time has
the Ville bound from the original expectation at that time. -/
theorem Supermartingale.ville_continuous_tail (hf : Supermartingale f ℱ μ)
    (hnonneg : ∀ t ω, 0 ≤ f t ω)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω))
    (s : ℝ≥0) {a : ℝ} (ha : 0 < a) :
    μ.real {ω | ∃ t : ℝ≥0, s ≤ t ∧ a ≤ f t ω} ≤ (∫ ω, f s ω ∂μ) / a := by
  let u (t : ℝ≥0) := s + t
  have hu : Monotone u := fun _ _ h ↦ add_le_add le_rfl h
  have hshift := (hf.indexComap hu).ville_continuous_le_of_orderBot
    (fun t ↦ hnonneg (u t))
    (hcont.mono fun ω hω ↦ hω.comp (continuous_const.add continuous_id)) ha
  have hb0 : (⊥ : ℝ≥0) = 0 := (bot_unique (show (0 : ℝ≥0) ≤ ⊥ from zero_le)).symm
  simp only [Function.comp_apply, u, hb0, add_zero] at hshift
  have hsub : {ω | ∃ t : ℝ≥0, s ≤ t ∧ a ≤ f t ω} ⊆
      {ω | ∃ t : ℝ≥0, a ≤ f (s + t) ω} := by
    rintro ω ⟨t, hst, ht⟩
    exact ⟨t - s, by simpa only [add_tsub_cancel_of_le hst] using ht⟩
  exact (measureReal_mono hsub).trans hshift

/-- **Continuous nonnegative supermartingale attraction from vanishing means.**
For almost surely continuous paths on the entire nonnegative time axis,
convergence of the original expectations to zero gives almost-sure path
convergence to zero. Tail Ville bounds control all future times; neither
filtration completeness nor right continuity is assumed.
-/
@[main_result, folklore]
theorem Supermartingale.continuous_attraction_of_mean_tendsto_zero
    (hf : Supermartingale f ℱ μ) (hnonneg : ∀ t ω, 0 ≤ f t ω)
    (hcont : ∀ᵐ ω ∂μ, Continuous (fun t ↦ f t ω))
    (hmean : Tendsto (fun t : ℝ≥0 ↦ ∫ ω, f t ω ∂μ) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 ↦ f t ω) atTop (𝓝 0) := by
  classical
  have hNat : Tendsto (fun N : ℕ ↦ (N : ℝ≥0)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mp (by simpa only [NNReal.coe_natCast] using
      (tendsto_natCast_atTop_atTop : Tendsto (fun N : ℕ ↦ (N : ℝ)) atTop atTop))
  have hnull (a : ℝ) (ha : 0 < a) :
      μ (⋂ N : ℕ, {ω | ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ a ≤ f t ω}) = 0 := by
    let E (N : ℕ) := {ω | ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ a ≤ f t ω}
    have hbound (N : ℕ) : μ.real (⋂ n, E n) ≤ (∫ ω, f N ω ∂μ) / a :=
      (measureReal_mono (Set.iInter_subset E N)).trans
        (hf.ville_continuous_tail hnonneg hcont N ha)
    have hlim : Tendsto (fun N : ℕ ↦ (∫ ω, f N ω ∂μ) / a) atTop (𝓝 0) := by
      simpa only [zero_div, Function.comp_def] using (hmean.comp hNat).div_const a
    have hzero : μ.real (⋂ n, E n) = 0 :=
      le_antisymm (ge_of_tendsto hlim (Eventually.of_forall hbound)) measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hzero
  have hsmall (k : ℕ) : ∀ᵐ ω ∂μ,
      ω ∉ ⋂ N : ℕ, {ω | ∃ t : ℝ≥0, (N : ℝ≥0) ≤ t ∧ 1 / ((k : ℝ) + 1) ≤ f t ω} :=
    measure_eq_zero_iff_ae_notMem.mp (hnull _ (by positivity))
  filter_upwards [ae_all_iff.mpr hsmall] with ω hω
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun t ↦ ha.trans_le (hnonneg t ω))
  · intro b hb
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hb
    have hnot := hω k
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hnot
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    filter_upwards [eventually_ge_atTop (N : ℝ≥0)] with t ht
    exact (hN t ht).trans hk

end MeasureTheory
