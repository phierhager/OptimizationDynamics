/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimControlledSDE
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Probability.Ito.Filtered.CommonStopping
import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple

/-! # Global untruncated locally Lipschitz controlled SDEs (`16.04`)

This module extends `OptimizationDynamics.OptimalControl.Stochastic.MultidimControlledSDE` with
stopping-time consistency, radius-free stopped `L²` bounds, Markov non-explosion, and the global
pasted non-exploding solution for locally Lipschitz + linear-growth multidimensional controlled
Itô SDEs driven by `m`-dimensional orthogonal filtered Brownian motion:

* `multiItoIntegralAt_stopKernel`, `scalarDriftMod_stopKernel`, `multiDriftProcess_stopKernel`:
  coordinatewise stopped-integral locality lifted from `CommonStopping.itoContinuousMod_stopKernel`.
* `firstExitTime`, `firstExitTime_isStop`, `norm_le_of_le_firstExitTime`,
  `norm_eq_of_firstExitTime_lt`: closed-ball exit time API (no completeness or right-continuity
  needed for pathwise-continuous adapted processes).
* `truncated_multi_sde_stopped_eq`: stopping-time consistency `X_{R₁} = X_{R₂}` on `⟦0, τ⟧`.
* `truncated_multi_sde_stopped_l2_bound`: radius-free stopped `L²` moment bound.
* `truncated_multi_sde_nonexplosion`: Markov exit-probability decay `μ.real {τ_R < T} ≤ M / R²`.
* `exists_global_locally_lipschitz_multi_sde`: global non-exploding pasted solution `X` satisfying
  the untruncated locally Lipschitz SDE locally on `⟦0, τ_n⟧` with `μ(⋃_n {τ_n = T}) = 1`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2 (timeMeasure)
open OptimizationDynamics.Probability.Multidim
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

section StoppedLocalityAndGlobal

open MathFin.FilteredIto.CommonStopping
open MathFin.FilteredIto.CommonContinuous (itoContinuousMod)

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Coordinatewise stopped multidimensional Itô integral: almost surely for all `t ≤ T`,
`multiItoIntegralAt (stopKernel H) t = multiItoIntegralAt H (min t (τ ω))`. -/
theorem multiItoIntegralAt_stopKernel {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (H : Fin d → Fin m → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiItoIntegralAt hW T (fun a j ↦ stopKernel T hτ (H a j)) t ω =
        multiItoIntegralAt hW T H (min t (τ ω)) ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ j : Fin m, ∀ t ≤ T,
      itoContinuousMod T (hW.measurable j) (stopKernel T hτ (H a j)) t ω =
        itoContinuousMod T (hW.measurable j) (H a j) (min t (τ ω)) ω :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
      itoContinuousMod_stopKernel (hW.brownian j) T (hW.measurable j)
        (hW.continuous j) hτ (H a j)
  filter_upwards [hall] with ω hω t htT
  ext a
  simp only [multiItoIntegralAt_apply]
  exact Finset.sum_congr rfl fun j _ ↦ hω a j t htT

/-- Pathwise stopped scalar drift integral: almost surely for all `t ≤ T`,
`scalarDriftMod (stopKernel φ) t = scalarDriftMod φ (min t (τ ω))`. -/
theorem scalarDriftMod_stopKernel (T : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (φ : PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      scalarDriftMod T ℱ (stopKernel T hτ φ) t ω =
        scalarDriftMod T ℱ φ (min t (τ ω)) ω := by
  have hcoe : (fun z : ℝ≥0 × Ω ↦ (stopKernel T hτ φ) z) =ᵐ[(timeMeasureT T).prod μ]
      fun z ↦ stopFactor τ z * φ z :=
    ae_eq_of_ae_eq_trim (coeFn_stopKernel T hτ φ)
  have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hcoe
  filter_upwards [Measure.ae_ae_of_ae_prod hswap,
    scalarDriftMod_eq_setIntegral_all T ℱ (stopKernel T hτ φ),
    scalarDriftMod_eq_setIntegral_all T ℱ φ] with ω hω h1 h2 t htT
  rw [h1 t htT, h2 (min t (τ ω)) ((min_le_left _ _).trans htT)]
  have hsub : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc 0 t)),
      (stopKernel T hτ φ) (s, ω) = stopFactor τ (s, ω) * φ (s, ω) :=
    ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) hω
  calc ∫ s in Set.Ioc (0 : ℝ≥0) t, (stopKernel T hτ φ) (s, ω) ∂timeMeasure
      = ∫ s in Set.Ioc (0 : ℝ≥0) t, stopFactor τ (s, ω) * φ (s, ω) ∂timeMeasure :=
        setIntegral_congr_ae measurableSet_Ioc
          (((ae_restrict_iff' measurableSet_Ioc).mp hsub).mono fun s hs hmem ↦ hs hmem)
    _ = ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (Set.Ioc (0 : ℝ≥0) (min t (τ ω))).indicator (fun r ↦ φ (r, ω)) s ∂timeMeasure := by
        refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
        by_cases hτs : s ≤ τ ω
        · have hmem : s ∈ Set.Ioc (0 : ℝ≥0) (min t (τ ω)) := ⟨hs.1, le_min hs.2 hτs⟩
          rw [Set.indicator_of_mem hmem, stopFactor_apply, ite_eq_left hτs, one_mul]
        · have hnot : s ∉ Set.Ioc (0 : ℝ≥0) (min t (τ ω)) :=
            fun h ↦ hτs (h.2.trans (min_le_right _ _))
          rw [Set.indicator_of_notMem hnot, stopFactor_apply, ite_eq_right hτs, zero_mul]
    _ = ∫ s in Set.Ioc (0 : ℝ≥0) (min t (τ ω)), φ (s, ω) ∂timeMeasure := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr
          (Set.Ioc_subset_Ioc_right (min_le_left _ _))]

/-- Coordinatewise stopped multidimensional drift process. -/
theorem multiDriftProcess_stopKernel (T : ℝ≥0) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (b : Fin d → PredictableL2 μ ℱ T) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiDriftProcess T ℱ (fun a ↦ stopKernel T hτ (b a)) t ω =
        multiDriftProcess T ℱ b (min t (τ ω)) ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ t ≤ T,
      scalarDriftMod T ℱ (stopKernel T hτ (b a)) t ω =
        scalarDriftMod T ℱ (b a) (min t (τ ω)) ω :=
    ae_all_iff.mpr fun a ↦ scalarDriftMod_stopKernel T hτ (b a)
  filter_upwards [hall] with ω hω t htT
  ext a
  exact hω a t htT

/-- First exit time of `X` from the open ball `B(0, R)` capped at horizon `T`. -/
noncomputable def firstExitTime (T R : ℝ≥0) (X : ℝ≥0 → Ω → MultiState d) (ω : Ω) : ℝ≥0 :=
  sInf ({t : ℝ≥0 | t ≤ T ∧ (R : ℝ) ≤ ‖X t ω‖} ∪ {T})

lemma firstExitTime_le_T (T R : ℝ≥0) (X : ℝ≥0 → Ω → MultiState d) (ω : Ω) :
    firstExitTime T R X ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Or.inr rfl)

lemma norm_le_of_lt_firstExitTime {T R : ℝ≥0} {X : ℝ≥0 → Ω → MultiState d} {ω : Ω}
    {s : ℝ≥0} (hs : s < firstExitTime T R X ω) :
    ‖X s ω‖ < (R : ℝ) := by
  by_contra h
  push Not at h
  have hsT : s ≤ T := hs.le.trans (firstExitTime_le_T T R X ω)
  have hle : firstExitTime T R X ω ≤ s :=
    csInf_le (OrderBot.bddBelow _) (Or.inl ⟨hsT, h⟩)
  exact not_lt_of_ge hle hs

lemma norm_le_of_le_firstExitTime {T R : ℝ≥0} {X : ℝ≥0 → Ω → MultiState d} {ω : Ω}
    (hcont : ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T))
    (h0 : ‖X 0 ω‖ ≤ (R : ℝ))
    {s : ℝ≥0} (hs : s ≤ firstExitTime T R X ω) :
    ‖X s ω‖ ≤ (R : ℝ) := by
  rcases lt_or_eq_of_le hs with hlt | rfl
  · exact (norm_le_of_lt_firstExitTime hlt).le
  · by_cases hzero : firstExitTime T R X ω = 0
    · rw [hzero]; exact h0
    · have hpos : 0 < firstExitTime T R X ω := pos_iff_ne_zero.mpr hzero
      have hτT : firstExitTime T R X ω ≤ T := firstExitTime_le_T T R X ω
      let seq : ℕ → ℝ≥0 := fun n ↦
        (1 - 1 / ((n : ℝ) + 2)).toNNReal * firstExitTime T R X ω
      have hseq_lt (n : ℕ) : seq n < firstExitTime T R X ω := by
        have hlt1 : (1 - 1 / ((n : ℝ) + 2)).toNNReal < 1 := by
          rw [← NNReal.coe_lt_coe, NNReal.coe_one, Real.coe_toNNReal _ (by
            have : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 := by
              rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
            linarith)]
          have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
          linarith
        calc seq n < 1 * firstExitTime T R X ω :=
            mul_lt_mul_of_pos_right hlt1 hpos
          _ = firstExitTime T R X ω := one_mul _
      have hseq_lim : Tendsto seq atTop (𝓝 (firstExitTime T R X ω)) := by
        have h1 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) atTop (𝓝 (1 : ℝ)) := by
          have h0' : Tendsto (fun n : ℕ ↦ 1 / (((n + 1 : ℕ) : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
          have heq : (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 2)) =
              (fun n : ℕ ↦ 1 - 1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
            ext n; simp only [Nat.cast_add, Nat.cast_one]; ring
          rw [heq]
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0'
        have h2 : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 2)).toNNReal) atTop (𝓝 (1 : ℝ≥0)) := by
          rw [← NNReal.tendsto_coe]
          have h1' : Tendsto (fun n : ℕ ↦ max (1 - 1 / ((n : ℝ) + 2)) 0) atTop
              (𝓝 (max (1 : ℝ) 0)) :=
            h1.max tendsto_const_nhds
          simpa [Real.coe_toNNReal'] using h1'
        simpa only [seq, one_mul] using h2.mul_const (firstExitTime T R X ω)
      have hseq_mem (n : ℕ) : seq n ∈ Set.Icc (0 : ℝ≥0) T :=
        ⟨zero_le, (hseq_lt n).le.trans hτT⟩
      have hlim_X : Tendsto (fun n ↦ ‖X (seq n) ω‖) atTop (𝓝 ‖X (firstExitTime T R X ω) ω‖) :=
        (hcont.norm (firstExitTime T R X ω) ⟨zero_le, hτT⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within seq hseq_lim
            (Eventually.of_forall hseq_mem))
      exact le_of_tendsto hlim_X (Eventually.of_forall fun n ↦
        (norm_le_of_lt_firstExitTime (hseq_lt n)).le)

lemma norm_eq_of_firstExitTime_lt {T R : ℝ≥0} {X : ℝ≥0 → Ω → MultiState d} {ω : Ω}
    (hcont : ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T))
    (h0 : ‖X 0 ω‖ ≤ (R : ℝ))
    (hlt : firstExitTime T R X ω < T) :
    ‖X (firstExitTime T R X ω) ω‖ = (R : ℝ) := by
  refine le_antisymm (norm_le_of_le_firstExitTime hcont h0 le_rfl) ?_
  let S : Set ℝ≥0 := {t : ℝ≥0 | t ≤ T ∧ (R : ℝ) ≤ ‖X t ω‖} ∪ {T}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed (Set.Icc (0 : ℝ≥0) T ∩ (fun t : ℝ≥0 ↦ ‖X t ω‖) ⁻¹' Set.Ici (R : ℝ)) :=
      hcont.norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have heq : S = (Set.Icc (0 : ℝ≥0) T ∩ (fun t : ℝ≥0 ↦ ‖X t ω‖) ⁻¹' Set.Ici (R : ℝ)) ∪ {T} := by
      ext t; simp [S]
    rw [heq]; exact h1.union isClosed_singleton
  have hS_ne : S.Nonempty := ⟨T, Or.inr rfl⟩
  have hmem : firstExitTime T R X ω ∈ S := hS_closed.csInf_mem hS_ne (OrderBot.bddBelow S)
  rcases hmem with ⟨_, hge⟩ | heq
  · exact hge
  · exact absurd heq hlt.ne

/-- For any adapted process `X` with pathwise continuous trajectories on `[0, T]`, the first exit
time `firstExitTime T R X` is an `ℱ`-stopping time (no completeness or right-continuity needed). -/
theorem firstExitTime_isStop {T R : ℝ≥0} {X : ℝ≥0 → Ω → MultiState d}
    (hadapt : ∀ t ≤ T, StronglyMeasurable[ℱ t] (X t))
    (hcont : ∀ ω, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T)) :
    IsStop ℱ (firstExitTime T R X) := by
  intro r
  by_cases hrT : T ≤ r
  · have : {ω | firstExitTime T R X ω ≤ r} = Set.univ :=
      Set.eq_univ_of_forall fun ω ↦ (firstExitTime_le_T T R X ω).trans hrT
    rw [this]; exact MeasurableSet.univ
  · have hr_lt : r < T := lt_of_not_ge hrT
    have heq : {ω | firstExitTime T R X ω ≤ r} =
        ⋂ k : ℕ, ((⋃ (q : ℚ) (_hq : 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (r : ℝ)),
          {ω | (R : ℝ) - 1 / ((k : ℝ) + 1) < ‖X (Real.toNNReal q) ω‖}) ∪
            {ω | (R : ℝ) ≤ ‖X r ω‖}) := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_union, Set.mem_iUnion]
      constructor
      · intro hle k
        let S : Set ℝ≥0 := {t : ℝ≥0 | t ≤ T ∧ (R : ℝ) ≤ ‖X t ω‖} ∪ {T}
        have hS_closed : IsClosed S := by
          have h1 : IsClosed (Set.Icc (0 : ℝ≥0) T ∩ (fun t : ℝ≥0 ↦ ‖X t ω‖) ⁻¹' Set.Ici (R : ℝ)) :=
            (hcont ω).norm.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
          have hs_eq : S = (Set.Icc (0 : ℝ≥0) T ∩ (fun t : ℝ≥0 ↦ ‖X t ω‖) ⁻¹' Set.Ici (R : ℝ)) ∪
              {T} := by ext t; simp [S]
          rw [hs_eq]; exact h1.union isClosed_singleton
        have hmem : firstExitTime T R X ω ∈ S :=
          hS_closed.csInf_mem ⟨T, Or.inr rfl⟩ (OrderBot.bddBelow S)
        have hge : (R : ℝ) ≤ ‖X (firstExitTime T R X ω) ω‖ := by
          rcases hmem with ⟨_, h⟩ | he
          · exact h
          · exact absurd (he ▸ hle) (not_le_of_gt hr_lt)
        by_cases hτr : firstExitTime T R X ω = r
        · exact Or.inr (hτr ▸ hge)
        · left
          have hτ_lt : firstExitTime T R X ω < r := lt_of_le_of_ne hle hτr
          have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
          have hopen := (hcont ω).norm.continuousWithinAt ⟨zero_le, hle.trans hr_lt.le⟩
          rw [Metric.continuousWithinAt_iff] at hopen
          obtain ⟨δ, hδ_pos, hδ⟩ := hopen (1 / ((k : ℝ) + 1)) hpos
          obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
            (show (firstExitTime T R X ω : ℝ) < min (r : ℝ) ((firstExitTime T R X ω : ℝ) + δ)
              from lt_min hτ_lt (by linarith))
          have hq_nn : 0 ≤ (q : ℝ) := (firstExitTime T R X ω).coe_nonneg.trans hq1.le
          have hq_le_r : (q : ℝ) ≤ (r : ℝ) := hq2.le.trans (min_le_left _ _)
          refine ⟨q, ⟨hq_nn, hq_le_r⟩, ?_⟩
          have hdist : dist (Real.toNNReal q) (firstExitTime T R X ω) < δ := by
            rw [NNReal.dist_eq, Real.coe_toNNReal _ hq_nn, abs_of_pos (sub_pos.mpr hq1)]
            have : (q : ℝ) < (firstExitTime T R X ω : ℝ) + δ :=
              lt_of_lt_of_le hq2 (min_le_right _ _)
            linarith
          have hnd := hδ ⟨zero_le, (Real.toNNReal_le_iff_le_coe.mpr hq_le_r).trans hr_lt.le⟩ hdist
          rw [Real.dist_eq] at hnd
          linarith [(abs_lt.mp hnd).1]
      · intro hall
        by_cases hxr : (R : ℝ) ≤ ‖X r ω‖
        · exact csInf_le (OrderBot.bddBelow _) (Or.inl ⟨hr_lt.le, hxr⟩)
        · have hqex : ∀ k : ℕ, ∃ t : ℝ≥0, t ≤ r ∧
              (R : ℝ) - 1 / ((k : ℝ) + 1) < ‖X t ω‖ := fun k ↦ by
            rcases hall k with ⟨q, ⟨hq1, hq2⟩, hgt⟩ | hrge
            · exact ⟨Real.toNNReal q, Real.toNNReal_le_iff_le_coe.mpr hq2, hgt⟩
            · exact absurd hrge hxr
          choose ts hts_le hts_gt using hqex
          obtain ⟨s, hs_mem, φ, hφ_mono, hφ_lim⟩ :=
            isCompact_Icc.tendsto_subseq (x := ts) fun k ↦ ⟨zero_le, hts_le k⟩
          have hlim_X : Tendsto (fun k ↦ ‖X (ts (φ k)) ω‖) atTop (𝓝 ‖X s ω‖) :=
            ((hcont ω).norm s ⟨hs_mem.1, hs_mem.2.trans hr_lt.le⟩).tendsto.comp
              (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
                (Eventually.of_forall fun k ↦ ⟨zero_le, (hts_le _).trans hr_lt.le⟩))
          have hlim_lb : Tendsto (fun k : ℕ ↦ (R : ℝ) - 1 / (((φ k : ℕ) : ℝ) + 1)) atTop
              (𝓝 (R : ℝ)) := by
            simpa using tendsto_const_nhds.sub
              ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop)
          have hR_le : (R : ℝ) ≤ ‖X s ω‖ :=
            le_of_tendsto_of_tendsto hlim_lb hlim_X (Eventually.of_forall fun k ↦ (hts_gt _).le)
          have hτ_le_s : firstExitTime T R X ω ≤ s :=
            csInf_le (OrderBot.bddBelow _) (Or.inl ⟨hs_mem.2.trans hr_lt.le, hR_le⟩)
          exact hτ_le_s.trans hs_mem.2
    rw [heq]
    refine MeasurableSet.iInter fun k ↦ ?_
    refine (MeasurableSet.iUnion fun q ↦ MeasurableSet.iUnion fun hq ↦ ?_).union ?_
    · have hm_lt : Measurable[ℱ r] (fun ω ↦ ‖X (Real.toNNReal q) ω‖) :=
        ((hadapt (Real.toNNReal q) ((Real.toNNReal_le_iff_le_coe.mpr hq.2).trans hr_lt.le)).mono
          (ℱ.mono (Real.toNNReal_le_iff_le_coe.mpr hq.2))).norm.measurable
      exact hm_lt measurableSet_Ioi
    · exact ((hadapt r hr_lt.le).norm.measurable) measurableSet_Ici

/-- **Stopping-time consistency for radial truncations (`16.04`).**
For `R₁ ≤ R₂`, any strong solutions `X₁` of `C.truncate R₁` and `X₂` of `C.truncate R₂` with the
same initial state `X₀` and admissible control `u`, and any `ℱ`-stopping time `τ` along which both
solutions remain in the closed ball `B(0, R₁)`, the stopped trajectories are indistinguishable on
`[0, T]`. This differs from Chapter 1, Theorem 6.16 of [yongzhou1999] by deriving local uniqueness
explicitly from `CommonStopping.itoContinuousMod_stopKernel` and `multi_integral_gronwall_le`. -/
@[main_result, cite yongzhou1999 "Chapter 1, Section 6.3, Theorem 6.16" (relation := adapted)]
theorem truncated_multi_sde_stopped_eq {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : LocallyLipschitzControlledSDEData ℱ μ d m U)
    {R₁ R₂ : ℝ≥0} (hR : R₁ ≤ R₂)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X₁ X₂ : ℝ≥0 → Ω → MultiState d}
    {b₁ b₂ : Fin d → PredictableL2 μ ℱ T}
    {H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX₁ : IsMultiSDESolution hW T ((C.truncate R₁).toNonautonomousData u.predictable) X₀ X₁ b₁ H₁)
    (hX₂ : IsMultiSDESolution hW T ((C.truncate R₂).toNonautonomousData u.predictable) X₀ X₂ b₂ H₂)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ)
    (hball : ∀ᵐ ω ∂μ, ∀ s ≤ min T (τ ω), 0 < s → ‖X₁ s ω‖ ≤ (R₁ : ℝ) ∧ ‖X₂ s ω‖ ≤ (R₁ : ℝ)) :
    ∀ᵐ ω ∂μ, ∀ t ≤ T, X₁ (min t (τ ω)) ω = X₂ (min t (τ ω)) ω := by
  let Δb : Fin d → PredictableL2 μ ℱ T := fun a ↦ stopKernel T hτ (b₁ a - b₂ a)
  let ΔH : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ stopKernel T hτ (H₁ a j - H₂ a j)
  let Y₁ := multiItoProcess hW T X₀ (fun a ↦ stopKernel T hτ (b₁ a))
    (fun a j ↦ stopKernel T hτ (H₁ a j))
  let Y₂ := multiItoProcess hW T X₀ (fun a ↦ stopKernel T hτ (b₂ a))
    (fun a j ↦ stopKernel T hτ (H₂ a j))
  have hY₁_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = X₁ (min t (τ ω)) ω := by
    filter_upwards [hX₁.equation, multiDriftProcess_stopKernel T hτ b₁,
      multiItoIntegralAt_stopKernel hW T hτ H₁] with ω hx hd hi t htT
    have hmt : min t (τ ω) ≤ T := (min_le_left _ _).trans htT
    rw [hx (min t (τ ω)) hmt]
    simp only [Y₁, multiItoProcess, hd t htT, hi t htT]
  have hY₂_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y₂ t ω = X₂ (min t (τ ω)) ω := by
    filter_upwards [hX₂.equation, multiDriftProcess_stopKernel T hτ b₂,
      multiItoIntegralAt_stopKernel hW T hτ H₂] with ω hx hd hi t htT
    have hmt : min t (τ ω) ≤ T := (min_le_left _ _).trans htT
    rw [hx (min t (τ ω)) hmt]
    simp only [Y₂, multiItoProcess, hd t htT, hi t htT]
  have hY_diff : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      Y₁ t ω - Y₂ t ω = multiDriftProcess T ℱ Δb t ω + multiItoIntegralAt hW T ΔH t ω := by
    filter_upwards [hY₁_eq, hY₂_eq, hX₁.equation, hX₂.equation,
      multiDriftProcess_stopKernel T hτ (b₁ - b₂),
      multiItoIntegralAt_stopKernel hW T hτ (H₁ - H₂),
      multiDriftProcess_sub_ae T ℱ b₁ b₂,
      multiItoIntegralAt_sub_ae hW T H₁ H₂]
      with ω hy₁ hy₂ hx₁ hx₂ hd hi hds his t htT
    have hmt : min t (τ ω) ≤ T := (min_le_left _ _).trans htT
    rw [hy₁ t htT, hy₂ t htT, hx₁ (min t (τ ω)) hmt, hx₂ (min t (τ ω)) hmt]
    change _ = multiDriftProcess T ℱ (fun a ↦ stopKernel T hτ ((b₁ - b₂) a)) t ω +
      multiItoIntegralAt hW T (fun a j ↦ stopKernel T hτ ((H₁ - H₂) a j)) t ω
    rw [hd t htT, hi t htT, ← hds (min t (τ ω)) hmt, ← his (min t (τ ω)) hmt]
    unfold multiItoProcess
    abel
  let ZY₁ : PredictableMultiL2 μ ℱ T d :=
    (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem _ _).toLp (Function.uncurry Y₁)
  let ZY₂ : PredictableMultiL2 μ ℱ T d :=
    (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem _ _).toLp (Function.uncurry Y₂)
  let ZΔ := ZY₁ - ZY₂
  have hZΔ_ae : ⇑ZΔ =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry fun s ω ↦ Y₁ s ω - Y₂ s ω := by
    filter_upwards [Lp.coeFn_sub ZY₁ ZY₂,
      (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem _ _).coeFn_toLp,
      (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem _ _).coeFn_toLp] with z hs h1 h2
    rw [hs, Pi.sub_apply, h1, h2]; rfl
  have hball_trim : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
      z.1 ≤ τ z.2 → ‖X₁ z.1 z.2‖ ≤ (R₁ : ℝ) ∧ ‖X₂ z.1 z.2‖ ≤ (R₁ : ℝ) := by
    have hset_p : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω |
        z.1 ≤ τ z.2 → ‖X₁ z.1 z.2‖ ≤ (R₁ : ℝ) ∧ ‖X₂ z.1 z.2‖ ≤ (R₁ : ℝ)} := by
      have h1 : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ≤ τ z.2} :=
        measurableSet_stochInterval hτ
      have h2 : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | ‖X₁ z.1 z.2‖ ≤ (R₁ : ℝ)} :=
        hX₁.predictable.norm.measurable measurableSet_Iic
      have h3 : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | ‖X₂ z.1 z.2‖ ≤ (R₁ : ℝ)} :=
        hX₂.predictable.norm.measurable measurableSet_Iic
      have heq : {z : ℝ≥0 × Ω | z.1 ≤ τ z.2 → ‖X₁ z.1 z.2‖ ≤ (R₁ : ℝ) ∧ ‖X₂ z.1 z.2‖ ≤ (R₁ : ℝ)} =
          {z | z.1 ≤ τ z.2}ᶜ ∪ ({z | ‖X₁ z.1 z.2‖ ≤ (R₁ : ℝ)} ∩ {z | ‖X₂ z.1 z.2‖ ≤ (R₁ : ℝ)}) := by
        ext z; simp [imp_iff_not_or]
      rw [heq]; exact h1.compl.union (h2.inter h3)
    refine ae_trimMeasureT_of_ae_prod T ℱ hset_p ?_
    have hswap : ∀ᵐ p ∂(μ.prod (timeMeasureT T)),
        p.2 ≤ τ p.1 → ‖X₁ p.2 p.1‖ ≤ (R₁ : ℝ) ∧ ‖X₂ p.2 p.1‖ ≤ (R₁ : ℝ) :=
      (Measure.ae_prod_iff_ae_ae ((ℱ.predictable_le_prod _ hset_p).preimage measurable_swap)).mpr
        (hball.mono fun ω hω ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs hτs ↦
          hω s (le_min hs.2 hτs) hs.1)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap
  have hY_ae_trim : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
      z.1 ≤ τ z.2 → Y₁ z.1 z.2 = X₁ z.1 z.2 ∧ Y₂ z.1 z.2 = X₂ z.1 z.2 := by
    have hsm₁ := multiItoProcess_isStronglyPredictable hW T hX₀
      (fun a ↦ stopKernel T hτ (b₁ a)) (fun a j ↦ stopKernel T hτ (H₁ a j))
    have hsm₂ := multiItoProcess_isStronglyPredictable hW T hX₀
      (fun a ↦ stopKernel T hτ (b₂ a)) (fun a j ↦ stopKernel T hτ (H₂ a j))
    have hset : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω |
        z.1 ≤ τ z.2 → Y₁ z.1 z.2 = X₁ z.1 z.2 ∧ Y₂ z.1 z.2 = X₂ z.1 z.2} := by
      have heq : {z : ℝ≥0 × Ω | z.1 ≤ τ z.2 → Y₁ z.1 z.2 = X₁ z.1 z.2 ∧ Y₂ z.1 z.2 = X₂ z.1 z.2} =
          {z | z.1 ≤ τ z.2}ᶜ ∪ ({z | Y₁ z.1 z.2 = X₁ z.1 z.2} ∩ {z | Y₂ z.1 z.2 = X₂ z.1 z.2}) := by
        ext z; simp [imp_iff_not_or]
      rw [heq]
      exact (measurableSet_stochInterval hτ).compl.union
        ((measurableSet_eq_fun hsm₁.measurable hX₁.predictable.measurable).inter
          (measurableSet_eq_fun hsm₂.measurable hX₂.predictable.measurable))
    refine ae_trimMeasureT_of_ae_prod T ℱ hset ?_
    have hswap : ∀ᵐ p ∂(μ.prod (timeMeasureT T)),
        p.2 ≤ τ p.1 → Y₁ p.2 p.1 = X₁ p.2 p.1 ∧ Y₂ p.2 p.1 = X₂ p.2 p.1 :=
      (Measure.ae_prod_iff_ae_ae ((ℱ.predictable_le_prod _ hset).preimage measurable_swap)).mpr
        (by
          filter_upwards [hY₁_eq, hY₂_eq] with ω hy₁ hy₂
          refine ae_restrict_of_forall_mem measurableSet_Ioc fun s hs hτs ↦ ?_
          have hmin : min s (τ ω) = s := min_eq_left hτs
          dsimp only [Prod.swap]
          have h1 := hy₁ s hs.2; have h2 := hy₂ s hs.2
          rw [hmin] at h1 h2
          exact ⟨h1, h2⟩)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap
  let K : ℝ := 2 * ((T : ℝ) * (C.driftLip R₁ : ℝ) ^ 2 + (m : ℝ) * (C.diffLip R₁ : ℝ) ^ 2)
  have hK_nn : 0 ≤ K := mul_nonneg (by norm_num) (by positivity)
  have hZΔ_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖ZΔ z‖ ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
    (Lp.memLp ZΔ).norm.integrable_sq
  have h_pt : ∀ t ≤ T, ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂μ ≤ K * multiBandEnergy T t ZΔ := by
    intro t htT
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := t)) htT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T ΔH htT).norm.integrable_sq
    have hsplit : ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂μ ≤
        2 * ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ +
        2 * ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ := by
      have h_int_eq : ∫ ω, (2 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 +
            2 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2) ∂μ =
          2 * ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ +
          2 * ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ := by
        rw [integral_add
          (f := fun ω ↦ 2 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2)
          (g := fun ω ↦ 2 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2)
          (hid.const_mul 2) (hii.const_mul 2),
          integral_const_mul, integral_const_mul]
      rw [← h_int_eq]
      have hΔY_int : Integrable (fun ω ↦ ‖Y₁ t ω - Y₂ t ω‖ ^ 2) μ := by
        have h_eq : (fun ω ↦ ‖Y₁ t ω - Y₂ t ω‖ ^ 2) =ᵐ[μ]
            fun ω ↦ ‖multiDriftProcess T ℱ Δb t ω + multiItoIntegralAt hW T ΔH t ω‖ ^ 2 :=
          hY_diff.mono fun ω hω ↦ by dsimp only; rw [hω t htT]
        have hd_m : MemLp (multiDriftProcess T ℱ Δb t) 2 μ := by
          simpa [multiDriftProcess_zero] using
            multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := t)) htT
        exact (hd_m.add (multiItoIntegralAt_memLp hW T ΔH htT)).norm.integrable_sq.congr h_eq.symm
      refine integral_mono_ae hΔY_int ((hid.const_mul 2).add (hii.const_mul 2))
        (hY_diff.mono fun ω hω ↦ ?_)
      dsimp only; rw [hω t htT]
      have htri := norm_add_le (multiDriftProcess T ℱ Δb t ω) (multiItoIntegralAt hW T ΔH t ω)
      have hsq : (‖multiDriftProcess T ℱ Δb t ω‖ + ‖multiItoIntegralAt hW T ΔH t ω‖) ^ 2 ≤
          2 * ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 + 2 * ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖multiDriftProcess T ℱ Δb t ω‖ - ‖multiItoIntegralAt hW T ΔH t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact htri)).trans hsq
    have hdrift_bd : ∫ ω, ‖multiDriftProcess T ℱ Δb t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (C.driftLip R₁ : ℝ) ^ 2 * multiBandEnergy T t ZΔ := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ Δb (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (Δb a z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
        (Lp.memLp (Δb a)).integrable_sq.integrableOn
      have hi_r : IntegrableOn (fun z ↦ (C.driftLip R₁ : ℝ) ^ 2 * ‖ZΔ z‖ ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
        (hZΔ_int.const_mul _).integrableOn
      have hb_sum : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (Δb a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (C.driftLip R₁ : ℝ) ^ 2 * multiBandEnergy T t ZΔ := by
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a, multiBandEnergy,
          ← integral_const_mul]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          hi_r (ae_restrict_of_ae ?_)
        have hae : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            Δb a z = stopFactor τ z * (b₁ a z - b₂ a z) :=
          ae_all_iff.mpr fun a : Fin d ↦ by
            filter_upwards [coeFn_stopKernel T hτ (b₁ a - b₂ a),
              Lp.coeFn_sub (b₁ a) (b₂ a)] with z hsk hsub
            rw [hsk, hsub, Pi.sub_apply]
        have hae_b1 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            b₁ a z = ((C.truncate R₁).drift z.1 z.2 (X₁ z.1 z.2) (u.control z.1 z.2)) a :=
          ae_all_iff.mpr fun a ↦ hX₁.drift_ae a
        have hae_b2 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            b₂ a z = ((C.truncate R₂).drift z.1 z.2 (X₂ z.1 z.2) (u.control z.1 z.2)) a :=
          ae_all_iff.mpr fun a ↦ hX₂.drift_ae a
        filter_upwards [hae, hae_b1, hae_b2, hball_trim, hY_ae_trim, hZΔ_ae]
          with z hbz hb₁ hb₂ hb hy hz
        by_cases hτs : z.1 ≤ τ z.2
        · obtain ⟨hx₁_bd, hx₂_bd⟩ := hb hτs
          obtain ⟨hy₁_z, hy₂_z⟩ := hy hτs
          have hr₁ := radialRetract_eq_self hx₁_bd
          have hr₂ := radialRetract_eq_self (hx₂_bd.trans (NNReal.coe_le_coe.mpr hR))
          have hsf : stopFactor τ z = 1 := by simp [stopFactor_apply, hτs]
          have hsum_eq : ∑ a : Fin d, (Δb a z) ^ 2 =
              ‖C.drift z.1 z.2 (X₁ z.1 z.2) (u.control z.1 z.2) -
                C.drift z.1 z.2 (X₂ z.1 z.2) (u.control z.1 z.2)‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hbz a, hsf, one_mul, hb₁ a, hb₂ a]
            simp only [LocallyLipschitzControlledSDEData.truncate, hr₁, hr₂]; rfl
          rw [hsum_eq, show ‖ZΔ z‖ = ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ by
            rw [hz]; change ‖Y₁ z.1 z.2 - Y₂ z.1 z.2‖ = _; rw [hy₁_z, hy₂_z]]
          have hlip := C.drift_lipschitz_ball R₁ z.1 z.2 (u.control z.1 z.2) hx₁_bd hx₂_bd
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          linarith [show ((C.driftLip R₁ : ℝ) * ‖X₁ z.1 z.2 - X₂ z.1 z.2‖) ^ 2 =
            (C.driftLip R₁ : ℝ) ^ 2 * ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2 by ring]
        · have hsf : stopFactor τ z = 0 := by rw [stopFactor_apply, ite_eq_right hτs]
          have h0_sum : ∑ a : Fin d, (Δb a z) ^ 2 = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by rw [hbz a, hsf]; simp
          rw [h0_sum]; positivity
      have h_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (Δb a z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      exact (h0.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast htT) h_nn).trans
        (mul_le_mul_of_nonneg_left hb_sum T.coe_nonneg))).trans_eq (by ring)
    have hdiff_bd : ∫ ω, ‖multiItoIntegralAt hW T ΔH t ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (C.diffLip R₁ : ℝ) ^ 2 * multiBandEnergy T t ZΔ := by
      rw [multiItoIntegralAt_isometry hW T ΔH htT, Finset.sum_comm]
      have hper_j (j : Fin m) : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (ΔH a j z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (C.diffLip R₁ : ℝ) ^ 2 * multiBandEnergy T t ZΔ := by
        have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (ΔH a j z) ^ 2)
            (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
          (Lp.memLp (ΔH a j)).integrable_sq.integrableOn
        have hi_r : IntegrableOn (fun z ↦ (C.diffLip R₁ : ℝ) ^ 2 * ‖ZΔ z‖ ^ 2)
            (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
          (hZΔ_int.const_mul _).integrableOn
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a, multiBandEnergy,
          ← integral_const_mul]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          hi_r (ae_restrict_of_ae ?_)
        have hae : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            ΔH a j z = stopFactor τ z * (H₁ a j z - H₂ a j z) :=
          ae_all_iff.mpr fun a : Fin d ↦ by
            filter_upwards [coeFn_stopKernel T hτ (H₁ a j - H₂ a j),
              Lp.coeFn_sub (H₁ a j) (H₂ a j)] with z hsk hsub
            rw [hsk, hsub, Pi.sub_apply]
        have hae_h1 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            H₁ a j z = ((C.truncate R₁).diff z.1 z.2 (X₁ z.1 z.2) (u.control z.1 z.2) j) a :=
          ae_all_iff.mpr fun a ↦ hX₁.diff_ae a j
        have hae_h2 : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            H₂ a j z = ((C.truncate R₂).diff z.1 z.2 (X₂ z.1 z.2) (u.control z.1 z.2) j) a :=
          ae_all_iff.mpr fun a ↦ hX₂.diff_ae a j
        filter_upwards [hae, hae_h1, hae_h2, hball_trim, hY_ae_trim, hZΔ_ae]
          with z hhz hh₁ hh₂ hb hy hz
        by_cases hτs : z.1 ≤ τ z.2
        · obtain ⟨hx₁_bd, hx₂_bd⟩ := hb hτs
          obtain ⟨hy₁_z, hy₂_z⟩ := hy hτs
          have hr₁ := radialRetract_eq_self hx₁_bd
          have hr₂ := radialRetract_eq_self (hx₂_bd.trans (NNReal.coe_le_coe.mpr hR))
          have hsf : stopFactor τ z = 1 := by simp [stopFactor_apply, hτs]
          have hsum_eq : ∑ a : Fin d, (ΔH a j z) ^ 2 =
              ‖C.diff z.1 z.2 (X₁ z.1 z.2) (u.control z.1 z.2) j -
                C.diff z.1 z.2 (X₂ z.1 z.2) (u.control z.1 z.2) j‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [hhz a, hsf, one_mul, hh₁ a, hh₂ a]
            simp only [LocallyLipschitzControlledSDEData.truncate, hr₁, hr₂]; rfl
          rw [hsum_eq, show ‖ZΔ z‖ = ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ by
            rw [hz]; change ‖Y₁ z.1 z.2 - Y₂ z.1 z.2‖ = _; rw [hy₁_z, hy₂_z]]
          have hlip := C.diff_lipschitz_ball R₁ z.1 z.2 (u.control z.1 z.2) j hx₁_bd hx₂_bd
          have hpow := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          linarith [show ((C.diffLip R₁ : ℝ) * ‖X₁ z.1 z.2 - X₂ z.1 z.2‖) ^ 2 =
            (C.diffLip R₁ : ℝ) ^ 2 * ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2 by ring]
        · have hsf : stopFactor τ z = 0 := by rw [stopFactor_apply, ite_eq_right hτs]
          have h0_sum : ∑ a : Fin d, (ΔH a j z) ^ 2 = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by rw [hhz a, hsf]; simp
          rw [h0_sum]; positivity
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (ΔH a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (C.diffLip R₁ : ℝ) ^ 2 * multiBandEnergy T t ZΔ :=
            Finset.sum_le_sum fun j _ ↦ hper_j j
        _ = (m : ℝ) * (C.diffLip R₁ : ℝ) ^ 2 * multiBandEnergy T t ZΔ := by
            simp [Finset.sum_const, Fintype.card_fin, mul_assoc]
    dsimp only [K]
    linarith
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω‖ ^ 2 ∂μ
  let M : ℝ := K * ∫ z, ‖ZΔ z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
  have h_bdd : ∀ t ≤ T, ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂μ ≤ M := fun t htT ↦ by
    have hmb : multiBandEnergy T t ZΔ ≤ ∫ z, ‖ZΔ z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      setIntegral_le_integral (Lp.memLp ZΔ).norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact (h_pt t htT).trans (mul_le_mul_of_nonneg_left hmb hK_nn)
  have hΔ_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Y₁ z.1 z.2 - Y₂ z.1 z.2‖ ^ 2)
      ((timeMeasureT T).prod μ) :=
    (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp ZΔ)).norm.integrable_sq.congr
      ((ae_eq_of_ae_eq_trim hZΔ_ae).mono fun z hz ↦ by
        change ZΔ z = Function.uncurry (fun s ω ↦ Y₁ s ω - Y₂ s ω) z at hz
        dsimp only [Function.uncurry] at hz; dsimp only; rw [hz])
  have h_time_int : IntegrableOn (fun s : ℝ≥0 ↦ φ s) (Set.Ioc 0 T) timeMeasure := by
    have h1 : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, ‖Y₁ s ω - Y₂ s ω‖ ^ 2 ∂μ)
        (Set.Ioc 0 T) timeMeasure := hΔ_prod.integral_prod_left
    exact h1.congr_fun (fun s _ ↦ by simp [φ]) measurableSet_Ioc
  have h_gron := multi_integral_gronwall_le (T := (T : ℝ)) (A := 0) (K := K) (M := M)
    le_rfl hK_nn (integrableOn_vol_of_timeMeasure h_time_int)
    (fun s hs ↦ h_bdd (Real.toNNReal s) (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (fun s hs ↦ by
      let s' : ℝ≥0 := ⟨s, hs.1⟩
      have hband : multiBandEnergy T s' ZΔ = ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u := by
        rw [multiBandEnergy_eq_slices T hs.2 ZΔ hZΔ_ae,
          ← setIntegral_timeMeasure_eq_vol (f := φ) s']
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [φ]
      change ∫ ω, ‖Y₁ (Real.toNNReal s) ω - Y₂ (Real.toNNReal s) ω‖ ^ 2 ∂μ ≤
        0 + K * ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u
      rw [zero_add, Real.toNNReal_of_nonneg hs.1, ← hband]
      exact h_pt s' hs.2)
  have hzero_t : ∀ t ≤ T, (fun ω ↦ Y₁ t ω) =ᵐ[μ] (fun ω ↦ Y₂ t ω) := fun t htT ↦ by
    have hle0 : ∫ ω, ‖Y₁ t ω - Y₂ t ω‖ ^ 2 ∂μ ≤ 0 := by
      simpa [φ] using h_gron (t : ℝ) ⟨t.coe_nonneg, htT⟩
    have hi : Integrable (fun ω ↦ ‖Y₁ t ω - Y₂ t ω‖ ^ 2) μ := by
      have h_eq : (fun ω ↦ ‖Y₁ t ω - Y₂ t ω‖ ^ 2) =ᵐ[μ]
          fun ω ↦ ‖multiDriftProcess T ℱ Δb t ω + multiItoIntegralAt hW T ΔH t ω‖ ^ 2 :=
        hY_diff.mono fun ω hω ↦ by dsimp only; rw [hω t htT]
      have hd_m : MemLp (multiDriftProcess T ℱ Δb t) 2 μ := by
        simpa [multiDriftProcess_zero] using
          multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := t)) htT
      exact (hd_m.add (multiItoIntegralAt_memLp hW T ΔH htT)).norm.integrable_sq.congr h_eq.symm
    have hzero_ae : (fun ω ↦ ‖Y₁ t ω - Y₂ t ω‖ ^ 2) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).mp
        (le_antisymm hle0 (integral_nonneg fun _ ↦ sq_nonneg _))
    exact hzero_ae.mono fun ω hω ↦
      sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (by simpa using hω)))
  have hY_indist : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω := by
    have hcoord (a : Fin d) : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω a = Y₂ t ω a :=
      MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
        ((multiItoProcess_continuousOn hW T X₀ _ _).mono fun ω hc ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_continuousOn hc)
        ((multiItoProcess_continuousOn hW T X₀ _ _).mono fun ω hc ↦
          (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_continuousOn hc)
        (fun t htT ↦ (hzero_t t htT).mono fun ω hω ↦ congrArg (fun v : MultiState d ↦ v a) hω)
    exact (ae_all_iff.mpr hcoord).mono fun ω hω t htT ↦ by
      ext a; exact hω a t htT
  filter_upwards [hY₁_eq, hY₂_eq, hY_indist] with ω hy₁ hy₂ heq t htT
  rw [← hy₁ t htT, ← hy₂ t htT, heq t htT]

/-- **Radius-free stopped `L²` moment bound for truncated locally Lipschitz SDEs (`16.04`).**
For any truncation radius `R : ℝ≥0` and any stopping time `τ : Ω → ℝ≥0`, the stopped process
`X (min t (τ ω))` obeys the exact same radius-independent linear-growth Grönwall bound. -/
theorem truncated_multi_sde_stopped_l2_bound {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : LocallyLipschitzControlledSDEData ℱ μ d m U)
    (R : ℝ≥0)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    (hu_mem : MemLp (Function.uncurry u.control) 2 (trimMeasureT (μ := μ) T ℱ))
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T ((C.truncate R).toNonautonomousData u.predictable) X₀ X bZ HZ)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    ∀ t ≤ T, ∫ ω, ‖X (min t (τ ω)) ω‖ ^ 2 ∂μ ≤
      (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
        6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) *
          (2 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)))) *
        Real.exp (6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) * t) := by
  let sb : Fin d → PredictableL2 μ ℱ T := fun a ↦ stopKernel T hτ (bZ a)
  let sH : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ stopKernel T hτ (HZ a j)
  let Y := multiItoProcess hW T X₀ sb sH
  have hY_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = X (min t (τ ω)) ω := by
    filter_upwards [hX.equation, multiDriftProcess_stopKernel T hτ bZ,
      multiItoIntegralAt_stopKernel hW T hτ HZ] with ω hx hd hi t htT
    rw [hx (min t (τ ω)) ((min_le_left _ _).trans htT)]
    unfold Y multiItoProcess
    dsimp only [sb, sH]
    rw [hd t htT, hi t htT]
  let ZY : PredictableMultiL2 μ ℱ T d :=
    (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem sb sH).toLp (Function.uncurry Y)
  have hZY_ae : ⇑ZY =ᵐ[trimMeasureT (μ := μ) T ℱ] Function.uncurry Y :=
    (multiItoProcess_memLp_prod hW T hX₀ hX₀_mem sb sH).coeFn_toLp
  let U2 : ℝ := 2 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ))
  have hmass : (trimMeasureT (μ := μ) T ℱ).real Set.univ = (T : ℝ) := by
    rw [Measure.real, trimMeasureT, trim_measurableSet_eq _ MeasurableSet.univ,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := μ), mul_one, timeMeasureT,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
      MathFin.ItoIntegralL2.timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact T.coe_nonneg),
      NNReal.coe_zero, sub_zero]
  have h1_u_int : Integrable (fun z : ℝ≥0 × Ω ↦ (1 + ‖u.control z.1 z.2‖) ^ 2)
      (trimMeasureT (μ := μ) T ℱ) :=
    ((memLp_const (1 : ℝ)).add hu_mem.norm).integrable_sq
  have h1_u_le : ∫ z, (1 + ‖u.control z.1 z.2‖) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤ U2 := by
    have hi_rhs : Integrable (fun z : ℝ≥0 × Ω ↦ 2 * (1 + ‖u.control z.1 z.2‖ ^ 2))
        (trimMeasureT (μ := μ) T ℱ) :=
      ((integrable_const (1 : ℝ)).add hu_mem.norm.integrable_sq).const_mul 2
    calc ∫ z, (1 + ‖u.control z.1 z.2‖) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
        ≤ ∫ z, 2 * (1 + ‖u.control z.1 z.2‖ ^ 2) ∂(trimMeasureT (μ := μ) T ℱ) :=
          integral_mono h1_u_int hi_rhs fun z ↦ by nlinarith [sq_nonneg (1 - ‖u.control z.1 z.2‖)]
      _ = 2 * (∫ _z : ℝ≥0 × Ω, (1 : ℝ) ∂(trimMeasureT (μ := μ) T ℱ) +
            ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)) := by
          rw [integral_const_mul,
            integral_add (f := fun _ : ℝ≥0 × Ω ↦ (1 : ℝ))
              (g := fun z : ℝ≥0 × Ω ↦ ‖u.control z.1 z.2‖ ^ 2)
              (integrable_const 1) hu_mem.norm.integrable_sq]
      _ = U2 := by simp [U2, hmass]
  let G2 : ℝ := 2 * (C.growth : ℝ) ^ 2
  let A : ℝ := 3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) + 6 * ((T : ℝ) + (m : ℝ)) * G2 * U2
  let K : ℝ := 6 * ((T : ℝ) + (m : ℝ)) * G2
  have hU2_nn : 0 ≤ U2 := mul_nonneg (by norm_num)
    (add_nonneg T.coe_nonneg (integral_nonneg fun _ ↦ sq_nonneg _))
  have hG2_nn : 0 ≤ G2 := mul_nonneg (by norm_num) (sq_nonneg _)
  have hA_nn : 0 ≤ A := add_nonneg (mul_nonneg (by norm_num) (integral_nonneg fun _ ↦ sq_nonneg _))
    (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hG2_nn) hU2_nn)
  have hK_nn : 0 ≤ K := mul_nonneg (mul_nonneg (by norm_num) (by positivity)) hG2_nn
  have hZY_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖ZY z‖ ^ 2) (trimMeasureT (μ := μ) T ℱ) :=
    (Lp.memLp ZY).norm.integrable_sq
  have hY_ae_trim : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), z.1 ≤ τ z.2 → Y z.1 z.2 = X z.1 z.2 := by
    have hsm := multiItoProcess_isStronglyPredictable hW T hX₀ sb sH
    have hset : MeasurableSet[ℱ.predictable]
        {z : ℝ≥0 × Ω | z.1 ≤ τ z.2 → Y z.1 z.2 = X z.1 z.2} := by
      have heq : {z : ℝ≥0 × Ω | z.1 ≤ τ z.2 → Y z.1 z.2 = X z.1 z.2} =
          {z | z.1 ≤ τ z.2}ᶜ ∪ {z | Y z.1 z.2 = X z.1 z.2} := by ext z; simp [imp_iff_not_or]
      rw [heq]
      exact (measurableSet_stochInterval hτ).compl.union
        (measurableSet_eq_fun hsm.measurable hX.predictable.measurable)
    refine ae_trimMeasureT_of_ae_prod T ℱ hset ?_
    have hswap : ∀ᵐ p ∂(μ.prod (timeMeasureT T)), p.2 ≤ τ p.1 → Y p.2 p.1 = X p.2 p.1 :=
      (Measure.ae_prod_iff_ae_ae ((ℱ.predictable_le_prod _ hset).preimage measurable_swap)).mpr
        (hY_eq.mono fun ω hω ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun s hs hτs ↦ by
          change Y s ω = X s ω
          have hτs' : s ≤ τ ω := hτs
          have h1 := hω s hs.2
          rw [min_eq_left hτs'] at h1
          exact h1)
    exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae hswap
  have h_pt : ∀ t ≤ T, ∫ ω, ‖Y t ω‖ ^ 2 ∂μ ≤ A + K * multiBandEnergy T t ZY := by
    intro t htT
    have hi0 := hX₀_mem.norm.integrable_sq
    have hid : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ sb t ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ sb (zero_le (a := t)) htT).norm.integrable_sq
    have hii := (multiItoIntegralAt_memLp hW T sH htT).norm.integrable_sq
    have hsplit : ∫ ω, ‖Y t ω‖ ^ 2 ∂μ ≤
        3 * ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ + 3 * ∫ ω, ‖multiDriftProcess T ℱ sb t ω‖ ^ 2 ∂μ +
        3 * ∫ ω, ‖multiItoIntegralAt hW T sH t ω‖ ^ 2 ∂μ := by
      have h_int_eq : ∫ ω, (3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ sb t ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T sH t ω‖ ^ 2) ∂μ =
          3 * ∫ ω, ‖X₀ ω‖ ^ 2 ∂μ + 3 * ∫ ω, ‖multiDriftProcess T ℱ sb t ω‖ ^ 2 ∂μ +
          3 * ∫ ω, ‖multiItoIntegralAt hW T sH t ω‖ ^ 2 ∂μ := by
        rw [integral_add
          (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ sb t ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiItoIntegralAt hW T sH t ω‖ ^ 2)
          ((hi0.const_mul 3).add (hid.const_mul 3)) (hii.const_mul 3),
          integral_add (f := fun ω ↦ 3 * ‖X₀ ω‖ ^ 2)
          (g := fun ω ↦ 3 * ‖multiDriftProcess T ℱ sb t ω‖ ^ 2)
          (hi0.const_mul 3) (hid.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [← h_int_eq]
      refine integral_mono (multiItoProcess_memLp hW T hX₀_mem sb sH htT).norm.integrable_sq
        (((hi0.const_mul 3).add (hid.const_mul 3)).add (hii.const_mul 3)) fun ω ↦ ?_
      have htri : ‖Y t ω‖ ≤ ‖X₀ ω‖ + ‖multiDriftProcess T ℱ sb t ω‖ +
          ‖multiItoIntegralAt hW T sH t ω‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      have hsq : (‖X₀ ω‖ + ‖multiDriftProcess T ℱ sb t ω‖ +
          ‖multiItoIntegralAt hW T sH t ω‖) ^ 2 ≤
          3 * ‖X₀ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ sb t ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T sH t ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖X₀ ω‖ - ‖multiDriftProcess T ℱ sb t ω‖),
          sq_nonneg (‖X₀ ω‖ - ‖multiItoIntegralAt hW T sH t ω‖),
          sq_nonneg (‖multiDriftProcess T ℱ sb t ω‖ - ‖multiItoIntegralAt hW T sH t ω‖)]
      exact (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (by positivity)]; exact htri)).trans hsq
    have h_rhs_int : IntegrableOn (fun z : ℝ≥0 × Ω ↦
        G2 * (1 + ‖u.control z.1 z.2‖) ^ 2 + G2 * ‖ZY z‖ ^ 2) (Set.Ioc 0 t ×ˢ Set.univ)
        (trimMeasureT (μ := μ) T ℱ) :=
      ((h1_u_int.const_mul G2).add (hZY_int.const_mul G2)).integrableOn
    have h_rhs_le : ∫ z in Set.Ioc 0 t ×ˢ Set.univ,
        (G2 * (1 + ‖u.control z.1 z.2‖) ^ 2 + G2 * ‖ZY z‖ ^ 2)
        ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * U2 + G2 * multiBandEnergy T t ZY := by
      rw [integral_add (h1_u_int.const_mul G2).integrableOn (hZY_int.const_mul G2).integrableOn,
        integral_const_mul, integral_const_mul]
      have h0_le : ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (1 + ‖u.control z.1 z.2‖) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤ U2 :=
        (setIntegral_le_integral h1_u_int (ae_of_all _ fun _ ↦ sq_nonneg _)).trans h1_u_le
      exact add_le_add (mul_le_mul_of_nonneg_left h0_le hG2_nn) le_rfl
    have h_drift_bd : ∫ ω, ‖multiDriftProcess T ℱ sb t ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (G2 * U2 + G2 * multiBandEnergy T t ZY) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ sb (zero_le (a := t)) htT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (sb a z) ^ 2)
          (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
        (Lp.memLp (sb a)).integrable_sq.integrableOn
      have hb_sum : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (sb a z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * U2 + G2 * multiBandEnergy T t ZY := by
        refine (show _ ≤ ∫ z in Set.Ioc 0 t ×ˢ Set.univ, _
            ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans h_rhs_le
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          h_rhs_int (ae_restrict_of_ae ?_)
        have hae : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            sb a z = stopFactor τ z * bZ a z :=
          ae_all_iff.mpr fun a : Fin d ↦ by
            filter_upwards [coeFn_stopKernel T hτ (bZ a)] with z hsk
            exact hsk
        have hae_b : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            bZ a z = (C.drift z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2)) a :=
          ae_all_iff.mpr fun a ↦ hX.drift_ae a
        filter_upwards [hae, hae_b, hY_ae_trim, hZY_ae] with z hbz hb_val hy hz
        by_cases hτs : z.1 ≤ τ z.2
        · have hsf : stopFactor τ z = 1 := by simp [stopFactor_apply, hτs]
          have hnorm_eq : ∑ a : Fin d, (sb a z) ^ 2 =
              ‖C.drift z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2)‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [hbz a, hsf, one_mul, hb_val a]
          have hg := C.drift_growth z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2)
          have hr := norm_radialRetract_le_self R (X z.1 z.2)
          have hstep : ‖C.drift z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2)‖ ≤
              (C.growth : ℝ) * ((1 + ‖u.control z.1 z.2‖) + ‖ZY z‖) := by
            rw [show ‖ZY z‖ = ‖X z.1 z.2‖ by rw [hz]; exact congrArg norm (hy hτs)]
            exact hg.trans (mul_le_mul_of_nonneg_left (by linarith) C.growth.coe_nonneg)
          rw [hnorm_eq]; dsimp only [G2]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hstep 2,
            sq_nonneg ((1 + ‖u.control z.1 z.2‖) - ‖ZY z‖)]
        · have hsf : stopFactor τ z = 0 := by rw [stopFactor_apply, ite_eq_right hτs]
          have h0_sum : ∑ a : Fin d, (sb a z) ^ 2 = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by rw [hbz a, hsf]; simp
          rw [h0_sum]; positivity
      have h_nn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (sb a z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      exact h0.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast htT) h_nn).trans
        (mul_le_mul_of_nonneg_left hb_sum T.coe_nonneg))
    have h_diff_bd : ∫ ω, ‖multiItoIntegralAt hW T sH t ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (G2 * U2 + G2 * multiBandEnergy T t ZY) := by
      rw [multiItoIntegralAt_isometry hW T sH htT, Finset.sum_comm]
      have hper_j (j : Fin m) : ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (sH a j z) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤ G2 * U2 + G2 * multiBandEnergy T t ZY := by
        have hi_l (a : Fin d) : IntegrableOn (fun z ↦ (sH a j z) ^ 2)
            (Set.Ioc 0 t ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) :=
          (Lp.memLp (sH a j)).integrable_sq.integrableOn
        refine (show _ ≤ ∫ z in Set.Ioc 0 t ×ˢ Set.univ, _
            ∂(trimMeasureT (μ := μ) T ℱ) from ?_).trans h_rhs_le
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_l a]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_l a)
          h_rhs_int (ae_restrict_of_ae ?_)
        have hae : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            sH a j z = stopFactor τ z * HZ a j z :=
          ae_all_iff.mpr fun a : Fin d ↦ by
            filter_upwards [coeFn_stopKernel T hτ (HZ a j)] with z hsk
            exact hsk
        have hae_h : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∀ a : Fin d,
            HZ a j z = (C.diff z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2) j) a :=
          ae_all_iff.mpr fun a ↦ hX.diff_ae a j
        filter_upwards [hae, hae_h, hY_ae_trim, hZY_ae] with z hhz hh_val hy hz
        by_cases hτs : z.1 ≤ τ z.2
        · have hsf : stopFactor τ z = 1 := by simp [stopFactor_apply, hτs]
          have hnorm_eq : ∑ a : Fin d, (sH a j z) ^ 2 =
              ‖C.diff z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2) j‖ ^ 2 := by
            rw [EuclideanSpace.real_norm_sq_eq]
            exact Finset.sum_congr rfl fun a _ ↦ by rw [hhz a, hsf, one_mul, hh_val a]
          have hg := C.diff_growth z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2) j
          have hr := norm_radialRetract_le_self R (X z.1 z.2)
          have hstep : ‖C.diff z.1 z.2 (radialRetract R (X z.1 z.2)) (u.control z.1 z.2) j‖ ≤
              (C.growth : ℝ) * ((1 + ‖u.control z.1 z.2‖) + ‖ZY z‖) := by
            rw [show ‖ZY z‖ = ‖X z.1 z.2‖ by rw [hz]; exact congrArg norm (hy hτs)]
            exact hg.trans (mul_le_mul_of_nonneg_left (by linarith) C.growth.coe_nonneg)
          rw [hnorm_eq]; dsimp only [G2]
          nlinarith [pow_le_pow_left₀ (norm_nonneg _) hstep 2,
            sq_nonneg ((1 + ‖u.control z.1 z.2‖) - ‖ZY z‖)]
        · have hsf : stopFactor τ z = 0 := by rw [stopFactor_apply, ite_eq_right hτs]
          have h0_sum : ∑ a : Fin d, (sH a j z) ^ 2 = 0 :=
            Finset.sum_eq_zero fun a _ ↦ by rw [hhz a, hsf]; simp
          rw [h0_sum]; positivity
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 t ×ˢ Set.univ, (sH a j z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (G2 * U2 + G2 * multiBandEnergy T t ZY) :=
            Finset.sum_le_sum fun j _ ↦ hper_j j
        _ = (m : ℝ) * (G2 * U2 + G2 * multiBandEnergy T t ZY) := by
            simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, mul_add]
    have hmb_nn : 0 ≤ multiBandEnergy T t ZY :=
      setIntegral_nonneg (measurableSet_predictable_Ioc_prod 0 t MeasurableSet.univ)
        fun _ _ ↦ sq_nonneg _
    dsimp only [A, K]
    nlinarith [h_drift_bd, h_diff_bd, hG2_nn, hU2_nn, hmb_nn, T.coe_nonneg,
      Nat.cast_nonneg (α := ℝ) m]
  let φ : ℝ → ℝ := fun s ↦ ∫ ω, ‖Y (Real.toNNReal s) ω‖ ^ 2 ∂μ
  let M : ℝ := A + K * ∫ z, ‖ZY z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
  have h_bdd : ∀ t ≤ T, ∫ ω, ‖Y t ω‖ ^ 2 ∂μ ≤ M := fun t htT ↦ by
    have hmb : multiBandEnergy T t ZY ≤ ∫ z, ‖ZY z‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
      setIntegral_le_integral (Lp.memLp ZY).norm.integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)
    exact (h_pt t htT).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hmb hK_nn))
  have hY_prod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖Y z.1 z.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
    (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp ZY)).norm.integrable_sq.congr
      ((ae_eq_of_ae_eq_trim hZY_ae).mono fun z hz ↦ by
        change ZY z = Function.uncurry Y z at hz
        dsimp only [Function.uncurry] at hz; dsimp only; rw [hz])
  have h_time_int : IntegrableOn (fun s : ℝ≥0 ↦ φ s) (Set.Ioc 0 T) timeMeasure := by
    have h1 : IntegrableOn (fun s : ℝ≥0 ↦ ∫ ω, ‖Y s ω‖ ^ 2 ∂μ)
        (Set.Ioc 0 T) timeMeasure := hY_prod.integral_prod_left
    exact h1.congr_fun (fun s _ ↦ by simp [φ]) measurableSet_Ioc
  have h_gron := multi_integral_gronwall_le (T := (T : ℝ)) (A := A) (K := K) (M := M)
    hA_nn hK_nn (integrableOn_vol_of_timeMeasure h_time_int)
    (fun s hs ↦ h_bdd (Real.toNNReal s) (Real.toNNReal_le_iff_le_coe.mpr hs.2))
    (fun s hs ↦ by
      let s' : ℝ≥0 := ⟨s, hs.1⟩
      have hband : multiBandEnergy T s' ZY = ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u := by
        rw [multiBandEnergy_eq_slices T hs.2 ZY hZY_ae,
          ← setIntegral_timeMeasure_eq_vol (f := φ) s']
        exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by simp [φ]
      change ∫ ω, ‖Y (Real.toNNReal s) ω‖ ^ 2 ∂μ ≤ A + K * ∫ u in Set.Ioc (0 : ℝ) (s' : ℝ), φ u
      rw [Real.toNNReal_of_nonneg hs.1, ← hband]
      exact h_pt s' hs.2)
  intro t htT
  have heq : ∫ ω, ‖X (min t (τ ω)) ω‖ ^ 2 ∂μ = ∫ ω, ‖Y t ω‖ ^ 2 ∂μ :=
    integral_congr_ae (hY_eq.mono fun ω hω ↦ by dsimp only; rw [hω t htT])
  rw [heq]
  simpa [φ, A, K, G2, U2] using h_gron (t : ℝ) ⟨t.coe_nonneg, htT⟩

/-- **Non-explosion bound for truncated locally Lipschitz controlled SDEs (`16.04`).**
If `τ_R := firstExitTime T R X_R` is an `ℱ`-stopping time for a path-continuous solution `X_R` of
`C.truncate R` starting in `‖X₀‖ ≤ R` (a.e.), then by Markov's inequality and the radius-free
stopped `L²` bound `M`, `μ.real {ω | τ_R ω < T} ≤ M / R²`. -/
theorem truncated_multi_sde_nonexplosion {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : LocallyLipschitzControlledSDEData ℱ μ d m U)
    {R : ℝ≥0} (hR : 0 < R)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    (hu_mem : MemLp (Function.uncurry u.control) 2 (trimMeasureT (μ := μ) T ℱ))
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T ((C.truncate R).toNonautonomousData u.predictable) X₀ X bZ HZ)
    (hcont : ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T))
    (hτ : IsStop ℱ (firstExitTime T R X)) :
    let M : ℝ := (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
        6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) *
          (2 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)))) *
        Real.exp (6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) * T)
    μ.real {ω | firstExitTime T R X ω < T} ≤ M / (R : ℝ) ^ 2 := by
  intro M
  let τ := firstExitTime T R X
  have hstop_bd := truncated_multi_sde_stopped_l2_bound hW T C R u hu_mem hX₀ hX₀_mem hX hτ T le_rfl
  have hmin_eq : ∀ ω, min T (τ ω) = τ ω := fun ω ↦ min_eq_right (firstExitTime_le_T T R X ω)
  have hX0_eq : ∀ᵐ ω ∂μ, X 0 ω = X₀ ω :=
    hX.equation.mono fun ω hω ↦ by
      simpa [multiItoProcess_zero] using hω 0 (zero_le (a := T))
  have hbd_R : ∀ᵐ ω ∂μ, τ ω < T → (R : ℝ) ^ 2 ≤ ‖X (τ ω) ω‖ ^ 2 := by
    filter_upwards [hcont, hX0_eq] with ω hc h0 hlt
    by_cases hx0 : ‖X₀ ω‖ ≤ (R : ℝ)
    · rw [norm_eq_of_firstExitTime_lt hc (h0.symm ▸ hx0) hlt]
    · have hτ0 : τ ω = 0 := le_antisymm
        (csInf_le (OrderBot.bddBelow _) (Or.inl ⟨zero_le, by rw [h0]; exact (lt_of_not_ge hx0).le⟩))
        zero_le
      rw [hτ0, h0]
      exact pow_le_pow_left₀ R.coe_nonneg (lt_of_not_ge hx0).le 2
  have hY_int : Integrable (fun ω ↦ ‖X (τ ω) ω‖ ^ 2) μ := by
    let sb : Fin d → PredictableL2 μ ℱ T := fun a ↦ stopKernel T hτ (bZ a)
    let sH : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ stopKernel T hτ (HZ a j)
    let Y := multiItoProcess hW T X₀ sb sH
    have hY_eq : (fun ω ↦ ‖Y T ω‖ ^ 2) =ᵐ[μ] fun ω ↦ ‖X (τ ω) ω‖ ^ 2 := by
      filter_upwards [hX.equation, multiDriftProcess_stopKernel T hτ bZ,
        multiItoIntegralAt_stopKernel hW T hτ HZ] with ω hx hd hi
      have hx' := hx (τ ω) (firstExitTime_le_T T R X ω)
      rw [hx']
      unfold Y multiItoProcess
      dsimp only [sb, sH]
      rw [hd T le_rfl, hi T le_rfl, hmin_eq ω]
    exact (multiItoProcess_memLp hW T hX₀_mem sb sH le_rfl).norm.integrable_sq.congr hY_eq
  have hmeas_lt : MeasurableSet {ω | τ ω < T} := by
    by_cases hT0 : T = 0
    · subst hT0
      have : {ω | τ ω < 0} = ∅ := by ext ω; simp
      rw [this]; exact MeasurableSet.empty
    have : {ω | τ ω < T} = ⋃ k : ℕ, {ω | τ ω ≤ (T : ℝ≥0) - (1 / ((k : ℝ) + 1)).toNNReal} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hlt
        obtain ⟨k, hk⟩ := exists_nat_gt (1 / ((T : ℝ) - (τ ω : ℝ)))
        refine ⟨k, ?_⟩
        have hdiff_pos : 0 < (T : ℝ) - (τ ω : ℝ) := sub_pos.mpr hlt
        have h1_lt : 1 / ((k : ℝ) + 1) < (T : ℝ) - (τ ω : ℝ) := by
          have hk' : 1 / ((T : ℝ) - (τ ω : ℝ)) < (k : ℝ) + 1 := by linarith
          exact (div_lt_iff₀ (by positivity)).mpr
            (by nlinarith [(div_lt_iff₀ hdiff_pos).mp hk'])
        rw [← NNReal.coe_le_coe]
        have hsub : ((T - (1 / ((k : ℝ) + 1)).toNNReal : ℝ≥0) : ℝ) =
            (T : ℝ) - 1 / ((k : ℝ) + 1) := by
          rw [NNReal.coe_sub (by
            rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (by positivity)]
            linarith [(τ ω).coe_nonneg]), Real.coe_toNNReal _ (by positivity)]
        rw [hsub]; linarith
      · rintro ⟨k, hle⟩
        have hpos : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
        have hδ_pos : (0 : ℝ≥0) < (1 / ((k : ℝ) + 1)).toNNReal := Real.toNNReal_pos.mpr hpos
        exact lt_of_le_of_lt hle (tsub_lt_self (pos_iff_ne_zero.mpr hT0) hδ_pos)
    rw [this]
    exact MeasurableSet.iUnion fun k ↦ ℱ.le _ _ (hτ _)
  have hind_le : ∀ᵐ ω ∂μ,
      ({ω | τ ω < T}).indicator (fun _ ↦ (R : ℝ) ^ 2) ω ≤ ‖X (τ ω) ω‖ ^ 2 := by
    filter_upwards [hbd_R] with ω hω
    by_cases h : τ ω < T
    · rw [Set.indicator_of_mem (show ω ∈ {ω | τ ω < T} from h)]; exact hω h
    · rw [Set.indicator_of_notMem (show ω ∉ {ω | τ ω < T} from h)]; exact sq_nonneg _
  have hmarkov : (R : ℝ) ^ 2 * μ.real {ω | τ ω < T} ≤ ∫ ω, ‖X (τ ω) ω‖ ^ 2 ∂μ := by
    calc (R : ℝ) ^ 2 * μ.real {ω | τ ω < T}
        = ∫ ω, ({ω | τ ω < T}).indicator (fun _ ↦ (R : ℝ) ^ 2) ω ∂μ := by
          rw [integral_indicator_const _ hmeas_lt, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω, ‖X (τ ω) ω‖ ^ 2 ∂μ :=
          integral_mono_ae ((integrable_const _).indicator hmeas_lt) hY_int hind_le
  have hR_pos : (0 : ℝ) < (R : ℝ) ^ 2 := by positivity
  rw [le_div_iff₀ hR_pos]
  calc μ.real {ω | τ ω < T} * (R : ℝ) ^ 2
      = (R : ℝ) ^ 2 * μ.real {ω | τ ω < T} := mul_comm _ _
    _ ≤ ∫ ω, ‖X (τ ω) ω‖ ^ 2 ∂μ := hmarkov
    _ = ∫ ω, ‖X (min T (τ ω)) ω‖ ^ 2 ∂μ := by simp only [hmin_eq]
    _ ≤ M := hstop_bd

/-- **Global non-exploding solution for locally Lipschitz + linear-growth controlled SDEs
(`16.04`).**
For any locally Lipschitz controlled SDE data `C` with global linear growth, any admissible
square-integrable control `u`, and any `ℱ₀`-measurable `L²` initial state `X₀` on a horizon
`[0, T]`, if the radial truncations `X_n` have `ℱ`-stopping first exit times
`τ_n = firstExitTime T n X_n`
(e.g., on a right-continuous filtration or for pathwise continuous versions), then:
1. `τ_n ≤ τ_{n+1}` a.s. and `X_n = X_m` a.s. on `⟦0, τ_n⟧` for all `n ≤ m`;
2. `μ.real {ω | τ_n ω < T} → 0` as `n → ∞` (non-explosion: `μ (⋃ n, {τ_n = T}) = 1`);
3. pasting `X t ω := X_{n*(ω)} t ω` yields a global a.s. path-continuous process `X` on `[0, T]`
   satisfying `X t ω = X_n t ω` a.s. on `⟦0, τ_n⟧` for every `n : ℕ` (so `X` solves the
   **untruncated** locally Lipschitz SDE on every `⟦0, τ_n⟧`).

This differs from Chapter 1, Theorem 6.16 of [yongzhou1999] by carrying out the complete
radial-retraction consistency, Markov non-explosion, and pasting construction on `m`-dimensional
orthogonal filtered Brownian systems. -/
@[main_result, cite yongzhou1999 "Chapter 1, Section 6.3, Theorem 6.16" (relation := adapted)]
theorem exists_global_locally_lipschitz_multi_sde {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : LocallyLipschitzControlledSDEData ℱ μ d m U)
    {constraint : ℝ≥0 → Ω → Set U}
    (u : Probability.Multidim.AdmissibleControl ℱ U constraint)
    (hu_mem : MemLp (Function.uncurry u.control) 2 (trimMeasureT (μ := μ) T ℱ))
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    (hstop : ∀ (R : ℝ≥0) (k : ℕ) (X : ℝ≥0 → Ω → MultiState d),
      IsGlobalControlledSDESolution hW (C.truncate (k : ℝ≥0)) u X₀ X →
      IsStop ℱ (firstExitTime T R X)) :
    ∃ (X : ℝ≥0 → Ω → MultiState d) (τ : ℕ → Ω → ℝ≥0),
      (∀ n, IsStop ℱ (τ n)) ∧
      (∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ X t ω) (Set.Icc 0 T)) ∧
      (∀ᵐ ω ∂μ, ∀ n : ℕ, τ n ω ≤ τ (n + 1) ω) ∧
      Tendsto (fun n : ℕ ↦ μ.real {ω | τ n ω < T}) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂μ, ∃ n : ℕ, τ n ω = T) ∧
      (∀ n : ℕ, ∃ (Xₙ : ℝ≥0 → Ω → MultiState d)
          (bₙ : Fin d → PredictableL2 μ ℱ T)
          (Hₙ : Fin d → Fin m → PredictableL2 μ ℱ T),
        IsMultiSDESolution hW T ((C.truncate (n : ℝ≥0)).toNonautonomousData u.predictable)
          X₀ Xₙ bₙ Hₙ ∧
        (∀ᵐ ω ∂μ, ∀ t ≤ min T (τ n ω), X t ω = Xₙ t ω ∧ (0 < t → ‖X t ω‖ ≤ (n : ℝ)))) := by
  have hex (n : ℕ) :=
    exists_unique_truncated_locally_lipschitz_multi_sde hW C (n : ℝ≥0) u hX₀ hX₀_mem
  choose Xseq hXseq_sol _ using hex
  let τ (n : ℕ) : Ω → ℝ≥0 := firstExitTime T (n : ℝ≥0) (Xseq n)
  have hτ_stop (n : ℕ) : IsStop ℱ (τ n) := hstop (n : ℝ≥0) n (Xseq n) (hXseq_sol n)
  have hsolT (n : ℕ) := (hXseq_sol n).horizon_solution T
  have hcont_seq (n : ℕ) : ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ Xseq n t ω) (Set.Icc 0 T) :=
    (hXseq_sol n).continuous.mono fun _ h ↦ h.continuousOn
  have hX0_eq (n : ℕ) : ∀ᵐ ω ∂μ, Xseq n 0 ω = X₀ ω := by
    obtain ⟨_, _, hsol⟩ := hsolT n
    exact hsol.equation.mono fun ω hω ↦ by simpa [multiItoProcess_zero] using hω 0 zero_le
  -- Consistency: for any `n ≤ k`, `τ n ≤ τ k` and `Xseq n = Xseq k` on `⟦0, τ n⟧` a.s.
  have hconsist : ∀ {n k : ℕ}, n ≤ k →
      ∀ᵐ ω ∂μ, τ n ω ≤ τ k ω ∧ ∀ t ≤ τ n ω, Xseq n t ω = Xseq k t ω := by
    intro n k hnk
    obtain ⟨b₁, H₁, h₁⟩ := hsolT n
    obtain ⟨b₂, H₂, h₂⟩ := hsolT k
    let σ₂ : Ω → ℝ≥0 := firstExitTime T (n : ℝ≥0) (Xseq k)
    have hσ₂_stop : IsStop ℱ σ₂ := hstop (n : ℝ≥0) k (Xseq k) (hXseq_sol k)
    let σ : Ω → ℝ≥0 := fun ω ↦ min (τ n ω) (σ₂ ω)
    have hσ_stop : IsStop ℱ σ := fun r ↦ by
      have : {ω | σ ω ≤ r} = {ω | τ n ω ≤ r} ∪ {ω | σ₂ ω ≤ r} := by
        ext ω; simp [σ, min_le_iff]
      rw [this]; exact (hτ_stop n r).union (hσ₂_stop r)
    have hball : ∀ᵐ ω ∂μ, ∀ s ≤ min T (σ ω), 0 < s →
        ‖Xseq n s ω‖ ≤ (n : ℝ) ∧ ‖Xseq k s ω‖ ≤ (n : ℝ) := by
      filter_upwards [hcont_seq n, hcont_seq k, hX0_eq n, hX0_eq k]
        with ω hc₁ hc₂ h0₁ h0₂ s hs hspos
      have hs₁ : s ≤ τ n ω := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hs₂ : s ≤ σ₂ ω := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hx0_le : ‖X₀ ω‖ ≤ (n : ℝ) := by
        by_contra hgt
        push Not at hgt
        have hτ0 : τ n ω = 0 := le_antisymm
          (csInf_le (OrderBot.bddBelow _)
            (Or.inl ⟨zero_le, by rw [h0₁]; exact hgt.le⟩)) zero_le
        exact not_lt_of_ge (hτ0 ▸ hs₁) hspos
      exact ⟨norm_le_of_le_firstExitTime hc₁ (h0₁.symm ▸ hx0_le) hs₁,
        norm_le_of_le_firstExitTime hc₂ (h0₂.symm ▸ hx0_le) hs₂⟩
    have heq_σ := truncated_multi_sde_stopped_eq hW T C (Nat.cast_le.mpr hnk) u
      hX₀ hX₀_mem h₁ h₂ hσ_stop hball
    filter_upwards [heq_σ, hcont_seq n, hcont_seq k, hX0_eq n, hX0_eq k]
      with ω heq hc₁ hc₂ h0₁ h0₂
    have hσ_eq : τ n ω = σ₂ ω := by
      by_cases hx0 : ‖X₀ ω‖ ≤ (n : ℝ)
      · rcases lt_trichotomy (τ n ω) (σ₂ ω) with hlt | hsame | hgt
        · have hσ_is : σ ω = τ n ω := min_eq_left hlt.le
          have hτltT : τ n ω < T := lt_of_lt_of_le hlt (firstExitTime_le_T T _ _ ω)
          have hn1 : ‖Xseq n (τ n ω) ω‖ = (n : ℝ) :=
            norm_eq_of_firstExitTime_lt hc₁ (h0₁.symm ▸ hx0) hτltT
          have heq_at : Xseq n (τ n ω) ω = Xseq k (τ n ω) ω := by
            simpa [hσ_is, min_eq_right hτltT.le] using heq (τ n ω) hτltT.le
          have hle_σ₂ : σ₂ ω ≤ τ n ω :=
            csInf_le (OrderBot.bddBelow _) (Or.inl ⟨hτltT.le, heq_at ▸ hn1.ge⟩)
          exact absurd hle_σ₂ (not_le_of_gt hlt)
        · exact hsame
        · have hσ_is : σ ω = σ₂ ω := min_eq_right hgt.le
          have hτltT : σ₂ ω < T := lt_of_lt_of_le hgt (firstExitTime_le_T T _ _ ω)
          have hn2 : ‖Xseq k (σ₂ ω) ω‖ = (n : ℝ) :=
            norm_eq_of_firstExitTime_lt hc₂ (h0₂.symm ▸ hx0) hτltT
          have heq_at : Xseq n (σ₂ ω) ω = Xseq k (σ₂ ω) ω := by
            simpa [hσ_is, min_eq_right hτltT.le] using heq (σ₂ ω) hτltT.le
          have hle_σ₁ : τ n ω ≤ σ₂ ω :=
            csInf_le (OrderBot.bddBelow _) (Or.inl ⟨hτltT.le, heq_at.symm ▸ hn2.ge⟩)
          exact absurd hle_σ₁ (not_le_of_gt hgt)
      · push Not at hx0
        have h10 : τ n ω = 0 := le_antisymm
          (csInf_le (OrderBot.bddBelow _) (Or.inl ⟨zero_le, by rw [h0₁]; exact hx0.le⟩)) zero_le
        have h20 : σ₂ ω = 0 := le_antisymm
          (csInf_le (OrderBot.bddBelow _) (Or.inl ⟨zero_le, by rw [h0₂]; exact hx0.le⟩)) zero_le
        rw [h10, h20]
    have hσ₂_le_τk : σ₂ ω ≤ τ k ω := by
      refine csInf_le_csInf (OrderBot.bddBelow _) ⟨T, Or.inr rfl⟩ ?_
      rintro t (⟨htT, hge⟩ | rfl)
      · exact Or.inl ⟨htT, (Nat.cast_le.mpr hnk).trans hge⟩
      · exact Or.inr rfl
    refine ⟨hσ_eq.trans_le hσ₂_le_τk, fun t ht ↦ ?_⟩
    have htT : t ≤ T := ht.trans (firstExitTime_le_T T _ _ ω)
    have hσ_is : σ ω = τ n ω := by simp [σ, hσ_eq]
    simpa [hσ_is, min_eq_left ht] using heq t htT
  have hmono_ae : ∀ᵐ ω ∂μ, ∀ n : ℕ, τ n ω ≤ τ (n + 1) ω :=
    ae_all_iff.mpr fun n ↦ (hconsist (Nat.le_succ n)).mono fun _ h ↦ h.1
  have hconsist_all : ∀ᵐ ω ∂μ, ∀ n k : ℕ, n ≤ k →
      τ n ω ≤ τ k ω ∧ ∀ t ≤ τ n ω, Xseq n t ω = Xseq k t ω :=
    ae_all_iff.mpr fun n ↦ ae_all_iff.mpr fun k ↦ by
      by_cases hnk : n ≤ k
      · exact (hconsist hnk).mono fun _ h _ ↦ h
      · exact Eventually.of_forall fun _ h ↦ absurd h hnk
  -- Non-explosion bound: `μ.real {τ n < T} ≤ M / n² → 0`.
  let M : ℝ := (3 * (∫ ω, ‖X₀ ω‖ ^ 2 ∂μ) +
      6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) *
        (2 * ((T : ℝ) + ∫ z, ‖u.control z.1 z.2‖ ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)))) *
      Real.exp (6 * ((T : ℝ) + (m : ℝ)) * (2 * (C.growth : ℝ) ^ 2) * T)
  have hdecay : Tendsto (fun n : ℕ ↦ μ.real {ω | τ n ω < T}) atTop (𝓝 0) := by
    have hupper : Tendsto (fun n : ℕ ↦ M / (n : ℝ) ^ 2) atTop (𝓝 0) := by
      have hsq : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        refine squeeze_zero (fun _ ↦ by positivity) (fun n ↦ ?_)
          (show Tendsto (fun n : ℕ ↦ 2 / ((n : ℝ) + 1)) atTop (𝓝 0) by
            simpa [div_eq_mul_inv] using h1.const_mul (2 : ℝ))
        by_cases hn : n = 0
        · subst hn; norm_num
        · have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg ((n : ℝ) - 1)]
      simpa [div_eq_mul_inv] using hsq.const_mul M
    have hbd_ev : ∀ᶠ n : ℕ in atTop, μ.real {ω | τ n ω < T} ≤ M / (n : ℝ) ^ 2 :=
      eventually_atTop.mpr ⟨1, fun n hn ↦ by
        obtain ⟨b, H, hsol⟩ := hsolT n
        have hn_pos : (0 : ℝ≥0) < (n : ℝ≥0) :=
          Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
        simpa [M, τ] using
          truncated_multi_sde_nonexplosion hW T C hn_pos u hu_mem hX₀ hX₀_mem hsol
            (hcont_seq n) (hτ_stop n)⟩
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg) hbd_ev hupper
  -- Almost-sure finiteness of stabilization index: `μ (⋂ n, {τ n < T}) = 0`.
  have hno_expl : ∀ᵐ ω ∂μ, ∃ n : ℕ, τ n ω = T := by
    have hnull : μ (⋂ n : ℕ, {ω | τ n ω < T}) = 0 := by
      have hle_all (n : ℕ) : μ.real (⋂ k : ℕ, {ω | τ k ω < T}) ≤ μ.real {ω | τ n ω < T} :=
        measureReal_mono (Set.iInter_subset _ n)
      have hreal0 : μ.real (⋂ k : ℕ, {ω | τ k ω < T}) = 0 :=
        le_antisymm (ge_of_tendsto hdecay (Eventually.of_forall hle_all)) ENNReal.toReal_nonneg
      exact (ENNReal.toReal_eq_zero_iff _).mp hreal0 |>.resolve_right (measure_ne_top _ _)
    have hcompl : ∀ᵐ ω ∂μ, ω ∉ ⋂ n : ℕ, {ω | τ n ω < T} :=
      ae_iff.mpr (by
        have : {a | ¬a ∉ ⋂ n : ℕ, {ω | τ n ω < T}} = ⋂ n : ℕ, {ω | τ n ω < T} := by
          ext a; simp
        rw [this]; exact hnull)
    filter_upwards [hcompl] with ω hω
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_lt] at hω
    obtain ⟨n, hn⟩ := hω
    exact ⟨n, le_antisymm (firstExitTime_le_T T _ _ ω) hn⟩
  -- Paste the global solution at the least stabilization index `n*(ω)`.
  classical
  let X (t : ℝ≥0) (ω : Ω) : MultiState d :=
    if h : ∃ n : ℕ, τ n ω = T then Xseq (Nat.find h) t ω else 0
  have hcont_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, ContinuousOn (fun t : ℝ≥0 ↦ Xseq n t ω) (Set.Icc 0 T) :=
    ae_all_iff.mpr hcont_seq
  have hX0_all : ∀ᵐ ω ∂μ, ∀ n : ℕ, Xseq n 0 ω = X₀ ω := ae_all_iff.mpr hX0_eq
  refine ⟨X, τ, hτ_stop, ?_, hmono_ae, hdecay, hno_expl, fun n ↦ ?_⟩
  · filter_upwards [hcont_all, hno_expl] with ω hcont hex_ω
    have heq : (fun t : ℝ≥0 ↦ X t ω) = fun t ↦ Xseq (Nat.find hex_ω) t ω := by
      ext t; simp [X, dite_eq_left hex_ω]
    rw [heq]; exact hcont (Nat.find hex_ω)
  · obtain ⟨bₙ, Hₙ, hsolₙ⟩ := hsolT n
    refine ⟨Xseq n, bₙ, Hₙ, hsolₙ, ?_⟩
    filter_upwards [hconsist_all, hcont_all, hX0_all, hno_expl]
      with ω hc hcont h0 hex_ω t ht
    let n₀ := Nat.find hex_ω
    have hn₀ : τ n₀ ω = T := Nat.find_spec hex_ω
    have ht_le : t ≤ τ n ω := ht.trans (min_le_right _ _)
    have hX_eq_n : X t ω = Xseq n t ω := by
      simp only [X, dite_eq_left hex_ω]
      by_cases hle : n ≤ n₀
      · exact ((hc n n₀ hle).2 t ht_le).symm
      · have hgt : n₀ ≤ n := Nat.le_of_not_ge hle
        exact (hc n₀ n hgt).2 t (hn₀.symm ▸ (ht.trans (min_le_left _ _)))
    refine ⟨hX_eq_n, fun htpos ↦ ?_⟩
    rw [hX_eq_n]
    have hx0_le : ‖X₀ ω‖ ≤ (n : ℝ) := by
      by_contra hgt; push Not at hgt
      have hτ0 : τ n ω = 0 := le_antisymm
        (csInf_le (OrderBot.bddBelow _) (Or.inl ⟨zero_le, by rw [h0 n]; exact hgt.le⟩)) zero_le
      exact not_lt_of_ge (hτ0 ▸ ht_le) htpos
    exact norm_le_of_le_firstExitTime (hcont n) ((h0 n).symm ▸ hx0_le) ht_le

end StoppedLocalityAndGlobal

end OptimizationDynamics.OptimalControl.Stochastic
