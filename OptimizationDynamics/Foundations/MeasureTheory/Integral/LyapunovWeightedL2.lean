/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from PaperLib/MeasureTheory/Integral/AumannLyapunov.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026c]).
The upstream project is distributed under Apache 2.0.
Changes: selected finite-dimensional perturbation arguments; weak compactness of
scalar L2 constraints and Holder pairing replace the newer L1-dual representation;
shared intrinsic atomlessness and weak-space calculus; Lean/mathlib v4.34.1 APIs.
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannCompact
import OptimizationDynamics.Foundations.Analysis.Normed.Module.WeakSpace
import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless

/-!
# Measurable-weight Lyapunov splitting through scalar L2 compactness

An extreme point of a weakly compact set of scalar weights preserving a finite-dimensional
vector integral is almost everywhere binary. Its level set attains that vector integral.
The proof reuses existing scalar L2 constraint compactness, reflexivity, and Holder pairing.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace Metric Function
open scoped ENNReal NNReal

namespace MeasureTheory

private lemma exists_disjoint_subsets_pos {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (hμ : IsAtomless μ) {D : Set Ω} (hD : MeasurableSet D) (hpos : 0 < μ D) (hfin : μ D < ∞) :
    ∀ n : ℕ, ∃ B : Fin n → Set Ω,
      (∀ j, MeasurableSet (B j)) ∧ (∀ j, B j ⊆ D) ∧
        Pairwise (Disjoint on B) ∧ ∀ j, 0 < μ (B j)
  | 0 => ⟨fun j ↦ j.elim0, fun j ↦ j.elim0, fun j ↦ j.elim0, Subsingleton.pairwise,
      fun j ↦ j.elim0⟩
  | 1 => ⟨fun _ ↦ D, fun _ ↦ hD, fun _ ↦ Subset.rfl, Subsingleton.pairwise, fun _ ↦ hpos⟩
  | m + 2 => by
      obtain ⟨B₀, hB₀_meas, hB₀_sub, hB₀_pos, hB₀_lt⟩ := hμ.exists_lt_lt hD hpos
      have hrem_pos : 0 < μ (D \ B₀) := by
        rw [measure_sdiff hB₀_sub hB₀_meas.nullMeasurableSet (hB₀_lt.trans hfin).ne]
        exact tsub_pos_of_lt hB₀_lt
      have hrem_fin : μ (D \ B₀) < ∞ := (measure_mono sdiff_subset).trans_lt hfin
      obtain ⟨B', hB'_meas, hB'_sub, hB'_disj, hB'_pos⟩ :=
        exists_disjoint_subsets_pos hμ (hD.diff hB₀_meas) hrem_pos hrem_fin (m + 1)
      refine ⟨Fin.cons B₀ B', Fin.cases hB₀_meas hB'_meas,
        Fin.cases hB₀_sub (fun j ↦ (hB'_sub j).trans sdiff_subset), ?_,
        Fin.cases hB₀_pos hB'_pos⟩
      intro i j
      refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
      · intro hij; exact absurd rfl hij
      · intro j' _
        change Disjoint B₀ (B' j')
        exact disjoint_sdiff_self_right.mono_right (hB'_sub j')
      · intro i' _
        change Disjoint (B' i') B₀
        exact (disjoint_sdiff_self_right.mono_right (hB'_sub i')).symm
      · intro j' i' hij
        change Disjoint (B' i') (B' j')
        exact hB'_disj fun h ↦ hij (congrArg Fin.succ h)

private lemma exists_nontrivial_ker_fin_succ {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] (v : Fin (Module.finrank ℝ E + 1) → E)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ c : Fin (Module.finrank ℝ E + 1) → ℝ,
      (∃ j, c j ≠ 0) ∧ (∀ j, |c j| ≤ ε) ∧ ∑ j, c j • v j = 0 := by
  let N := Module.finrank ℝ E + 1
  let T : (Fin N → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c ↦ ∑ j, c j • v j
      map_add' := fun c₁ c₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c ↦ by simp [mul_smul, Finset.smul_sum] }
  have hnot_inj : ¬ Function.Injective T := by
    intro hinj
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp [N] at hle
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff] at hnot_inj
  push Not at hnot_inj
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ := hnot_inj
  have hj₀ : ∃ j, c₀ j ≠ 0 := by
    by_contra! hall
    exact hc₀_ne (funext hall)
  let M : ℝ := ∑ j : Fin N, |c₀ j|
  have hM_pos : 0 < M := by
    obtain ⟨j₀, hj₀⟩ := hj₀
    exact lt_of_lt_of_le (abs_pos.mpr hj₀)
      (Finset.single_le_sum (fun j _ ↦ abs_nonneg (c₀ j)) (Finset.mem_univ j₀))
  let s : ℝ := ε / M
  have hs_pos : 0 < s := div_pos hε hM_pos
  refine ⟨s • c₀, ?_, ?_, ?_⟩
  · obtain ⟨j₀, hj₀⟩ := hj₀
    exact ⟨j₀, mul_ne_zero hs_pos.ne' hj₀⟩
  · intro j
    have hj_le : |c₀ j| ≤ M :=
      Finset.single_le_sum (fun k _ ↦ abs_nonneg (c₀ k)) (Finset.mem_univ j)
    calc |s * c₀ j| = (ε / M) * |c₀ j| := by rw [abs_mul, abs_of_pos hs_pos]
      _ ≤ (ε / M) * M := by gcongr
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'
  · have hTc₀ : T c₀ = 0 := hc₀_ker
    have hTs : T (s • c₀) = 0 := by rw [map_smul, hTc₀, smul_zero]
    exact hTs


section IntegralMap

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] {μ : Measure Ω}

private def integralSmulL2CLM (f : Lp E 2 μ) : Lp ℝ 2 μ →L[ℝ] E :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E).flip.lpPairing μ 2 2 f

private theorem integralSmulL2CLM_apply (f : Lp E 2 μ) (u : Lp ℝ 2 μ) :
    integralSmulL2CLM f u = ∫ ω, u ω • f ω ∂μ := by
  rw [integralSmulL2CLM, ContinuousLinearMap.lpPairing_eq_integral]
  rfl

private theorem integralSmulL2CLM_toLp {f : Ω → E} (hf : MemLp f 2 μ) (u : Lp ℝ 2 μ) :
    integralSmulL2CLM (hf.toLp f) u = ∫ ω, u ω • f ω ∂μ := by
  rw [integralSmulL2CLM_apply]
  exact integral_congr_ae (hf.coeFn_toLp.mono fun ω hω ↦ congrArg (u ω • ·) hω)

end IntegralMap

section WeightedSplitting

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Measurable-weight Lyapunov splitting for `L²` integrands.** Every measurable weight
between zero and one has the same vector integral as the indicator of a constructed
measurable set. This differs from [paperlib2026c] by using scalar `L²` weak compactness and
Holder pairing in place of the newer `L¹` dual-representation interface. -/
@[main_result, cite paperlib2026c (relation := adapted)]
theorem exists_measurableSet_setIntegral_eq_of_memLp_two (hμ : IsAtomless μ)
    {f : Ω → E} (hf : MemLp f 2 μ) {w : Ω → ℝ} (hw : AEStronglyMeasurable w μ)
    (hw01 : ∀ᵐ ω ∂μ, w ω ∈ Icc (0 : ℝ) 1) :
    ∃ A : Set Ω, MeasurableSet A ∧ (∫ ω in A, f ω ∂μ) = ∫ ω, w ω • f ω ∂μ := by
  let X := Lp ℝ 2 μ
  let T : X →L[ℝ] E := integralSmulL2CLM (hf.toLp f)
  let v : E := ∫ ω, w ω • f ω ∂μ
  let S : Set X := {u | ∀ᵐ ω ∂μ, u ω ∈ Icc (0 : ℝ) 1}
  let K : Set X := S ∩ T ⁻¹' {v}
  have hfi : Integrable f μ := hf.integrable (by norm_num)
  have hSclosed : IsClosed S :=
    OptimizationDynamics.Correspondence.isClosed_setOf_ae_mem_L2
      (Eventually.of_forall fun _ ↦ isClosed_Icc)
  have hSconvex : Convex ℝ S :=
    OptimizationDynamics.Correspondence.convex_setOf_ae_mem_L2
      (Eventually.of_forall fun _ ↦ convex_Icc _ _)
  have hSbounded : Bornology.IsBounded S :=
    OptimizationDynamics.Correspondence.isBounded_setOf_ae_mem_L2 (memLp_const (1 : ℝ))
      (Eventually.of_forall fun _ x hx ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg hx.1]
        exact hx.2)
  have hKclosed : IsClosed K := hSclosed.inter (isClosed_singleton.preimage T.continuous)
  have hKconvex : Convex ℝ K :=
    hSconvex.inter ((convex_singleton v).linear_preimage T.toLinearMap)
  have hwtop : MemLp w ∞ μ := memLp_top_of_bound hw 1 (hw01.mono fun ω hω ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg hω.1]
    exact hω.2)
  have hwp : MemLp w 2 μ := hwtop.mono_exponent le_top
  have hKne : K.Nonempty := by
    refine ⟨hwp.toLp w, ?_, ?_⟩
    · filter_upwards [hwp.coeFn_toLp, hw01] with ω heq hmem
      rwa [heq]
    · change integralSmulL2CLM (hf.toLp f) (hwp.toLp w) = v
      rw [integralSmulL2CLM_toLp]
      exact integral_congr_ae (hwp.coeFn_toLp.mono fun ω hω ↦ congrArg (· • f ω) hω)
  have hKcompact : IsCompact (toWeakSpace ℝ X '' K) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image
      (hSbounded.subset inter_subset_left) hKclosed hKconvex
  let : LocallyConvexSpace ℝ (WeakSpace ℝ X) := WeakBilin.locallyConvexSpace
  obtain ⟨z, hz⟩ := hKcompact.extremePoints_nonempty (hKne.image (toWeakSpace ℝ X))
  obtain ⟨u, huK, rfl⟩ := extremePoints_subset hz
  have hu01 : ∀ᵐ ω ∂μ, u ω ∈ Icc (0 : ℝ) 1 := huK.1
  have huT : T u = v := huK.2
  have hu_meas : Measurable (u : Ω → ℝ) := (Lp.stronglyMeasurable u).measurable
  have hu_binary : ∀ᵐ ω ∂μ, u ω = 0 ∨ u ω = 1 := by
    have hmid_null : μ {ω | 0 < u ω ∧ u ω < 1} = 0 := by
      by_contra hmid
      have hcov : {ω | 0 < u ω ∧ u ω < 1} ⊆
          ⋃ n : ℕ, {ω | 1 / ((n : ℝ) + 3) ≤ u ω ∧ u ω ≤ 1 - 1 / ((n : ℝ) + 3)} := by
        intro ω ⟨h0, h1⟩
        let δ := min (u ω) (1 - u ω)
        have hδ : 0 < δ := lt_min h0 (sub_pos.mpr h1)
        obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
        have hinv : 1 / ((n : ℝ) + 3) < δ := by
          have hn' : 1 / δ < (n : ℝ) + 3 := by linarith
          exact (div_lt_iff₀ (by positivity)).mpr
            ((div_lt_iff₀ hδ).mp hn' |>.trans_eq (mul_comm _ _))
        exact mem_iUnion.mpr ⟨n, hinv.le.trans (min_le_left _ _),
          by linarith [hinv.le.trans (min_le_right _ _)]⟩
      obtain ⟨n, hn_pos⟩ := exists_measure_pos_of_not_measure_iUnion_null
        (fun hnull ↦ hmid (measure_mono_null hcov hnull))
      let ε : ℝ := 1 / ((n : ℝ) + 3)
      have hε : 0 < ε := by positivity
      let D : Set Ω := {ω | ε ≤ u ω ∧ u ω ≤ 1 - ε}
      have hD : MeasurableSet D :=
        (measurableSet_le measurable_const hu_meas).inter
          (measurableSet_le hu_meas measurable_const)
      obtain ⟨B, hBmeas, hBsub, hBdisj, hBpos⟩ :=
        exists_disjoint_subsets_pos hμ hD hn_pos (measure_lt_top μ D)
          (Module.finrank ℝ E + 1)
      obtain ⟨c, ⟨j₀, hj₀⟩, hc_bound, hc_sum⟩ :=
        exists_nontrivial_ker_fin_succ (fun j ↦ ∫ ω in B j, f ω ∂μ) hε
      let h : Ω → ℝ := fun ω ↦ ∑ j, (B j).indicator (fun _ ↦ c j) ω
      have hh_meas : Measurable h :=
        Finset.measurable_sum Finset.univ fun j _ ↦ measurable_const.indicator (hBmeas j)
      have hh_on (j) {ω} (hω : ω ∈ B j) : h ω = c j := by
        dsimp only [h]
        rw [Finset.sum_eq_single j]
        · exact indicator_of_mem hω _
        · intro k _ hkj
          exact indicator_of_notMem (disjoint_left.mp (hBdisj hkj.symm) hω) _
        · intro hn; exact absurd (Finset.mem_univ j) hn
      have hh_bound : ∀ ω, |h ω| ≤ ε ∧ (ω ∉ D → h ω = 0) := by
        intro ω
        by_cases hex : ∃ j, ω ∈ B j
        · obtain ⟨j, hj⟩ := hex
          exact ⟨hh_on j hj ▸ hc_bound j, fun hn ↦ absurd (hBsub j hj) hn⟩
        · push Not at hex
          have heq : h ω = 0 := by
            dsimp only [h]
            exact Finset.sum_eq_zero fun j _ ↦ indicator_of_notMem (hex j) _
          exact ⟨by simp [heq, hε.le], fun _ ↦ heq⟩
      have hhp : MemLp h 2 μ := (memLp_top_of_bound hh_meas.aestronglyMeasurable ε
        (Eventually.of_forall fun ω ↦ by rw [Real.norm_eq_abs]; exact (hh_bound ω).1)).mono_exponent
          le_top
      let hLp : X := hhp.toLp h
      have hh_ne : hLp ≠ 0 := by
        intro hzero
        have hae : h =ᵐ[μ] 0 :=
          hhp.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp hzero)
        have hn : ∀ᵐ ω ∂μ, ω ∉ B j₀ := hae.mono fun ω heq hω ↦
          hj₀ ((hh_on j₀ hω).symm.trans heq)
        exact (hBpos j₀).ne' (measure_eq_zero_iff_ae_notMem.mpr hn)
      have hhT : T hLp = 0 := by
        change integralSmulL2CLM (hf.toLp f) hLp = 0
        rw [integralSmulL2CLM_toLp]
        have heq : (fun ω ↦ hLp ω • f ω) =ᵐ[μ]
            (fun ω ↦ ∑ j, (B j).indicator (fun ω' ↦ c j • f ω') ω) := by
          filter_upwards [hhp.coeFn_toLp] with ω hcoe
          rw [hcoe]
          dsimp only [h]
          rw [Finset.sum_smul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          by_cases hω : ω ∈ B j <;> simp [hω]
        rw [integral_congr_ae heq]
        change (∫ ω, ∑ j, (B j).indicator (c j • f) ω ∂μ) = 0
        rw [integral_finsetSum Finset.univ fun j _ ↦ (hfi.smul (c j)).indicator (hBmeas j)]
        convert! hc_sum using 1
        apply Finset.sum_congr rfl
        intro j _
        rw [integral_indicator (hBmeas j)]
        change (∫ ω in B j, c j • f ω ∂μ) = c j • ∫ ω in B j, f ω ∂μ
        rw [integral_smul]
      have hplus01 : ∀ᵐ ω ∂μ, (u + hLp : X) ω ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [Lp.coeFn_add u hLp, hhp.coeFn_toLp, hu01] with ω hadd hcoe h01
        rw [hadd, Pi.add_apply, hcoe]
        by_cases hω : ω ∈ D
        · have habs := abs_le.mp (hh_bound ω).1
          exact ⟨by linarith [hω.1, habs.1], by linarith [hω.2, habs.2]⟩
        · rw [(hh_bound ω).2 hω, add_zero]
          exact h01
      have hminus01 : ∀ᵐ ω ∂μ, (u - hLp : X) ω ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [Lp.coeFn_sub u hLp, hhp.coeFn_toLp, hu01] with ω hsub hcoe h01
        rw [hsub, Pi.sub_apply, hcoe]
        by_cases hω : ω ∈ D
        · have habs := abs_le.mp (hh_bound ω).1
          exact ⟨by linarith [hω.1, habs.2], by linarith [hω.2, habs.1]⟩
        · rw [(hh_bound ω).2 hω, sub_zero]
          exact h01
      have hplus : u + hLp ∈ K := ⟨hplus01, by change T (u + hLp) = v; simp [huT, hhT]⟩
      have hminus : u - hLp ∈ K := ⟨hminus01, by change T (u - hLp) = v; simp [huT, hhT]⟩
      have hseg : toWeakSpace ℝ X u ∈ openSegment ℝ
          (toWeakSpace ℝ X (u + hLp)) (toWeakSpace ℝ X (u - hLp)) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
          simp only [map_add, map_sub]
          module⟩
      have hext := hz.2 ⟨u + hLp, hplus, rfl⟩ ⟨u - hLp, hminus, rfl⟩ hseg
      exact hh_ne (add_eq_left.mp ((toWeakSpace ℝ X).injective hext))
    filter_upwards [hu01, measure_eq_zero_iff_ae_notMem.mp hmid_null] with ω h01 hnot
    rcases eq_or_lt_of_le h01.1 with h0 | h0
    · exact Or.inl h0.symm
    · rcases eq_or_lt_of_le h01.2 with h1 | h1
      · exact Or.inr h1
      · exact absurd ⟨h0, h1⟩ hnot
  let A : Set Ω := {ω | (1 / 2 : ℝ) ≤ u ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hu_meas
  refine ⟨A, hA, ?_⟩
  have hind : A.indicator f =ᵐ[μ] fun ω ↦ u ω • f ω := by
    filter_upwards [hu_binary] with ω hbin
    rcases hbin with h0 | h1
    · have hn : ω ∉ A := by simp [A, h0]
      simp [hn, h0]
    · have hp : ω ∈ A := by simp [A, h1]; norm_num
      simp [hp, h1]
  rw [← integral_indicator hA, integral_congr_ae hind]
  exact (integralSmulL2CLM_toLp hf u).symm.trans huT

end WeightedSplitting

end MeasureTheory
