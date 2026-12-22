/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from PaperLib/MeasureTheory/Integral/AumannLyapunov.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026c]).
The upstream project is distributed under Apache 2.0.
Changes: reuse of the local measurable-weight splitting theorem and shared intrinsic
atomlessness; selected finite simplex-partition induction; general finite nonempty
index types; Lean/mathlib v4.34.1 APIs, provenance, and statement pins.
-/

module

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Foundations.MeasureTheory.Measure.Atomless
import OptimizationDynamics.Foundations.MeasureTheory.Integral.LyapunovWeighted

/-!
# Measurable-weight Lyapunov partitions

Nonnegative measurable weights summing almost everywhere to one can be replaced by a
constructed measurable partition while preserving all cross vector integrals of a finite
family of integrable finite-dimensional maps. The partition covers the source everywhere,
including null regions where the weights need not form a simplex.
-/

@[expose] public section

noncomputable section

open Set Filter Topology TopologicalSpace Function
open scoped NNReal ENNReal

namespace MeasureTheory

private lemma integrable_pi_of_forall {Ω E ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure Ω} {g : Ω → ι → E}
    (hg : ∀ i, Integrable (fun ω ↦ g ω i) μ) :
    Integrable g μ := by
  classical
  have h_eq : g = fun ω ↦ ∑ i : ι, ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i (g ω i) := by
    ext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h_eq]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    (ContinuousLinearMap.single ℝ (fun _ : ι ↦ E) i).integrable_comp (hg i)

private lemma exists_partition_setIntegral_eq_succ :
    ∀ (k : ℕ) {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
      (_ : IsAtomless μ)
      [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      {f : Fin (k + 1) → Ω → E} (_ : ∀ j, Integrable (f j) μ)
      {w : Fin (k + 1) → Ω → ℝ} (_ : ∀ i, AEStronglyMeasurable (w i) μ)
      (_ : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) (_ : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1),
      ∃ A : Fin (k + 1) → Set Ω,
        (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
          ∀ i j, (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ
  | 0, Ω, E, _, μ, _, _, _, _, _, f, hf, w, _, _, hw_sum => by
      let : Subsingleton (Fin (0 + 1)) := inferInstanceAs (Subsingleton (Fin 1))
      have huniv : (⋃ _ : Fin (0 + 1), (univ : Set Ω)) = univ := iUnion_const univ
      refine ⟨fun _ ↦ univ, fun _ ↦ MeasurableSet.univ, Subsingleton.pairwise, huniv, ?_⟩
      intro i j
      fin_cases i
      rw [setIntegral_univ]
      refine integral_congr_ae ?_
      filter_upwards [hw_sum] with ω hsum
      have hw0 : w 0 ω = 1 := by simpa using hsum
      simp [hw0]
  | k + 1, Ω, E, _, μ, _, hμ, _, _, _, f, hf, w, hw_meas, hw_nn, hw_sum => by
      classical
      let wm : Fin (k + 2) → Ω → ℝ := fun i ↦ (hw_meas i).mk (w i)
      have hwm_meas : ∀ i, Measurable (wm i) := fun i ↦ (hw_meas i).stronglyMeasurable_mk.measurable
      have hwm_ae : ∀ i, w i =ᵐ[μ] wm i := fun i ↦ (hw_meas i).ae_eq_mk
      let r : Ω → ℝ := fun ω ↦ ∑ i : Fin (k + 1), wm i.succ ω
      have hr_meas : Measurable r :=
        Finset.measurable_sum Finset.univ fun i _ ↦ hwm_meas i.succ
      let good : Set Ω := {ω | 0 < r ω} ∩ ⋂ l : Fin (k + 1), {ω | 0 ≤ wm l.succ ω}
      have hgood_meas : MeasurableSet good :=
        (measurableSet_lt measurable_const hr_meas).inter
          (MeasurableSet.iInter fun l ↦ measurableSet_le measurable_const (hwm_meas l.succ))
      let v : Fin (k + 1) → Ω → ℝ := fun i ω ↦
        if ω ∈ good then wm i.succ ω / r ω else (if i = 0 then 1 else 0)
      have hv_meas : ∀ i, Measurable (v i) := fun i ↦
        Measurable.ite hgood_meas ((hwm_meas i.succ).div hr_meas) measurable_const
      have hv_Icc : ∀ i ω, v i ω ∈ Icc (0 : ℝ) 1 := by
        intro i ω
        dsimp only [v]
        split_ifs with hg hi0
        · rcases hg with ⟨hr_pos, hnn⟩
          have hl : ∀ l : Fin (k + 1), 0 ≤ wm l.succ ω := fun l ↦ mem_iInter.mp hnn l
          have hle_r : wm i.succ ω ≤ r ω :=
            Finset.single_le_sum (fun l _ ↦ hl l) (Finset.mem_univ i)
          exact ⟨div_nonneg (hl i) hr_pos.le, (div_le_one hr_pos).mpr hle_r⟩
        · exact ⟨zero_le_one, le_rfl⟩
        · exact ⟨le_rfl, zero_le_one⟩
      have hv_sum : ∀ ω, ∑ i : Fin (k + 1), v i ω = 1 := by
        intro ω
        dsimp only [v]
        by_cases hg : ω ∈ good
        · simp only [hg, ↓reduceIte, ← Finset.sum_div]
          exact div_self hg.1.ne'
        · simp [hg]
      have hv_rel : ∀ i : Fin (k + 1),
          (fun ω ↦ (1 - w 0 ω) * v i ω) =ᵐ[μ] w i.succ := by
        intro i
        filter_upwards [eventually_all.mpr hwm_ae, eventually_all.mpr hw_nn, hw_sum]
          with ω heq hnn hsum
        have hsum_m : wm 0 ω + r ω = 1 := by
          have hsplit := Fin.sum_univ_succ (fun idx : Fin (k + 2) ↦ wm idx ω)
          have hsum' : ∑ idx : Fin (k + 2), wm idx ω = 1 := by simpa [heq] using hsum
          dsimp only [r]
          linarith
        have hr_eq : 1 - w 0 ω = r ω := by rw [heq 0]; linarith
        have hnn_m : ∀ l : Fin (k + 1), 0 ≤ wm l.succ ω := fun l ↦ heq l.succ ▸ hnn l.succ
        rw [hr_eq, heq i.succ]
        rcases eq_or_lt_of_le (Finset.sum_nonneg fun l _ ↦ hnn_m l : 0 ≤ r ω) with hr0 | hr_pos
        · have hr0' : r ω = 0 := hr0.symm
          have hwi0 : wm i.succ ω = 0 :=
            le_antisymm ((Finset.single_le_sum (fun l _ ↦ hnn_m l) (Finset.mem_univ i)).trans
              hr0'.le) (hnn_m i)
          rw [hr0', zero_mul, hwi0]
        · have hg : ω ∈ good := ⟨hr_pos, mem_iInter.mpr hnn_m⟩
          dsimp only [v]
          simp only [hg, ↓reduceIte]
          exact mul_div_cancel₀ _ hr_pos.ne'
      have hvf_int : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
          Integrable (fun ω ↦ v i ω • f j ω) μ := by
        intro i j
        refine (hf j).norm.mono' ((hv_meas i).aestronglyMeasurable.smul (hf j).aestronglyMeasurable)
          (.of_forall fun ω ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hv_Icc i ω).1]
        exact mul_le_of_le_one_left (norm_nonneg _) (hv_Icc i ω).2
      let G : Ω → (Fin (k + 2) → E) × (Fin (k + 1) → Fin (k + 2) → E) :=
        fun ω ↦ (fun j ↦ f j ω, fun i j ↦ v i ω • f j ω)
      have hG_int : Integrable G μ :=
        (integrable_pi_of_forall hf).prodMk
          (integrable_pi_of_forall fun i ↦ integrable_pi_of_forall fun j ↦ hvf_int i j)
      have hw0_Icc : ∀ᵐ ω ∂μ, w 0 ω ∈ Icc (0 : ℝ) 1 := by
        filter_upwards [eventually_all.mpr hw_nn, hw_sum] with ω hnn hsum
        exact ⟨hnn 0, hsum ▸ Finset.single_le_sum (fun l _ ↦ hnn l) (Finset.mem_univ 0)⟩
      obtain ⟨A₀, hA₀_meas, hA₀_eq⟩ :=
        exists_measurableSet_setIntegral_eq hμ hG_int (hw_meas 0) hw0_Icc
      have hG_smul_int : Integrable (fun ω ↦ w 0 ω • G ω) μ := by
        refine hG_int.norm.mono' ((hw_meas 0).smul hG_int.aestronglyMeasurable)
          (hw0_Icc.mono fun ω hω ↦ ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
        exact mul_le_of_le_one_left (norm_nonneg _) hω.2
      have hA₀_f : ∀ j : Fin (k + 2), (∫ ω in A₀, f j ω ∂μ) = ∫ ω, w 0 ω • f j ω ∂μ := by
        intro j
        let π₁ : ((Fin (k + 2) → E) × (Fin (k + 1) → Fin (k + 2) → E)) →L[ℝ] E :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) ↦ E) j).comp
            (ContinuousLinearMap.fst ℝ _ _)
        have h := congrArg π₁ hA₀_eq
        rwa [← ContinuousLinearMap.integral_comp_comm π₁ hG_int.integrableOn,
          ← ContinuousLinearMap.integral_comp_comm π₁ hG_smul_int] at h
      have hA₀_vf : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
          (∫ ω in A₀, v i ω • f j ω ∂μ) = ∫ ω, w 0 ω • (v i ω • f j ω) ∂μ := by
        intro i j
        let π₂ : ((Fin (k + 2) → E) × (Fin (k + 1) → Fin (k + 2) → E)) →L[ℝ] E :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) ↦ E) j).comp
            ((ContinuousLinearMap.proj (R := ℝ)
              (φ := fun _ : Fin (k + 1) ↦ Fin (k + 2) → E) i).comp
              (ContinuousLinearMap.snd ℝ _ _))
        have h := congrArg π₂ hA₀_eq
        rwa [← ContinuousLinearMap.integral_comp_comm π₂ hG_int.integrableOn,
          ← ContinuousLinearMap.integral_comp_comm π₂ hG_smul_int] at h
      have hA₀c_vf : ∀ (i : Fin (k + 1)) (j : Fin (k + 2)),
          (∫ ω in A₀ᶜ, v i ω • f j ω ∂μ) = ∫ ω, w i.succ ω • f j ω ∂μ := by
        intro i j
        have hsplit := integral_add_compl hA₀_meas (hvf_int i j)
        have hw0_vf_int : Integrable (fun ω ↦ w 0 ω • (v i ω • f j ω)) μ := by
          refine (hvf_int i j).norm.mono'
            ((hw_meas 0).smul (hvf_int i j).aestronglyMeasurable) (hw0_Icc.mono fun ω hω ↦ ?_)
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hω.1]
          exact mul_le_of_le_one_left (norm_nonneg _) hω.2
        have hrem : (∫ ω in A₀ᶜ, v i ω • f j ω ∂μ) =
            ∫ ω, (v i ω • f j ω - w 0 ω • (v i ω • f j ω)) ∂μ := by
          rw [integral_sub (hvf_int i j) hw0_vf_int, ← hA₀_vf i j, ← hsplit, add_sub_cancel_left]
        rw [hrem]
        refine integral_congr_ae ?_
        filter_upwards [hv_rel i] with ω hrel
        calc v i ω • f j ω - w 0 ω • (v i ω • f j ω)
            = ((1 - w 0 ω) * v i ω) • f j ω := by module
          _ = w i.succ ω • f j ω := by rw [hrel]
      let μ' : Measure Ω := μ.restrict A₀ᶜ
      have hμ' : IsAtomless μ' := hμ.restrict hA₀_meas.compl
      let F_all : Fin (k + 1) → Ω → (Fin (k + 2) → E) := fun _ ω j ↦ f j ω
      have hF_all_int : ∀ i : Fin (k + 1), Integrable (F_all i) μ' :=
        fun _ ↦ integrable_pi_of_forall fun j ↦ (hf j).integrableOn
      obtain ⟨B, hB_meas, hB_disj, hB_univ, hB_eq⟩ :=
        exists_partition_setIntegral_eq_succ k hμ' hF_all_int
          (fun i ↦ (hv_meas i).aestronglyMeasurable)
          (fun i ↦ .of_forall fun ω ↦ (hv_Icc i ω).1)
          (.of_forall hv_sum)
      let A : Fin (k + 2) → Set Ω := Fin.cons A₀ (fun i ↦ A₀ᶜ ∩ B i)
      refine ⟨A, Fin.cases hA₀_meas (fun i ↦ hA₀_meas.compl.inter (hB_meas i)), ?_, ?_, ?_⟩
      · intro idx₁ idx₂
        refine Fin.cases ?_ ?_ idx₁ <;> refine Fin.cases ?_ ?_ idx₂
        · intro hne; exact absurd rfl hne
        · intro i₂ _
          change Disjoint A₀ (A₀ᶜ ∩ B i₂)
          exact disjoint_compl_right.mono_right inter_subset_left
        · intro i₁ _
          change Disjoint (A₀ᶜ ∩ B i₁) A₀
          exact disjoint_compl_left.mono_left inter_subset_left
        · intro i₂ i₁ hne
          change Disjoint (A₀ᶜ ∩ B i₁) (A₀ᶜ ∩ B i₂)
          exact (hB_disj fun h ↦ hne (congrArg Fin.succ h)).mono
            inter_subset_right inter_subset_right
      · ext ω
        simp only [mem_iUnion, mem_univ, iff_true]
        by_cases hω : ω ∈ A₀
        · exact ⟨0, hω⟩
        · obtain ⟨i, hi⟩ := mem_iUnion.mp (hB_univ.symm ▸ mem_univ ω)
          exact ⟨i.succ, hω, hi⟩
      · intro idx j
        refine Fin.cases ?_ ?_ idx
        · exact hA₀_f j
        · intro i
          change (∫ ω in A₀ᶜ ∩ B i, f j ω ∂μ) = ∫ ω, w i.succ ω • f j ω ∂μ
          let πj : (Fin (k + 2) → E) →L[ℝ] E :=
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + 2) ↦ E) j
          have h_proj := congrArg πj (hB_eq i i)
          have hvF_int : Integrable (fun ω ↦ v i ω • F_all i ω) μ' :=
            integrable_pi_of_forall fun l ↦ (hvf_int i l).integrableOn
          rw [← ContinuousLinearMap.integral_comp_comm πj (hF_all_int i).integrableOn,
            ← ContinuousLinearMap.integral_comp_comm πj hvF_int] at h_proj
          have h_rest : μ'.restrict (B i) = μ.restrict (A₀ᶜ ∩ B i) := by
            rw [Measure.restrict_restrict (hB_meas i), inter_comm]
          calc (∫ ω in A₀ᶜ ∩ B i, f j ω ∂μ)
              = ∫ ω in B i, f j ω ∂μ' := by rw [h_rest]
            _ = ∫ ω, v i ω • f j ω ∂μ' := h_proj
            _ = ∫ ω in A₀ᶜ, v i ω • f j ω ∂μ := rfl
            _ = ∫ ω, w i.succ ω • f j ω ∂μ := hA₀c_vf i j


variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **Lyapunov simplex partition.** A measurable partition replaces nonnegative weights
summing almost everywhere to one and preserves every cross vector integral.
This differs from [paperlib2026c] by reusing local splitting and intrinsic atomlessness. -/
@[main_result, cite paperlib2026c (relation := adapted)]
theorem exists_partition_setIntegral_eq (hμ : IsAtomless μ) {m : ℕ} [NeZero m]
    {f : Fin m → Ω → E} (hf : ∀ j, Integrable (f j) μ)
    {w : Fin m → Ω → ℝ} (hw : ∀ i, AEStronglyMeasurable (w i) μ)
    (hw_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) (hw_sum : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1) :
    ∃ A : Fin m → Set Ω,
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
      (∀ i j, (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ) ∧
      (∫ ω, (∑ i, (A i).indicator (f i) ω) ∂μ) = ∑ i, ∫ ω, w i ω • f i ω ∂μ := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  obtain ⟨A, hA, hdisj, huniv, heq⟩ :=
    exists_partition_setIntegral_eq_succ k hμ hf hw hw_nn hw_sum
  refine ⟨A, hA, hdisj, huniv, heq, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hf i).indicator (hA i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hA i), heq i i]

/-- **Finite-index Lyapunov partition.** The measurable-weight simplex partition theorem
holds for any finite nonempty index type and preserves all cross integrals and the glued sum. -/
@[main_result, folklore]
theorem exists_partition_setIntegral_eq_fintype {ι : Type*} [Fintype ι] [Nonempty ι]
    (hμ : IsAtomless μ) {f : ι → Ω → E} (hf : ∀ j, Integrable (f j) μ)
    {w : ι → Ω → ℝ} (hw : ∀ i, AEStronglyMeasurable (w i) μ)
    (hw_nn : ∀ i, ∀ᵐ ω ∂μ, 0 ≤ w i ω) (hw_sum : ∀ᵐ ω ∂μ, ∑ i, w i ω = 1) :
    ∃ A : ι → Set Ω,
      (∀ i, MeasurableSet (A i)) ∧ Pairwise (Disjoint on A) ∧ (⋃ i, A i) = univ ∧
      (∀ i j, (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ) ∧
      (∫ ω, (∑ i, (A i).indicator (f i) ω) ∂μ) = ∑ i, ∫ ω, w i ω • f i ω ∂μ := by
  classical
  let e := Fintype.equivFin ι
  let : NeZero (Fintype.card ι) := ⟨Fintype.card_ne_zero⟩
  have hsum (ω) : ∑ i : Fin (Fintype.card ι), w (e.symm i) ω = ∑ i : ι, w i ω :=
    Fintype.sum_equiv e.symm _ _ (fun _ ↦ rfl)
  obtain ⟨B, hB, hdisj, huniv, heq, _⟩ := exists_partition_setIntegral_eq hμ
    (fun i ↦ hf (e.symm i)) (fun i ↦ hw (e.symm i)) (fun i ↦ hw_nn (e.symm i))
    (hw_sum.mono fun ω hω ↦ (hsum ω).trans hω)
  let A : ι → Set Ω := fun i ↦ B (e i)
  have hA : ∀ i, MeasurableSet (A i) := fun i ↦ hB (e i)
  have hAdisj : Pairwise (Disjoint on A) := fun _ _ hne ↦
    hdisj (fun heq ↦ hne (e.injective heq))
  have hAuniv : (⋃ i, A i) = univ := by
    ext ω
    simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨j, hj⟩ := mem_iUnion.mp (huniv.symm ▸ mem_univ ω)
    exact ⟨e.symm j, by simpa only [A, e.apply_symm_apply] using hj⟩
  have hAeq (i j) : (∫ ω in A i, f j ω ∂μ) = ∫ ω, w i ω • f j ω ∂μ := by
    simpa only [A, e.symm_apply_apply] using heq (e i) (e j)
  refine ⟨A, hA, hAdisj, hAuniv, hAeq, ?_⟩
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hf i).indicator (hA i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_indicator (hA i), hAeq i i]

end MeasureTheory
