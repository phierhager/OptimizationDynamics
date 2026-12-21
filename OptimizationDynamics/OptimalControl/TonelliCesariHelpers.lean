/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Helper Lemmas for Unbounded Tonelli–Cesari Existence (`13.12`)

Self-contained measure-theoretic and convex-separation helpers supporting
`OptimizationDynamics.OptimalControl.TonelliCesariUnbounded`:
- `ae_nonneg_of_weak_nonneg`: weak-`L¹` limits of a.e. nonnegative functions stay nonnegative a.e.
- `ae_tendsto_one_of_weak_monotone_bounds`: a.e. convergence `aK K → 1` for weak limits of
  monotone truncation indicators with vanishing complement measure.
- `epigraph_shift_convex` and `epigraph_isClosed_of_superlinear`: convexity and closedness of the
  shifted velocity–cost epigraph `Q'(t, z)`.
- `ae_mem_epigraph_of_halfspaces`: strict Hahn–Banach separation over a countable dense family of
  rational supporting half-spaces with superlinear coercivity tail control.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped RealInnerProductSpace ENNReal

namespace OptimizationDynamics.OptimalControl

/-- Weak-`L¹` limit of nonnegative functions is nonnegative almost everywhere. -/
lemma ae_nonneg_of_weak_nonneg {μ : Measure ℝ}
    {g : ℕ → ℝ → ℝ} {g_lim : ℝ → ℝ}
    (_hg_int : ∀ j, Integrable (g j) μ)
    (hg_nn : ∀ j, ∀ᵐ t ∂μ, 0 ≤ g j t)
    (hlim_int : Integrable g_lim μ)
    (hweak : ∀ (h : ℝ → ℝ), AEStronglyMeasurable h μ →
      (∃ C : ℝ, ∀ᵐ t ∂μ, ‖h t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t, h t * g j t ∂μ) atTop (𝓝 (∫ t, h t * g_lim t ∂μ))) :
    ∀ᵐ t ∂μ, 0 ≤ g_lim t := by
  by_contra hnot
  let A : Set ℝ := {t : ℝ | g_lim t < 0}
  have hA_nm : NullMeasurableSet A μ :=
    hlim_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Iio
  have hA_pos : μ A ≠ 0 := fun h0 ↦ hnot (by rw [ae_iff]; simpa [A, not_le] using h0)
  have ht := hweak (A.indicator fun _ ↦ (1 : ℝ)) (aestronglyMeasurable_const.indicator₀ hA_nm)
    ⟨1, Eventually.of_forall fun t ↦ by by_cases h : t ∈ A <;> simp [h]⟩
  have h_nn : 0 ≤ ∫ t in A, g_lim t ∂μ := by
    have h1 := ge_of_tendsto ht (Eventually.of_forall fun j ↦
      integral_nonneg_of_ae ((hg_nn j).mono fun t hgt ↦
        mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) t) hgt))
    have h_eq : (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t * g_lim t) = A.indicator g_lim := by
      ext t; by_cases h : t ∈ A <;> simp [h]
    rw [h_eq, integral_indicator₀ hA_nm] at h1; exact h1
  have h_st : 0 < ∫ t in A, (-g_lim t) ∂μ := by
    rw [integral_pos_iff_support_of_nonneg_ae]
    · have hsupp : Function.support (fun t ↦ -g_lim t) ∩ A = A := by
        ext t; simp only [mem_inter_iff, Function.mem_support, ne_eq, neg_eq_zero]
        exact ⟨fun h ↦ h.2, fun ht ↦ ⟨ne_of_lt ht, ht⟩⟩
      have hsnm : NullMeasurableSet (Function.support (fun t ↦ -g_lim t)) μ :=
        hlim_int.aestronglyMeasurable.neg.aemeasurable.nullMeasurable
          (isOpen_ne_fun continuous_id continuous_const).measurableSet
      rw [Measure.restrict_apply₀
        (hsnm.mono_ac Measure.restrict_le_self.absolutelyContinuous), hsupp]
      exact pos_iff_ne_zero.mpr hA_pos
    · filter_upwards [ae_restrict_mem₀ hA_nm] with t ht; exact (neg_pos.mpr ht).le
    · exact hlim_int.neg.mono_measure Measure.restrict_le_self
  rw [integral_neg] at h_st; linarith

/-- Weak-`L¹` limits of monotone truncation indicators `1_{S_K(j)}` whose complement measure is
`O(1/K)` uniformly in `j` converge almost everywhere to `1`. -/
lemma ae_tendsto_one_of_weak_monotone_bounds {μ : Measure ℝ} [IsFiniteMeasure μ]
    {a b B₁ : ℝ} (hab : a < b) (hμ : μ = volume.restrict (Icc a b))
    {S_trunc : ℕ → ℕ → Set ℝ}
    (hS_meas : ∀ K j, MeasurableSet (S_trunc K j))
    (hS_mono : ∀ K j, S_trunc K j ⊆ S_trunc (K + 1) j)
    (h_tail_mc : ∀ K ≥ 1, ∀ j, (μ (S_trunc K j)ᶜ).toReal ≤ B₁ / (K : ℝ))
    {aK : ℕ → ℝ → ℝ}
    (haK_int : ∀ K, Integrable (aK K) μ)
    (ha_weak : ∀ K (g : ℝ → ℝ), AEStronglyMeasurable g μ →
      (∃ C : ℝ, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t, g t * (S_trunc K j).indicator (fun _ ↦ (1 : ℝ)) t ∂μ)
        atTop (𝓝 (∫ t, g t * aK K t ∂μ))) :
    ∀ᵐ t ∂μ, Tendsto (fun K : ℕ ↦ aK K t) atTop (𝓝 1) := by
  let aT : ℕ → ℕ → ℝ → ℝ := fun K j ↦ (S_trunc K j).indicator (fun _ ↦ (1 : ℝ))
  have haT_int : ∀ K j, Integrable (aT K j) μ := fun K j ↦
    (integrable_const (1 : ℝ)).indicator (hS_meas K j)
  have h_weak_sub : ∀ {g₁ g₂ : ℕ → ℝ → ℝ} {l₁ l₂ : ℝ → ℝ},
      (∀ j, Integrable (g₁ j) μ) → (∀ j, Integrable (g₂ j) μ) →
      Integrable l₁ μ → Integrable l₂ μ →
      (∀ h, AEStronglyMeasurable h μ → (∃ C, ∀ᵐ t ∂μ, ‖h t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t, h t * g₁ j t ∂μ) atTop (𝓝 (∫ t, h t * l₁ t ∂μ))) →
      (∀ h, AEStronglyMeasurable h μ → (∃ C, ∀ᵐ t ∂μ, ‖h t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t, h t * g₂ j t ∂μ) atTop (𝓝 (∫ t, h t * l₂ t ∂μ))) →
      ∀ h, AEStronglyMeasurable h μ → (∃ C, ∀ᵐ t ∂μ, ‖h t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t, h t * (g₁ j t - g₂ j t) ∂μ) atTop
          (𝓝 (∫ t, h t * (l₁ t - l₂ t) ∂μ)) := by
    intro g₁ g₂ l₁ l₂ hg₁ hg₂ hl₁ hl₂ hw₁ hw₂ h hh hbd
    obtain ⟨C, hC⟩ := hbd
    have hi : ∀ {f : ℝ → ℝ}, Integrable f μ → Integrable (fun t ↦ h t * f t) μ := fun hf ↦
      (hf.norm.const_mul C).mono' (hh.mul hf.aestronglyMeasurable)
        (hC.mono fun t ht ↦ by rw [norm_mul]; exact mul_le_mul_of_nonneg_right ht (norm_nonneg _))
    have ht := (hw₁ h hh ⟨C, hC⟩).sub (hw₂ h hh ⟨C, hC⟩)
    refine ht.congr' (Eventually.of_forall fun j ↦ ?_) |>.trans_eq ?_
    · rw [← integral_sub (hi (hg₁ j)) (hi (hg₂ j))]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
    · rw [← integral_sub (hi hl₁) (hi hl₂)]
      exact congrArg 𝓝 (integral_congr_ae (Eventually.of_forall fun t ↦ by ring))
  have haK_01 : ∀ K, ∀ᵐ t ∂μ, 0 ≤ aK K t ∧ aK K t ≤ 1 := fun K ↦ by
    have h0 : ∀ᵐ t ∂μ, 0 ≤ aK K t := ae_nonneg_of_weak_nonneg (haT_int K)
      (fun j ↦ Eventually.of_forall fun t ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) t)
      (haK_int K) (ha_weak K)
    have h1 : ∀ᵐ t ∂μ, 0 ≤ 1 - aK K t := ae_nonneg_of_weak_nonneg
      (g := fun j t ↦ 1 - aT K j t) (g_lim := fun t ↦ 1 - aK K t)
      (fun j ↦ (integrable_const (1 : ℝ)).sub (haT_int K j))
      (fun j ↦ Eventually.of_forall fun t ↦ by by_cases h : t ∈ S_trunc K j <;> simp [aT, h])
      ((integrable_const (1 : ℝ)).sub (haK_int K))
      (h_weak_sub (fun _ ↦ integrable_const (1 : ℝ)) (haT_int K)
        (integrable_const (1 : ℝ)) (haK_int K)
        (fun _ _ _ ↦ tendsto_const_nhds) (ha_weak K))
    exact h0.and (h1.mono fun _ ht ↦ by linarith)
  have haK_mono_ae : ∀ K, ∀ᵐ t ∂μ, aK K t ≤ aK (K + 1) t := fun K ↦ by
    have h := ae_nonneg_of_weak_nonneg (g := fun j t ↦ aT (K + 1) j t - aT K j t)
      (g_lim := fun t ↦ aK (K + 1) t - aK K t)
      (fun j ↦ (haT_int (K + 1) j).sub (haT_int K j))
      (fun j ↦ Eventually.of_forall fun t ↦ by
        by_cases h1 : t ∈ S_trunc K j
        · simp [aT, h1, hS_mono K j h1]
        · by_cases h2 : t ∈ S_trunc (K + 1) j <;> simp [aT, h1, h2])
      ((haK_int (K + 1)).sub (haK_int K))
      (h_weak_sub (haT_int (K + 1)) (haT_int K) (haK_int (K + 1)) (haK_int K)
        (ha_weak (K + 1)) (ha_weak K))
    exact h.mono fun _ ht ↦ sub_nonneg.mp ht
  have hμ_univ : (μ univ).toReal = b - a := by
    rw [hμ, Measure.restrict_apply_univ, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le)]
  have h_int_err : ∀ K ≥ 1, ∫ t, (1 - aK K t) ∂μ ≤ B₁ / (K : ℝ) := fun K hK ↦ by
    have ht := ha_weak K (fun _ ↦ (1 : ℝ)) aestronglyMeasurable_const
      ⟨1, Eventually.of_forall fun _ ↦ by norm_num⟩
    have h_ge : ∀ j, (b - a) - B₁ / (K : ℝ) ≤ ∫ t, aT K j t ∂μ := fun j ↦ by
      have h_eq : ∫ t, (1 - aT K j t) ∂μ = (μ (S_trunc K j)ᶜ).toReal := by
        have : (fun t ↦ 1 - aT K j t) = (S_trunc K j)ᶜ.indicator (fun _ ↦ (1 : ℝ)) := by
          ext t; by_cases h : t ∈ S_trunc K j <;> simp [aT, h]
        rw [this, integral_indicator (hS_meas K j).compl, setIntegral_const, smul_eq_mul,
          mul_one, Measure.real]
      rw [integral_sub (integrable_const (1 : ℝ)) (haT_int K j), integral_const, smul_eq_mul,
        mul_one, Measure.real, hμ_univ] at h_eq
      linarith [h_tail_mc K hK j]
    have h_lim_ge : (b - a) - B₁ / (K : ℝ) ≤ ∫ t, aK K t ∂μ :=
      ge_of_tendsto (by simpa only [one_mul] using ht) (Eventually.of_forall h_ge)
    rw [integral_sub (integrable_const (1 : ℝ)) (haK_int K), integral_const, smul_eq_mul,
      mul_one, Measure.real, hμ_univ]
    linarith
  let a_lim : ℝ → ℝ := fun t ↦ (⨆ K : ℕ, ENNReal.ofReal (aK K t)).toReal
  have ha_tend_lim : ∀ᵐ t ∂μ, Tendsto (fun K : ℕ ↦ aK K t) atTop (𝓝 (a_lim t)) := by
    filter_upwards [ae_all_iff.mpr haK_01, ae_all_iff.mpr haK_mono_ae] with t h01 hmono
    have h_sup_le : (⨆ K : ℕ, ENNReal.ofReal (aK K t)) ≤ 1 :=
      iSup_le fun K ↦ by simpa using ENNReal.ofReal_le_ofReal (h01 K).2
    have h_fin : (⨆ K : ℕ, ENNReal.ofReal (aK K t)) ≠ ∞ :=
      (lt_of_le_of_lt h_sup_le ENNReal.one_lt_top).ne
    have he := tendsto_atTop_iSup (monotone_nat_of_le_succ fun K ↦
      ENNReal.ofReal_le_ofReal (hmono K))
    simpa [Function.comp_def, a_lim, ENNReal.toReal_ofReal (h01 _).1] using
      (ENNReal.tendsto_toReal h_fin).comp he
  have ha_lim_le : ∀ᵐ t ∂μ, a_lim t ≤ 1 := by
    filter_upwards [ae_all_iff.mpr haK_01, ha_tend_lim] with t h01 ht
    exact le_of_tendsto ht (Eventually.of_forall fun K ↦ (h01 K).2)
  have h_i_lim : Integrable (fun t ↦ 1 - a_lim t) μ :=
    (integrable_const (1 : ℝ)).mono'
      (aestronglyMeasurable_const.sub
        (aestronglyMeasurable_of_tendsto_ae atTop
          (fun K ↦ (haK_int K).aestronglyMeasurable) ha_tend_lim))
      (by filter_upwards [ha_lim_le, ae_all_iff.mpr haK_01, ha_tend_lim] with t hle h01 ht
          have hnn : 0 ≤ a_lim t := ge_of_tendsto ht (Eventually.of_forall fun K ↦ (h01 K).1)
          rw [Real.norm_of_nonneg (sub_nonneg.mpr hle)]; linarith)
  have h_int_0 : ∫ t, (1 - a_lim t) ∂μ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨K, hK⟩ := exists_nat_gt (B₁ / ε)
    have hK1 : 1 ≤ max K 1 := le_max_right _ _
    have h_mono_K : ∀ᵐ t ∂μ, aK (max K 1) t ≤ a_lim t := by
      filter_upwards [ae_all_iff.mpr haK_mono_ae, ha_tend_lim] with t hmono ht
      exact ge_of_tendsto ht (by
        filter_upwards [eventually_ge_atTop (max K 1)] with K' hK'
        exact monotone_nat_of_le_succ hmono hK')
    have h_le1 : ∫ t, (1 - a_lim t) ∂μ ≤ ∫ t, (1 - aK (max K 1) t) ∂μ :=
      integral_mono_ae h_i_lim ((integrable_const (1 : ℝ)).sub (haK_int (max K 1)))
        (h_mono_K.mono fun _ ht ↦ by linarith)
    have h_le2 : B₁ / (max K 1 : ℝ) ≤ ε := by
      have hp : (0 : ℝ) < max (K : ℝ) 1 := by positivity
      rw [div_le_iff₀ hp]
      have : B₁ / ε < max (K : ℝ) 1 := lt_of_lt_of_le hK (le_max_left (K : ℝ) 1)
      have := (div_lt_iff₀ hε).mp this; linarith
    have h_err := h_int_err (max K 1) hK1
    push_cast at h_err
    linarith
  have h_zero : ∫ t, (1 - a_lim t) ∂μ = 0 :=
    le_antisymm h_int_0 (integral_nonneg_of_ae (ha_lim_le.mono fun _ h ↦ sub_nonneg.mpr h))
  have ha_lim_eq : ∀ᵐ t ∂μ, a_lim t = 1 := by
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae
      (ha_lim_le.mono fun _ h ↦ sub_nonneg.mpr h) h_i_lim).mp h_zero] with t ht
    dsimp at ht; linarith
  filter_upwards [ha_tend_lim, ha_lim_eq] with t ht heq
  rwa [heq] at ht

/-- Vertical shift preserves convexity of the velocity–cost epigraph. -/
lemma epigraph_shift_convex {E V : Type*} [AddCommGroup E] [Module ℝ E]
    {f : ℝ → E → V → E} {L : ℝ → E → V → ℝ} {U_set : Set V} {c₀ t : ℝ} {z : E}
    (hQ : Convex ℝ {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t z u ∧ L t z u ≤ q.2}) :
    Convex ℝ {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t z u ∧ L t z u + c₀ ≤ q.2} := by
  have hshift : {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t z u ∧ L t z u + c₀ ≤ q.2} =
      (fun q : E × ℝ ↦ (q.1, q.2 + c₀)) ''
        {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t z u ∧ L t z u ≤ q.2} := by
    ext ⟨w, r⟩; simp only [mem_ofPred_eq, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨u, hu, rfl, hLr⟩
      exact ⟨(f t z u, r - c₀), ⟨u, hu, rfl, by linarith⟩, rfl, by ring⟩
    · rintro ⟨⟨w', r'⟩, ⟨u, hu, hw, hLr⟩, rfl, rfl⟩
      exact ⟨u, hu, hw, by linarith⟩
  rw [hshift]
  have haff : (fun q : E × ℝ ↦ (q.1, q.2 + c₀)) =
      ⇑(AffineMap.id ℝ (E × ℝ) + AffineMap.const ℝ (E × ℝ) ((0 : E), c₀)) := by
    funext ⟨w, r⟩; simp
  rw [haff]
  exact hQ.affine_image _

/-- Superlinear coercivity and closed control set imply closedness of the velocity–cost
epigraph `Q'(t, z)`. -/
lemma epigraph_isClosed_of_superlinear {E V : Type*}
    [NormedAddCommGroup E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {f : ℝ → E → V → E} {L' : ℝ → E → V → ℝ} {U_set : Set V} {θ' : ℝ → ℝ}
    {t : ℝ} {z : E}
    (hU_closed : IsClosed U_set)
    (hf_cont : Continuous (fun p : (ℝ × E) × V ↦ f p.1.1 p.1.2 p.2))
    (hL'_cont : Continuous (fun p : (ℝ × E) × V ↦ L' p.1.1 p.1.2 p.2))
    (hL'_ge_θ' : ∀ u : V, θ' ‖u‖ ≤ L' t z u)
    (h_sup1 : ∃ R₁ ≥ (1 : ℝ), ∀ r ≥ R₁, r ≤ θ' r) :
    IsClosed {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t z u ∧ L' t z u ≤ q.2} := by
  rw [← isSeqClosed_iff_isClosed]
  intro seq q hmem hlim
  choose u_s hu_s hf_s hL_s using hmem
  have hlim_snd : Tendsto (fun m ↦ (seq m).2) atTop (𝓝 q.2) :=
    (continuous_snd.tendsto q).comp hlim
  obtain ⟨B_r, hB_r⟩ :=
    (isBounded_range_of_tendsto (fun m ↦ (seq m).2) hlim_snd).subset_closedBall 0
  have h_r_le : ∀ m, (seq m).2 ≤ B_r := fun m ↦ by
    have := hB_r (mem_range_self m)
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    exact (le_abs_self _).trans this
  obtain ⟨R₁', _, hR₁'⟩ := h_sup1
  let R_u : ℝ := max R₁' (max B_r 0 + 1)
  have hu_bd : ∀ m, u_s m ∈ closedBall (0 : V) R_u := fun m ↦ by
    rw [mem_closedBall, dist_zero_right]
    by_contra hgt; push Not at hgt
    have h1 : ‖u_s m‖ ≤ θ' ‖u_s m‖ := hR₁' ‖u_s m‖ ((le_max_left _ _).trans hgt.le)
    have h2 : θ' ‖u_s m‖ ≤ (seq m).2 := (hL'_ge_θ' (u_s m)).trans (hL_s m)
    linarith [h_r_le m, le_max_left B_r 0, (le_max_right R₁' (max B_r 0 + 1)).trans_lt hgt]
  obtain ⟨u, _, ψ, hψ, hu_lim⟩ := (isCompact_closedBall (0 : V) R_u).tendsto_subseq hu_bd
  have hu_U : u ∈ U_set := hU_closed.mem_of_tendsto hu_lim (Eventually.of_forall fun j ↦ hu_s (ψ j))
  have hf_lim : Tendsto (fun j ↦ f t z (u_s (ψ j))) atTop (𝓝 (f t z u)) :=
    ((hf_cont.comp ((continuous_const (y := (t, z))).prodMk continuous_id)).tendsto u).comp hu_lim
  have hL_lim : Tendsto (fun j ↦ L' t z (u_s (ψ j))) atTop (𝓝 (L' t z u)) :=
    ((hL'_cont.comp ((continuous_const (y := (t, z))).prodMk continuous_id)).tendsto u).comp hu_lim
  refine ⟨u, hu_U, ?_, ?_⟩
  · have h1 := ((continuous_fst.tendsto q).comp (hlim.comp hψ.tendsto_atTop)).congr
      fun j ↦ hf_s (ψ j)
    exact tendsto_nhds_unique h1 hf_lim
  · exact le_of_tendsto_of_tendsto hL_lim
      ((continuous_snd.tendsto q).comp (hlim.comp hψ.tendsto_atTop))
      (Eventually.of_forall fun j ↦ hL_s (ψ j))

/-- Pointwise epigraph membership from countable dense rational supporting half-spaces, using
strict Hahn–Banach separation and superlinear coercivity tail control. -/
lemma mem_epigraph_of_halfspaces {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V]
    {f : ℝ → E → V → E} {L' : ℝ → E → V → ℝ} {U_set : Set V}
    {θ' : ℝ → ℝ} {C_f R_x t : ℝ} {x_val w_val : E} {l_val : ℝ}
    {dE : ℕ → E} (hdE : DenseRange dE)
    (hCf : 0 ≤ C_f) (hx_bd : ‖x_val‖ ≤ R_x) (hl_nn : 0 ≤ l_val)
    (hU_ne : U_set.Nonempty)
    (hQ'_conv : Convex ℝ {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t x_val u ∧ L' t x_val u ≤ q.2})
    (hQ'_closed : IsClosed {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t x_val u ∧ L' t x_val u ≤ q.2})
    (hf_growth : ∀ u : V, ‖f t x_val u‖ ≤ C_f * (1 + ‖x_val‖ + ‖u‖))
    (hL'_ge_θ' : ∀ u : V, θ' ‖u‖ ≤ L' t x_val u)
    (hL'_nn : ∀ u : V, 0 ≤ L' t x_val u)
    (h_sup : ∀ M : ℝ, ∃ R_M ≥ (1 : ℝ), ∀ r ≥ R_M, M * r ≤ θ' r)
    (hgood : ∀ (ip : ℕ) (iβ : {r : ℚ // 0 < r}) (iq : ℚ),
      (∀ u ∈ U_set, ⟪dE ip, f t x_val u⟫ - (iβ.1 : ℝ) * L' t x_val u ≤ (iq : ℝ)) →
      ⟪dE ip, w_val⟫ - (iβ.1 : ℝ) * l_val ≤ (iq : ℝ)) :
    (w_val, l_val) ∈ {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t x_val u ∧ L' t x_val u ≤ q.2} := by
  by_contra hnot
  obtain ⟨ℓ₀, s₀₀, hℓ₀_lt, hℓ₀_gt⟩ := geometric_hahn_banach_point_closed hQ'_conv hQ'_closed hnot
  let ℓ := -ℓ₀
  let s₀ : ℝ := -s₀₀
  have hℓ_lt : s₀ < ℓ (w_val, l_val) := neg_lt_neg hℓ₀_lt
  have hℓ_gt : ∀ b ∈ {q : E × ℝ | ∃ u ∈ U_set, q.1 = f t x_val u ∧ L' t x_val u ≤ q.2},
      ℓ b < s₀ := fun b hb ↦ neg_lt_neg (hℓ₀_gt b hb)
  let p₀ : E := (InnerProductSpace.toDual ℝ E).symm (ℓ.comp (ContinuousLinearMap.inl ℝ E ℝ))
  let γ₀ : ℝ := ℓ (0, 1)
  have hℓ_eq : ∀ (z : E) (r : ℝ), ℓ (z, r) = ⟪p₀, z⟫ + γ₀ * r := fun z r ↦ by
    have hsp : (z, r) = (z, 0) + r • ((0 : E), (1 : ℝ)) := by ext <;> simp
    conv_lhs => rw [hsp, map_add, map_smul]
    simp [p₀, γ₀, smul_eq_mul, mul_comm]
  have hRx_nn : 0 ≤ R_x := (norm_nonneg x_val).trans hx_bd
  have hγ_np : γ₀ ≤ 0 := by
    by_contra hpos; push Not at hpos
    obtain ⟨u₀, hu₀⟩ := hU_ne
    let r_big : ℝ := max (L' t x_val u₀) ((s₀ - ⟪p₀, f t x_val u₀⟫) / γ₀ + 1)
    have h1 := hℓ_gt (f t x_val u₀, r_big) ⟨u₀, hu₀, rfl, le_max_left _ _⟩
    rw [hℓ_eq] at h1
    have h2 : s₀ - ⟪p₀, f t x_val u₀⟫ < γ₀ * r_big := by
      have := (div_lt_iff₀ hpos).mp (show (s₀ - ⟪p₀, f t x_val u₀⟫) / γ₀ < r_big by
        linarith [le_max_right (L' t x_val u₀) ((s₀ - ⟪p₀, f t x_val u₀⟫) / γ₀ + 1)])
      linarith
    linarith
  let β₀ : ℝ := -γ₀
  have hβ₀_nn : 0 ≤ β₀ := neg_nonneg.mpr hγ_np
  have h_pt_gt : s₀ < ⟪p₀, w_val⟫ - β₀ * l_val := by
    have := hℓ_lt; rw [hℓ_eq] at this; dsimp only [β₀]; linarith
  have h_set_lt : ∀ u ∈ U_set, ⟪p₀, f t x_val u⟫ - β₀ * L' t x_val u < s₀ := fun u hu ↦ by
    have := hℓ_gt (f t x_val u, L' t x_val u) ⟨u, hu, rfl, le_rfl⟩
    rw [hℓ_eq] at this; dsimp only [β₀]; linarith
  let δ : ℝ := (⟪p₀, w_val⟫ - β₀ * l_val) - s₀
  have hδ_pos : 0 < δ := sub_pos.mpr h_pt_gt
  obtain ⟨βq, hβq_gt, hβq_lt⟩ := exists_rat_btwn
    (lt_add_of_pos_right β₀ (by positivity : 0 < δ / (4 * (l_val + 1))))
  have hβq_pos : 0 < βq := by exact_mod_cast (lt_of_le_of_lt hβ₀_nn hβq_gt)
  let β : ℝ := (βq : ℝ)
  have hβ_diff_pos : 0 < β - β₀ := sub_pos.mpr hβq_gt
  obtain ⟨R_t1, hRt1_ge, hRt1⟩ := h_sup ((C_f * (2 + R_x) + 1) / (β - β₀))
  let M_tail : ℝ := C_f * (1 + R_x + R_t1)
  have hM_tail_nn : 0 ≤ M_tail := by
    dsimp only [M_tail]; exact mul_nonneg hCf (by linarith)
  let r_p : ℝ := min 1 (δ / (4 * (M_tail + ‖w_val‖ + 1)))
  have hr_p_pos : 0 < r_p := lt_min zero_lt_one (by positivity)
  obtain ⟨ip, hip⟩ := hdE.exists_mem_open Metric.isOpen_ball ⟨p₀, mem_ball_self hr_p_pos⟩
  have hp_d : ‖dE ip - p₀‖ < r_p := by simpa [mem_ball, dist_eq_norm] using hip
  have hp_le1 : ‖dE ip - p₀‖ ≤ 1 := (hp_d.trans_le (min_le_left _ _)).le
  have hp_sm : ‖dE ip - p₀‖ * (M_tail + ‖w_val‖ + 1) < δ / 4 := by
    have h1 : ‖dE ip - p₀‖ < δ / (4 * (M_tail + ‖w_val‖ + 1)) :=
      hp_d.trans_le (min_le_right _ _)
    have hpos : 0 < M_tail + ‖w_val‖ + 1 := by positivity
    calc ‖dE ip - p₀‖ * (M_tail + ‖w_val‖ + 1)
        < δ / (4 * (M_tail + ‖w_val‖ + 1)) * (M_tail + ‖w_val‖ + 1) :=
          mul_lt_mul_of_pos_right h1 hpos
      _ = δ / 4 := by field_simp
  obtain ⟨qq, hqq_gt, hqq_lt⟩ := exists_rat_btwn (show s₀ + δ / 4 < s₀ + δ / 2 by linarith)
  have h_in_S : ∀ u ∈ U_set, ⟪dE ip, f t x_val u⟫ - β * L' t x_val u ≤ (qq : ℝ) := by
    intro u hu
    have h_split : ⟪dE ip, f t x_val u⟫ - β * L' t x_val u =
        (⟪p₀, f t x_val u⟫ - β₀ * L' t x_val u) +
        ⟪dE ip - p₀, f t x_val u⟫ - (β - β₀) * L' t x_val u := by
      rw [inner_sub_left]; ring
    rw [h_split]
    by_cases hu_big : R_t1 ≤ ‖u‖
    · have h_f_bd : ‖f t x_val u‖ ≤ C_f * (2 + R_x) * ‖u‖ := by
        have h1 := hf_growth u
        have hu1 : 1 ≤ ‖u‖ := hRt1_ge.trans hu_big
        have h2 : 1 + ‖x_val‖ + ‖u‖ ≤ (2 + R_x) * ‖u‖ := by nlinarith
        exact h1.trans (by nlinarith)
      have h_in_bd : ⟪dE ip - p₀, f t x_val u⟫ ≤ (β - β₀) * L' t x_val u := by
        calc ⟪dE ip - p₀, f t x_val u⟫
            ≤ ‖dE ip - p₀‖ * ‖f t x_val u‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ 1 * (C_f * (2 + R_x) * ‖u‖) := mul_le_mul hp_le1 h_f_bd (norm_nonneg _) zero_le_one
          _ ≤ (C_f * (2 + R_x) + 1) * ‖u‖ := by linarith [norm_nonneg u]
          _ = (β - β₀) * ((C_f * (2 + R_x) + 1) / (β - β₀) * ‖u‖) := by field_simp
          _ ≤ (β - β₀) * θ' ‖u‖ := mul_le_mul_of_nonneg_left (hRt1 ‖u‖ hu_big) hβ_diff_pos.le
          _ ≤ (β - β₀) * L' t x_val u :=
              mul_le_mul_of_nonneg_left (hL'_ge_θ' u) hβ_diff_pos.le
      linarith [h_set_lt u hu]
    · have h_f_bd : ‖f t x_val u‖ ≤ M_tail :=
        (hf_growth u).trans
          (mul_le_mul_of_nonneg_left (by linarith) hCf)
      have h_in_bd : ⟪dE ip - p₀, f t x_val u⟫ ≤ δ / 4 := by
        calc ⟪dE ip - p₀, f t x_val u⟫
            ≤ ‖dE ip - p₀‖ * ‖f t x_val u‖ :=
              (le_abs_self _).trans (abs_real_inner_le_norm _ _)
          _ ≤ ‖dE ip - p₀‖ * (M_tail + ‖w_val‖ + 1) :=
              mul_le_mul_of_nonneg_left (by linarith [norm_nonneg w_val]) (norm_nonneg _)
          _ ≤ δ / 4 := hp_sm.le
      linarith [h_set_lt u hu, mul_nonneg hβ_diff_pos.le (hL'_nn u)]
  have h_bad := hgood ip ⟨βq, hβq_pos⟩ qq h_in_S
  have h_w_err : |⟪dE ip - p₀, w_val⟫| ≤ δ / 4 := by
    calc |⟪dE ip - p₀, w_val⟫|
        ≤ ‖dE ip - p₀‖ * ‖w_val‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖dE ip - p₀‖ * (M_tail + ‖w_val‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
      _ ≤ δ / 4 := hp_sm.le
  have h_l_err : (β - β₀) * l_val ≤ δ / 4 := by
    calc (β - β₀) * l_val
        ≤ δ / (4 * (l_val + 1)) * l_val :=
          mul_le_mul_of_nonneg_right (by linarith) hl_nn
      _ ≤ δ / (4 * (l_val + 1)) * (l_val + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = δ / 4 := by field_simp
  have h_eq_w : ⟪dE ip, w_val⟫ = ⟪p₀, w_val⟫ + ⟪dE ip - p₀, w_val⟫ := by
    rw [inner_sub_left]; ring
  linarith [abs_le.mp h_w_err]

/-- Almost-everywhere supporting half-space inequality for weak-`L²` limits of truncated
velocity–cost–indicator triples along a uniformly convergent state sequence. -/
lemma ae_halfspace_of_weak_trunc {E V : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {μ : Measure ℝ}
    {a b R_x : ℝ} (hμ : μ = volume.restrict (Icc a b))
    {f : ℝ → E → V → E} {L' : ℝ → E → V → ℝ} {U_set : Set V}
    (hf_cont : Continuous (fun p : (ℝ × E) × V ↦ f p.1.1 p.1.2 p.2))
    (hL'_cont : Continuous (fun p : (ℝ × E) × V ↦ L' p.1.1 p.1.2 p.2))
    {x_star : ℝ → E} (hx_star_cont : Continuous x_star)
    (hx_star_bd : ∀ t ∈ Icc a b, ‖x_star t‖ ≤ R_x)
    {xn : ℕ → ℝ → E} {un : ℕ → ℝ → V}
    (hxn_bd : ∀ j, ∀ t ∈ Icc a b, ‖xn j t‖ ≤ R_x)
    (hun_U : ∀ j, ∀ t ∈ Icc a b, un j t ∈ U_set)
    (hx_unif : ∀ ε > 0, ∃ N, ∀ j ≥ N, ∀ t ∈ Icc a b, ‖xn j t - x_star t‖ ≤ ε)
    {wK : ℕ → ℝ → E} {lK aK : ℕ → ℝ → ℝ}
    {w_star : ℝ → E} {l_star : ℝ → ℝ}
    {Km : ℕ → ℕ} (hKm_mono : StrictMono Km)
    (hwK_int : ∀ K, Integrable (wK K) μ)
    (hlK_int : ∀ K, Integrable (lK K) μ)
    (haK_int : ∀ K, Integrable (aK K) μ)
    (hw_ae_tend : ∀ᵐ t ∂μ, Tendsto (fun m ↦ wK (Km m) t) atTop (𝓝 (w_star t)))
    (hl_ae_tend : ∀ᵐ t ∂μ, Tendsto (fun K ↦ lK K t) atTop (𝓝 (l_star t)))
    (ha_ae_tend : ∀ᵐ t ∂μ, Tendsto (fun K ↦ aK K t) atTop (𝓝 1))
    (hvT_int : ∀ (K : ℕ) j,
      Integrable ({t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun t ↦ f t (xn j t) (un j t))) μ)
    (hlT_int : ∀ (K : ℕ) j,
      Integrable ({t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun t ↦ L' t (xn j t) (un j t))) μ)
    (haT_int : ∀ (K : ℕ) j,
      Integrable ({t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hw_weak : ∀ (K : ℕ) (g : ℝ → E), AEStronglyMeasurable g μ →
      (∃ C, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t,
        ⟪g t, {t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun t ↦ f t (xn j t) (un j t)) t⟫ ∂μ)
        atTop (𝓝 (∫ t, ⟪g t, wK K t⟫ ∂μ)))
    (hl_weak : ∀ (K : ℕ) (g : ℝ → ℝ), AEStronglyMeasurable g μ →
      (∃ C, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t,
        g t * {t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun t ↦ L' t (xn j t) (un j t)) t ∂μ)
        atTop (𝓝 (∫ t, g t * lK K t ∂μ)))
    (ha_weak : ∀ (K : ℕ) (g : ℝ → ℝ), AEStronglyMeasurable g μ →
      (∃ C, ∀ᵐ t ∂μ, ‖g t‖ ≤ C) →
      Tendsto (fun j ↦ ∫ t,
        g t * {t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun _ ↦ (1 : ℝ)) t ∂μ)
        atTop (𝓝 (∫ t, g t * aK K t ∂μ)))
    (p : E) (β q : ℝ) :
    ∀ᵐ t ∂μ,
      t ∈ {t ∈ Icc a b | ∀ u ∈ U_set, ⟪p, f t (x_star t) u⟫ - β * L' t (x_star t) u ≤ q} →
      ⟪p, w_star t⟫ - β * l_star t ≤ q := by
  let S_set : Set ℝ :=
    {t ∈ Icc a b | ∀ u ∈ U_set, ⟪p, f t (x_star t) u⟫ - β * L' t (x_star t) u ≤ q}
  have hS_cl : IsClosed S_set := by
    have heq : S_set = Icc a b ∩ ⋂ u ∈ U_set,
        {t : ℝ | ⟪p, f t (x_star t) u⟫ - β * L' t (x_star t) u ≤ q} := by
      ext t; simp [S_set]
    rw [heq]
    refine isClosed_Icc.inter (isClosed_biInter fun u _ ↦ ?_)
    have hc : Continuous fun t : ℝ ↦ ⟪p, f t (x_star t) u⟫ - β * L' t (x_star t) u :=
      (continuous_const.inner (hf_cont.comp ((continuous_id.prodMk hx_star_cont).prodMk
        continuous_const))).sub (continuous_const.mul
        (hL'_cont.comp ((continuous_id.prodMk hx_star_cont).prodMk continuous_const)))
    exact isClosed_le hc continuous_const
  have h_step_K : ∀ K : ℕ, ∀ᵐ t ∂μ, t ∈ S_set → ⟪p, wK K t⟫ - β * lK K t ≤ q * aK K t := by
    intro K
    have h_eps : ∀ ε > 0, ∀ᵐ t ∂μ,
        t ∈ S_set → ⟪p, wK K t⟫ - β * lK K t ≤ (q + ε) * aK K t := by
      intro ε hε
      let hφ : (ℝ × E) × V → ℝ := fun z ↦ ⟪p, f z.1.1 z.1.2 z.2⟫ - β * L' z.1.1 z.1.2 z.2
      have hφ_c : Continuous hφ :=
        (continuous_const.inner hf_cont).sub (continuous_const.mul hL'_cont)
      have h_unif :=
        (((isCompact_Icc (a := a) (b := b)).prod (isCompact_closedBall (0 : E) R_x)).prod
          (isCompact_closedBall (0 : V) (K : ℝ))).uniformContinuousOn_of_continuous
            hφ_c.continuousOn
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp h_unif ε hε
      obtain ⟨N, hN⟩ := hx_unif (δ / 2) (half_pos hδ_pos)
      by_contra hnot
      let A : Set ℝ := {t : ℝ | t ∈ S_set ∧ (q + ε) * aK K t < ⟪p, wK K t⟫ - β * lK K t}
      let g : ℝ → ℝ := fun t ↦ (⟪p, wK K t⟫ - β * lK K t) - (q + ε) * aK K t
      have hg_i : Integrable g μ :=
        (((innerSL ℝ p).integrable_comp (hwK_int K)).sub ((hlK_int K).const_mul β)).sub
          ((haK_int K).const_mul (q + ε))
      have hA_nm : NullMeasurableSet A μ := by
        have h1 : NullMeasurableSet S_set μ := hS_cl.measurableSet.nullMeasurableSet
        have h2 : NullMeasurableSet {t : ℝ | 0 < g t} μ :=
          hg_i.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Ioi
        have heq : A = S_set ∩ {t : ℝ | 0 < g t} := by ext t; simp [A, g, sub_pos]
        rw [heq]; exact h1.inter h2
      have hA_pos : μ A ≠ 0 := fun h0 ↦ hnot (by
        rw [ae_iff]
        have : {t : ℝ | ¬(t ∈ S_set → ⟪p, wK K t⟫ - β * lK K t ≤ (q + ε) * aK K t)} = A := by
          ext t; simp only [mem_ofPred_eq, A, not_imp, not_le]
        rwa [this])
      have hg_am : AEStronglyMeasurable (A.indicator fun _ ↦ (1 : ℝ)) μ :=
        aestronglyMeasurable_const.indicator₀ hA_nm
      have hg_bd : ∃ C : ℝ, ∀ᵐ t ∂μ, ‖A.indicator (fun _ ↦ (1 : ℝ)) t‖ ≤ C :=
        ⟨1, Eventually.of_forall fun t ↦ by by_cases h : t ∈ A <;> simp [h]⟩
      have hw_t := hw_weak K (A.indicator fun _ ↦ p) (aestronglyMeasurable_const.indicator₀ hA_nm)
        ⟨‖p‖, Eventually.of_forall fun t ↦ by by_cases h : t ∈ A <;> simp [h]⟩
      have hl_t := hl_weak K (A.indicator fun _ ↦ (1 : ℝ)) hg_am hg_bd
      have ha_t := ha_weak K (A.indicator fun _ ↦ (1 : ℝ)) hg_am hg_bd
      have h_lim := (hw_t.sub (hl_t.const_mul β)).sub (ha_t.const_mul (q + ε))
      let vT := fun j ↦ {t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun t ↦ f t (xn j t) (un j t))
      let lT := fun j ↦ {t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun t ↦ L' t (xn j t) (un j t))
      let aT := fun j ↦ {t : ℝ | ‖un j t‖ ≤ (K : ℝ)}.indicator (fun _ ↦ (1 : ℝ))
      have h_ev_le : ∀ᶠ j in atTop,
          ((∫ t, ⟪A.indicator (fun _ ↦ p) t, vT j t⟫ ∂μ) -
            β * ∫ t, A.indicator (fun _ ↦ (1 : ℝ)) t * lT j t ∂μ) -
            (q + ε) * ∫ t, A.indicator (fun _ ↦ (1 : ℝ)) t * aT j t ∂μ ≤ 0 := by
        filter_upwards [eventually_ge_atTop N] with j hj
        have hi1 : Integrable (fun t ↦ ⟪A.indicator (fun _ ↦ p) t, vT j t⟫) μ :=
          ((hvT_int K j).norm.const_mul ‖p‖).mono'
            (continuous_inner.comp_aestronglyMeasurable
              ((aestronglyMeasurable_const.indicator₀ hA_nm).prodMk
                (hvT_int K j).aestronglyMeasurable))
            (Eventually.of_forall fun t ↦ by
              rw [Real.norm_eq_abs]
              exact (abs_real_inner_le_norm _ _).trans (by
                by_cases h : t ∈ A
                · simp [h, vT]
                · simp only [indicator_of_notMem h, norm_zero, zero_mul]
                  positivity))
        have hi2 : Integrable (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t * lT j t) μ :=
          (hlT_int K j).norm.mono' (hg_am.mul (hlT_int K j).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              rw [norm_mul]; by_cases h : t ∈ A <;> simp [h, lT])
        have hi3 : Integrable (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t * aT j t) μ :=
          (haT_int K j).norm.mono' (hg_am.mul (haT_int K j).aestronglyMeasurable)
            (Eventually.of_forall fun t ↦ by
              rw [norm_mul]; by_cases h : t ∈ A <;> simp [h, aT])
        have hi12 : Integrable (fun t ↦ ⟪A.indicator (fun _ ↦ p) t, vT j t⟫ -
            β * (A.indicator (fun _ ↦ (1 : ℝ)) t * lT j t)) μ := hi1.sub (hi2.const_mul β)
        rw [← integral_const_mul β, ← integral_sub hi1 (hi2.const_mul β),
          ← integral_const_mul (q + ε), ← integral_sub hi12 (hi3.const_mul (q + ε))]
        refine integral_nonpos_of_ae ?_
        have hmem_Icc : ∀ᵐ t ∂μ, t ∈ Icc a b := by
          rw [hμ]; exact ae_restrict_mem measurableSet_Icc
        filter_upwards [hmem_Icc] with t ht
        by_cases hA : t ∈ A
        · by_cases hS : ‖un j t‖ ≤ (K : ℝ)
          · simp only [indicator_of_mem hA, vT, lT, aT,
              indicator_of_mem (show t ∈ {s : ℝ | ‖un j s‖ ≤ (K : ℝ)} from hS), one_mul, mul_one]
            have hd_x : ‖xn j t - x_star t‖ < δ := lt_of_le_of_lt
              (hN j hj t ht) (half_lt_self hδ_pos)
            have h_close := hδ ((t, xn j t), un j t)
              ⟨⟨ht, by simpa [mem_closedBall, dist_zero_right] using hxn_bd j t ht⟩,
               by simpa [mem_closedBall, dist_zero_right] using hS⟩
              ((t, x_star t), un j t)
              ⟨⟨ht, by simpa [mem_closedBall, dist_zero_right] using hx_star_bd t ht⟩,
               by simpa [mem_closedBall, dist_zero_right] using hS⟩
              (by rw [Prod.dist_eq, Prod.dist_eq, dist_self, dist_self, max_lt_iff, max_lt_iff]
                  exact ⟨⟨hδ_pos, by simpa [dist_eq_norm] using hd_x⟩, hδ_pos⟩)
            have h_base : hφ ((t, x_star t), un j t) ≤ q := hA.1.2 (un j t) (hun_U j t ht)
            have h_diff : hφ ((t, xn j t), un j t) - hφ ((t, x_star t), un j t) ≤ ε :=
              (abs_le.mp (show |hφ ((t, xn j t), un j t) - hφ ((t, x_star t), un j t)| ≤ ε by
                simpa [Real.dist_eq] using h_close.le)).2
            have h_tot : hφ ((t, xn j t), un j t) ≤ q + ε := by linarith
            exact sub_nonpos.mpr h_tot
          · have hnotS : t ∉ {s : ℝ | ‖un j s‖ ≤ (K : ℝ)} := hS
            simp [indicator_of_mem hA, vT, lT, aT, indicator_of_notMem hnotS]
        · simp [indicator_of_notMem hA]
      have h_rhs_le : ∫ t in A, g t ∂μ ≤ 0 := by
        have h1 := le_of_tendsto h_lim h_ev_le
        have h_eq1 : ∫ t, ⟪A.indicator (fun _ ↦ p) t, wK K t⟫ ∂μ =
            ∫ t in A, ⟪p, wK K t⟫ ∂μ := by
          have : (fun t ↦ ⟪A.indicator (fun _ ↦ p) t, wK K t⟫) =
              A.indicator (fun t ↦ ⟪p, wK K t⟫) := by ext t; by_cases h : t ∈ A <;> simp [h]
          rw [this, integral_indicator₀ hA_nm]
        rw [h_eq1] at h1
        have h_eq2 : ∫ t, A.indicator (fun _ ↦ (1 : ℝ)) t * lK K t ∂μ =
            ∫ t in A, lK K t ∂μ := by
          have : (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t * lK K t) = A.indicator (lK K) := by
            ext t; by_cases h : t ∈ A <;> simp [h]
          rw [this, integral_indicator₀ hA_nm]
        have h_eq3 : ∫ t, A.indicator (fun _ ↦ (1 : ℝ)) t * aK K t ∂μ =
            ∫ t in A, aK K t ∂μ := by
          have : (fun t ↦ A.indicator (fun _ ↦ (1 : ℝ)) t * aK K t) = A.indicator (aK K) := by
            ext t; by_cases h : t ∈ A <;> simp [h]
          rw [this, integral_indicator₀ hA_nm]
        rw [h_eq2, h_eq3] at h1
        have hiwA : Integrable (fun t ↦ ⟪p, wK K t⟫) (μ.restrict A) :=
          (innerSL ℝ p).integrable_comp ((hwK_int K).mono_measure Measure.restrict_le_self)
        have hilA : Integrable (fun t ↦ β * lK K t) (μ.restrict A) :=
          ((hlK_int K).mono_measure Measure.restrict_le_self).const_mul β
        have hiaA : Integrable (fun t ↦ (q + ε) * aK K t) (μ.restrict A) :=
          ((haK_int K).mono_measure Measure.restrict_le_self).const_mul (q + ε)
        have hiwlA : Integrable (fun t ↦ ⟪p, wK K t⟫ - β * lK K t) (μ.restrict A) :=
          hiwA.sub hilA
        rw [← integral_const_mul β, ← integral_sub hiwA hilA,
          ← integral_const_mul (q + ε), ← integral_sub hiwlA hiaA] at h1
        exact h1
      have h_st : 0 < ∫ t in A, g t ∂μ := by
        rw [integral_pos_iff_support_of_nonneg_ae]
        · have hsupp : Function.support g ∩ A = A := by
            ext t; simp only [mem_inter_iff, Function.mem_support, ne_eq]
            exact ⟨fun h ↦ h.2, fun ht ↦ ⟨ne_of_gt (sub_pos.mpr ht.2), ht⟩⟩
          have hsnm : NullMeasurableSet (Function.support g) μ :=
            hg_i.aestronglyMeasurable.aemeasurable.nullMeasurable
              (isOpen_ne_fun continuous_id continuous_const).measurableSet
          rw [Measure.restrict_apply₀ (hsnm.mono_ac Measure.restrict_le_self.absolutelyContinuous),
            hsupp]
          exact pos_iff_ne_zero.mpr hA_pos
        · filter_upwards [ae_restrict_mem₀ hA_nm] with t ht; exact (sub_pos.mpr ht.2).le
        · exact hg_i.mono_measure Measure.restrict_le_self
      linarith
    filter_upwards [ae_all_iff.mpr fun m : ℕ ↦ h_eps (1 / ((m : ℝ) + 1)) (by positivity)]
      with t ht hS
    have h_t : Tendsto (fun m : ℕ ↦ (q + 1 / ((m : ℝ) + 1)) * aK K t) atTop (𝓝 (q * aK K t)) := by
      simpa using
        ((tendsto_const_nhds (x := q)).add
          tendsto_one_div_add_atTop_nhds_zero_nat).mul_const (aK K t)
    exact ge_of_tendsto h_t (Eventually.of_forall fun m ↦ ht m hS)
  filter_upwards [ae_all_iff.mpr h_step_K, hw_ae_tend, hl_ae_tend, ha_ae_tend]
    with t ht hw hl ha hS
  have h_lhs : Tendsto (fun m ↦ ⟪p, wK (Km m) t⟫ - β * lK (Km m) t) atTop
      (𝓝 (⟪p, w_star t⟫ - β * l_star t)) :=
    (tendsto_const_nhds.inner hw).sub ((hl.comp hKm_mono.tendsto_atTop).const_mul β)
  have h_rhs : Tendsto (fun m ↦ q * aK (Km m) t) atTop (𝓝 q) := by
    simpa using (ha.comp hKm_mono.tendsto_atTop).const_mul q
  exact le_of_tendsto_of_tendsto h_lhs h_rhs (Eventually.of_forall fun m ↦ ht (Km m) hS)

/-- Every `L¹`-Cauchy sequence of integrable functions into a complete normed space has a strictly
increasing subsequence converging both almost everywhere and in `L¹` (at rate `2 * (1/2)^m`). -/
lemma exists_l1_ae_limit_of_cauchy {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {μ : Measure ℝ} {wK : ℕ → ℝ → E}
    (hwK_int : ∀ K, Integrable (wK K) μ)
    (hwK_cauchy : ∀ ε > 0, ∃ K₀, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀, ∫ t, ‖wK K₂ t - wK K₁ t‖ ∂μ ≤ ε) :
    ∃ (Km : ℕ → ℕ) (w_star : ℝ → E),
      StrictMono Km ∧
      Integrable w_star μ ∧
      (∀ᵐ t ∂μ, Tendsto (fun m ↦ wK (Km m) t) atTop (𝓝 (w_star t))) ∧
      (∀ m, ∫ t, ‖w_star t - wK (Km m) t‖ ∂μ ≤ 2 * (1 / 2 : ℝ) ^ m) := by
  classical
  have h_pick : ∀ m : ℕ, ∃ K₀ : ℕ, ∀ K₁ ≥ K₀, ∀ K₂ ≥ K₀,
      ∫ t, ‖wK K₂ t - wK K₁ t‖ ∂μ ≤ (1 / 2 : ℝ) ^ m := fun m ↦
    hwK_cauchy ((1 / 2 : ℝ) ^ m) (by positivity)
  choose K₀_of hK₀_of using h_pick
  let Km : ℕ → ℕ := Nat.rec (K₀_of 0) fun m prev ↦ max (prev + 1) (K₀_of (m + 1))
  have hKm_mono : StrictMono Km := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (Km m)) (le_max_left _ _)
  have hKm_step : ∀ m, ∫ t, ‖wK (Km (m + 1)) t - wK (Km m) t‖ ∂μ ≤ (1 / 2 : ℝ) ^ m := by
    intro m
    have h1 : K₀_of m ≤ Km m := by
      cases m with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    have h2 : K₀_of m ≤ Km (m + 1) := h1.trans (hKm_mono (Nat.lt_succ_self m)).le
    exact hK₀_of m (Km m) h1 (Km (m + 1)) h2
  have h_sum_lt_top : ∫⁻ t, (∑' m : ℕ, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) ∂μ ≠ ∞ := by
    have h_am_term : ∀ m : ℕ, AEMeasurable (fun t ↦ ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) μ :=
      fun m ↦ ((hwK_int (Km (m + 1))).sub (hwK_int (Km m))).aestronglyMeasurable.enorm
    have h_am_sum : ∀ N : ℕ,
        AEMeasurable (fun t ↦ ∑ m ∈ Finset.range N, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) μ :=
      fun N ↦ by
        induction N with
        | zero => simp [aemeasurable_const]
        | succ N ih =>
          have h_eq' : (fun t ↦ ∑ m ∈ Finset.range (N + 1), ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) =
              fun t ↦ (∑ m ∈ Finset.range N, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) +
                ‖wK (Km (N + 1)) t - wK (Km N) t‖ₑ := by
            ext t; exact Finset.sum_range_succ _ N
          rw [h_eq']; exact ih.add (h_am_term N)
    have h_eq : ∫⁻ t, (∑' m : ℕ, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) ∂μ =
        ⨆ N : ℕ, ∫⁻ t, ∑ m ∈ Finset.range N, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ ∂μ := by
      have h_pt : (fun t ↦ ∑' m : ℕ, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) =
          fun t ↦ ⨆ N : ℕ, ∑ m ∈ Finset.range N, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ := by
        ext t; exact ENNReal.tsum_eq_iSup_nat
      rw [h_pt]
      exact lintegral_iSup' h_am_sum (Eventually.of_forall fun t N₁ N₂ h ↦
        Finset.sum_le_sum_of_subset (Finset.range_mono h))
    rw [h_eq]
    have hle : ∀ m, ∫⁻ t, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ ∂μ ≤
        ENNReal.ofReal ((1 / 2 : ℝ) ^ m) := fun m ↦ by
      have hi : Integrable (fun t ↦ wK (Km (m + 1)) t - wK (Km m) t) μ :=
        (hwK_int (Km (m + 1))).sub (hwK_int (Km m))
      rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
      exact ENNReal.ofReal_le_ofReal (hKm_step m)
    have h_sum_int : ∀ N : ℕ,
        ∫⁻ t, ∑ m ∈ Finset.range N, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ ∂μ =
          ∑ m ∈ Finset.range N, ∫⁻ t, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ ∂μ := fun N ↦ by
      induction N with
      | zero => simp
      | succ N ih =>
        have h_eq' : (fun t ↦ ∑ m ∈ Finset.range (N + 1), ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) =
            fun t ↦ (∑ m ∈ Finset.range N, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) +
              ‖wK (Km (N + 1)) t - wK (Km N) t‖ₑ := by
          ext t; exact Finset.sum_range_succ _ N
        rw [h_eq', lintegral_add_left' (h_am_sum N), ih, Finset.sum_range_succ]
    have h_bd : ∀ N : ℕ, ∫⁻ t, ∑ m ∈ Finset.range N, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ ∂μ ≤
        ENNReal.ofReal 2 := fun N ↦ by
      rw [h_sum_int N]
      calc ∑ m ∈ Finset.range N, ∫⁻ t, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ ∂μ
          ≤ ∑ m ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ m) :=
            Finset.sum_le_sum fun m _ ↦ hle m
        _ = ENNReal.ofReal (∑ m ∈ Finset.range N, (1 / 2 : ℝ) ^ m) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by
            have hsum := summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
            have hts : ∑' m : ℕ, (1 / 2 : ℝ) ^ m = 2 := by
              rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
            exact (hsum.sum_le_tsum (Finset.range N) fun _ _ ↦ by positivity).trans_eq hts)
    exact (lt_of_le_of_lt (iSup_le h_bd) ENNReal.ofReal_lt_top).ne
  have h_ae_sum : ∀ᵐ t ∂μ, Summable (fun m : ℕ ↦ ‖wK (Km (m + 1)) t - wK (Km m) t‖) := by
    have h_am_t : ∀ m : ℕ, AEMeasurable (fun t ↦ ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) μ :=
      fun m ↦ ((hwK_int (Km (m + 1))).sub (hwK_int (Km m))).aestronglyMeasurable.enorm
    have h_ae_lt : ∀ᵐ t ∂μ, (∑' m : ℕ, ‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ) < ∞ :=
      ae_lt_top' (AEMeasurable.tsum h_am_t) h_sum_lt_top
    filter_upwards [h_ae_lt] with t ht
    have h_to : (fun m : ℕ ↦ (‖wK (Km (m + 1)) t - wK (Km m) t‖ₑ).toReal) =
        fun m : ℕ ↦ ‖wK (Km (m + 1)) t - wK (Km m) t‖ := by
      ext m; simp [enorm_eq_nnnorm]
    rw [← h_to]
    exact ENNReal.summable_toReal ht.ne
  have h_ae_conv : ∀ᵐ t ∂μ, ∃ w : E, Tendsto (fun m ↦ wK (Km m) t) atTop (𝓝 w) := by
    filter_upwards [h_ae_sum] with t ht
    exact cauchySeq_tendsto_of_complete
      (cauchySeq_of_summable_dist (by simpa [dist_eq_norm, norm_sub_rev] using ht))
  let w_star : ℝ → E := fun t ↦
    if h : ∃ w : E, Tendsto (fun m ↦ wK (Km m) t) atTop (𝓝 w) then h.choose else 0
  have hw_ae_tend : ∀ᵐ t ∂μ, Tendsto (fun m ↦ wK (Km m) t) atTop (𝓝 (w_star t)) := by
    filter_upwards [h_ae_conv] with t ht
    simpa [w_star, ht] using ht.choose_spec
  have hw_star_am : AEStronglyMeasurable w_star μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun m ↦ (hwK_int (Km m)).aestronglyMeasurable)
      hw_ae_tend
  have hw_L1_e : ∀ m, ∫⁻ t, ‖w_star t - wK (Km m) t‖ₑ ∂μ ≤
      ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := fun m ↦ by
    have h_fn_bd : ∀ N : ℕ, ∫⁻ t, ‖wK (Km (m + N)) t - wK (Km m) t‖ₑ ∂μ ≤
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := fun N ↦ by
      have htri : ∀ N' : ℕ, ∀ t, ‖wK (Km (m + N')) t - wK (Km m) t‖ₑ ≤
          ∑ k ∈ Finset.range N', ‖wK (Km (m + k + 1)) t - wK (Km (m + k)) t‖ₑ := fun N' ↦ by
        induction N' with
        | zero => intro t; simp
        | succ N' ih =>
          intro t; rw [Finset.sum_range_succ, add_comm]
          have h1 : ‖wK (Km (m + N' + 1)) t - wK (Km m) t‖ₑ ≤
              ‖wK (Km (m + N')) t - wK (Km m) t‖ₑ +
              ‖wK (Km (m + N' + 1)) t - wK (Km (m + N')) t‖ₑ := by
            have := enorm_add_le (wK (Km (m + N')) t - wK (Km m) t)
              (wK (Km (m + N' + 1)) t - wK (Km (m + N')) t)
            simpa [add_comm, sub_add_sub_cancel] using this
          rw [show N' + 1 + m = m + N' + 1 by omega]
          exact h1.trans (add_le_add (ih t) le_rfl)
      calc ∫⁻ t, ‖wK (Km (m + N)) t - wK (Km m) t‖ₑ ∂μ
          ≤ ∫⁻ t, ∑ k ∈ Finset.range N, ‖wK (Km (m + k + 1)) t - wK (Km (m + k)) t‖ₑ ∂μ :=
            lintegral_mono (htri N)
        _ = ∑ k ∈ Finset.range N, ∫⁻ t, ‖wK (Km (m + k + 1)) t - wK (Km (m + k)) t‖ₑ ∂μ :=
            lintegral_finsetSum' _ fun k _ ↦
              ((hwK_int (Km (m + k + 1))).sub (hwK_int (Km (m + k)))).aestronglyMeasurable.enorm
        _ ≤ ∑ k ∈ Finset.range N, ENNReal.ofReal ((1 / 2 : ℝ) ^ (m + k)) :=
            Finset.sum_le_sum fun k _ ↦ by
              have hi : Integrable (fun t ↦ wK (Km (m + k + 1)) t - wK (Km (m + k)) t) μ :=
                (hwK_int (Km (m + k + 1))).sub (hwK_int (Km (m + k)))
              rw [← ofReal_integral_norm_eq_lintegral_enorm hi]
              exact ENNReal.ofReal_le_ofReal (hKm_step (m + k))
        _ = ENNReal.ofReal (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + k)) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity).symm
        _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hsum : Summable (fun k : ℕ ↦ (1 / 2 : ℝ) ^ (m + k)) :=
              ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ))
                (by norm_num) (by norm_num)).mul_left ((1 / 2 : ℝ) ^ m)).congr fun k ↦
                (pow_add _ _ _).symm
            calc ∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (m + k)
                ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (m + k) := hsum.sum_le_tsum _ fun _ _ ↦ by positivity
              _ = (1 / 2 : ℝ) ^ m * ∑' k : ℕ, (1 / 2 : ℝ) ^ k := by
                  rw [← tsum_mul_left]; congr 1; ext k; rw [pow_add]
              _ = 2 * (1 / 2 : ℝ) ^ m := by
                  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have h_ae_lim : ∀ᵐ t ∂μ, Filter.liminf
        (fun N : ℕ ↦ ‖wK (Km (m + N)) t - wK (Km m) t‖ₑ) atTop = ‖w_star t - wK (Km m) t‖ₑ := by
      filter_upwards [hw_ae_tend] with t hlim
      have ht := ((hlim.comp (tendsto_add_atTop_nat m)).sub
        (tendsto_const_nhds (x := wK (Km m) t))).enorm
      simpa only [Function.comp_def, Nat.add_comm] using ht.liminf_eq
    calc ∫⁻ t, ‖w_star t - wK (Km m) t‖ₑ ∂μ
        = ∫⁻ t, Filter.liminf (fun N ↦ ‖wK (Km (m + N)) t - wK (Km m) t‖ₑ) atTop ∂μ :=
          (lintegral_congr_ae h_ae_lim).symm
      _ ≤ Filter.liminf (fun N ↦ ∫⁻ t, ‖wK (Km (m + N)) t - wK (Km m) t‖ₑ ∂μ) atTop :=
          lintegral_liminf_le' fun N ↦
            ((hwK_int (Km (m + N))).sub (hwK_int (Km m))).aestronglyMeasurable.enorm
      _ ≤ ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) :=
          liminf_le_of_frequently_le' (Eventually.of_forall h_fn_bd).frequently
  have hw_star_int : Integrable w_star μ := by
    have hsub_i : Integrable (fun t ↦ w_star t - wK (Km 0) t) μ :=
      ⟨hw_star_am.sub (hwK_int (Km 0)).aestronglyMeasurable,
        lt_of_le_of_lt (hw_L1_e 0) ENNReal.ofReal_lt_top⟩
    exact (hsub_i.add (hwK_int (Km 0))).congr (Eventually.of_forall fun t ↦ by simp)
  have hw_L1_err : ∀ m, ∫ t, ‖w_star t - wK (Km m) t‖ ∂μ ≤ 2 * (1 / 2 : ℝ) ^ m := fun m ↦ by
    have hi : Integrable (fun t ↦ w_star t - wK (Km m) t) μ := hw_star_int.sub (hwK_int (Km m))
    have h2 : ENNReal.ofReal (∫ t, ‖w_star t - wK (Km m) t‖ ∂μ) ≤
        ENNReal.ofReal (2 * (1 / 2 : ℝ) ^ m) := by
      rw [ofReal_integral_norm_eq_lintegral_enorm hi]; exact hw_L1_e m
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h2
  exact ⟨Km, w_star, hKm_mono, hw_star_int, hw_ae_tend, hw_L1_err⟩

end OptimizationDynamics.OptimalControl
