/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.Aumann
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Castaing
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance

/-!
# Banach-space Aumann integral and Filippov measurable selection

For integrably bounded, Effros-measurable, closed nonempty-valued correspondences into a
separable Banach space:
1. Support-function interchange: the support function of the raw Aumann integral equals the
   integral of the pointwise support functions, without requiring compact fibers or finite
   ambient measure.
2. Support characterization of the closed convex Aumann integral via Hahn–Banach separation.
3. Carathéodory composition measurability and Filippov's implicit measurable selection theorem
   on Polish spaces (both compact-contained and sigma-compact versions).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Metric TopologicalSpace
open scoped Topology

namespace OptimizationDynamics.Correspondence

section SupportInterchange

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure Ω} {M : Ω → Set E}

private lemma bddAbove_image_iff_castaing {hclosed : ∀ ω, IsClosed (M ω)}
    {hne : ∀ ω, (M ω).Nonempty} {hM : IsEffrosMeasurable M} (ξ : StrongDual ℝ E) (ω : Ω) :
    BddAbove ((fun x ↦ ξ x) '' M ω) ↔
      BddAbove (Set.range fun k ↦ ξ (castaingSeq hne hclosed hM k ω)) := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact hc ⟨_, castaingSeq_mem hne hclosed hM k ω, rfl⟩
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    rw [← closure_range_castaingSeq_eq hne hclosed hM ω] at hx
    have hcl : IsClosed {z : E | ξ z ≤ c} := isClosed_Iic.preimage ξ.continuous
    have hsub : Set.range (fun k ↦ castaingSeq hne hclosed hM k ω) ⊆ {z : E | ξ z ≤ c} := by
      rintro _ ⟨k, rfl⟩
      exact hc ⟨k, rfl⟩
    exact hcl.closure_subset_iff.mpr hsub hx

/-- Pointwise identity between the fiber support function `sSup (ξ '' M ω)` and the countable
supremum along a Castaing representation of `M`. -/
lemma sSup_image_eq_iSup_castaingSeq (hclosed : ∀ ω, IsClosed (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : IsEffrosMeasurable M) (ξ : StrongDual ℝ E) (ω : Ω) :
    sSup ((fun x ↦ ξ x) '' M ω) = ⨆ k, ξ (castaingSeq hne hclosed hM k ω) := by
  by_cases hbdd : BddAbove (Set.range fun k ↦ ξ (castaingSeq hne hclosed hM k ω))
  · have hbddM : BddAbove ((fun x ↦ ξ x) '' M ω) :=
      (bddAbove_image_iff_castaing ξ ω).mpr hbdd
    refine le_antisymm ?_ ?_
    · refine csSup_le ((hne ω).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      rw [← closure_range_castaingSeq_eq hne hclosed hM ω] at hx
      let S := ⨆ k, ξ (castaingSeq hne hclosed hM k ω)
      have hcl : IsClosed {z : E | ξ z ≤ S} := isClosed_Iic.preimage ξ.continuous
      have hsub : Set.range (fun k ↦ castaingSeq hne hclosed hM k ω) ⊆ {z : E | ξ z ≤ S} := by
        rintro _ ⟨k, rfl⟩
        exact le_ciSup hbdd k
      exact hcl.closure_subset_iff.mpr hsub hx
    · refine ciSup_le fun k ↦ ?_
      exact le_csSup hbddM ⟨_, castaingSeq_mem hne hclosed hM k ω, rfl⟩
  · have hnot : ¬ BddAbove ((fun x ↦ ξ x) '' M ω) :=
      fun h ↦ hbdd ((bddAbove_image_iff_castaing ξ ω).mp h)
    rw [Real.sSup_of_not_bddAbove hnot, Real.iSup_of_not_bddAbove hbdd]

private lemma bddAbove_image_of_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ξ : StrongDual ℝ E) {S : Set E} {c : ℝ} (hc : ∀ x ∈ S, ‖x‖ ≤ c) :
    BddAbove ((fun x ↦ ξ x) '' S) := by
  refine ⟨‖ξ‖ * c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact (Real.le_norm_self _).trans
    ((ξ.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hc x hx) (norm_nonneg ξ)))

/-- Measurability of the pointwise support function `ω ↦ sSup (ξ '' M ω)`. -/
lemma measurable_sSup_image (hclosed : ∀ ω, IsClosed (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : IsEffrosMeasurable M) (ξ : StrongDual ℝ E) :
    Measurable fun ω ↦ sSup ((fun x ↦ ξ x) '' M ω) := by
  have heq : (fun ω ↦ sSup ((fun x ↦ ξ x) '' M ω)) =
      fun ω ↦ ⨆ k, ξ (castaingSeq hne hclosed hM k ω) :=
    funext (sSup_image_eq_iSup_castaingSeq hclosed hne hM ξ)
  rw [heq]
  exact Measurable.iSup fun k ↦
    ξ.continuous.measurable.comp (measurable_castaingSeq hne hclosed hM k)

private noncomputable def castaingMaxApprox (hne : ∀ ω, (M ω).Nonempty)
    (hclosed : ∀ ω, IsClosed (M ω)) (hM : IsEffrosMeasurable M) (ξ : StrongDual ℝ E) :
    ℕ → Ω → E
  | 0, ω => castaingSeq hne hclosed hM 0 ω
  | N + 1, ω =>
      let prev := castaingMaxApprox hne hclosed hM ξ N ω
      let nxt := castaingSeq hne hclosed hM (N + 1) ω
      if ξ prev < ξ nxt then nxt else prev

private lemma measurable_castaingMaxApprox (hne : ∀ ω, (M ω).Nonempty)
    (hclosed : ∀ ω, IsClosed (M ω)) (hM : IsEffrosMeasurable M) (ξ : StrongDual ℝ E) :
    ∀ N, Measurable (castaingMaxApprox hne hclosed hM ξ N)
  | 0 => measurable_castaingSeq hne hclosed hM 0
  | N + 1 => by
      have hm_prev := measurable_castaingMaxApprox hne hclosed hM ξ N
      have hm_nxt := measurable_castaingSeq hne hclosed hM (N + 1)
      have hset : MeasurableSet {ω | ξ (castaingMaxApprox hne hclosed hM ξ N ω) <
          ξ (castaingSeq hne hclosed hM (N + 1) ω)} :=
        measurableSet_lt (ξ.continuous.measurable.comp hm_prev)
          (ξ.continuous.measurable.comp hm_nxt)
      exact Measurable.ite hset hm_nxt hm_prev

private lemma castaingMaxApprox_mem (hne : ∀ ω, (M ω).Nonempty)
    (hclosed : ∀ ω, IsClosed (M ω)) (hM : IsEffrosMeasurable M) (ξ : StrongDual ℝ E) :
    ∀ N ω, castaingMaxApprox hne hclosed hM ξ N ω ∈ M ω
  | 0, ω => castaingSeq_mem hne hclosed hM 0 ω
  | N + 1, ω => by
      dsimp only [castaingMaxApprox]
      split_ifs
      · exact castaingSeq_mem hne hclosed hM (N + 1) ω
      · exact castaingMaxApprox_mem hne hclosed hM ξ N ω

private lemma le_castaingMaxApprox (hne : ∀ ω, (M ω).Nonempty)
    (hclosed : ∀ ω, IsClosed (M ω)) (hM : IsEffrosMeasurable M) (ξ : StrongDual ℝ E) :
    ∀ N k ω, k ≤ N →
      ξ (castaingSeq hne hclosed hM k ω) ≤ ξ (castaingMaxApprox hne hclosed hM ξ N ω)
  | 0, k, ω, hk => by
      obtain rfl := Nat.le_zero.mp hk
      exact le_rfl
  | N + 1, k, ω, hk => by
      dsimp only [castaingMaxApprox]
      rcases Nat.lt_or_eq_of_le hk with hlt | rfl
      · have hprev := le_castaingMaxApprox hne hclosed hM ξ N k ω (Nat.lt_succ_iff.mp hlt)
        split_ifs with hlt2
        · exact hprev.trans hlt2.le
        · exact hprev
      · split_ifs with hlt2
        · exact le_rfl
        · exact not_lt.mp hlt2

private lemma castaingMaxApprox_mono (hne : ∀ ω, (M ω).Nonempty)
    (hclosed : ∀ ω, IsClosed (M ω)) (hM : IsEffrosMeasurable M) (ξ : StrongDual ℝ E)
    (N : ℕ) (ω : Ω) :
    ξ (castaingMaxApprox hne hclosed hM ξ N ω) ≤
      ξ (castaingMaxApprox hne hclosed hM ξ (N + 1) ω) := by
  dsimp only [castaingMaxApprox]
  split_ifs with hlt
  · exact hlt.le
  · exact le_rfl

/-- **Banach-space Aumann support-function interchange** ([aumann1965]). For an integrably
bounded, Effros-measurable, closed nonempty-valued correspondence `M` into a separable Banach
space `E`, the pointwise support function `ω ↦ sSup (ξ '' M ω)` is integrable and its integral
equals the support function `sSup (ξ '' aumannIntegral μ M)` of the raw Aumann integral. -/
@[main_result, cite aumann1965 "Section 4, Support-function interchange for the Aumann integral"]
theorem aumannIntegral_support_eq_integral_iSup (hclosed : ∀ ω, IsClosed (M ω))
    (hne : ∀ ω, (M ω).Nonempty) (hM : IsEffrosMeasurable M) (hb : IsIntegrablyBounded μ M)
    (ξ : StrongDual ℝ E) :
    Integrable (fun ω ↦ sSup ((fun x ↦ ξ x) '' M ω)) μ ∧
      sSup ((fun y ↦ ξ y) '' aumannIntegral μ M) =
        ∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ := by
  obtain ⟨b, hb_int, hb_ae⟩ := (isIntegrablyBounded_iff_exists_integrable_bound hM).mp hb
  have hmeas := measurable_sSup_image hclosed hne hM ξ
  have hs_bound : ∀ᵐ ω ∂μ, ‖sSup ((fun x ↦ ξ x) '' M ω)‖ ≤ ‖‖ξ‖ * b ω‖ := by
    filter_upwards [hb_ae] with ω hω
    have hbdd := bddAbove_image_of_norm_le ξ hω
    have hlow : -(‖ξ‖ * b ω) ≤ sSup ((fun x ↦ ξ x) '' M ω) := by
      have h0 : -(‖ξ‖ * b ω) ≤ ξ (castaingSeq hne hclosed hM 0 ω) := by
        have hle := (Real.le_norm_self _).trans (ξ.le_opNorm (-castaingSeq hne hclosed hM 0 ω))
        rw [map_neg, norm_neg] at hle
        have hbx := hω _ (castaingSeq_mem hne hclosed hM 0 ω)
        linarith [mul_le_mul_of_nonneg_left hbx (norm_nonneg ξ)]
      exact h0.trans (le_csSup hbdd ⟨_, castaingSeq_mem hne hclosed hM 0 ω, rfl⟩)
    have hupp : sSup ((fun x ↦ ξ x) '' M ω) ≤ ‖ξ‖ * b ω := by
      refine csSup_le ((hne ω).image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact (Real.le_norm_self _).trans
        ((ξ.le_opNorm x).trans (mul_le_mul_of_nonneg_left (hω x hx) (norm_nonneg ξ)))
    rw [Real.norm_eq_abs, abs_le]
    refine ⟨(neg_le_neg (le_abs_self _)).trans hlow, hupp.trans (le_abs_self _)⟩
  have hs_int : Integrable (fun ω ↦ sSup ((fun x ↦ ξ x) '' M ω)) μ :=
    (hb_int.const_mul ‖ξ‖).mono hmeas.aestronglyMeasurable hs_bound
  have h0_mem : ∫ ω, castaingSeq hne hclosed hM 0 ω ∂μ ∈ aumannIntegral μ M := by
    have hm0 :=
      (measurable_castaingSeq hne hclosed hM 0).stronglyMeasurable.aestronglyMeasurable (μ := μ)
    have hint0 := hb.integrable hm0 (Eventually.of_forall (castaingSeq_mem hne hclosed hM 0))
    exact ⟨_, ⟨hint0, Eventually.of_forall (castaingSeq_mem hne hclosed hM 0)⟩, rfl⟩
  have h_le : ∀ y ∈ aumannIntegral μ M, ξ y ≤ ∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ := by
    rintro y ⟨f, hf, rfl⟩
    change ξ (∫ ω, f ω ∂μ) ≤ ∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ
    rw [← ξ.integral_comp_comm hf.1]
    refine integral_mono_ae (ξ.integrable_comp hf.1) hs_int ?_
    filter_upwards [hf.2, hb_ae] with ω hfmω hω
    exact le_csSup (bddAbove_image_of_norm_le ξ hω) ⟨f ω, hfmω, rfl⟩
  have hupper : sSup ((fun y ↦ ξ y) '' aumannIntegral μ M) ≤
      ∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ := by
    refine csSup_le ⟨_, _, h0_mem, rfl⟩ ?_
    rintro _ ⟨y, hy, rfl⟩
    exact h_le y hy
  have hbdd_aum : BddAbove ((fun y ↦ ξ y) '' aumannIntegral μ M) := by
    refine ⟨∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact h_le y hy
  let fN : ℕ → Ω → E := castaingMaxApprox hne hclosed hM ξ
  have hfN_int : ∀ N, Integrable (fN N) μ := fun N ↦
    hb.integrable
      (measurable_castaingMaxApprox hne hclosed hM ξ N).stronglyMeasurable.aestronglyMeasurable
      (Eventually.of_forall (castaingMaxApprox_mem hne hclosed hM ξ N))
  have hF_meas : ∀ N, AEStronglyMeasurable (fun ω ↦ ξ (fN N ω)) μ :=
    fun N ↦ (ξ.integrable_comp (hfN_int N)).aestronglyMeasurable
  have hF_dom : ∀ N, ∀ᵐ ω ∂μ, ‖ξ (fN N ω)‖ ≤ ‖ξ‖ * b ω := by
    intro N
    filter_upwards [hb_ae] with ω hω
    exact (ξ.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hω _ (castaingMaxApprox_mem hne hclosed hM ξ N ω))
        (norm_nonneg ξ))
  have hF_tend : ∀ᵐ ω ∂μ, Tendsto (fun N ↦ ξ (fN N ω)) atTop
      (𝓝 (sSup ((fun x ↦ ξ x) '' M ω))) := by
    filter_upwards [hb_ae] with ω hω
    have hbdd := bddAbove_image_of_norm_le ξ hω
    have h_mono : Monotone fun N ↦ ξ (fN N ω) :=
      monotone_nat_of_le_succ fun N ↦ castaingMaxApprox_mono hne hclosed hM ξ N ω
    have h_le_s : ∀ N, ξ (fN N ω) ≤ sSup ((fun x ↦ ξ x) '' M ω) := fun N ↦
      le_csSup hbdd ⟨_, castaingMaxApprox_mem hne hclosed hM ξ N ω, rfl⟩
    have h_sup : ⨆ N, ξ (fN N ω) = sSup ((fun x ↦ ξ x) '' M ω) := by
      refine le_antisymm (ciSup_le h_le_s) ?_
      rw [sSup_image_eq_iSup_castaingSeq hclosed hne hM ξ ω]
      refine ciSup_le fun k ↦ ?_
      exact (le_castaingMaxApprox hne hclosed hM ξ k k ω le_rfl).trans
        (le_ciSup ⟨_, Set.forall_mem_range.mpr h_le_s⟩ k)
    rw [← h_sup]
    exact tendsto_atTop_ciSup h_mono ⟨_, Set.forall_mem_range.mpr h_le_s⟩
  have h_lim : Tendsto (fun N ↦ ∫ ω, ξ (fN N ω) ∂μ) atTop
      (𝓝 (∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ ‖ξ‖ * b ω) hF_meas
      (hb_int.const_mul ‖ξ‖) hF_dom hF_tend
  have h_each : ∀ N, ∫ ω, ξ (fN N ω) ∂μ ≤ sSup ((fun y ↦ ξ y) '' aumannIntegral μ M) := by
    intro N
    rw [ξ.integral_comp_comm (hfN_int N)]
    exact le_csSup hbdd_aum ⟨_, ⟨fN N, ⟨hfN_int N,
      Eventually.of_forall (castaingMaxApprox_mem hne hclosed hM ξ N)⟩, rfl⟩, rfl⟩
  have hlower : ∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ ≤ sSup ((fun y ↦ ξ y) '' aumannIntegral μ M) :=
    le_of_tendsto_of_tendsto' h_lim tendsto_const_nhds h_each
  exact ⟨hs_int, le_antisymm hupper hlower⟩

/-- **Support characterization of the closed Aumann integral** ([aumann1965]). When `M` has
almost everywhere convex closed nonempty values and is integrably bounded into a separable Banach
space `E`, a point `y` belongs to `closure (aumannIntegral μ M)` iff it is bounded by the
integral of the pointwise support function against every continuous linear functional
`ξ : StrongDual ℝ E`. -/
@[main_result, cite aumann1965 "Section 4, Support characterization of the closed Aumann integral"]
theorem mem_closure_aumannIntegral_iff_support (hconv : ∀ᵐ ω ∂μ, Convex ℝ (M ω))
    (hclosed : ∀ ω, IsClosed (M ω)) (hne : ∀ ω, (M ω).Nonempty) (hM : IsEffrosMeasurable M)
    (hb : IsIntegrablyBounded μ M) (y : E) :
    y ∈ closure (aumannIntegral μ M) ↔
      ∀ ξ : StrongDual ℝ E, ξ y ≤ ∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ := by
  constructor
  · intro hy ξ
    have hs_eq := (aumannIntegral_support_eq_integral_iSup hclosed hne hM hb ξ).2
    rw [← hs_eq]
    have hmem : ξ y ∈ closure ((fun z ↦ ξ z) '' aumannIntegral μ M) :=
      image_closure_subset_closure_image ξ.continuous ⟨y, hy, rfl⟩
    have hsub : closure ((fun z ↦ ξ z) '' aumannIntegral μ M) ⊆
        Set.Iic (sSup ((fun z ↦ ξ z) '' aumannIntegral μ M)) := by
      refine isClosed_Iic.closure_subset_iff.mpr ?_
      rintro _ ⟨z, hz, rfl⟩
      have hbdd : BddAbove ((fun z ↦ ξ z) '' aumannIntegral μ M) := by
        obtain ⟨b, _, hb_ae⟩ := (isIntegrablyBounded_iff_exists_integrable_bound hM).mp hb
        have hs_int := (aumannIntegral_support_eq_integral_iSup hclosed hne hM hb ξ).1
        refine ⟨∫ ω, sSup ((fun x ↦ ξ x) '' M ω) ∂μ, ?_⟩
        rintro _ ⟨w, ⟨f, hf, rfl⟩, rfl⟩
        change ξ (∫ ω, f ω ∂μ) ≤ _
        rw [← ξ.integral_comp_comm hf.1]
        refine integral_mono_ae (ξ.integrable_comp hf.1) hs_int ?_
        filter_upwards [hf.2, hb_ae] with ω hfmω hω
        exact le_csSup (bddAbove_image_of_norm_le ξ hω) ⟨f ω, hfmω, rfl⟩
      exact le_csSup hbdd ⟨z, hz, rfl⟩
    exact hsub hmem
  · intro hy
    by_contra hnot
    obtain ⟨ξ, u, ha, hyu⟩ := geometric_hahn_banach_closed_point
      (convex_aumannIntegral hconv).closure isClosed_closure hnot
    have hm0 :=
      (measurable_castaingSeq hne hclosed hM 0).stronglyMeasurable.aestronglyMeasurable (μ := μ)
    have hint0 := hb.integrable hm0 (Eventually.of_forall (castaingSeq_mem hne hclosed hM 0))
    have h0_mem : ∫ ω, castaingSeq hne hclosed hM 0 ω ∂μ ∈ aumannIntegral μ M :=
      ⟨_, ⟨hint0, Eventually.of_forall (castaingSeq_mem hne hclosed hM 0)⟩, rfl⟩
    have hsup_le : sSup ((fun z ↦ ξ z) '' aumannIntegral μ M) ≤ u := by
      refine csSup_le ⟨_, _, h0_mem, rfl⟩ ?_
      rintro _ ⟨a, ha_mem, rfl⟩
      exact (ha a (subset_closure ha_mem)).le
    have hs_eq := (aumannIntegral_support_eq_integral_iSup hclosed hne hM hb ξ).2
    have hcontra := hy ξ
    rw [← hs_eq] at hcontra
    linarith

end SupportInterchange

section FilippovSelection

/-- **Carathéodory composition measurability.** If `f : Ω → X → Y` is measurable in `ω` and
continuous in `x`, with `X` separable metric and `Y` Borel metrizable, then `ω ↦ f ω (u ω)`
is measurable whenever `u : Ω → X` is measurable. -/
lemma measurable_caratheodory_comp {Ω X Y : Type*} [MeasurableSpace Ω]
    [MetricSpace X] [SeparableSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    [TopologicalSpace Y] [PseudoMetrizableSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {f : Ω → X → Y} (hf_meas : ∀ x, Measurable fun ω ↦ f ω x)
    (hf_cont : ∀ ω, Continuous (f ω)) {u : Ω → X} (hu : Measurable u) :
    Measurable fun ω ↦ f ω (u ω) := by
  rcases isEmpty_or_nonempty Ω with _ | ⟨⟨ω₀⟩⟩
  · exact measurable_of_empty _
  · have : Nonempty X := ⟨u ω₀⟩
    obtain ⟨d, hd⟩ := exists_dense_seq X
    classical
    let idx : ℕ → X → ℕ := fun n x ↦
      Nat.find (Metric.mem_closure_range_iff.mp (hd x) ((n + 1 : ℝ)⁻¹) (by positivity))
    have hidx_meas : ∀ n m : ℕ, MeasurableSet {x : X | idx n x = m} := by
      intro n m
      have heq : {x : X | idx n x = m} =
          Metric.ball (d m) (n + 1 : ℝ)⁻¹ ∩
            (⋃ j < m, Metric.ball (d j) (n + 1 : ℝ)⁻¹)ᶜ := by
        ext x
        simp only [idx, mem_ofPred_eq, mem_inter_iff, mem_compl_iff, mem_iUnion, exists_prop,
          Metric.mem_ball, Nat.find_eq_iff, not_exists, not_and]
      rw [heq]
      refine Metric.isOpen_ball.measurableSet.inter ?_
      exact (MeasurableSet.iUnion fun j ↦
        MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet).compl
    let g : ℕ → Ω → Y := fun n ω ↦ f ω (d (idx n (u ω)))
    have hg_meas : ∀ n, Measurable (g n) := by
      intro n S hS
      have hpre : g n ⁻¹' S =
          ⋃ m : ℕ, (u ⁻¹' {x : X | idx n x = m}) ∩ ((fun ω ↦ f ω (d m)) ⁻¹' S) := by
        ext ω
        simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq, g]
        exact ⟨fun h ↦ ⟨idx n (u ω), rfl, h⟩, fun ⟨m, hm, hmem⟩ ↦ hm ▸ hmem⟩
      rw [hpre]
      exact MeasurableSet.iUnion fun m ↦ (hu (hidx_meas n m)).inter ((hf_meas (d m)) hS)
    have hg_tend : ∀ ω, Tendsto (fun n ↦ g n ω) atTop (𝓝 (f ω (u ω))) := by
      intro ω
      have hu_tend : Tendsto (fun n ↦ d (idx n (u ω))) atTop (𝓝 (u ω)) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
        refine ⟨N, fun n hn ↦ ?_⟩
        have hspec : dist (u ω) (d (idx n (u ω))) < (n + 1 : ℝ)⁻¹ :=
          Nat.find_spec (Metric.mem_closure_range_iff.mp (hd (u ω)) ((n + 1 : ℝ)⁻¹) (by positivity))
        rw [dist_comm] at hspec
        have hinv : (n + 1 : ℝ)⁻¹ ≤ (N + 1 : ℝ)⁻¹ := by
          rw [inv_eq_one_div, inv_eq_one_div]
          exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hn)
        rw [one_div] at hN
        exact hspec.trans (hinv.trans_lt hN)
      exact (hf_cont ω).continuousAt.tendsto.comp hu_tend
    exact measurable_of_tendsto_metrizable hg_meas (tendsto_pi_nhds.mpr hg_tend)

private lemma isEffrosMeasurable_preimage_eq_of_exhaustion {Ω X Y : Type*}
    [MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {M : Ω → Set X} (hclosed : ∀ ω, IsClosed (M ω)) (hne : ∀ ω, (M ω).Nonempty)
    (hM : IsEffrosMeasurable M) {f : Ω → X → Y}
    (hf_meas : ∀ x, Measurable fun ω ↦ f ω x) (hf_cont : ∀ ω, Continuous (f ω))
    {y : Ω → Y} (hy_meas : Measurable y)
    (hexh : ∀ U : Set X, IsOpen U →
      ∃ C : ℕ → Set X, (∀ m, IsCompact (C m)) ∧ (∀ m, C m ⊆ U) ∧
        (∀ ω, M ω ∩ U ⊆ ⋃ m, C m)) :
    IsEffrosMeasurable (fun ω ↦ {x ∈ M ω | f ω x = y ω}) := by
  intro U hU
  obtain ⟨C, hC_comp, hC_sub, hC_cov⟩ := hexh U hU
  let K : Ω → Set X := fun ω ↦ {x ∈ M ω | f ω x = y ω}
  have h_union : {ω | (K ω ∩ U).Nonempty} = ⋃ m : ℕ, {ω | (K ω ∩ C m).Nonempty} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · rintro ⟨x, ⟨hxM, hfx⟩, hxU⟩
      obtain ⟨m, hm⟩ := mem_iUnion.mp (hC_cov ω ⟨hxM, hxU⟩)
      exact ⟨m, x, ⟨hxM, hfx⟩, hm⟩
    · rintro ⟨m, x, hxK, hxC⟩
      exact ⟨x, hxK, hC_sub m hxC⟩
  rw [h_union]
  refine MeasurableSet.iUnion fun m ↦ ?_
  by_cases hm_ne : (C m).Nonempty
  · let σ := castaingSeq hne hclosed hM
    have hσ_meas : ∀ j, Measurable (σ j) := measurable_castaingSeq hne hclosed hM
    have h_char : {ω | (K ω ∩ C m).Nonempty} =
        ⋂ k : ℕ, ⋃ j : ℕ, {ω | Metric.infDist (σ j ω) (C m) < (k + 1 : ℝ)⁻¹ ∧
          dist (f ω (σ j ω)) (y ω) < (k + 1 : ℝ)⁻¹} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      constructor
      · rintro ⟨x, ⟨hxM, hfx⟩, hxC⟩ k
        set r : ℝ := (k + 1 : ℝ)⁻¹
        have hr : 0 < r := by positivity
        obtain ⟨δ, hδ, hδ_spec⟩ := Metric.continuousAt_iff.mp (hf_cont ω).continuousAt r hr
        have hx_cl : x ∈ closure (Set.range fun j ↦ σ j ω) := by
          rw [closure_range_castaingSeq_eq hne hclosed hM ω]
          exact hxM
        obtain ⟨j, hj⟩ := Metric.mem_closure_range_iff.mp hx_cl (min δ r) (lt_min hδ hr)
        refine ⟨j, ?_, ?_⟩
        · exact (Metric.infDist_le_dist_of_mem hxC).trans_lt
            (by rw [dist_comm]; exact hj.trans_le (min_le_right _ _))
        · rw [← hfx]
          exact hδ_spec (by rw [dist_comm]; exact hj.trans_le (min_le_left _ _))
      · intro hω
        choose j hj using hω
        have h_c : ∀ k : ℕ, ∃ c ∈ C m, dist (σ (j k) ω) c < (k + 1 : ℝ)⁻¹ :=
          fun k ↦ (Metric.infDist_lt_iff hm_ne).mp (hj k).1
        choose c hc_mem hc_dist using h_c
        obtain ⟨x, hxC, φ, hφ_mono, hx_lim⟩ := (hC_comp m).isSeqCompact hc_mem
        have hσ_lim : Tendsto (fun k ↦ σ (j (φ k)) ω) atTop (𝓝 x) := by
          rw [Metric.tendsto_atTop] at hx_lim ⊢
          intro ε hε
          obtain ⟨K₁, hK₁⟩ := hx_lim (ε / 2) (half_pos hε)
          obtain ⟨K₂, hK₂⟩ := exists_nat_one_div_lt (half_pos hε)
          refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
          have h1 : dist (σ (j (φ k)) ω) (c (φ k)) < ε / 2 := by
            have hk2 : K₂ ≤ φ k := (le_max_right K₁ K₂).trans (hk.trans (hφ_mono.id_le k))
            have hinv : (φ k + 1 : ℝ)⁻¹ ≤ (K₂ + 1 : ℝ)⁻¹ := by
              rw [inv_eq_one_div, inv_eq_one_div]
              exact one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.succ_le_succ hk2)
            rw [one_div] at hK₂
            exact (hc_dist (φ k)).trans (hinv.trans_lt hK₂)
          have h2 : dist (c (φ k)) x < ε / 2 := hK₁ k ((le_max_left K₁ K₂).trans hk)
          exact (dist_triangle _ _ _).trans_lt (by linarith)
        have hxM : x ∈ M ω :=
          (hclosed ω).mem_of_tendsto hσ_lim
            (Eventually.of_forall fun k ↦ castaingSeq_mem hne hclosed hM _ ω)
        have hf_lim1 : Tendsto (fun k ↦ f ω (σ (j (φ k)) ω)) atTop (𝓝 (f ω x)) :=
          (hf_cont ω).continuousAt.tendsto.comp hσ_lim
        have hf_lim2 : Tendsto (fun k ↦ f ω (σ (j (φ k)) ω)) atTop (𝓝 (y ω)) := by
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt hε
          refine ⟨K₁, fun k hk ↦ ?_⟩
          have hk1 : K₁ ≤ φ k := hk.trans (hφ_mono.id_le k)
          have hinv : (φ k + 1 : ℝ)⁻¹ ≤ (K₁ + 1 : ℝ)⁻¹ := by
            rw [inv_eq_one_div, inv_eq_one_div]
            exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hk1)
          rw [one_div] at hK₁
          exact (hj (φ k)).2.trans (hinv.trans_lt hK₁)
        have hfxy : f ω x = y ω := tendsto_nhds_unique hf_lim1 hf_lim2
        exact ⟨x, ⟨hxM, hfxy⟩, hxC⟩
    rw [h_char]
    refine MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun j ↦ ?_
    have hm1 : MeasurableSet {ω | Metric.infDist (σ j ω) (C m) < (k + 1 : ℝ)⁻¹} :=
      measurableSet_lt ((Metric.continuous_infDist_pt _).measurable.comp (hσ_meas j))
        measurable_const
    have hfσ : Measurable fun ω ↦ f ω (σ j ω) :=
      measurable_caratheodory_comp hf_meas hf_cont (hσ_meas j)
    have hdist_meas : Measurable fun ω ↦ dist (f ω (σ j ω)) (y ω) :=
      continuous_dist.measurable.comp (hfσ.prodMk hy_meas)
    have hm2 : MeasurableSet {ω | dist (f ω (σ j ω)) (y ω) < (k + 1 : ℝ)⁻¹} :=
      measurableSet_lt hdist_meas measurable_const
    exact hm1.inter hm2
  · have h_empty : {ω | (K ω ∩ C m).Nonempty} = ∅ := by
      ext ω
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
      rintro ⟨x, _, hxC⟩
      exact hm_ne ⟨x, hxC⟩
    rw [h_empty]
    exact MeasurableSet.empty

private lemma closed_inter_compact_exhaustion {X : Type*} [MetricSpace X]
    {K₀ U : Set X} (hK₀ : IsCompact K₀) (hU : IsOpen U) :
    ∃ C : ℕ → Set X, (∀ m, IsCompact (C m)) ∧ (∀ m, C m ⊆ U) ∧ K₀ ∩ U ⊆ ⋃ m, C m := by
  by_cases hUc : Uᶜ.Nonempty
  · refine ⟨fun k ↦ K₀ ∩ {x | (k + 1 : ℝ)⁻¹ ≤ Metric.infDist x Uᶜ}, fun k ↦ ?_, fun k x hx ↦ ?_,
      fun x hx ↦ ?_⟩
    · have hcl : IsClosed {x : X | (k + 1 : ℝ)⁻¹ ≤ Metric.infDist x Uᶜ} :=
        isClosed_Ici.preimage (Metric.continuous_infDist_pt _)
      exact hK₀.inter_right hcl
    · by_contra hxU
      have h0 : Metric.infDist x Uᶜ = 0 := Metric.infDist_zero_of_mem hxU
      have hpos : (0 : ℝ) < (k + 1 : ℝ)⁻¹ := by positivity
      have hx2 : (k + 1 : ℝ)⁻¹ ≤ Metric.infDist x Uᶜ := hx.2
      linarith
    · have hx_not : x ∉ closure Uᶜ := by
        rw [hU.isClosed_compl.closure_eq, mem_compl_iff, not_not]
        exact hx.2
      have hpos : 0 < Metric.infDist x Uᶜ := (Metric.infDist_pos_iff_notMem_closure hUc).mp hx_not
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
      rw [one_div] at hk
      exact mem_iUnion.mpr ⟨k, hx.1, hk.le⟩
  · have hUuniv : U = univ := by
      rw [not_nonempty_iff_eq_empty, compl_empty_iff] at hUc
      exact hUc
    exact ⟨fun _ ↦ K₀, fun _ ↦ hK₀, fun _ x _ ↦ hUuniv ▸ mem_univ x,
      fun x hx ↦ mem_iUnion.mpr ⟨0, hx.1⟩⟩

/-- **Filippov measurable selection theorem (compactly contained fibers)** ([filippov1967]). Let
`M : Ω → Set X` be an Effros-measurable closed nonempty correspondence contained in a fixed
compact set `K₀` of a Polish Borel space `X` (without assuming `X` is `σ`-compact), and let
`f : Ω → X → Y` be Carathéodory into a separable metric Borel space `Y`. For any measurable
`y : Ω → Y` with `∀ ω, y ω ∈ f ω '' M ω`, there is a measurable selection `u : Ω → X` with
`u ω ∈ M ω` and `f ω (u ω) = y ω` for all `ω`. -/
@[main_result, cite filippov1967 "Lemma 1, Filippov implicit measurable selection (compact fibers)"]
theorem filippov_measurable_selection_of_compact {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {M : Ω → Set X} (hclosed : ∀ ω, IsClosed (M ω)) (hne : ∀ ω, (M ω).Nonempty)
    (hM : IsEffrosMeasurable M) {K₀ : Set X} (hK₀ : IsCompact K₀) (hsub : ∀ ω, M ω ⊆ K₀)
    {f : Ω → X → Y} (hf_meas : ∀ x, Measurable fun ω ↦ f ω x) (hf_cont : ∀ ω, Continuous (f ω))
    {y : Ω → Y} (hy_meas : Measurable y) (hy_mem : ∀ ω, y ω ∈ f ω '' M ω) :
    ∃ u : Ω → X, Measurable u ∧ ∀ ω, u ω ∈ M ω ∧ f ω (u ω) = y ω := by
  let := upgradeIsCompletelyMetrizable X
  let K : Ω → Set X := fun ω ↦ {x ∈ M ω | f ω x = y ω}
  have hK_closed : ∀ ω, IsClosed (K ω) := fun ω ↦
    (hclosed ω).inter ((isClosed_singleton (x := y ω)).preimage (hf_cont ω))
  have hK_ne : ∀ ω, (K ω).Nonempty := fun ω ↦ by
    obtain ⟨x, hxM, hfx⟩ := hy_mem ω
    exact ⟨x, hxM, hfx⟩
  have hK_meas : IsEffrosMeasurable K := by
    refine isEffrosMeasurable_preimage_eq_of_exhaustion hclosed hne hM hf_meas hf_cont hy_meas ?_
    intro U hU
    obtain ⟨C, hCc, hCu, hCcov⟩ := closed_inter_compact_exhaustion hK₀ hU
    exact ⟨C, hCc, hCu, fun ω _ hx ↦ hCcov ⟨hsub ω hx.1, hx.2⟩⟩
  exact exists_measurable_forall_mem hK_closed hK_ne hK_meas

/-- **Filippov measurable selection theorem (σ-compact Polish spaces)** ([filippov1967]). Let
`M : Ω → Set X` be an Effros-measurable closed nonempty correspondence into a `σ`-compact Polish
Borel space `X`, and let `f : Ω → X → Y` be Carathéodory into a separable metric Borel space `Y`.
For any measurable `y : Ω → Y` with `∀ ω, y ω ∈ f ω '' M ω`, there is a measurable selection
`u : Ω → X` with `u ω ∈ M ω` and `f ω (u ω) = y ω` for all `ω`. -/
@[main_result, cite filippov1967 "Theorem 1, Filippov implicit measurable selection theorem"]
theorem filippov_measurable_selection {Ω X Y : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [SigmaCompactSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {M : Ω → Set X} (hclosed : ∀ ω, IsClosed (M ω)) (hne : ∀ ω, (M ω).Nonempty)
    (hM : IsEffrosMeasurable M) {f : Ω → X → Y}
    (hf_meas : ∀ x, Measurable fun ω ↦ f ω x) (hf_cont : ∀ ω, Continuous (f ω))
    {y : Ω → Y} (hy_meas : Measurable y) (hy_mem : ∀ ω, y ω ∈ f ω '' M ω) :
    ∃ u : Ω → X, Measurable u ∧ ∀ ω, u ω ∈ M ω ∧ f ω (u ω) = y ω := by
  let := upgradeIsCompletelyMetrizable X
  let K : Ω → Set X := fun ω ↦ {x ∈ M ω | f ω x = y ω}
  have hK_closed : ∀ ω, IsClosed (K ω) := fun ω ↦
    (hclosed ω).inter ((isClosed_singleton (x := y ω)).preimage (hf_cont ω))
  have hK_ne : ∀ ω, (K ω).Nonempty := fun ω ↦ by
    obtain ⟨x, hxM, hfx⟩ := hy_mem ω
    exact ⟨x, hxM, hfx⟩
  have hK_meas : IsEffrosMeasurable K := by
    refine isEffrosMeasurable_preimage_eq_of_exhaustion hclosed hne hM hf_meas hf_cont hy_meas ?_
    intro U hU
    choose C hCc hCu hCcov using fun m : ℕ ↦
      closed_inter_compact_exhaustion (isCompact_compactCovering X m) hU
    refine ⟨fun p ↦ C p.unpair.1 p.unpair.2, fun p ↦ hCc _ _, fun p ↦ hCu _ _, fun ω x hx ↦ ?_⟩
    obtain ⟨m, hm⟩ := mem_iUnion.mp ((iUnion_compactCovering X).symm ▸ mem_univ x)
    obtain ⟨k, hk⟩ := mem_iUnion.mp (hCcov m ⟨hm, hx.2⟩)
    refine mem_iUnion.mpr ⟨Nat.pair m k, ?_⟩
    simpa [Nat.unpair_pair] using hk
  exact exists_measurable_forall_mem hK_closed hK_ne hK_meas

end FilippovSelection

end OptimizationDynamics.Correspondence
