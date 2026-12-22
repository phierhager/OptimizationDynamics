/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.LocallyConvex.AbsConvex
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.LocallyConvex.WeakDual

/-!
# Kakutani–Fan–Glicksberg fixed-point theorem and weak-star probability embeddings

Establishes the infinite-dimensional Kakutani–Fan–Glicksberg fixed-point theorem (`[fan1952]`,
`[glicksberg1952]`) on arbitrary Hausdorff locally convex real topological vector spaces, derived
from finite-dimensional `kakutani_fixedPoint` via open/closed absolutely convex neighborhood bases,
Minkowski gauges, and Glicksberg's simplex approximation.

Specializes to a weak-star affine homeomorphic embedding `probToWeakDual` from Borel probability
measures `ProbabilityMeasure Z` on a compact Hausdorff space with `HasOuterApproxClosed Z` into a
compact convex subset of `WeakDual ℝ C(Z, ℝ)`, yielding a closed-graph fixed-point theorem on
`ProbabilityMeasure Z` (`exists_fixed_point_probabilityMeasure`) for continuous-state mean-field
games (`20.08`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped BoundedContinuousFunction ENNReal Pointwise

namespace OptimizationDynamics

section FanGlicksberg

private theorem absConvex_gauge_continuous {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {V : Set E}
    (hV_nhds : V ∈ 𝓝 (0 : E)) (hV_abs : AbsConvex ℝ V) : Continuous (gauge V) := by
  have hV_absb : Absorbent ℝ V := absorbent_nhds_zero hV_nhds
  have hV_symm : ∀ z ∈ V, -z ∈ V := fun z hz ↦ by
    simpa using hV_abs.1 (-1 : ℝ) (by norm_num) (smul_mem_smul_set hz)
  have hgap : ∀ x y : E, |gauge V x - gauge V y| ≤ gauge V (x - y) := by
    intro x y
    rw [abs_sub_le_iff]
    refine ⟨?_, ?_⟩
    · have h1 : gauge V x ≤ gauge V (x - y) + gauge V y := by
        simpa [sub_add_cancel] using gauge_add_le hV_abs.2 hV_absb (x - y) y
      linarith
    · have h2 : gauge V y ≤ gauge V (y - x) + gauge V x := by
        simpa [sub_add_cancel] using gauge_add_le hV_abs.2 hV_absb (y - x) x
      rw [← neg_sub x y, gauge_neg hV_symm] at h2
      linarith
  rw [continuous_iff_continuousAt]
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have hsub : Tendsto (fun y : E ↦ y - x) (𝓝 x) (𝓝 0) := by
    rw [← sub_self x]
    exact tendsto_id.sub tendsto_const_nhds
  have h0 : Tendsto (fun y : E ↦ gauge V (y - x)) (𝓝 x) (𝓝 0) :=
    (tendsto_gauge_nhds_zero hV_nhds).comp hsub
  filter_upwards [h0 (Iio_mem_nhds hε)] with y hy
  rw [Real.dist_eq]
  exact lt_of_le_of_lt (hgap y x) hy

private theorem absConvex_approx_exists {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K) (hK_conv : Convex ℝ K)
    {Φ : E → Set E} (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K) (hΦ_conv : ∀ x ∈ K, Convex ℝ (Φ x))
    (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_closed : IsClosed {p : K × K | p.2.1 ∈ Φ p.1.1})
    {U : Set E} (hU_nhds : U ∈ 𝓝 (0 : E)) (hU_closed : IsClosed U) (hU_abs : AbsConvex ℝ U) :
    ∃ x ∈ K, ∃ y ∈ Φ x, y - x ∈ U := by
  obtain ⟨V, ⟨hV0, hV_open, hV_abs⟩, hVU⟩ :=
    (nhds_hasBasis_absConvex_open ℝ E).mem_iff.1 hU_nhds
  have hV_nhds : V ∈ 𝓝 (0 : E) := hV_open.mem_nhds hV0
  have hV_absb : Absorbent ℝ V := absorbent_nhds_zero hV_nhds
  have hgauge_cont : Continuous (gauge V) := absConvex_gauge_continuous hV_nhds hV_abs
  have hcov : K ⊆ ⋃ x : K, (fun y : E ↦ y - x.1) ⁻¹' V := fun y hy ↦
    mem_iUnion.mpr ⟨⟨y, hy⟩, by simpa using hV0⟩
  obtain ⟨s, hs_sub⟩ := hK_comp.elim_finite_subcover (fun x : K ↦ (fun y : E ↦ y - x.1) ⁻¹' V)
    (fun x ↦ hV_open.preimage (continuous_id.sub continuous_const)) hcov
  have hs_ne : s.Nonempty := by
    obtain ⟨y0, hy0⟩ := hK_ne
    obtain ⟨x0, hx0s, _⟩ := mem_iUnion₂.1 (hs_sub hy0)
    exact ⟨x0, hx0s⟩
  classical
  let n : ℕ := s.card
  have hn : 0 < n := Finset.card_pos.mpr hs_ne
  let e : Fin n ≃ s := s.equivFin.symm
  let p : Fin n → E := fun i ↦ (e i).1.1
  have hpK : ∀ i, p i ∈ K := fun i ↦ (e i).1.2
  let Δ : Set (Fin n → ℝ) := {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hΔ_conv : Convex ℝ Δ := by
    intro w₁ hw₁ w₂ hw₂ a b ha hb hab
    refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hw₁.1 i)) (mul_nonneg hb (hw₂.1 i)), ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      hw₁.2, hw₂.2, mul_one, hab]
  have hΔ_closed : IsClosed Δ := by
    have h0 : IsClosed {w : Fin n → ℝ | ∀ i, 0 ≤ w i} := by
      have hset : {w : Fin n → ℝ | ∀ i, 0 ≤ w i} = ⋂ i : Fin n, {w | 0 ≤ w i} := by
        ext w; simp
      rw [hset]
      exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
    exact IsClosed.inter h0
      (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i) continuous_const)
  have hΔ_comp : IsCompact Δ := by
    refine Metric.isCompact_of_isClosed_isBounded hΔ_closed ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : Fin n → ℝ)]
    refine ⟨1, fun w hw ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [Real.norm_of_nonneg (hw.1 i)]
    calc
      w i ≤ ∑ j : Fin n, w j := Finset.single_le_sum (fun j _ ↦ hw.1 j) (Finset.mem_univ i)
      _ = 1 := hw.2
  have hΔ_ne : Δ.Nonempty := by
    let i0 : Fin n := ⟨0, hn⟩
    refine ⟨Pi.single i0 1, fun i ↦ ?_, by simp⟩
    by_cases hi : i = i0
    · simp [hi]
    · simp [hi]
  let π : (Fin n → ℝ) → E := fun w ↦ ∑ i : Fin n, w i • p i
  have hπ_cont : Continuous π :=
    continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const
  have hπ_maps : ∀ w ∈ Δ, π w ∈ K := fun w hw ↦
    hK_conv.sum_mem (fun i _ ↦ hw.1 i) hw.2 fun i _ ↦ hpK i
  let ψ : Fin n → E → ℝ := fun i y ↦ max 0 (1 - gauge V (y - p i))
  have hψ_nonneg : ∀ i y, 0 ≤ ψ i y := fun _ _ ↦ le_max_left 0 _
  have hψ_sum_pos : ∀ y ∈ K, 0 < ∑ i : Fin n, ψ i y := by
    intro y hy
    obtain ⟨x0, hx0s, hx0V⟩ := mem_iUnion₂.1 (hs_sub hy)
    let i0 : Fin n := e.symm ⟨x0, hx0s⟩
    have hpi0 : p i0 = x0.1 := congrArg (fun z : s ↦ z.1.1) (e.apply_symm_apply ⟨x0, hx0s⟩)
    have hlt : gauge V (y - p i0) < 1 := by
      rw [hpi0]
      exact gauge_lt_one_of_mem_of_isOpen hV_open hx0V
    exact Finset.sum_pos' (fun i _ ↦ hψ_nonneg i y)
      ⟨i0, Finset.mem_univ i0, lt_max_of_lt_right (sub_pos.mpr hlt)⟩
  have happrox : ∀ y ∈ K, ∃ w ∈ Δ, π w - y ∈ U := by
    intro y hy
    let S : ℝ := ∑ i : Fin n, ψ i y
    have hS_pos : 0 < S := hψ_sum_pos y hy
    let w : Fin n → ℝ := fun i ↦ ψ i y / S
    have hw_simplex : w ∈ Δ := by
      refine ⟨fun i ↦ div_nonneg (hψ_nonneg i y) hS_pos.le, ?_⟩
      simp only [w, ← Finset.sum_div]
      exact div_self hS_pos.ne'
    refine ⟨w, hw_simplex, ?_⟩
    let d : Fin n → E := fun i ↦ if w i = 0 then 0 else p i - y
    have hdiff_eq : π w - y = ∑ i : Fin n, w i • d i := by
      calc
        π w - y = (∑ i : Fin n, w i • p i) - (∑ i : Fin n, w i) • y := by
          rw [hw_simplex.2, one_smul]
        _ = ∑ i : Fin n, (w i • p i - w i • y) := by
          rw [Finset.sum_smul, ← Finset.sum_sub_distrib]
        _ = ∑ i : Fin n, w i • (p i - y) :=
          Finset.sum_congr rfl fun i _ ↦ (smul_sub (w i) (p i) y).symm
        _ = ∑ i : Fin n, w i • d i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          by_cases hwi : w i = 0 <;> simp [d, hwi]
    rw [hdiff_eq]
    refine hU_abs.2.sum_mem (fun i _ ↦ hw_simplex.1 i) hw_simplex.2 fun i _ ↦ ?_
    by_cases hwi : w i = 0
    · simp only [d, hwi, ↓reduceIte]
      exact hU_abs.1.zero_mem ⟨0, hVU hV0⟩
    · simp only [d, hwi, ↓reduceIte]
      have hψ_pos : 0 < ψ i y := by
        by_contra hle
        push Not at hle
        have hψ0 : ψ i y = 0 := le_antisymm hle (hψ_nonneg i y)
        exact hwi (by simp [w, hψ0])
      have hlt : gauge V (y - p i) < 1 := by
        have hmax : ψ i y = 1 - gauge V (y - p i) := by
          simp only [ψ, max_eq_right_iff]
          by_contra hlt'
          push Not at hlt'
          have h0 : ψ i y = 0 := max_eq_left hlt'.le
          linarith
        linarith
      have hyV : y - p i ∈ V :=
        setOfPred_gauge_lt_one_subset_self hV_abs.2 hV0 hV_absb hlt
      have hneg := hU_abs.1 (-1 : ℝ) (by norm_num) (smul_mem_smul_set (hVU hyV))
      simpa [neg_sub] using hneg
  let Ψ : (Fin n → ℝ) → Set (Fin n → ℝ) := fun w ↦ {v ∈ Δ | ∃ y ∈ Φ (π w), π v - y ∈ U}
  have hΨ_maps : ∀ w ∈ Δ, Ψ w ⊆ Δ := fun _ _ _ hv ↦ hv.1
  have hΨ_conv : ∀ w ∈ Δ, Convex ℝ (Ψ w) := by
    intro w hw v₁ hv₁ v₂ hv₂ a b ha hb hab
    refine ⟨hΔ_conv hv₁.1 hv₂.1 ha hb hab, ?_⟩
    obtain ⟨y₁, hy₁Φ, hy₁U⟩ := hv₁.2
    obtain ⟨y₂, hy₂Φ, hy₂U⟩ := hv₂.2
    refine ⟨a • y₁ + b • y₂, hΦ_conv (π w) (hπ_maps w hw) hy₁Φ hy₂Φ ha hb hab, ?_⟩
    have hπ_lin : π (a • v₁ + b • v₂) = a • π v₁ + b • π v₂ := by
      simp only [π, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [add_smul, mul_smul, mul_smul]
    have hsub : π (a • v₁ + b • v₂) - (a • y₁ + b • y₂) =
        a • (π v₁ - y₁) + b • (π v₂ - y₂) := by
      rw [hπ_lin, smul_sub, smul_sub]
      abel
    rw [hsub]
    exact hU_abs.2 hy₁U hy₂U ha hb hab
  have hΨ_ne : ∀ w ∈ Δ, (Ψ w).Nonempty := by
    intro w hw
    obtain ⟨y, hyΦ⟩ := hΦ_ne (π w) (hπ_maps w hw)
    obtain ⟨v, hv_simp, hvU⟩ := happrox y (hΦ_sub (π w) (hπ_maps w hw) hyΦ)
    exact ⟨v, hv_simp, y, hyΦ, hvU⟩
  have hΨ_graph : IsClosed {z : Δ × (Fin n → ℝ) | z.2 ∈ Ψ z.1.1} := by
    have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
    have hT : IsClosed {q : (Δ × Δ) × K |
        q.2.1 ∈ Φ (π q.1.1.1) ∧ π q.1.2.1 - q.2.1 ∈ U} := by
      have h1 : IsClosed {q : (Δ × Δ) × K | q.2.1 ∈ Φ (π q.1.1.1)} := by
        let g : (Δ × Δ) × K → K × K := fun q ↦
          (⟨π q.1.1.1, hπ_maps q.1.1.1 q.1.1.2⟩, q.2)
        have hg : Continuous g := Continuous.prodMk
          ((hπ_cont.comp
            (continuous_subtype_val.comp (continuous_fst.comp continuous_fst))).subtype_mk _)
          continuous_snd
        exact hΦ_closed.preimage hg
      have h2 : IsClosed {q : (Δ × Δ) × K | π q.1.2.1 - q.2.1 ∈ U} := by
        let h : (Δ × Δ) × K → E := fun q ↦ π q.1.2.1 - q.2.1
        have hh : Continuous h :=
          (hπ_cont.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_fst))).sub
            (continuous_subtype_val.comp continuous_snd)
        exact hU_closed.preimage hh
      exact h1.inter h2
    have hproj : IsClosed {p : Δ × Δ | ∃ y : K, y.1 ∈ Φ (π p.1.1) ∧ π p.2.1 - y.1 ∈ U} := by
      convert isClosedMap_fst_of_compactSpace _ hT using 1
      ext ⟨w, v⟩
      simp [mem_image]
    let emb : Δ × Δ → Δ × (Fin n → ℝ) := fun p ↦ (p.1, p.2.1)
    have hemb : IsClosedEmbedding emb :=
      (Topology.IsClosedEmbedding.id).prodMap hΔ_closed.isClosedEmbedding_subtypeVal
    have himg : {z : Δ × (Fin n → ℝ) | z.2 ∈ Ψ z.1.1} =
        emb '' {p : Δ × Δ | ∃ y : K, y.1 ∈ Φ (π p.1.1) ∧ π p.2.1 - y.1 ∈ U} := by
      ext ⟨w, v⟩
      simp only [Ψ, mem_ofPred_eq, mem_image, Prod.exists, emb]
      constructor
      · rintro ⟨hvΔ, y, hyΦ, hyU⟩
        exact ⟨w, ⟨v, hvΔ⟩, ⟨⟨y, hΦ_sub _ (hπ_maps _ w.2) hyΦ⟩, hyΦ, hyU⟩, rfl⟩
      · rintro ⟨w', v', ⟨⟨y, _⟩, hyΦ, hyU⟩, hpair⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
        exact ⟨v'.2, y, hyΦ, hyU⟩
    rw [himg]
    exact hemb.isClosed_iff_image_isClosed.1 hproj
  obtain ⟨w, hwΔ, hwΨ⟩ := kakutani_fixedPoint hΔ_conv hΔ_comp hΔ_ne hΨ_graph hΨ_maps hΨ_conv hΨ_ne
  obtain ⟨y, hyΦ, hyU⟩ := hwΨ.2
  refine ⟨π w, hπ_maps w hwΔ, y, hyΦ, ?_⟩
  have hneg := hU_abs.1 (-1 : ℝ) (by norm_num) (smul_mem_smul_set hyU)
  simpa [neg_sub] using hneg

/-- **Kakutani–Fan–Glicksberg fixed-point theorem (`[fan1952]`, `[glicksberg1952]`).**
Let `K` be a nonempty compact convex subset of a Hausdorff locally convex real topological vector
space `E`, and let `Φ : E → Set E` have nonempty convex values inside `K` and a closed graph on
`K × K`. Then `Φ` admits a fixed point `x ∈ K` with `x ∈ Φ x`.
This differs from `[fan1952]` and `[glicksberg1952]` by reducing directly to finite-dimensional
`kakutani_fixedPoint` on standard simplices via Minkowski gauges of open/closed absolutely convex
neighborhood bases. -/
@[main_result, cite fan1952 "Theorem 1 (Fixed-point theorem in locally convex spaces)"
    (relation := adapted)]
theorem kakutani_fan_glicksberg {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [T2Space E]
    [LocallyConvexSpace ℝ E] {K : Set E} (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    (hK_conv : Convex ℝ K) {Φ : E → Set E} (hΦ_sub : ∀ x ∈ K, Φ x ⊆ K)
    (hΦ_conv : ∀ x ∈ K, Convex ℝ (Φ x)) (hΦ_ne : ∀ x ∈ K, (Φ x).Nonempty)
    (hΦ_closed : IsClosed {p : K × K | p.2.1 ∈ Φ p.1.1}) : ∃ x ∈ K, x ∈ Φ x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK_comp
  let 𝒰 : Set (Set E) := {U | U ∈ 𝓝 (0 : E) ∧ IsClosed U ∧ AbsConvex ℝ U}
  let F : 𝒰 → Set K := fun U ↦ {x : K | ∃ y : K, y.1 ∈ Φ x.1 ∧ y.1 - x.1 ∈ U.1}
  have hF_closed : ∀ U : 𝒰, IsClosed (F U) := by
    intro U
    have hT : IsClosed {p : K × K | p.2.1 ∈ Φ p.1.1 ∧ p.2.1 - p.1.1 ∈ U.1} :=
      hΦ_closed.inter (U.2.2.1.preimage
        ((continuous_subtype_val.comp continuous_snd).sub
          (continuous_subtype_val.comp continuous_fst)))
    convert isClosedMap_fst_of_compactSpace _ hT using 1
    ext x
    simp [F]
  have hF_fip : ∀ S : Finset 𝒰, (⋂ U ∈ S, F U).Nonempty := by
    intro S
    let US : Set E := ⋂ U ∈ S, U.1
    have hUS_𝒰 : US ∈ 𝒰 := by
      refine ⟨?_, ?_, ?_⟩
      · exact (Filter.biInter_finset_mem S).mpr fun U _ ↦ U.2.1
      · exact isClosed_biInter fun U _ ↦ U.2.2.1
      · exact AbsConvex.iInter₂ fun U _ ↦ U.2.2.2
    obtain ⟨x, hxK, y, hyΦ, hyU⟩ := absConvex_approx_exists hK_ne hK_comp hK_conv
      hΦ_sub hΦ_conv hΦ_ne hΦ_closed hUS_𝒰.1 hUS_𝒰.2.1 hUS_𝒰.2.2
    refine ⟨⟨x, hxK⟩, mem_iInter₂.mpr fun U hU ↦ ?_⟩
    exact ⟨⟨y, hΦ_sub x hxK hyΦ⟩, hyΦ, mem_iInter₂.1 hyU U hU⟩
  by_contra hno
  have h_inter : (⋂ U : 𝒰, F U) = ∅ := by
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx_all
    apply hno
    refine ⟨x.1, x.2, ?_⟩
    by_contra hxΦ
    have hΦx_closed_K : IsClosed {y : K | y.1 ∈ Φ x.1} :=
      hΦ_closed.preimage (Continuous.prodMk continuous_const continuous_id)
    have hΦx_comp : IsCompact (Φ x.1) := by
      have hsub : (Subtype.val '' {y : K | y.1 ∈ Φ x.1}) = Φ x.1 := by
        ext y
        simp only [mem_image, mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun hy ↦ ⟨hΦ_sub x.1 x.2 hy, hy⟩⟩
      rw [← hsub]
      exact (hΦx_closed_K.isCompact).image continuous_subtype_val
    have hΦx_closed : IsClosed (Φ x.1) := hΦx_comp.isClosed
    have hopen : IsOpen ((fun z : E ↦ x.1 + z) ⁻¹' (Φ x.1)ᶜ) :=
      hΦx_closed.isOpen_compl.preimage (continuous_const.add continuous_id)
    have hnhds : (fun z : E ↦ x.1 + z) ⁻¹' (Φ x.1)ᶜ ∈ 𝓝 (0 : E) :=
      hopen.mem_nhds (by simpa using hxΦ)
    obtain ⟨U, ⟨hU_nhds, hU_closed, hU_abs⟩, hU_sub⟩ :=
      (nhds_hasBasis_absConvex_closed ℝ E).mem_iff.1 hnhds
    obtain ⟨y, hyΦ, hyU⟩ := hx_all ⟨U, hU_nhds, hU_closed, hU_abs⟩
    have hcontra : x.1 + (y.1 - x.1) ∉ Φ x.1 := hU_sub hyU
    rw [add_sub_cancel] at hcontra
    exact hcontra hyΦ
  have hdisj : Disjoint (univ : Set K) (⋂ U : 𝒰, F U) := by
    rw [h_inter]
    exact disjoint_empty univ
  obtain ⟨S, hS⟩ := isCompact_univ.elim_finite_subfamily_closed F hF_closed hdisj
  obtain ⟨x, hx⟩ := hF_fip S
  exact hS.le_bot ⟨mem_univ x, hx⟩

end FanGlicksberg

section ProbabilityWeakDual

/-- Convex mixture `(1 - t) • μ + t • ν` of two Borel probability measures for `t ∈ [0, 1]`. -/
def probCombo {Z : Type*} [MeasurableSpace Z] (μ ν : ProbabilityMeasure Z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : ProbabilityMeasure Z :=
  ⟨ENNReal.ofReal (1 - t) • (μ : Measure Z) + ENNReal.ofReal t • (ν : Measure Z), by
    refine ⟨?_⟩
    simp only [Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    rw [← ENNReal.ofReal_add (sub_nonneg.mpr ht1) ht0]
    simp⟩

theorem probCombo_apply {Z : Type*} [MeasurableSpace Z] (μ ν : ProbabilityMeasure Z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (s : Set Z) :
    (probCombo μ ν ht0 ht1 : Measure Z) s =
      ENNReal.ofReal (1 - t) * (μ : Measure Z) s + ENNReal.ofReal t * (ν : Measure Z) s := rfl

theorem integral_probCombo {Z : Type*} [MeasurableSpace Z] (μ ν : ProbabilityMeasure Z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {f : Z → ℝ}
    (hfμ : Integrable f (μ : Measure Z)) (hfν : Integrable f (ν : Measure Z)) :
    ∫ z, f z ∂(probCombo μ ν ht0 ht1 : Measure Z) =
      (1 - t) * ∫ z, f z ∂(μ : Measure Z) + t * ∫ z, f z ∂(ν : Measure Z) := by
  change ∫ z, f z ∂(ENNReal.ofReal (1 - t) • (μ : Measure Z) +
    ENNReal.ofReal t • (ν : Measure Z)) = _
  rw [integral_add_measure (hfμ.smul_measure ENNReal.ofReal_ne_top)
      (hfν.smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (sub_nonneg.mpr ht1), ENNReal.toReal_ofReal ht0,
    smul_eq_mul, smul_eq_mul]

/-- Weak-star embedding of a Borel probability measure on a compact space `Z` into
`WeakDual ℝ C(Z, ℝ)`. -/
def probToWeakDual {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : ProbabilityMeasure Z) :
    WeakDual ℝ C(Z, ℝ) :=
  StrongDual.toWeakDual
    (LinearMap.mkContinuous
      { toFun := fun f ↦ ∫ z, f z ∂(μ : Measure Z)
        map_add' := fun f g ↦ integral_add
          (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
            (ae_of_all _ fun z ↦ ContinuousMap.norm_coe_le_norm f z))
          (Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖
            (ae_of_all _ fun z ↦ ContinuousMap.norm_coe_le_norm g z))
        map_smul' := fun c f ↦ integral_smul c (⇑f) }
      1
      (fun f ↦ by
        rw [one_mul]
        calc
          ‖∫ z, f z ∂(μ : Measure Z)‖ ≤ ∫ z, ‖f z‖ ∂(μ : Measure Z) :=
            norm_integral_le_integral_norm _
          _ ≤ ∫ _, ‖f‖ ∂(μ : Measure Z) := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
              (integrable_const _) (ae_of_all _ fun z ↦ ContinuousMap.norm_coe_le_norm f z)
          _ = ‖f‖ := by simp))

@[simp]
theorem probToWeakDual_apply {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ : ProbabilityMeasure Z) (f : C(Z, ℝ)) :
    (probToWeakDual μ) f = ∫ z, f z ∂(μ : Measure Z) := rfl

theorem probToWeakDual_continuous {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] :
    Continuous (probToWeakDual (Z := Z)) := by
  refine WeakDual.continuous_of_continuous_eval fun f ↦ ?_
  simpa using ProbabilityMeasure.continuous_integral_continuousMap (X := Z) f

theorem probToWeakDual_injective {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [HasOuterApproxClosed Z] [MeasurableSpace Z] [BorelSpace Z] :
    Function.Injective (probToWeakDual (Z := Z)) := by
  intro μ ν h
  apply ProbabilityMeasure.toMeasure_injective
  have hfm : μ.toFiniteMeasure = ν.toFiniteMeasure := by
    apply FiniteMeasure.ext_of_forall_integral_eq
    intro f
    let g : C(Z, ℝ) := (ContinuousMap.equivBoundedOfCompact Z ℝ).symm f
    have hg := congrArg (fun L : WeakDual ℝ C(Z, ℝ) ↦ L g) h
    simpa [g] using hg
  exact congrArg FiniteMeasure.toMeasure hfm

theorem probToWeakDual_probCombo {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [MeasurableSpace Z] [OpensMeasurableSpace Z] (μ ν : ProbabilityMeasure Z)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    probToWeakDual (probCombo μ ν ht0 ht1) =
      (1 - t) • probToWeakDual μ + t • probToWeakDual ν := by
  apply WeakDual.toStrongDual.injective
  ext f
  simp only [map_add, map_smul, add_apply, smul_apply,
    WeakDual.toStrongDual_apply, smul_eq_mul, probToWeakDual_apply]
  exact integral_probCombo μ ν ht0 ht1
    (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z ↦ ContinuousMap.norm_coe_le_norm f z))
    (Integrable.of_bound f.continuous.aestronglyMeasurable ‖f‖
      (ae_of_all _ fun z ↦ ContinuousMap.norm_coe_le_norm f z))

/-- **Kakutani–Fan–Glicksberg fixed-point theorem on Borel probability measures.**
On any nonempty compact Hausdorff space `Z` satisfying `HasOuterApproxClosed Z` (in particular
every compact metrizable space), any closed-graph set-valued map
`Φ : ProbabilityMeasure Z → Set (ProbabilityMeasure Z)` with nonempty mixture-convex values admits
a fixed point `μ ∈ Φ μ`.
This differs from `[glicksberg1952]` by embedding `ProbabilityMeasure Z` as a compact convex subset
of `WeakDual ℝ C(Z, ℝ)` via `probToWeakDual` and applying `kakutani_fan_glicksberg`. -/
@[main_result, cite glicksberg1952 "Theorem (Fixed-point theorem in locally convex spaces)"
    (relation := adapted)]
theorem exists_fixed_point_probabilityMeasure {Z : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [T2Space Z] [HasOuterApproxClosed Z] [Nonempty Z] [MeasurableSpace Z] [BorelSpace Z]
    {Φ : ProbabilityMeasure Z → Set (ProbabilityMeasure Z)}
    (hΦ_ne : ∀ μ, (Φ μ).Nonempty)
    (hΦ_conv : ∀ μ ν₁ ν₂, ν₁ ∈ Φ μ → ν₂ ∈ Φ μ →
      ∀ t (ht0 : 0 ≤ t) (ht1 : t ≤ 1), probCombo ν₁ ν₂ ht0 ht1 ∈ Φ μ)
    (hΦ_closed : IsClosed {p : ProbabilityMeasure Z × ProbabilityMeasure Z | p.2 ∈ Φ p.1}) :
    ∃ μ : ProbabilityMeasure Z, μ ∈ Φ μ := by
  classical
  let K : Set (WeakDual ℝ C(Z, ℝ)) := range (probToWeakDual (Z := Z))
  have hK_ne : K.Nonempty :=
    ⟨probToWeakDual (Measure.dirac (Classical.arbitrary Z)).toProbabilityMeasure, ⟨_, rfl⟩⟩
  have hK_comp : IsCompact K := by
    simpa only [K, ← image_univ] using isCompact_univ.image probToWeakDual_continuous
  have hK_conv : Convex ℝ K := by
    rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    refine ⟨probCombo μ ν hb hb1, ?_⟩
    rw [probToWeakDual_probCombo μ ν hb hb1, show a = 1 - b by linarith]
  let eqv : ProbabilityMeasure Z ≃ K := Equiv.ofInjective probToWeakDual probToWeakDual_injective
  have heqv_cont : Continuous eqv := probToWeakDual_continuous.subtype_mk _
  let e : ProbabilityMeasure Z ≃ₜ K :=
    { toEquiv := eqv
      continuous_toFun := heqv_cont
      continuous_invFun := heqv_cont.continuous_symm_of_equiv_compact_to_t2 }
  let Ψ : WeakDual ℝ C(Z, ℝ) → Set (WeakDual ℝ C(Z, ℝ)) := fun l ↦
    if h : l ∈ K then probToWeakDual '' Φ (e.symm ⟨l, h⟩) else ∅
  have hΨ_sub : ∀ l ∈ K, Ψ l ⊆ K := by
    intro l hl y hy
    simp only [Ψ, dite_eq_left, hl, mem_image] at hy
    obtain ⟨ν, _, rfl⟩ := hy
    exact ⟨ν, rfl⟩
  have hΨ_ne : ∀ l ∈ K, (Ψ l).Nonempty := by
    intro l hl
    simp only [Ψ, dite_eq_left, hl]
    obtain ⟨ν, hν⟩ := hΦ_ne (e.symm ⟨l, hl⟩)
    exact ⟨probToWeakDual ν, ν, hν, rfl⟩
  have hΨ_conv : ∀ l ∈ K, Convex ℝ (Ψ l) := by
    intro l hl
    simp only [Ψ, dite_eq_left, hl]
    rintro _ ⟨ν₁, hν₁, rfl⟩ _ ⟨ν₂, hν₂, rfl⟩ a b ha hb hab
    have hb1 : b ≤ 1 := by linarith
    refine ⟨probCombo ν₁ ν₂ hb hb1, hΦ_conv _ ν₁ ν₂ hν₁ hν₂ b hb hb1, ?_⟩
    rw [probToWeakDual_probCombo ν₁ ν₂ hb hb1, show a = 1 - b by linarith]
  have hΨ_closed : IsClosed {p : K × K | p.2.1 ∈ Ψ p.1.1} := by
    let ee : K × K ≃ₜ ProbabilityMeasure Z × ProbabilityMeasure Z :=
      e.symm.prodCongr e.symm
    have hpre : {p : K × K | p.2.1 ∈ Ψ p.1.1} =
        ee ⁻¹' {q : ProbabilityMeasure Z × ProbabilityMeasure Z | q.2 ∈ Φ q.1} := by
      ext ⟨l₁, l₂⟩
      simp only [mem_ofPred_eq, mem_preimage, ee, Homeomorph.prodCongr, Equiv.prodCongr_apply,
        Homeomorph.homeomorph_mk_coe, Prod.map_apply]
      constructor
      · intro h
        simp only [Ψ, dite_eq_left, l₁.2, mem_image] at h
        obtain ⟨ν, hν, hνeq⟩ := h
        have hνe : ν = e.symm l₂ :=
          probToWeakDual_injective (hνeq.trans (congrArg Subtype.val (e.apply_symm_apply l₂)).symm)
        simpa [hνe] using hν
      · intro h
        simp only [Ψ, dite_eq_left, l₁.2, mem_image]
        exact ⟨e.symm l₂, h, congrArg Subtype.val (e.apply_symm_apply l₂)⟩
    rw [hpre]
    exact hΦ_closed.preimage ee.continuous
  have : LocallyConvexSpace ℝ (WeakDual ℝ C(Z, ℝ)) :=
    WeakBilin.locallyConvexSpace (B := topDualPairing ℝ C(Z, ℝ))
  obtain ⟨l, hlK, hlΨ⟩ := kakutani_fan_glicksberg hK_ne hK_comp hK_conv hΨ_sub hΨ_conv hΨ_ne
    hΨ_closed
  simp only [Ψ, dite_eq_left, hlK, mem_image] at hlΨ
  obtain ⟨μ, hμΦ, hμeq⟩ := hlΨ
  have heq : μ = e.symm ⟨l, hlK⟩ :=
    probToWeakDual_injective (hμeq.trans (congrArg Subtype.val (e.apply_symm_apply ⟨l, hlK⟩)).symm)
  exact ⟨μ, by simpa [heq] using hμΦ⟩

end ProbabilityWeakDual

end OptimizationDynamics
