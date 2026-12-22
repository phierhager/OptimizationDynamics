/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Geometry.Simplex.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Real.Sqrt

/-!
# The Fan–Glicksberg–Kakutani fixed-point theorem

We generalize `kakutani_fixedPoint` from finite-dimensional real normed spaces to arbitrary
**locally convex Hausdorff real topological vector spaces** (`[LocallyConvexSpace ℝ E] [T2Space E]`,
no finite-dimensionality, metrizability, or completeness required), following [fan1952] and
[glicksberg1952].

The proof is completely elementary and builds directly on `kakutani_fixedPoint`:
1. Given any open convex symmetric neighborhood `V` of `0`, compactness of `s` yields finitely many
   points `a : Fin k → E` in `s` such that `s ⊆ ⋃ j, (a j + V)`.
2. Using the continuous linear map `L(w) = ∑ j, w j • a j` from `simplex (Fin k)` into `s`, the
   thickened correspondence `SW(w) = {v ∈ simplex (Fin k) | ∃ z ∈ F (L w), L v - z ∈ closure V}`
   has nonempty convex values and a closed graph on `simplex (Fin k) × (Fin k → ℝ)`.
3. Applying `kakutani_fixedPoint` on `simplex (Fin k)` yields `x_V = L w* ∈ s` with
   `x_V ∈ F x_V + closure V`.
4. The closed sets `C_V = {x ∈ s | ∃ y ∈ F x, x - y ∈ closure V}` form a downward-directed family
   of nonempty closed subsets of compact `s`, so `⋂_V C_V` is nonempty.
5. Local convexity and closedness of `F x*` force `x* ∈ F x*`.
-/

@[expose] public section

open Filter Finset Set Topology

namespace OptimizationDynamics

/-- **Fan–Glicksberg–Kakutani fixed-point theorem** ([fan1952], [glicksberg1952]).
On a nonempty compact convex subset `s` of an arbitrary locally convex Hausdorff real topological
vector space `E`, every closed-graph correspondence `F : E → Set E` with nonempty convex values in
`s` has a fixed point `x ∈ s` with `x ∈ F x`. No finite-dimensionality, metrizability, or
completeness is assumed. This differs from [glicksberg1952] by expressing upper hemicontinuity via
a closed graph on `s × E` and reducing finite-cover approximations directly to
`kakutani_fixedPoint` on `simplex (Fin k)`. -/
@[main_result, cite glicksberg1952 "Fixed point theorem in locally convex spaces"
    (relation := adapted)]
theorem fan_glicksberg_fixedPoint {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E]
    {s : Set E} (hconv : Convex ℝ s) (hcomp : IsCompact s) (hne : s.Nonempty)
    {F : E → Set E}
    (hgraph : IsClosed {z : s × E | z.2 ∈ F z.1})
    (hmaps : ∀ x ∈ s, F x ⊆ s)
    (hvalues : ∀ x ∈ s, Convex ℝ (F x))
    (hnonempty : ∀ x ∈ s, (F x).Nonempty) :
    ∃ x ∈ s, x ∈ F x := by
  have hFx_closed : ∀ x ∈ s, IsClosed (F x) := fun x hx ↦
    hgraph.preimage ((continuous_const (y := (⟨x, hx⟩ : s))).prodMk continuous_id)
  have hconv_sym : ∀ {U : Set E}, U ∈ 𝓝 (0 : E) → Convex ℝ U →
      ∃ V : Set E, V ∈ 𝓝 (0 : E) ∧ IsOpen V ∧ Convex ℝ V ∧ (∀ v ∈ V, -v ∈ V) ∧ V ⊆ U := by
    intro U hU hUc
    let V := interior (U ∩ (-U))
    have hV_mem : V ∈ 𝓝 (0 : E) := by
      have hneg : (-U) ∈ 𝓝 (0 : E) := by
        have h : Tendsto (fun x : E ↦ -x) (𝓝 0) (𝓝 0) := by
          simpa only [neg_zero] using continuous_neg.tendsto (0 : E)
        exact h.eventually hU
      exact interior_mem_nhds.mpr (Filter.inter_mem hU hneg)
    have hV_conv : Convex ℝ V := by
      have hn : Convex ℝ (-U) := by
        intro x hx y hy a b ha hb hab
        have hmem := hUc (by simpa using hx) (by simpa using hy) ha hb hab
        change -(a • x + b • y) ∈ U
        rw [neg_add, ← smul_neg, ← smul_neg]
        exact hmem
      exact (hUc.inter hn).interior
    have hV_sym : ∀ v ∈ V, -v ∈ V := fun v hv ↦ by
      have hsub : (fun x : E ↦ -x) ⁻¹' V ⊆ U ∩ (-U) := fun a ha ↦
        ⟨by simpa using (interior_subset ha).2, by simpa using (interior_subset ha).1⟩
      exact interior_maximal hsub (isOpen_interior.preimage continuous_neg)
        (by simpa using hv)
    exact ⟨V, hV_mem, isOpen_interior, hV_conv, hV_sym,
      fun _ h ↦ (interior_subset h).1⟩
  let ι := {V : Set E // V ∈ 𝓝 (0 : E) ∧ IsOpen V ∧ Convex ℝ V ∧ (∀ v ∈ V, -v ∈ V)}
  have hι_ne : Nonempty ι := by
    obtain ⟨U, ⟨hU_mem, hU_conv⟩, -⟩ :=
      (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp Filter.univ_mem
    obtain ⟨V, h1, h2, h3, h4, -⟩ := hconv_sym hU_mem hU_conv
    exact ⟨⟨V, h1, h2, h3, h4⟩⟩
  let C : ι → Set E := fun V ↦ {x ∈ s | ∃ y ∈ F x, x - y ∈ closure V.1}
  have : CompactSpace s := isCompact_iff_compactSpace.mp hcomp
  have hC_closed : ∀ V : ι, IsClosed (C V) := by
    intro V
    let P : Set (s × s) := {p : s × s | (p.2 : E) ∈ F p.1 ∧ (p.1 : E) - (p.2 : E) ∈ closure V.1}
    have hP_closed : IsClosed P :=
      (hgraph.preimage (continuous_fst.prodMk continuous_snd.subtype_val)).inter
        (isClosed_closure.preimage (continuous_fst.subtype_val.sub continuous_snd.subtype_val))
    have himg : (fun p : s × s ↦ (p.1 : E)) '' P = C V := by
      ext x; constructor
      · rintro ⟨⟨⟨x, hx⟩, ⟨y, _⟩⟩, ⟨hyF, hsub⟩, rfl⟩; exact ⟨hx, y, hyF, hsub⟩
      · rintro ⟨hx, y, hyF, hsub⟩; exact ⟨⟨⟨x, hx⟩, ⟨y, hmaps x hx hyF⟩⟩, ⟨hyF, hsub⟩, rfl⟩
    rw [← himg]
    exact (hP_closed.isCompact.image continuous_fst.subtype_val).isClosed
  have hC_ne : ∀ V : ι, (C V).Nonempty := by
    intro V
    have hcov : s ⊆ ⋃ a ∈ s, (fun x : E ↦ x - a) ⁻¹' V.1 := by
      intro x hx
      refine mem_iUnion₂.mpr ⟨x, hx, ?_⟩
      simpa using mem_of_mem_nhds V.2.1
    obtain ⟨t, hts, htfin, htcov⟩ := hcomp.elim_finite_subcover_image
      (fun a _ ↦ V.2.2.1.preimage (continuous_id.sub continuous_const)) hcov
    let e := htfin.toFinset.equivFin
    let k := htfin.toFinset.card
    let a : Fin k → E := fun j ↦ (e.symm j).1
    have ha_s : ∀ j : Fin k, a j ∈ s := fun j ↦ hts (htfin.mem_toFinset.mp (e.symm j).2)
    have hne_k : Nonempty (Fin k) := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨b, hb, -⟩ := mem_iUnion₂.mp (htcov hx)
      exact ⟨e ⟨b, htfin.mem_toFinset.mpr hb⟩⟩
    have hcov_a : ∀ z ∈ s, ∃ j : Fin k, z - a j ∈ V.1 := by
      intro z hz
      obtain ⟨b, hb, hzb⟩ := mem_iUnion₂.mp (htcov hz)
      refine ⟨e ⟨b, htfin.mem_toFinset.mpr hb⟩, ?_⟩
      simpa only [a, Equiv.symm_apply_apply, Set.mem_preimage, Pi.sub_apply, id_eq] using hzb
    let L : (Fin k → ℝ) → E := fun w ↦ ∑ j : Fin k, w j • a j
    have hL_cont : Continuous L :=
      continuous_finsetSum univ fun j _ ↦ (continuous_apply j).smul continuous_const
    have hL_mem : ∀ w ∈ simplex (Fin k), L w ∈ s := fun w hw ↦
      hconv.sum_mem (fun j _ ↦ hw.1 j) hw.2 fun j _ ↦ ha_s j
    have hL_add : ∀ w₁ w₂, L (w₁ + w₂) = L w₁ + L w₂ := fun w₁ w₂ ↦ by
      dsimp only [L]; simp_rw [Pi.add_apply, add_smul, sum_add_distrib]
    have hL_smul : ∀ (c : ℝ) w, L (c • w) = c • L w := fun c w ↦ by
      dsimp only [L]; rw [Finset.smul_sum]
      exact sum_congr rfl fun j _ ↦ by simp [smul_smul]
    let SW : (Fin k → ℝ) → Set (Fin k → ℝ) := fun w ↦
      {v ∈ simplex (Fin k) | ∃ z ∈ F (L w), L v - z ∈ closure V.1}
    have hSW_maps : ∀ w ∈ simplex (Fin k), SW w ⊆ simplex (Fin k) := fun _ _ _ hv ↦ hv.1
    have hSW_conv : ∀ w ∈ simplex (Fin k), Convex ℝ (SW w) := by
      intro w hw v₁ hv₁ v₂ hv₂ c d hc hd hcd
      refine ⟨convex_simplex hv₁.1 hv₂.1 hc hd hcd, ?_⟩
      obtain ⟨z₁, hz₁, hu₁⟩ := hv₁.2
      obtain ⟨z₂, hz₂, hu₂⟩ := hv₂.2
      refine ⟨c • z₁ + d • z₂, hvalues (L w) (hL_mem w hw) hz₁ hz₂ hc hd hcd, ?_⟩
      have heq : L (c • v₁ + d • v₂) - (c • z₁ + d • z₂) =
          c • (L v₁ - z₁) + d • (L v₂ - z₂) := by
        rw [hL_add, hL_smul, hL_smul, smul_sub, smul_sub]; abel
      rw [heq]
      exact V.2.2.2.1.closure hu₁ hu₂ hc hd hcd
    have hSW_ne : ∀ w ∈ simplex (Fin k), (SW w).Nonempty := by
      intro w hw
      obtain ⟨z, hzF⟩ := hnonempty (L w) (hL_mem w hw)
      obtain ⟨j, hzj⟩ := hcov_a z (hmaps (L w) (hL_mem w hw) hzF)
      refine ⟨Pi.single j 1, single_mem_simplex j, z, hzF, subset_closure ?_⟩
      have hLj : L (Pi.single j 1) = a j := by
        dsimp only [L]
        rw [sum_eq_single j (fun j' _ hj' ↦ by simp [Pi.single_eq_of_ne hj']) (by simp)]
        simp
      rw [hLj]
      simpa only [neg_sub] using V.2.2.2.2 _ hzj
    have hSW_graph : IsClosed {p : simplex (Fin k) × (Fin k → ℝ) | p.2 ∈ SW p.1} := by
      let Q : Set ((simplex (Fin k) × (Fin k → ℝ)) × s) :=
        {q | (q.2 : E) ∈ F (L q.1.1.1) ∧ L q.1.2 - (q.2 : E) ∈ closure V.1}
      have hQ_closed : IsClosed Q := by
        have h1 : IsClosed {q : (simplex (Fin k) × (Fin k → ℝ)) × s |
            (q.2 : E) ∈ F (L q.1.1.1)} :=
          hgraph.preimage (((hL_cont.comp
            (continuous_fst.subtype_val.comp continuous_fst)).subtype_mk
            fun q ↦ hL_mem q.1.1.1 q.1.1.2).prodMk continuous_snd.subtype_val)
        have h2 : IsClosed {q : (simplex (Fin k) × (Fin k → ℝ)) × s |
            L q.1.2 - (q.2 : E) ∈ closure V.1} :=
          isClosed_closure.preimage
            ((hL_cont.comp (continuous_snd.comp continuous_fst)).sub continuous_snd.subtype_val)
        exact h1.inter h2
      have hfst_cl : IsClosed (Prod.fst '' Q) := isClosedMap_fst_of_compactSpace Q hQ_closed
      have hS_cl : IsClosed {p : simplex (Fin k) × (Fin k → ℝ) | p.2 ∈ simplex (Fin k)} :=
        isCompact_simplex.isClosed.preimage continuous_snd
      have heq : {p : simplex (Fin k) × (Fin k → ℝ) | p.2 ∈ SW p.1} =
          {p : simplex (Fin k) × (Fin k → ℝ) | p.2 ∈ simplex (Fin k)} ∩ (Prod.fst '' Q) := by
        ext ⟨⟨w, hw⟩, v⟩; constructor
        · rintro ⟨hv, z, hzF, hsub⟩
          exact ⟨hv, ⟨⟨⟨⟨w, hw⟩, v⟩, ⟨z, hmaps (L w) (hL_mem w hw) hzF⟩⟩, ⟨hzF, hsub⟩, rfl⟩⟩
        · rintro ⟨hv, ⟨⟨_, ⟨z, _⟩⟩, ⟨hzF, hsub⟩, hpf⟩⟩
          cases hpf; exact ⟨hv, z, hzF, hsub⟩
      rw [heq]
      exact hS_cl.inter hfst_cl
    obtain ⟨w, hw, hwSW⟩ := kakutani_fixedPoint convex_simplex isCompact_simplex
      ⟨simplexBarycenter (Fin k), simplexBarycenter_mem_simplex⟩ hSW_graph hSW_maps hSW_conv hSW_ne
    exact ⟨L w, hL_mem w hw, hwSW.2⟩
  have hdir : Directed (· ⊇ ·) C := by
    intro V₁ V₂
    let V : ι := ⟨V₁.1 ∩ V₂.1, Filter.inter_mem V₁.2.1 V₂.2.1,
      V₁.2.2.1.inter V₂.2.2.1, V₁.2.2.2.1.inter V₂.2.2.2.1,
      fun v hv ↦ ⟨V₁.2.2.2.2 v hv.1, V₂.2.2.2.2 v hv.2⟩⟩
    exact ⟨V, fun _ ⟨hx, y, hyF, hsub⟩ ↦ ⟨hx, y, hyF, closure_mono Set.inter_subset_left hsub⟩,
      fun _ ⟨hx, y, hyF, hsub⟩ ↦ ⟨hx, y, hyF, closure_mono Set.inter_subset_right hsub⟩⟩
  obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    C hdir hC_ne (fun V ↦ hcomp.of_isClosed_subset (hC_closed V) fun _ h ↦ h.1) hC_closed
  have hx_s : x ∈ s := (mem_iInter.mp hx (Classical.arbitrary ι)).1
  refine ⟨x, hx_s, ?_⟩
  rw [← (hFx_closed x hx_s).closure_eq, mem_closure_iff_nhds]
  intro U hU
  have hdiff_mem : (fun y : E ↦ x - y) ⁻¹' U ∈ 𝓝 (0 : E) := by
    have h : Tendsto (fun y : E ↦ x - y) (𝓝 0) (𝓝 x) := by
      have hc : Continuous (fun y : E ↦ x - y) := continuous_const.sub continuous_id
      simpa only [sub_zero] using hc.tendsto 0
    exact h.eventually hU
  obtain ⟨W, ⟨hW_mem, hW_conv⟩, hW_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp hdiff_mem
  obtain ⟨W0, hW0_mem, -, -, -, hW0_sub⟩ := hconv_sym hW_mem hW_conv
  obtain ⟨W1, hW1_mem, hW1_add⟩ := exists_nhds_zero_half hW0_mem
  obtain ⟨W2, ⟨hW2_mem, hW2_conv⟩, hW2_sub⟩ :=
    (LocallyConvexSpace.convex_basis_zero ℝ E).mem_iff.mp hW1_mem
  obtain ⟨V0, hV0_mem, hV0_open, hV0_conv, hV0_sym, hV0_sub⟩ := hconv_sym hW2_mem hW2_conv
  let V : ι := ⟨V0, hV0_mem, hV0_open, hV0_conv, hV0_sym⟩
  obtain ⟨-, y, hyF, hsub⟩ := mem_iInter.mp hx V
  have hcl_sub : closure V.1 ⊆ W0 := by
    intro v hv
    have hpre_mem : (fun w : E ↦ v - w) ⁻¹' V.1 ∈ 𝓝 v := by
      have h : Tendsto (fun w : E ↦ v - w) (𝓝 v) (𝓝 0) := by
        have hc : Continuous (fun w : E ↦ v - w) := continuous_const.sub continuous_id
        simpa only [sub_self] using hc.tendsto v
      exact h.eventually V.2.1
    obtain ⟨w, hw_pre, hw_V⟩ := mem_closure_iff_nhds.mp hv _ hpre_mem
    have h1 : w ∈ W1 := hW2_sub (hV0_sub hw_V)
    have h2 : v - w ∈ W1 := hW2_sub (hV0_sub hw_pre)
    have := hW1_add w h1 (v - w) h2
    simpa only [add_sub_cancel] using this
  have hxy : x - y ∈ W := hW0_sub (hcl_sub hsub)
  have hy_U : y ∈ U := by
    have h : x - (x - y) ∈ U := hW_sub hxy
    rwa [sub_sub_cancel] at h
  exact ⟨y, hy_U, hyF⟩

end OptimizationDynamics
