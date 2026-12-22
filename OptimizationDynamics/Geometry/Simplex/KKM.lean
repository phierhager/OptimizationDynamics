/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Portions copyright (c) 2026 Harald Schilly. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Harald Schilly, Claude Opus 5.5

Adapted from ConvexAnalysis/KKM.lean in math-convex-analysis,
commit 2b5509fe205cf49a95efe7923a92336dd9cae091 (see [schilly2026]).
Changes: project imports and namespaces, existing simplex geometry, and the audited
Brouwer interface; compatibility with Lean/mathlib v4.34.1; provenance annotations.
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.MulAction
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Combination
import Mathlib.Topology.MetricSpace.HausdorffDistance
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional
import OptimizationDynamics.Meta.Provenance

/-!
# Knaster–Kuratowski–Mazurkiewicz intersection theorems

A simplex distance argument and the audited Brouwer theorem give finite KKM intersection.
Pullback along finite convex combinations gives the result in arbitrary real topological
vector spaces, with no finite-dimensionality or separation assumption. Compactness of one
closed fiber then gives the infinite-family intersection theorem of [fan1961].

This ports the KKM module of [schilly2026]. The original simplex theorem is [knaster1929].
-/

@[expose] public section

open Set Function Metric

namespace OptimizationDynamics.KKM

variable {ι E : Type*}

/-! ### KKM maps -/

section KKMMap

variable [AddCommGroup E] [Module ℝ E] {a : ι → E} {F G : ι → Set E}

/-- The sets `F i` form a **KKM map** for the points `a i` if every finite convex hull is
covered by its indexed fibers, as in [schilly2026]. The family may repeat points. -/
def IsKKMMap (a : ι → E) (F : ι → Set E) : Prop :=
  ∀ J : Finset ι, convexHull ℝ (a '' J) ⊆ ⋃ i ∈ J, F i

/-- For a KKM map, `a i ∈ F i`. -/
theorem IsKKMMap.mem (h : IsKKMMap a F) (i : ι) : a i ∈ F i := by
  classical
  simpa using h {i} (subset_convexHull ℝ _ (by simp))

/-- Larger sets form a KKM map as well. -/
theorem IsKKMMap.mono (h : IsKKMMap a F) (hFG : ∀ i, F i ⊆ G i) : IsKKMMap a G :=
  fun J ↦ (h J).trans (iUnion₂_mono fun i _ ↦ hFG i)

/-- A KKM map restricts along any map of the index types, in particular to a subfamily. -/
theorem IsKKMMap.comp {κ : Type*} (h : IsKKMMap a F) (e : κ → ι) : IsKKMMap (a ∘ e) (F ∘ e) := by
  classical
  intro J
  have hJ := h (J.image e)
  rw [Finset.coe_image, image_image] at hJ
  refine hJ.trans (iUnion₂_subset fun i hi ↦ ?_)
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hi
  exact subset_iUnion₂ (s := fun j (_ : j ∈ J) ↦ (F ∘ e) j) j hj

/-- A point `p` of the probability simplex gives a convex combination of the points `a i` with
`p i ≠ 0`. -/
private theorem sum_smul_mem_convexHull_image [Fintype ι] (a : ι → E) {p : ι → ℝ}
    (hp : p ∈ simplex ι) :
    ∑ i, p i • a i ∈ convexHull ℝ (a '' ↑(Finset.univ.filter fun i ↦ p i ≠ 0)) := by
  have hσJ : ∑ i, p i • a i = ∑ i ∈ Finset.univ.filter fun i ↦ p i ≠ 0, p i • a i :=
    (Finset.sum_filter_of_ne fun i _ hi ↦ left_ne_zero_of_smul hi).symm
  have hpJ : ∑ i ∈ Finset.univ.filter fun i ↦ p i ≠ 0, p i = 1 :=
    (Finset.sum_filter_of_ne fun _ _ hi ↦ hi).trans hp.2
  rw [hσJ]
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hp.1 i) hpJ fun i hi ↦
    subset_convexHull ℝ _ (mem_image_of_mem a hi)

end KKMMap

/-! ### The KKM lemma on the simplex -/

/-- For the vertices `Pi.single i 1` of the probability simplex, the KKM condition says that
every point `p` of the simplex lies in some `G i` with `0 < p i`. -/
theorem isKKMMap_single_iff [Fintype ι] [DecidableEq ι] {G : ι → Set (ι → ℝ)} :
    IsKKMMap (fun i ↦ Pi.single i (1 : ℝ)) G ↔
      ∀ p ∈ simplex ι, ∃ i, 0 < p i ∧ p ∈ G i := by
  refine ⟨fun h p hp ↦ ?_, fun h J p hp ↦ ?_⟩
  · have hmem := sum_smul_mem_convexHull_image (fun i ↦ Pi.single i (1 : ℝ)) hp
    have hsum : ∑ i, p i • (Pi.single i 1 : ι → ℝ) = p := by
      ext j
      simp [Pi.single_apply]
    rw [hsum] at hmem
    obtain ⟨i, hiJ, hi⟩ := mem_iUnion₂.1 (h _ hmem)
    exact ⟨i, lt_of_le_of_ne (hp.1 i) (Finset.mem_filter.1 hiJ).2.symm, hi⟩
  · -- the convex hull of the vertices in `J` is the face of the simplex spanned by them
    have hface : Convex ℝ {q : ι → ℝ | ∀ i ∉ J, q i = 0} := by
      intro q hq r hr α β _ _ _ i hi
      simp [hq i hi, hr i hi]
    have hp' := convexHull_min (t := simplex ι ∩ {q | ∀ i ∉ J, q i = 0})
      (by
        rintro _ ⟨i, hi, rfl⟩
        refine ⟨single_mem_simplex i, fun j hj ↦ ?_⟩
        simp [show j ≠ i from fun h ↦ hj (h ▸ hi)])
      (convex_simplex.inter hface) hp
    obtain ⟨i, hi, hiG⟩ := h p hp'.1
    have hiJ : i ∈ J := by
      by_contra hiJ
      exact hi.ne' (hp'.2 i hiJ)
    exact mem_iUnion₂.2 ⟨i, hiJ, hiG⟩

/-- The **KKM lemma on the probability simplex**: closed sets `G i` such that every point `p` of
the probability simplex lies in some `G i` with `0 < p i` have a common point in the simplex. The
hypothesis is the KKM condition for the vertices of the simplex (`isKKMMap_single_iff`). -/
theorem simplex_inter_iInter_nonempty [Fintype ι] [Nonempty ι]
    {G : ι → Set (ι → ℝ)} (hG : ∀ i, IsClosed (G i))
    (h : ∀ p ∈ simplex ι, ∃ i, 0 < p i ∧ p ∈ G i) :
    (simplex ι ∩ ⋂ i, G i).Nonempty := by
  classical
  by_contra hcon
  have hcon' : ∀ p ∈ simplex ι, ∃ k, p ∉ G k := fun p hp ↦ by
    by_contra! hk
    exact hcon ⟨p, hp, mem_iInter.2 hk⟩
  -- each `G i` contains the vertex `Pi.single i 1`
  have hne : ∀ i, (G i).Nonempty := fun i ↦ by
    obtain ⟨j, hj, hjG⟩ := h _ (single_mem_simplex i)
    have hji : j = i := by
      by_contra hji
      simp [hji] at hj
    exact ⟨_, hji ▸ hjG⟩
  set d : ι → (ι → ℝ) → ℝ := fun i p ↦ infDist p (G i)
  set D : (ι → ℝ) → ℝ := fun p ↦ ∑ k, d k p
  have hD0 : ∀ p, 0 ≤ D p := fun p ↦ Finset.sum_nonneg fun k _ ↦ infDist_nonneg
  set T : (ι → ℝ) → ι → ℝ := fun p j ↦ (p j + d j p) / (1 + D p)
  have hTc : ContinuousOn T (simplex ι) := by
    refine (continuous_pi fun j ↦ ?_).continuousOn
    exact ((continuous_apply j).add (continuous_infDist_pt _)).div
      (continuous_const.add (continuous_finsetSum _ fun k _ ↦ continuous_infDist_pt _))
      fun p ↦ (add_pos_of_pos_of_nonneg one_pos (hD0 p)).ne'
  have hTK : MapsTo T (simplex ι) (simplex ι) := fun p hp ↦ by
    have hpos : 0 < 1 + D p := add_pos_of_pos_of_nonneg one_pos (hD0 p)
    refine ⟨fun j ↦ div_nonneg (add_nonneg (hp.1 j) infDist_nonneg) hpos.le, ?_⟩
    simp only [T, ← Finset.sum_div, Finset.sum_add_distrib, hp.2]
    exact div_self hpos.ne'
  obtain ⟨p, hp, hfix⟩ := brouwer_fixedPoint convex_simplex isCompact_simplex
    ⟨_, simplexBarycenter_mem_simplex⟩ hTK hTc
  have hpos : 0 < 1 + D p := add_pos_of_pos_of_nonneg one_pos (hD0 p)
  -- `p j * D p = d j p` for all `j`
  have hpj : ∀ j, p j * D p = d j p := fun j ↦ by
    have := congrFun hfix j
    simp only [T] at this
    rw [div_eq_iff hpos.ne'] at this
    linarith
  obtain ⟨i, hi, hiG⟩ := h p hp
  obtain ⟨k, hk⟩ := hcon' p hp
  have hDp : 0 < D p := lt_of_lt_of_le (((hG k).notMem_iff_infDist_pos (hne k)).1 hk)
    (Finset.single_le_sum (f := fun k ↦ d k p) (fun k _ ↦ infDist_nonneg) (Finset.mem_univ k))
  have := hpj i
  rw [show d i p = 0 from infDist_zero_of_mem hiG] at this
  exact (mul_pos hi hDp).ne' this

/-! ### The KKM lemma and Ky Fan's lemma -/

variable [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E]
  [ContinuousSMul ℝ E] {a : ι → E} {F : ι → Set E}

/-- The **Knaster–Kuratowski–Mazurkiewicz lemma** [KKM][knaster1929]: for
finitely many points `a i` of a real topological vector space and a KKM map of closed sets `F i`
(the convex hull of `a '' J` is covered by the `F i` with `i ∈ J`, for every finite `J`), the
intersection `⋂ i, F i` meets the convex hull of the points. The simplex theorem extends to
arbitrary topological vector spaces by continuous pullback, as in [schilly2026]. -/
@[main_result, cite knaster1929 (relation := generalizes)]
theorem IsKKMMap.convexHull_inter_iInter_nonempty [Finite ι] [Nonempty ι] (h : IsKKMMap a F)
    (hF : ∀ i, IsClosed (F i)) : (convexHull ℝ (range a) ∩ ⋂ i, F i).Nonempty := by
  let := Fintype.ofFinite ι
  set σ : (ι → ℝ) → E := fun p ↦ ∑ i, p i • a i
  have hσc : Continuous σ := continuous_finsetSum _ fun i _ ↦
    (continuous_apply i).smul continuous_const
  obtain ⟨p, hp, hpF⟩ := simplex_inter_iInter_nonempty
    (G := fun i ↦ σ ⁻¹' F i) (fun i ↦ (hF i).preimage hσc) fun p hp ↦ by
      obtain ⟨i, hiJ, hi⟩ := mem_iUnion₂.1 (h _ (sum_smul_mem_convexHull_image a hp))
      exact ⟨i, lt_of_le_of_ne (hp.1 i) (Finset.mem_filter.1 hiJ).2.symm, hi⟩
  refine ⟨σ p, ?_, mem_iInter.2 fun i ↦ mem_iInter.1 hpF i⟩
  exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hp.1 i) hp.2 fun i _ ↦
    subset_convexHull ℝ _ (mem_range_self i)

/-- **Ky Fan's KKM lemma** [fan1961], with the compactness argument of [schilly2026]:
for points `a i` of a real topological vector space and a KKM map of closed sets `F i`, indexed by
an arbitrary type, the intersection `⋂ i, F i` is nonempty if one of the `F i` is compact.
This differs from [fan1961], Lemma 1, by allowing an indexed family of points,
possibly with repetitions, in a space that need not be Hausdorff. -/
@[main_result, cite fan1961 "Lemma 1" (relation := adapted)]
theorem IsKKMMap.iInter_nonempty_of_isCompact (h : IsKKMMap a F) (hF : ∀ i, IsClosed (F i))
    {i₀ : ι} (hi₀ : IsCompact (F i₀)) : (⋂ i, F i).Nonempty := by
  classical
  refine (hi₀.inter_iInter_nonempty F hF fun u ↦ ?_).mono inter_subset_right
  -- the KKM lemma for the finite family indexed by `insert i₀ u`
  set J := insert i₀ u
  have : Nonempty J := ⟨⟨i₀, Finset.mem_insert_self i₀ u⟩⟩
  obtain ⟨x, -, hx⟩ :=
    (h.comp ((↑) : J → ι)).convexHull_inter_iInter_nonempty fun j ↦ hF j
  rw [mem_iInter] at hx
  refine ⟨x, hx ⟨i₀, Finset.mem_insert_self i₀ u⟩, mem_iInter₂.2 fun i hi ↦ ?_⟩
  exact hx ⟨i, Finset.mem_insert_of_mem hi⟩

/-- A KKM family with fibers closed only relative to a nonempty compact convex domain has
a common point in that domain. No Hausdorff assumption or ambient closedness is required. -/
@[main_result, folklore]
theorem IsKKMMap.exists_mem_forall_mem {s : Set E} (h : IsKKMMap a F)
    (ha : ∀ i, a i ∈ s) (hne : s.Nonempty) (hc : IsCompact s) (hv : Convex ℝ s)
    (hclosed : ∀ i, IsClosed (((↑) : s → E) ⁻¹' F i)) :
    ∃ x ∈ s, ∀ i, x ∈ F i := by
  classical
  choose G hGc hGF using fun i ↦ isClosed_induced_iff.mp (hclosed i)
  have hiff : ∀ i x, x ∈ s → (x ∈ G i ↔ x ∈ F i) := by
    intro i x hx
    exact Set.ext_iff.mp (hGF i) ⟨x, hx⟩
  have hG : IsKKMMap a G := by
    intro J x hx
    have hxs : x ∈ s := convexHull_min (by rintro _ ⟨i, -, rfl⟩; exact ha i) hv hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (h J hx)
    exact mem_iUnion₂.mpr ⟨i, hi, (hiff i x hxs).mpr hxi⟩
  obtain ⟨x, hxs, hxG⟩ := hc.inter_iInter_nonempty G hGc fun J ↦ by
    rcases J.eq_empty_or_nonempty with rfl | hJ
    · simpa using hne
    · let : Nonempty J := ⟨⟨hJ.choose, hJ.choose_spec⟩⟩
      obtain ⟨x, hx, hxG⟩ :=
        (hG.comp ((↑) : J → ι)).convexHull_inter_iInter_nonempty fun i ↦ hGc i
      refine ⟨x, convexHull_min (by rintro _ ⟨i, rfl⟩; exact ha i) hv hx, ?_⟩
      exact mem_iInter₂.mpr fun i hi ↦ mem_iInter.mp hxG ⟨i, hi⟩
  exact ⟨x, hxs, fun i ↦ (hiff i x hxs).mp (mem_iInter.mp hxG i)⟩

end OptimizationDynamics.KKM
