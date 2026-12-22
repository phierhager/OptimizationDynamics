/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Order.BourbakiWitt
import OptimizationDynamics.Foundations.Topology.SetValued

/-!
# General set-valued continuity calculus (`2.02`)

Provides the general topological correspondence calculus beyond parameter-dependent images on
arbitrary topological spaces (`X`, `Y`, `Z`), closing the remaining `2.02` gaps:

* **Composition (`bind`) and continuous pushforward**: upper and lower hemicontinuity of
  `(G ∘ F)(x) = ⋃ y ∈ F x, G y` and `h '' F x`.
* **Unions, products, and intersections**: arbitrary unions for lower hemicontinuity, finite unions
  and compact-valued products for upper hemicontinuity, and intersections with closed-graph /
  open-graph correspondences.
* **Inverse-image and closed-graph calculus**: closed graph characterization for compact regular
  codomains, upper hemicontinuity of reverse correspondences `F⁻¹(y) = {x | y ∈ F x}` and
  continuous constraint pullbacks `{z ∈ C | g (x, z) ∈ F x}`.
* **Berge's Maximum Theorem** (`[berge1963]`): continuity of the marginal value function and
  compact-valued upper hemicontinuity of the optimal-choice correspondence.
-/

@[expose] public section

open Set Filter Topology

namespace OptimizationDynamics.Correspondence

section CompositionUnionProduct

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Set-valued composition (Kleisli bind) `(F >>= G) x := ⋃ y ∈ F x, G y`. -/
def bind (F : X → Set Y) (G : Y → Set Z) (x : X) : Set Z :=
  ⋃ y ∈ F x, G y

/-- Reverse (inverse-image) correspondence `inv F y := {x | y ∈ F x}`. -/
def inv (F : X → Set Y) (y : Y) : Set X :=
  {x | y ∈ F x}

/-- Continuous constraint pullback `constraintPullback C g F x := {z ∈ C | g (x, z) ∈ F x}`. -/
def constraintPullback {W : Type*} (C : Set W) (g : X × W → Y) (F : X → Set Y) (x : X) : Set W :=
  {z ∈ C | g (x, z) ∈ F x}

/-- **Upper hemicontinuity of set-valued composition** on arbitrary topological spaces: if `F` is
upper hemicontinuous at `x` and `G` is upper hemicontinuous at every `y ∈ F x`, then
`x' ↦ ⋃ y ∈ F x', G y` is upper hemicontinuous at `x`. -/
@[main_result, folklore]
theorem upperHemicontinuousAt_bind {F : X → Set Y} {G : Y → Set Z} {x : X}
    (hF : UpperHemicontinuousAt F x) (hG : ∀ y ∈ F x, UpperHemicontinuousAt G y) :
    UpperHemicontinuousAt (bind F G) x := by
  refine UpperHemicontinuousAt.of_forall_isOpen ?_
  intro U hU hsub
  have hnhds : ∀ y ∈ F x, ∃ V, IsOpen V ∧ y ∈ V ∧ ∀ y' ∈ V, G y' ⊆ U := by
    intro y hy
    have hGy : G y ⊆ U := fun z hz ↦ hsub (mem_biUnion hy hz)
    have hev : ∀ᶠ y' in 𝓝 y, G y' ⊆ U := (hG y hy).forall_isOpen U hU hGy
    rcases eventually_nhds_iff.mp hev with ⟨V, hVU, hVopen, hyV⟩
    exact ⟨V, hVopen, hyV, hVU⟩
  choose V hVopen hyV hVU using fun y : F x ↦ hnhds y.1 y.2
  let W : Set Y := ⋃ y : F x, V y
  have hWopen : IsOpen W := isOpen_iUnion fun y ↦ hVopen y
  have hFxW : F x ⊆ W := fun y hy ↦ mem_iUnion.mpr ⟨⟨y, hy⟩, hyV ⟨y, hy⟩⟩
  filter_upwards [hF.forall_isOpen W hWopen hFxW] with x' hx'
  intro z hz
  rcases mem_iUnion₂.mp hz with ⟨y', hy', hzG⟩
  rcases mem_iUnion.mp (hx' hy') with ⟨y, hy'V⟩
  exact hVU y y' hy'V hzG

/-- Global upper hemicontinuity of set-valued composition `bind F G`. -/
theorem upperHemicontinuous_bind {F : X → Set Y} {G : Y → Set Z}
    (hF : UpperHemicontinuous F) (hG : ∀ y, UpperHemicontinuousAt G y) :
    UpperHemicontinuous (bind F G) :=
  fun x ↦ upperHemicontinuousAt_bind (hF x) fun y _ ↦ hG y

/-- **Lower hemicontinuity of set-valued composition** on arbitrary topological spaces: if `F` is
lower hemicontinuous at `x` and `G` is lower hemicontinuous at every `y ∈ F x`, then
`x' ↦ ⋃ y ∈ F x', G y` is lower hemicontinuous at `x`. -/
@[main_result, folklore]
theorem lowerHemicontinuousAt_bind {F : X → Set Y} {G : Y → Set Z} {x : X}
    (hF : LowerHemicontinuousAt F x) (hG : ∀ y ∈ F x, LowerHemicontinuousAt G y) :
    LowerHemicontinuousAt (bind F G) x := by
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨z, hz, hzU⟩
  rcases mem_iUnion₂.mp hz with ⟨y, hy, hzG⟩
  have hGyU : (G y ∩ U).Nonempty := ⟨z, hzG, hzU⟩
  have hevG : ∀ᶠ y' in 𝓝 y, (G y' ∩ U).Nonempty :=
    (lowerHemicontinuousAt_iff.mp (hG y hy)) U hU hGyU
  rcases eventually_nhds_iff.mp hevG with ⟨W, hWG, hWopen, hyW⟩
  have hFxW : (F x ∩ W).Nonempty := ⟨y, hy, hyW⟩
  filter_upwards [(lowerHemicontinuousAt_iff.mp hF) W hWopen hFxW] with x' ⟨y', hy', hy'W⟩
  obtain ⟨z', hz'G, hz'U⟩ := hWG y' hy'W
  exact ⟨z', mem_biUnion hy' hz'G, hz'U⟩

/-- Global lower hemicontinuity of set-valued composition `bind F G`. -/
theorem lowerHemicontinuous_bind {F : X → Set Y} {G : Y → Set Z}
    (hF : LowerHemicontinuous F) (hG : ∀ y, LowerHemicontinuousAt G y) :
    LowerHemicontinuous (bind F G) :=
  fun x ↦ lowerHemicontinuousAt_bind (hF x) fun y _ ↦ hG y

/-- Continuous image of an upper hemicontinuous correspondence is upper hemicontinuous. -/
theorem upperHemicontinuousAt_image {F : X → Set Y} {h : Y → Z} {x : X}
    (hF : UpperHemicontinuousAt F x) (hh : Continuous h) :
    UpperHemicontinuousAt (fun x' ↦ h '' F x') x := by
  refine UpperHemicontinuousAt.of_forall_isOpen ?_
  intro U hU hsub
  have hpre : F x ⊆ h ⁻¹' U := fun y hy ↦ hsub (mem_image_of_mem h hy)
  filter_upwards [hF.forall_isOpen _ (hU.preimage hh) hpre] with x' hx'
  exact image_subset_iff.mpr hx'

/-- Continuous image of a lower hemicontinuous correspondence is lower hemicontinuous. -/
theorem lowerHemicontinuousAt_image {F : X → Set Y} {h : Y → Z} {x : X}
    (hF : LowerHemicontinuousAt F x) (hh : Continuous h) :
    LowerHemicontinuousAt (fun x' ↦ h '' F x') x := by
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨z, ⟨y, hy, hyz⟩, hzU⟩
  subst hyz
  have hpre : (F x ∩ h ⁻¹' U).Nonempty := ⟨y, hy, hzU⟩
  filter_upwards [(lowerHemicontinuousAt_iff.mp hF) (h ⁻¹' U) (hU.preimage hh) hpre] with x'
    ⟨y', hy', hy'U⟩
  exact ⟨h y', mem_image_of_mem h hy', hy'U⟩

/-- Arbitrary indexed union of lower hemicontinuous correspondences is lower hemicontinuous. -/
theorem lowerHemicontinuousAt_iUnion {ι : Type*} {F : ι → X → Set Y} {x : X}
    (hF : ∀ i, LowerHemicontinuousAt (F i) x) :
    LowerHemicontinuousAt (fun x' ↦ ⋃ i, F i x') x := by
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y, hy, hyU⟩
  rcases mem_iUnion.mp hy with ⟨i, hyi⟩
  filter_upwards [(lowerHemicontinuousAt_iff.mp (hF i)) U hU ⟨y, hyi, hyU⟩] with x'
    ⟨y', hy', hy'U⟩
  exact ⟨y', mem_iUnion.mpr ⟨i, hy'⟩, hy'U⟩

/-- Finite union of upper hemicontinuous correspondences is upper hemicontinuous. -/
theorem upperHemicontinuousAt_biUnion_finset {ι : Type*} (s : Finset ι) {F : ι → X → Set Y}
    {x : X} (hF : ∀ i ∈ s, UpperHemicontinuousAt (F i) x) :
    UpperHemicontinuousAt (fun x' ↦ ⋃ i ∈ s, F i x') x := by
  refine UpperHemicontinuousAt.of_forall_isOpen ?_
  intro U hU hsub
  have hev : ∀ i ∈ s, ∀ᶠ x' in 𝓝 x, F i x' ⊆ U := fun i hi ↦
    (hF i hi).forall_isOpen U hU fun y hy ↦ hsub (mem_biUnion hi hy)
  filter_upwards [(Finset.eventually_all s).mpr hev] with x' hx'
  intro y hy
  rcases mem_iUnion₂.mp hy with ⟨i, hi, hyi⟩
  exact hx' i hi hyi

/-- **Lower hemicontinuity of correspondence products** on arbitrary topological spaces. -/
@[main_result, folklore]
theorem lowerHemicontinuousAt_prod {F₁ : X → Set Y} {F₂ : X → Set Z} {x : X}
    (hF₁ : LowerHemicontinuousAt F₁ x) (hF₂ : LowerHemicontinuousAt F₂ x) :
    LowerHemicontinuousAt (fun x' ↦ F₁ x' ×ˢ F₂ x') x := by
  rw [lowerHemicontinuousAt_iff]
  intro W hW ⟨⟨y, z⟩, ⟨hy, hz⟩, hWyz⟩
  rcases isOpen_prod_iff.mp hW y z hWyz with ⟨U, V, hU, hV, hyU, hzV, hUV⟩
  have hev₁ := (lowerHemicontinuousAt_iff.mp hF₁) U hU ⟨y, hy, hyU⟩
  have hev₂ := (lowerHemicontinuousAt_iff.mp hF₂) V hV ⟨z, hz, hzV⟩
  filter_upwards [hev₁, hev₂] with x' ⟨y', hy'₁, hy'U⟩ ⟨z', hz'₂, hz'V⟩
  exact ⟨(y', z'), ⟨hy'₁, hz'₂⟩, hUV ⟨hy'U, hz'V⟩⟩

/-- **Upper hemicontinuity of compact-valued correspondence products** on arbitrary topological
spaces (proved via the generalized tube lemma). -/
@[main_result, folklore]
theorem upperHemicontinuousAt_prod {F₁ : X → Set Y} {F₂ : X → Set Z} {x : X}
    (hF₁ : UpperHemicontinuousAt F₁ x) (hF₂ : UpperHemicontinuousAt F₂ x)
    (hK₁ : IsCompact (F₁ x)) (hK₂ : IsCompact (F₂ x)) :
    UpperHemicontinuousAt (fun x' ↦ F₁ x' ×ˢ F₂ x') x := by
  refine UpperHemicontinuousAt.of_forall_isOpen ?_
  intro W hW hsub
  obtain ⟨U, V, hU, hV, hF₁U, hF₂V, hUV⟩ := generalized_tube_lemma hK₁ hK₂ hW hsub
  filter_upwards [hF₁.forall_isOpen U hU hF₁U, hF₂.forall_isOpen V hV hF₂V] with x' hx'₁ hx'₂
  exact (Set.prod_mono hx'₁ hx'₂).trans hUV

end CompositionUnionProduct

section IntersectionAndClosedGraph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Intersection of a compact-valued upper hemicontinuous correspondence with a closed-graph
correspondence** is upper hemicontinuous on arbitrary topological spaces (no separation axiom
needed). -/
@[main_result, folklore]
theorem upperHemicontinuousAt_inter_isClosed_graph {F G : X → Set Y} {x : X}
    (hF : UpperHemicontinuousAt F x) (hK : IsCompact (F x))
    (hG : IsClosed {p : X × Y | p.2 ∈ G p.1}) :
    UpperHemicontinuousAt (fun x' ↦ F x' ∩ G x') x := by
  refine UpperHemicontinuousAt.of_forall_isOpen ?_
  intro U hU hsub
  have hbad : IsCompact (F x \ U) := hK.inter_right hU.isClosed_compl
  have hprod : {x} ×ˢ (F x \ U) ⊆ {p : X × Y | p.2 ∈ G p.1}ᶜ := by
    rintro ⟨x', y⟩ ⟨hx', hyF, hyU⟩ hmem
    have hx_eq : x' = x := mem_singleton_iff.mp hx'
    exact hyU (hsub ⟨hyF, hx_eq ▸ hmem⟩)
  obtain ⟨V, W, hV, hW, hxV, hbadW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton hbad hG.isOpen_compl hprod
  have hFxUW : F x ⊆ U ∪ W := by
    intro y hy
    by_cases hyU : y ∈ U
    · exact Or.inl hyU
    · exact Or.inr (hbadW ⟨hy, hyU⟩)
  filter_upwards [hV.mem_nhds (hxV (mem_singleton x)),
    hF.forall_isOpen _ (hU.union hW) hFxUW] with x' hx'V hx'UW
  intro y ⟨hyF, hyG⟩
  rcases hx'UW hyF with hyU | hyW
  · exact hyU
  · exact False.elim ((hVW ⟨hx'V, hyW⟩) (show (x', y) ∈ {p : X × Y | p.2 ∈ G p.1} from hyG))

/-- Pointwise lower hemicontinuity is preserved under intersection with an open-graph
correspondence. -/
theorem lowerHemicontinuousAt_inter_isOpen_graph {F G : X → Set Y} {x : X}
    (hF : LowerHemicontinuousAt F x) (hG : IsOpen {p : X × Y | p.2 ∈ G p.1}) :
    LowerHemicontinuousAt (fun x' ↦ F x' ∩ G x') x := by
  rw [lowerHemicontinuousAt_iff]
  intro U hU ⟨y, ⟨hyF, hyG⟩, hyU⟩
  rcases isOpen_prod_iff.mp hG x y hyG with ⟨V, W, hV, hW, hxV, hyW, hVW⟩
  have hWU : IsOpen (W ∩ U) := hW.inter hU
  have hne : (F x ∩ (W ∩ U)).Nonempty := ⟨y, hyF, hyW, hyU⟩
  filter_upwards [hV.mem_nhds hxV, (lowerHemicontinuousAt_iff.mp hF) (W ∩ U) hWU hne] with
    x' hx'V ⟨y', hy'F, hy'W, hy'U⟩
  have hmem : (x', y') ∈ {p : X × Y | p.2 ∈ G p.1} := hVW ⟨hx'V, hy'W⟩
  exact ⟨y', ⟨hy'F, hmem⟩, hy'U⟩

/-- An upper hemicontinuous correspondence with closed values into a regular space has a closed
graph. -/
theorem isClosed_graph_of_upperHemicontinuous [RegularSpace Y] {F : X → Set Y}
    (hF : UpperHemicontinuous F) (hclosed : ∀ x, IsClosed (F x)) :
    IsClosed {p : X × Y | p.2 ∈ F p.1} := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, y⟩ hy
  change y ∉ F x at hy
  obtain ⟨K, hKnhds, hKclosed, hKsub⟩ :=
    exists_mem_nhds_isClosed_subset ((hclosed x).isOpen_compl.mem_nhds hy)
  have hFxK : F x ⊆ Kᶜ := fun z hz hzK ↦ hKsub hzK hz
  have hnhds : {p : X × Y | p.1 ∈ {x' | F x' ⊆ Kᶜ} ∧ p.2 ∈ K} ∈ 𝓝 (x, y) :=
    prod_mem_nhds (UpperHemicontinuousAt.forall_isOpen (hF x) _ hKclosed.isOpen_compl hFxK) hKnhds
  filter_upwards [hnhds] with ⟨x', y'⟩ ⟨hx', hy'⟩ hmem
  exact hx' hmem hy'

/-- **Closed-graph inverse correspondence criterion.** `inv F` has a closed graph iff `F` has a
closed graph. -/
theorem isClosed_graph_inv_iff {F : X → Set Y} :
    IsClosed {p : Y × X | p.2 ∈ inv F p.1} ↔ IsClosed {p : X × Y | p.2 ∈ F p.1} := by
  have heq : {p : Y × X | p.2 ∈ inv F p.1} = Prod.swap ⁻¹' {p : X × Y | p.2 ∈ F p.1} := rfl
  rw [heq]
  exact (Homeomorph.prodComm Y X).isClosed_preimage

/-- **Inverse-image upper hemicontinuity**: if `F` has a closed graph and `inv F` stays inside a
compact set near `y`, then `inv F` is upper hemicontinuous at `y`. In particular, if `X` is
compact, `inv F` is upper hemicontinuous everywhere. -/
@[main_result, folklore]
theorem upperHemicontinuousAt_inv_of_isClosed_graph {F : X → Set Y} {y : Y} {K : Set X}
    (hgraph : IsClosed {p : X × Y | p.2 ∈ F p.1}) (hK : IsCompact K)
    (hbound : ∀ᶠ y' in 𝓝 y, inv F y' ⊆ K) :
    UpperHemicontinuousAt (inv F) y :=
  upperHemicontinuousAt_of_isClosed_graph_of_eventually_subset_isCompact
    (isClosed_graph_inv_iff.mpr hgraph) hK hbound

/-- For a compact regular codomain `Y`, closed-valued upper hemicontinuity is equivalent to having
a closed graph. -/
theorem upperHemicontinuous_iff_isClosed_graph_of_compactSpace [CompactSpace Y] [RegularSpace Y]
    {F : X → Set Y} :
    (UpperHemicontinuous F ∧ ∀ x, IsClosed (F x)) ↔
      IsClosed {p : X × Y | p.2 ∈ F p.1} := by
  refine ⟨fun ⟨hF, hc⟩ ↦ isClosed_graph_of_upperHemicontinuous hF hc, fun hg ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · exact fun x ↦ upperHemicontinuousAt_of_isClosed_graph_of_eventually_subset_isCompact hg
      isCompact_univ (Eventually.of_forall fun _ ↦ subset_univ _)
  · exact hg.preimage (continuous_const.prodMk continuous_id)

/-- The continuous constraint pullback `{z ∈ C | g (x, z) ∈ F x}` has a closed graph whenever `C`
is closed, `g` is continuous, and `F` has a closed graph. -/
theorem isClosed_graph_constraintPullback {W : Type*} [TopologicalSpace W]
    {C : Set W} {g : X × W → Y} {F : X → Set Y}
    (hC : IsClosed C) (hg : Continuous g) (hgraph : IsClosed {p : X × Y | p.2 ∈ F p.1}) :
    IsClosed {p : X × W | p.2 ∈ constraintPullback C g F p.1} := by
  have heq : {p : X × W | p.2 ∈ constraintPullback C g F p.1} =
      {p : X × W | p.2 ∈ C} ∩ (fun p : X × W ↦ (p.1, g p)) ⁻¹' {q : X × Y | q.2 ∈ F q.1} := by
    ext ⟨_, _⟩; rfl
  rw [heq]
  exact (hC.preimage continuous_snd).inter (hgraph.preimage (continuous_fst.prodMk hg))

/-- A continuous constraint pullback into a closed compact set `C` is upper hemicontinuous
whenever `g` is continuous and `F` has a closed graph (e.g., `K`-feasibility sets
`{z ∈ C | g (x, z) ∈ K}` for a fixed closed set `K` follow by taking `F _ := K`). -/
theorem upperHemicontinuous_constraintPullback {W : Type*} [TopologicalSpace W]
    {C : Set W} {g : X × W → Y} {F : X → Set Y}
    (hC : IsCompact C) (hCcl : IsClosed C) (hg : Continuous g)
    (hgraph : IsClosed {p : X × Y | p.2 ∈ F p.1}) :
    UpperHemicontinuous (constraintPullback C g F) := fun _ ↦
  upperHemicontinuousAt_of_isClosed_graph_of_eventually_subset_isCompact
    (isClosed_graph_constraintPullback hCcl hg hgraph) hC
    (Eventually.of_forall fun _ _ hz ↦ hz.1)

end IntersectionAndClosedGraph

section BergeMaximum

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The marginal minimum value `v x := sInf ((fun y ↦ φ (x, y)) '' F x)`. -/
noncomputable def marginalMinValue (F : X → Set Y) (φ : X × Y → ℝ) (x : X) : ℝ :=
  sInf ((fun y ↦ φ (x, y)) '' F x)

/-- The optimal minimizer correspondence `argmin F φ x := {y ∈ F x | φ (x, y) ≤ v x}`. -/
noncomputable def marginalArgmin (F : X → Set Y) (φ : X × Y → ℝ) (x : X) : Set Y :=
  {y ∈ F x | φ (x, y) ≤ marginalMinValue F φ x}

/-- **Berge's Maximum Theorem (value continuity and optimal correspondence UHC)** `[berge1963]`:
for a nonempty compact-valued continuous (upper and lower hemicontinuous) correspondence `F` and a
continuous objective `φ : X × Y → ℝ` on arbitrary topological spaces, the optimal value function
`x ↦ inf_{y ∈ F x} φ (x, y)` is continuous and the argmin correspondence is nonempty,
compact-valued, and upper hemicontinuous. -/
@[main_result, cite berge1963 "Chapter VI, Section 3, Maximum Theorem"]
theorem berge_maximum {F : X → Set Y} {φ : X × Y → ℝ}
    (hFne : ∀ x, (F x).Nonempty) (hFcpt : ∀ x, IsCompact (F x))
    (hFuhc : UpperHemicontinuous F) (hFlhc : LowerHemicontinuous F) (hφ : Continuous φ) :
    Continuous (marginalMinValue F φ) ∧
      (∀ x, (marginalArgmin F φ x).Nonempty) ∧
      (∀ x, IsCompact (marginalArgmin F φ x)) ∧
      UpperHemicontinuous (marginalArgmin F φ) := by
  have hcont : Continuous (marginalMinValue F φ) := by
    rw [continuous_iff_continuousAt]
    intro x
    change Tendsto (marginalMinValue F φ) (𝓝 x) (𝓝 (marginalMinValue F φ x))
    rw [Metric.nhds_basis_ball.tendsto_right_iff]
    intro ε hε
    let v := marginalMinValue F φ
    have hcont_at : ∀ y ∈ F x, ∃ U V, IsOpen U ∧ IsOpen V ∧ x ∈ U ∧ y ∈ V ∧
        ∀ x' ∈ U, ∀ y' ∈ V, |φ (x', y') - φ (x, y)| < ε / 2 := by
      intro y _
      have hnhd : (φ ⁻¹' Metric.ball (φ (x, y)) (ε / 2)) ∈ 𝓝 (x, y) :=
        (hφ.continuousAt.tendsto).eventually (Metric.ball_mem_nhds _ (half_pos hε))
      rcases mem_nhds_prod_iff.mp hnhd with ⟨U', hU', V', hV', hUV⟩
      rcases mem_nhds_iff.mp hU' with ⟨U, hUU', hUo, hxU⟩
      rcases mem_nhds_iff.mp hV' with ⟨V, hVV', hVo, hyV⟩
      refine ⟨U, V, hUo, hVo, hxU, hyV, fun x' hx' y' hy' ↦ ?_⟩
      exact Metric.mem_ball.mp (hUV ⟨hUU' hx', hVV' hy'⟩)
    -- Upper bound on `v x'` via lower hemicontinuity at a minimizer `y₀ ∈ F x`:
    have hφ_cont : Continuous (fun y ↦ φ (x, y)) :=
      hφ.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y₀, hy₀F, hy₀_min⟩ := (hFcpt x).exists_isMinOn (hFne x) hφ_cont.continuousOn
    have hvx_eq : v x = φ (x, y₀) := by
      have himg : IsLeast ((fun y ↦ φ (x, y)) '' F x) (φ (x, y₀)) := by
        refine ⟨⟨y₀, hy₀F, rfl⟩, ?_⟩
        rintro _ ⟨y, hy, rfl⟩
        exact hy₀_min hy
      exact himg.csInf_eq
    obtain ⟨U₀, V₀, hU₀, hV₀, hxU₀, hy₀V₀, hUV₀⟩ := hcont_at y₀ hy₀F
    have hev_upper : ∀ᶠ x' in 𝓝 x, v x' < v x + ε := by
      filter_upwards [hU₀.mem_nhds hxU₀,
        (lowerHemicontinuousAt_iff.mp (hFlhc x)) V₀ hV₀ ⟨y₀, hy₀F, hy₀V₀⟩] with
        x' hx'U ⟨y', hy'F, hy'V⟩
      have hbdd : BddBelow ((fun y ↦ φ (x', y)) '' F x') :=
        ((hFcpt x').image (hφ.comp (continuous_const.prodMk continuous_id))).bddBelow
      have hle : v x' ≤ φ (x', y') := csInf_le hbdd ⟨y', hy'F, rfl⟩
      have hdiff := (abs_lt.mp (hUV₀ x' hx'U y' hy'V)).2
      linarith
    -- Lower bound on `v x'` via upper hemicontinuity and compactness of `F x`:
    have hv_le : ∀ y ∈ F x, v x ≤ φ (x, y) := fun y hy ↦
      csInf_le ((hFcpt x).image hφ_cont).bddBelow ⟨y, hy, rfl⟩
    let W : Set (X × Y) := {p | v x - ε / 2 < φ p}
    have hWopen : IsOpen W := isOpen_lt continuous_const hφ
    have htube : {x} ×ˢ F x ⊆ W := by
      rintro ⟨x', y⟩ ⟨hx', hy⟩
      have hxeq : x' = x := mem_singleton_iff.mp hx'
      change v x - ε / 2 < φ (x', y)
      rw [hxeq]
      linarith [hv_le y hy]
    obtain ⟨U₁, V₁, hU₁, hV₁, hxU₁, hFV₁, hU₁V₁⟩ :=
      generalized_tube_lemma isCompact_singleton (hFcpt x) hWopen htube
    have hev_lower : ∀ᶠ x' in 𝓝 x, v x - ε < v x' := by
      filter_upwards [hU₁.mem_nhds (hxU₁ (mem_singleton x)),
        UpperHemicontinuousAt.forall_isOpen (hFuhc x) _ hV₁ hFV₁] with x' hx'U₁ hx'V₁
      have hφ_cont' : Continuous (fun y ↦ φ (x', y)) :=
        hφ.comp (continuous_const.prodMk continuous_id)
      obtain ⟨y', hy'F, hy'_min⟩ := (hFcpt x').exists_isMinOn (hFne x') hφ_cont'.continuousOn
      have hvx'_eq : v x' = φ (x', y') := by
        have himg : IsLeast ((fun y ↦ φ (x', y)) '' F x') (φ (x', y')) := by
          refine ⟨⟨y', hy'F, rfl⟩, ?_⟩
          rintro _ ⟨y, hy, rfl⟩
          exact hy'_min hy
        exact himg.csInf_eq
      have hgt : v x - ε / 2 < φ (x', y') := hU₁V₁ ⟨hx'U₁, hx'V₁ hy'F⟩
      linarith
    filter_upwards [hev_upper, hev_lower] with x' h1 h2
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
    exact ⟨by linarith, by linarith⟩
  have hne : ∀ x, (marginalArgmin F φ x).Nonempty := by
    intro x
    have hφ_cont : Continuous (fun y ↦ φ (x, y)) :=
      hφ.comp (continuous_const.prodMk continuous_id)
    obtain ⟨y, hyF, hy_min⟩ := (hFcpt x).exists_isMinOn (hFne x) hφ_cont.continuousOn
    have hv_eq : marginalMinValue F φ x = φ (x, y) := by
      have himg : IsLeast ((fun y ↦ φ (x, y)) '' F x) (φ (x, y)) := by
        refine ⟨⟨y, hyF, rfl⟩, ?_⟩
        rintro _ ⟨z, hz, rfl⟩
        exact hy_min hz
      exact himg.csInf_eq
    exact ⟨y, hyF, le_of_eq hv_eq.symm⟩
  have hclosed_G : IsClosed {p : X × Y | φ p ≤ marginalMinValue F φ p.1} :=
    isClosed_le hφ (hcont.comp continuous_fst)
  have hcpt : ∀ x, IsCompact (marginalArgmin F φ x) := by
    intro x
    have hcl : IsClosed {y | φ (x, y) ≤ marginalMinValue F φ x} :=
      isClosed_le (hφ.comp (continuous_const.prodMk continuous_id)) continuous_const
    exact (hFcpt x).inter_right hcl
  have huhc : UpperHemicontinuous (marginalArgmin F φ) := fun x ↦
    upperHemicontinuousAt_inter_isClosed_graph (hFuhc x) (hFcpt x) hclosed_G
  exact ⟨hcont, hne, hcpt, huhc⟩

end BergeMaximum

end OptimizationDynamics.Correspondence
