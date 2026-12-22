/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.VI.CoerciveExistence
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.TopologicalExistence

/-!
# Brézis pseudomonotone operators and infinite-dimensional VI existence

This module formalizes Brézis's pseudomonotone operator theory (`[brezis1968]`) on arbitrary real
normed and reflexive real Banach spaces:

* **`IsNetBrezisPseudomonotoneOn T s`**: the weak-filter/net Brézis pseudomonotonicity condition
  requiring that whenever a `NeBot` filter `l` of points `x i ∈ s` converges weakly to `a ∈ s` with
  `limsup (T (x i) (x i - a)) l ≤ 0` (in `EReal`), every `y ∈ s` satisfies
  `T a (a - y) ≤ liminf (T (x i) (x i - y)) l`.
* **`IsBrezisPseudomonotoneOn T s`**: the classical weak-sequential Brézis pseudomonotonicity
  condition along sequences `x : ℕ → E` converging weakly to `a ∈ s` with
  `limsup (T (x n) (x n - a)) atTop ≤ 0`.
* **`IsLiminfPseudomonotoneOn T s`**: the stronger sequential condition assuming only
  `liminf (T (x n) (x n - a)) atTop ≤ 0`.
* **`IsDemicontinuousOn T s`**: norm-to-weak* continuity of `T : E → StrongDual ℝ E` on `s`.
* **`IsCompletelyContinuousOn T s`**: weak-to-norm sequential continuity on `s`, and
  **`IsWeakNetCompletelyContinuousOn T s`**: weak-filter-to-norm continuity on bounded subsets of
  `s` (satisfied by every compact linear operator `IsCompactOperator`).

## Main results

* `IsNetBrezisPseudomonotoneOn.isBrezisPseudomonotoneOn`,
  `IsLiminfPseudomonotoneOn.isBrezisPseudomonotoneOn`: hierarchy of pseudomonotonicity notions.
* `IsBrezisPseudomonotoneOn.liminf_self_nonneg` and `IsBrezisPseudomonotoneOn.add`: Brézis's
  nonnegative-liminf lemma and stability under addition (and likewise for the net version).
* `IsNetBrezisPseudomonotoneOn.of_isMonotoneOn_of_isHemicontinuousOn`: every monotone
  hemicontinuous operator is net-Brézis (hence sequentially Brézis) pseudomonotone, with no
  boundedness or separability hypothesis.
* `IsNetBrezisPseudomonotoneOn.of_isCompactOperator`: every compact continuous linear operator
  `K : E →L[ℝ] StrongDual ℝ E` is net-Brézis pseudomonotone on every bounded set.
* `exists_isVISolution_of_netBrezis_bounded` and `exists_isVISolution_of_netBrezis_coercive`:
  Brézis existence on bounded and coercive unbounded closed convex domains of arbitrary reflexive
  real Banach spaces (no separability assumed), including the monotone + compact-perturbation
  specializations.
* `exists_isVISolution_of_brezis_bounded_separable`,
  `exists_isVISolution_of_brezis_coercive_separable`,
  `exists_isVISolution_of_brezis_pairingCoercive_separable`: Brézis's classical weak-sequential
  existence theorem on bounded and coercive unbounded separable closed convex domains of arbitrary
  reflexive real Banach spaces, using Eberlein–Šmulian weak sequential compactness.

## References

* [brezis1968] for pseudomonotone operators and variational inequalities in reflexive spaces.
* [brezis2011] for weak compactness and reflexive Banach spaces.
-/

@[expose] public section

open Bornology Filter Metric Set Topology

namespace OptimizationDynamics.VI

universe u

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Helper lemmas for `EReal` `liminf` and `limsup` -/

private theorem ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : ∀ᶠ i in l, f i ≤ c) :
    limsup (fun i ↦ (f i : EReal)) l ≤ (c : EReal) :=
  limsup_le_of_le (by isBoundedDefault) (h.mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)

private theorem ereal_le_liminf_of_eventually_le {α : Type*} {l : Filter α} {f : α → ℝ} {c : ℝ}
    (h : ∀ᶠ i in l, c ≤ f i) :
    (c : EReal) ≤ liminf (fun i ↦ (f i : EReal)) l :=
  le_liminf_of_le (by isBoundedDefault) (h.mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)

private theorem ereal_le_liminf_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    {c : ℝ} (h : Tendsto f l (𝓝 c)) :
    (c : EReal) ≤ liminf (fun i ↦ (f i : EReal)) l := by
  have he : Tendsto (fun i ↦ (f i : EReal)) l (𝓝 (c : EReal)) :=
    (continuous_coe_real_ereal.tendsto c).comp h
  rw [he.liminf_eq]

private theorem ereal_limsup_eq_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    {c : ℝ} (h : Tendsto f l (𝓝 c)) :
    limsup (fun i ↦ (f i : EReal)) l = (c : EReal) :=
  ((continuous_coe_real_ereal.tendsto c).comp h).limsup_eq

private theorem ereal_liminf_eq_of_tendsto {α : Type*} {l : Filter α} [l.NeBot] {f : α → ℝ}
    {c : ℝ} (h : Tendsto f l (𝓝 c)) :
    liminf (fun i ↦ (f i : EReal)) l = (c : EReal) :=
  ((continuous_coe_real_ereal.tendsto c).comp h).liminf_eq

private theorem ereal_add_le_liminf_add {α : Type*} {l : Filter α}
    {f g : α → ℝ} {a b : ℝ}
    (hf : (a : EReal) ≤ liminf (fun i ↦ (f i : EReal)) l)
    (hg : (b : EReal) ≤ liminf (fun i ↦ (g i : EReal)) l) :
    ((a + b : ℝ) : EReal) ≤ liminf (fun i ↦ ((f i + g i : ℝ) : EReal)) l := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact bot_le
  | top => exact absurd hr (not_top_lt)
  | coe r =>
    have hr' : r < a + b := EReal.coe_lt_coe_iff.mp hr
    let ε : ℝ := (a + b - r) / 2
    have hε : 0 < ε := by positivity
    have hfa : ∀ᶠ i in l, a - ε ≤ f i := by
      have hlt : ((a - ε : ℝ) : EReal) < liminf (fun i ↦ (f i : EReal)) l :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hf
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ hi ↦ (EReal.coe_lt_coe_iff.mp hi).le
    have hgb : ∀ᶠ i in l, b - ε ≤ g i := by
      have hlt : ((b - ε : ℝ) : EReal) < liminf (fun i ↦ (g i : EReal)) l :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hg
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ hi ↦ (EReal.coe_lt_coe_iff.mp hi).le
    refine ereal_le_liminf_of_eventually_le ?_
    filter_upwards [hfa, hgb] with i hfi hgi
    dsimp only [ε] at hfi hgi
    linarith

private theorem ereal_limsup_left_nonpos_of_add {α : Type*} {l : Filter α}
    {f g : α → ℝ}
    (hadd : limsup (fun i ↦ ((f i + g i : ℝ) : EReal)) l ≤ 0)
    (hg : (0 : EReal) ≤ liminf (fun i ↦ (g i : EReal)) l) :
    limsup (fun i ↦ (f i : EReal)) l ≤ 0 := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact absurd hr (not_lt_bot)
  | top => exact le_top
  | coe r =>
    have hr' : 0 < r := EReal.coe_pos.mp hr
    let ε : ℝ := r / 2
    have hε : 0 < ε := by positivity
    have hfg : ∀ᶠ i in l, f i + g i ≤ ε := by
      have hlt : limsup (fun i ↦ ((f i + g i : ℝ) : EReal)) l < (ε : EReal) :=
        lt_of_le_of_lt hadd (EReal.coe_pos.mpr hε)
      exact (eventually_lt_of_limsup_lt hlt).mono fun _ hi ↦ (EReal.coe_lt_coe_iff.mp hi).le
    have hge : ∀ᶠ i in l, -ε ≤ g i := by
      have hlt : ((-ε : ℝ) : EReal) < liminf (fun i ↦ (g i : EReal)) l :=
        lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hg
      exact (eventually_lt_of_lt_liminf hlt).mono fun _ hi ↦ (EReal.coe_lt_coe_iff.mp hi).le
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [hfg, hge] with i h1 h2
    dsimp only [ε] at h1 h2
    linarith

private theorem ereal_limsup_le_of_add_tendsto_zero {α : Type*} {l : Filter α}
    {f g : α → ℝ}
    (hf : limsup (fun i ↦ (f i : EReal)) l ≤ 0)
    (hg : Tendsto g l (𝓝 0)) :
    limsup (fun i ↦ ((f i + g i : ℝ) : EReal)) l ≤ 0 := by
  refine le_of_forall_gt_imp_ge_of_dense fun r hr ↦ ?_
  induction r using EReal.rec with
  | bot => exact absurd hr (not_lt_bot)
  | top => exact le_top
  | coe r =>
    have hr' : 0 < r := EReal.coe_pos.mp hr
    let ε : ℝ := r / 2
    have hε : 0 < ε := by positivity
    have hfe : ∀ᶠ i in l, f i ≤ ε := by
      have hlt : limsup (fun i ↦ (f i : EReal)) l < (ε : EReal) :=
        lt_of_le_of_lt hf (EReal.coe_pos.mpr hε)
      exact (eventually_lt_of_limsup_lt hlt).mono fun _ hi ↦ (EReal.coe_lt_coe_iff.mp hi).le
    have hge : ∀ᶠ i in l, g i ≤ ε := by
      have hmem := hg.eventually (gt_mem_nhds hε)
      exact hmem.mono fun _ hi ↦ hi.le
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [hfe, hge] with i h1 h2
    dsimp only [ε] at h1 h2
    linarith

private theorem ereal_le_liminf_of_add_tendsto_zero {α : Type*} {l : Filter α} [l.NeBot]
    {f g : α → ℝ} {a : ℝ}
    (hf : (a : EReal) ≤ liminf (fun i ↦ (f i : EReal)) l)
    (hg : Tendsto g l (𝓝 0)) :
    (a : EReal) ≤ liminf (fun i ↦ ((f i + g i : ℝ) : EReal)) l := by
  simpa only [add_zero] using ereal_add_le_liminf_add hf (ereal_le_liminf_of_tendsto hg)

/-! ### Continuity and Brézis pseudomonotonicity definitions -/

/-- `T : E → StrongDual ℝ E` is *demicontinuous* on `s` if it is continuous from `s` (with the
norm topology) to the weak-* topology on `StrongDual ℝ E`. -/
def IsDemicontinuousOn (T : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ s → ∀ _v : E, ContinuousWithinAt (fun z ↦ T z _v) s x

/-- A continuous operator on `s` is demicontinuous on `s`. -/
theorem _root_.ContinuousOn.isDemicontinuousOn {T : E → StrongDual ℝ E} {s : Set E}
    (hT : ContinuousOn T s) : IsDemicontinuousOn T s :=
  fun x hx _v ↦ (hT x hx).clm_apply continuousWithinAt_const

/-- A demicontinuous operator on a convex set is hemicontinuous there. -/
theorem IsDemicontinuousOn.isHemicontinuousOn {T : E → StrongDual ℝ E} {s : Set E}
    (hs : Convex ℝ s) (hT : IsDemicontinuousOn T s) : IsHemicontinuousOn T s := by
  intro x hx y hy
  have hseg : MapsTo (fun t : ℝ ↦ x + t • (y - x)) (Ioc 0 1) s := fun t ht ↦
    hs.add_smul_sub_mem hx hy ⟨ht.1.le, ht.2⟩
  have hpath : ContinuousWithinAt (fun t : ℝ ↦ x + t • (y - x)) (Ioc 0 1) 0 := by
    have : Continuous (fun t : ℝ ↦ x + t • (y - x)) := by fun_prop
    exact this.continuousWithinAt
  have hTx : ContinuousWithinAt (fun z ↦ T z (y - x)) s (x + (0 : ℝ) • (y - x)) := by
    simpa only [zero_smul, add_zero] using hT hx (y - x)
  exact ContinuousWithinAt.comp (g := fun z ↦ T z (y - x)) (f := fun t : ℝ ↦ x + t • (y - x))
    hTx hpath hseg

/-- `T : E → StrongDual ℝ E` is *completely continuous* on `s` if every sequence in `s` converging
weakly to a point `a ∈ s` has norm-convergent images `T (x n) → T a`. -/
def IsCompletelyContinuousOn (T : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x : ℕ → E⦄ ⦃a : E⦄, (∀ n, x n ∈ s) → a ∈ s →
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E a)) →
    Tendsto (fun n ↦ T (x n)) atTop (𝓝 (T a))

/-- `T : E → StrongDual ℝ E` is *weak-net completely continuous* on `s` if every weakly convergent
filter contained in a bounded subset of `s` has norm-convergent images. Every compact continuous
linear operator satisfies this property. -/
def IsWeakNetCompletelyContinuousOn (T : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃α : Type u⦄ ⦃l : Filter α⦄ [l.NeBot] ⦃x : α → E⦄ ⦃a : E⦄,
    (∀ᶠ i in l, x i ∈ s) → a ∈ s → IsBounded (range x) →
    Tendsto (fun i ↦ toWeakSpace ℝ E (x i)) l (𝓝 (toWeakSpace ℝ E a)) →
    Tendsto (fun i ↦ T (x i)) l (𝓝 (T a))

/-- Every compact continuous linear operator `K : E →L[ℝ] StrongDual ℝ E` is weak-net completely
continuous on every set `s`. -/
theorem _root_.IsCompactOperator.isWeakNetCompletelyContinuousOn {K : E →L[ℝ] StrongDual ℝ E}
    (hK : IsCompactOperator K) (s : Set E) : IsWeakNetCompletelyContinuousOn K s := by
  intro α l _ x a _ _ hbdd hx
  obtain ⟨C, hC, hKC⟩ := hK.image_subset_compact_of_bounded (f := (K : E →ₗ[ℝ] StrongDual ℝ E)) hbdd
  have hev : ∀ᶠ i in l, K (x i) ∈ C := Eventually.of_forall fun i ↦ hKC ⟨x i, mem_range_self i, rfl⟩
  by_contra hnot
  rw [_root_.tendsto_nhds] at hnot
  push Not at hnot
  obtain ⟨U, hUo, hKaU, hfreq⟩ := hnot
  have hfreq : ∃ᶠ i in l, K (x i) ∉ U := fun hS ↦ by
    have : ∀ᶠ i in l, K (x i) ∈ U := hS.mono fun i hi ↦ not_not.mp hi
    exact hfreq this
  let l' : Filter α := l ⊓ 𝓟 {i | K (x i) ∉ U}
  have : l'.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hle : l' ≤ l := inf_le_left
  have hKC_ev : ∀ᶠ i in l', K (x i) ∈ C \ U := by
    have h1 : ∀ᶠ i in l', K (x i) ∈ C := hev.filter_mono hle
    have h2 : ∀ᶠ i in l', K (x i) ∉ U := mem_inf_of_right (mem_principal_self _)
    filter_upwards [h1, h2] with i hi1 hi2
    exact ⟨hi1, hi2⟩
  have hCU : IsCompact (C \ U) := hC.diff hUo
  obtain ⟨b, hbCU, hcl⟩ := hCU.exists_clusterPt (f := map (fun i ↦ K (x i)) l')
    (le_principal_iff.mpr (mem_map.mpr hKC_ev))
  have hbeq : b = K a := by
    refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun g ↦ ?_
    have hw : Tendsto (fun i ↦ g (K (x i))) l' (𝓝 (g (K a))) :=
      (tendsto_toWeakSpace_iff.mp hx (g.comp K)).mono_left hle
    have hclg : ClusterPt (g b) (map (fun i ↦ g (K (x i))) l') := by
      have h : ClusterPt (g b) (map g (map (fun i ↦ K (x i)) l')) :=
        hcl.map g.continuous.continuousAt Filter.tendsto_map
      simpa only [Filter.map_map, Function.comp_def] using h
    by_contra hne
    obtain ⟨V₁, V₂, hV₁, hV₂, hbV₁, hKaV₂, hdisj⟩ := t2_separation hne
    have h1 : ∃ᶠ i in l', g (K (x i)) ∈ V₁ := by
      rw [ClusterPt] at hclg
      exact Filter.frequently_iff.mpr fun {S} hS ↦ by
        obtain ⟨_, hv, i, hiS, rfl⟩ :=
          hclg.nonempty_of_mem (Filter.inter_mem_inf (hV₁.mem_nhds hbV₁) (image_mem_map hS))
        exact ⟨i, hiS, hv⟩
    have h2 : ∀ᶠ i in l', g (K (x i)) ∈ V₂ := hw.eventually (hV₂.mem_nhds hKaV₂)
    obtain ⟨i, hi1, hi2⟩ := (h1.and_eventually h2).exists
    exact Set.disjoint_left.mp hdisj hi1 hi2
  exact hbCU.2 (hbeq ▸ hKaU)

/-- **Brézis weak-sequential pseudomonotonicity** (`[brezis1968]`) on a set `s`:
whenever a sequence `x n ∈ s` converges weakly to `a ∈ s` with
`limsup ⟨T (x n), x n - a⟩ ≤ 0`, every `y ∈ s` satisfies
`⟨T a, a - y⟩ ≤ liminf ⟨T (x n), x n - y⟩`. -/
def IsBrezisPseudomonotoneOn (T : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x : ℕ → E⦄ ⦃a : E⦄, (∀ n, x n ∈ s) → a ∈ s →
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E a)) →
    limsup (fun n ↦ (T (x n) (x n - a) : EReal)) atTop ≤ 0 →
    ∀ ⦃y⦄, y ∈ s → (T a (a - y) : EReal) ≤ liminf (fun n ↦ (T (x n) (x n - y) : EReal)) atTop

/-- Stronger `liminf`-hypothesis variant of weak-sequential Brézis pseudomonotonicity:
`x n ⇀ a` and `liminf ⟨T (x n), x n - a⟩ ≤ 0` implies
`∀ y ∈ s, ⟨T a, a - y⟩ ≤ liminf ⟨T (x n), x n - y⟩`. -/
def IsLiminfPseudomonotoneOn (T : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃x : ℕ → E⦄ ⦃a : E⦄, (∀ n, x n ∈ s) → a ∈ s →
    Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E a)) →
    liminf (fun n ↦ (T (x n) (x n - a) : EReal)) atTop ≤ 0 →
    ∀ ⦃y⦄, y ∈ s → (T a (a - y) : EReal) ≤ liminf (fun n ↦ (T (x n) (x n - y) : EReal)) atTop

/-- Filter/net generalization of Brézis pseudomonotonicity on a set `s`. This notion applies on
arbitrary (possibly non-separable) reflexive real Banach spaces without requiring weak
metrizability. -/
def IsNetBrezisPseudomonotoneOn (T : E → StrongDual ℝ E) (s : Set E) : Prop :=
  ∀ ⦃α : Type u⦄ ⦃l : Filter α⦄ [l.NeBot] ⦃x : α → E⦄ ⦃a : E⦄,
    (∀ᶠ i in l, x i ∈ s) → a ∈ s → IsBounded (range x) →
    Tendsto (fun i ↦ toWeakSpace ℝ E (x i)) l (𝓝 (toWeakSpace ℝ E a)) →
    limsup (fun i ↦ (T (x i) (x i - a) : EReal)) l ≤ 0 →
    ∀ ⦃y⦄, y ∈ s → (T a (a - y) : EReal) ≤ liminf (fun i ↦ (T (x i) (x i - y) : EReal)) l

/-- Net Brézis pseudomonotonicity implies classical sequential Brézis pseudomonotonicity (since
every weakly convergent sequence is norm-bounded by uniform boundedness). -/
theorem IsNetBrezisPseudomonotoneOn.isBrezisPseudomonotoneOn {T : E → StrongDual ℝ E} {s : Set E}
    (hT : IsNetBrezisPseudomonotoneOn T s) : IsBrezisPseudomonotoneOn T s := by
  intro x a hx ha hw hsup y hy
  let l : Filter (ULift.{u} ℕ) := comap ULift.down atTop
  have : l.NeBot := Filter.comap_neBot fun S hS ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp hS
    exact ⟨ULift.up N, hN N le_rfl⟩
  have hmap : map ULift.down l = atTop := map_comap_of_surjective ULift.down_surjective atTop
  have hres := hT (α := ULift.{u} ℕ) (l := l) (x := fun k ↦ x k.down) (a := a)
    (Eventually.of_forall fun k ↦ hx k.down) ha
    ((isBounded_range_of_tendsto_toWeakSpace hw).subset fun _ ⟨k, hk⟩ ↦ ⟨k.down, hk⟩)
    (hw.comp (tendsto_comap (f := ULift.down)))
    (by
      have heq : limsup (fun k : ULift.{u} ℕ ↦ (T (x k.down) (x k.down - a) : EReal)) l =
          limsup (fun n ↦ (T (x n) (x n - a) : EReal)) atTop := by
        have hmem_iff : ∀ P : EReal → Prop,
            (∀ᶠ k : ULift.{u} ℕ in l, P (T (x k.down) (x k.down - a))) ↔
              ∀ᶠ n in atTop, P (T (x n) (x n - a)) := fun P ↦ by
          constructor
          · intro hk
            obtain ⟨S, hS, hsub⟩ := mem_comap.mp hk
            refine Filter.mem_of_superset hS fun n hn ↦ hsub (a := ULift.up n) hn
          · intro hn
            exact Filter.mem_comap.mpr ⟨_, hn, fun _ hk ↦ hk⟩
        dsimp only [limsup, limsSup]
        congr 1; ext r; exact hmem_iff (· ≤ r)
      rwa [heq])
    hy
  have heq : liminf (fun k : ULift.{u} ℕ ↦ (T (x k.down) (x k.down - y) : EReal)) l =
      liminf (fun n ↦ (T (x n) (x n - y) : EReal)) atTop := by
    have hmem_iff : ∀ P : EReal → Prop,
        (∀ᶠ k : ULift.{u} ℕ in l, P (T (x k.down) (x k.down - y))) ↔
          ∀ᶠ n in atTop, P (T (x n) (x n - y)) := fun P ↦ by
      constructor
      · intro hk
        obtain ⟨S, hS, hsub⟩ := mem_comap.mp hk
        refine Filter.mem_of_superset hS fun n hn ↦ hsub (a := ULift.up n) hn
      · intro hn
        exact Filter.mem_comap.mpr ⟨_, hn, fun _ hk ↦ hk⟩
    dsimp only [liminf, limsInf]
    congr 1; ext r; exact hmem_iff (r ≤ ·)
  rwa [heq] at hres

/-- The `liminf`-hypothesis variant implies classical `limsup` Brézis pseudomonotonicity. -/
theorem IsLiminfPseudomonotoneOn.isBrezisPseudomonotoneOn {T : E → StrongDual ℝ E} {s : Set E}
    (hT : IsLiminfPseudomonotoneOn T s) : IsBrezisPseudomonotoneOn T s :=
  fun _ _ hx ha hw hsup _ hy ↦ hT hx ha hw ((liminf_le_limsup (by isBoundedDefault)
    (by isBoundedDefault)).trans hsup) hy

/-! ### Self-liminf nonnegativity and addition stability -/

/-- For a Brézis pseudomonotone operator, every weakly convergent sequence in `s` satisfies
`0 ≤ liminf ⟨T (x n), x n - a⟩`. -/
theorem IsBrezisPseudomonotoneOn.liminf_self_nonneg {T : E → StrongDual ℝ E} {s : Set E}
    (hT : IsBrezisPseudomonotoneOn T s) {x : ℕ → E} {a : E} (hx : ∀ n, x n ∈ s) (ha : a ∈ s)
    (hw : Tendsto (fun n ↦ toWeakSpace ℝ E (x n)) atTop (𝓝 (toWeakSpace ℝ E a))) :
    (0 : EReal) ≤ liminf (fun n ↦ (T (x n) (x n - a) : EReal)) atTop := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hlr, hr0⟩ := EReal.exists_between_coe_real hlt
  have hfreq : ∃ᶠ n in atTop, T (x n) (x n - a) < r :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlr).mono fun _ hi ↦
      EReal.coe_lt_coe_iff.mp hi
  obtain ⟨φ, hφ, hφlt⟩ := extraction_of_frequently_atTop hfreq
  have hsup : limsup (fun k ↦ (T (x (φ k)) (x (φ k) - a) : EReal)) atTop ≤ (r : EReal) :=
    ereal_limsup_le_of_eventually_le (Eventually.of_forall fun k ↦ (hφlt k).le)
  have hres := hT (fun k ↦ hx (φ k)) ha (hw.comp hφ.tendsto_atTop) (hsup.trans hr0.le) ha
  simp only [sub_self, map_zero, EReal.coe_zero] at hres
  have hbad : liminf (fun k ↦ (T (x (φ k)) (x (φ k) - a) : EReal)) atTop ≤ (r : EReal) :=
    (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hsup
  exact not_lt_of_ge (hres.trans hbad) hr0

/-- For a net-Brézis pseudomonotone operator, every bounded weakly convergent filter in `s`
satisfies `0 ≤ liminf ⟨T (x i), x i - a⟩`. -/
theorem IsNetBrezisPseudomonotoneOn.liminf_self_nonneg {T : E → StrongDual ℝ E} {s : Set E}
    (hT : IsNetBrezisPseudomonotoneOn T s) {α : Type u} {l : Filter α} {x : α → E}
    {a : E} (hx : ∀ᶠ i in l, x i ∈ s) (ha : a ∈ s) (hb : IsBounded (range x))
    (hw : Tendsto (fun i ↦ toWeakSpace ℝ E (x i)) l (𝓝 (toWeakSpace ℝ E a))) :
    (0 : EReal) ≤ liminf (fun i ↦ (T (x i) (x i - a) : EReal)) l := by
  by_contra hlt
  push Not at hlt
  obtain ⟨r, hlr, hr0⟩ := EReal.exists_between_coe_real hlt
  have hfreq : ∃ᶠ i in l, T (x i) (x i - a) < r :=
    (frequently_lt_of_liminf_lt (by isBoundedDefault) hlr).mono fun _ hi ↦
      EReal.coe_lt_coe_iff.mp hi
  let l' : Filter α := l ⊓ 𝓟 {i | T (x i) (x i - a) < r}
  have : l'.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hle : l' ≤ l := inf_le_left
  have hev : ∀ᶠ i in l', T (x i) (x i - a) ≤ r := by
    have hmem : ∀ᶠ i in l', T (x i) (x i - a) < r := mem_inf_of_right (mem_principal_self _)
    exact hmem.mono fun _ hi ↦ hi.le
  have hsup : limsup (fun i ↦ (T (x i) (x i - a) : EReal)) l' ≤ (r : EReal) :=
    ereal_limsup_le_of_eventually_le hev
  have hres := hT (hx.filter_mono hle) ha hb (hw.mono_left hle) (hsup.trans hr0.le) ha
  simp only [sub_self, map_zero, EReal.coe_zero] at hres
  have hbad : liminf (fun i ↦ (T (x i) (x i - a) : EReal)) l' ≤ (r : EReal) :=
    (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hsup
  exact not_lt_of_ge (hres.trans hbad) hr0

/-- **Stability under addition (`[brezis1968]`)**: the sum of two Brézis pseudomonotone operators
is Brézis pseudomonotone. -/
@[main_result, cite brezis1968 "Proposition 10, sum of pseudomonotone operators"]
theorem IsBrezisPseudomonotoneOn.add {T₁ T₂ : E → StrongDual ℝ E} {s : Set E}
    (h₁ : IsBrezisPseudomonotoneOn T₁ s) (h₂ : IsBrezisPseudomonotoneOn T₂ s) :
    IsBrezisPseudomonotoneOn (fun x ↦ T₁ x + T₂ x) s := by
  intro x a hx ha hw hsup y hy
  have hadd : limsup (fun n ↦ ((T₁ (x n) (x n - a) + T₂ (x n) (x n - a) : ℝ) : EReal)) atTop ≤ 0 :=
    by simpa only [add_apply] using hsup
  have h1sup : limsup (fun n ↦ (T₁ (x n) (x n - a) : EReal)) atTop ≤ 0 :=
    ereal_limsup_left_nonpos_of_add hadd (h₂.liminf_self_nonneg hx ha hw)
  have hadd' : limsup (fun n ↦ ((T₂ (x n) (x n - a) + T₁ (x n) (x n - a) : ℝ) : EReal)) atTop ≤ 0 :=
    by simpa only [add_comm] using hadd
  have h2sup : limsup (fun n ↦ (T₂ (x n) (x n - a) : EReal)) atTop ≤ 0 :=
    ereal_limsup_left_nonpos_of_add hadd' (h₁.liminf_self_nonneg hx ha hw)
  have h1inf := h₁ hx ha hw h1sup hy
  have h2inf := h₂ hx ha hw h2sup hy
  simpa only [add_apply] using ereal_add_le_liminf_add h1inf h2inf

/-- The sum of two net-Brézis pseudomonotone operators is net-Brézis pseudomonotone. -/
theorem IsNetBrezisPseudomonotoneOn.add {T₁ T₂ : E → StrongDual ℝ E} {s : Set E}
    (h₁ : IsNetBrezisPseudomonotoneOn T₁ s) (h₂ : IsNetBrezisPseudomonotoneOn T₂ s) :
    IsNetBrezisPseudomonotoneOn (fun x ↦ T₁ x + T₂ x) s := by
  intro α l _ x a hx ha hb hw hsup y hy
  have hadd : limsup (fun i ↦ ((T₁ (x i) (x i - a) + T₂ (x i) (x i - a) : ℝ) : EReal)) l ≤ 0 := by
    simpa only [add_apply] using hsup
  have h1sup : limsup (fun i ↦ (T₁ (x i) (x i - a) : EReal)) l ≤ 0 :=
    ereal_limsup_left_nonpos_of_add hadd (h₂.liminf_self_nonneg hx ha hb hw)
  have hadd' : limsup (fun i ↦ ((T₂ (x i) (x i - a) + T₁ (x i) (x i - a) : ℝ) : EReal)) l ≤ 0 := by
    simpa only [add_comm] using hadd
  have h2sup : limsup (fun i ↦ (T₂ (x i) (x i - a) : EReal)) l ≤ 0 :=
    ereal_limsup_left_nonpos_of_add hadd' (h₁.liminf_self_nonneg hx ha hb hw)
  have h1inf := h₁ hx ha hb hw h1sup hy
  have h2inf := h₂ hx ha hb hw h2sup hy
  simpa only [add_apply] using ereal_add_le_liminf_add h1inf h2inf

/-! ### Key specializations: monotone hemicontinuous, completely continuous, and compact -/

/-- Every monotone hemicontinuous operator on a convex set `s` is net-Brézis (hence sequentially
Brézis) pseudomonotone, with no boundedness, demicontinuity, or separability hypothesis
(`[brezis1968]`). -/
@[main_result, cite brezis1968 "Monotone hemicontinuous operators are pseudomonotone"
  (relation := generalizes)]
theorem IsNetBrezisPseudomonotoneOn.of_isMonotoneOn_of_isHemicontinuousOn
    {T : E → StrongDual ℝ E} {s : Set E} (hs : Convex ℝ s)
    (hmono : IsMonotoneOn T s) (hhemi : IsHemicontinuousOn T s) :
    IsNetBrezisPseudomonotoneOn T s := by
  intro α l _ x a hx ha _ hw hsup y hy
  have hlim_a : Tendsto (fun i ↦ T a (x i - a)) l (𝓝 0) := by
    have := tendsto_toWeakSpace_iff.mp hw (T a)
    simpa only [map_sub, sub_self] using this.sub_const (T a a)
  have hlow_a : (0 : EReal) ≤ liminf (fun i ↦ (T (x i) (x i - a) : EReal)) l := by
    have hge : ∀ᶠ i in l, T a (x i - a) ≤ T (x i) (x i - a) := hx.mono fun i hi ↦ by
      have hm := hmono hi ha
      simp only [sub_apply] at hm
      linarith
    exact (ereal_le_liminf_of_tendsto hlim_a).trans
      (liminf_le_liminf (hge.mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)
        (by isBoundedDefault) (by isBoundedDefault))
  have htend_self : Tendsto (fun i ↦ T (x i) (x i - a)) l (𝓝 0) := by
    have heq_liminf : liminf (fun i ↦ (T (x i) (x i - a) : EReal)) l = 0 :=
      le_antisymm ((liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans hsup) hlow_a
    have heq_limsup : limsup (fun i ↦ (T (x i) (x i - a) : EReal)) l = 0 :=
      le_antisymm hsup (hlow_a.trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)))
    have hE : Tendsto (fun i ↦ Real.toEReal (T (x i) (x i - a))) l (𝓝 (Real.toEReal 0)) :=
      tendsto_of_le_liminf_of_limsup_le heq_liminf.ge heq_limsup.le
        (by isBoundedDefault) (by isBoundedDefault)
    exact (EReal.isEmbedding_coe.tendsto_nhds_iff (f := fun i ↦ T (x i) (x i - a))).mpr hE
  have hseg_bound : ∀ t ∈ Ioc (0 : ℝ) 1,
      (T (a + t • (y - a)) (a - y) : EReal) ≤ liminf (fun i ↦ (T (x i) (x i - y) : EReal)) l := by
    intro t ht
    set z : E := a + t • (y - a)
    have hz : z ∈ s := hs.add_smul_sub_mem ha hy ⟨ht.1.le, ht.2⟩
    have hlim_z : Tendsto (fun i ↦ T z (x i - a)) l (𝓝 0) := by
      have := tendsto_toWeakSpace_iff.mp hw (T z)
      simpa only [map_sub, sub_self] using this.sub_const (T z a)
    have hdiff_tend : Tendsto (fun i ↦
        (1 - t⁻¹) * T (x i) (x i - a) + t⁻¹ * T z (x i - a)) l (𝓝 0) := by
      simpa only [mul_zero, add_zero] using
        (htend_self.const_mul (1 - t⁻¹)).add (hlim_z.const_mul t⁻¹)
    have hge : ∀ᶠ i in l,
        T z (a - y) + ((1 - t⁻¹) * T (x i) (x i - a) + t⁻¹ * T z (x i - a)) ≤
          T (x i) (x i - y) := hx.mono fun i hi ↦ by
      have hm := hmono hi hz
      have hdecomp : x i - z = (x i - a) - t • (y - a) := by simp [z]; abel
      have hy_decomp : x i - y = (x i - a) + (a - y) := by abel
      rw [sub_apply, hdecomp, map_sub, map_sub, map_smul, smul_eq_mul] at hm
      rw [hy_decomp, map_add]
      have htpos : 0 < t := ht.1
      have hstep :
          T z (a - y) + t⁻¹ * T z (x i - a) - t⁻¹ * T (x i) (x i - a) ≤ T (x i) (a - y) := by
        have hmul : t * (T z (a - y) + t⁻¹ * T z (x i - a) - t⁻¹ * T (x i) (x i - a)) ≤
            t * T (x i) (a - y) := by
          have hzneg : T z (a - y) = -T z (y - a) := by rw [← neg_sub y a, map_neg]
          have hxneg : T (x i) (a - y) = -T (x i) (y - a) := by rw [← neg_sub y a, map_neg]
          have hxm : T (x i) (x i - a) = T (x i) (x i) - T (x i) a := map_sub _ _ _
          have hzm : T z (x i - a) = T z (x i) - T z a := map_sub _ _ _
          have hzsub : T z (x i - a - t • (y - a)) = T z (x i - a) - t * T z (y - a) := by
            rw [map_sub, map_smul, smul_eq_mul]
          rw [hzsub] at hm
          rw [hzneg, hxneg, hxm, hzm]
          field_simp [htpos.ne']
          linarith
        exact le_of_mul_le_mul_left hmul htpos
      linarith
    have hlow := ereal_le_liminf_of_add_tendsto_zero (a := T z (a - y))
      (ereal_le_liminf_of_eventually_le (Eventually.of_forall fun _ ↦ le_rfl)) hdiff_tend
    exact hlow.trans (liminf_le_liminf (hge.mono fun _ hi ↦ EReal.coe_le_coe_iff.mpr hi)
      (by isBoundedDefault) (by isBoundedDefault))
  have hlim_t : Tendsto (fun t : ℝ ↦ (T (a + t • (y - a)) (a - y) : EReal))
      (𝓝[Ioc 0 1] 0) (𝓝 (T a (a - y) : EReal)) := by
    have hreal :
        Tendsto (fun t : ℝ ↦ T (a + t • (y - a)) (a - y)) (𝓝[Ioc 0 1] 0) (𝓝 (T a (a - y))) := by
      have hneg := (hhemi ha hy).tendsto.neg
      simpa only [← map_neg, neg_sub, zero_smul, add_zero] using hneg
    exact (continuous_coe_real_ereal.tendsto _).comp hreal
  have : (𝓝[Ioc (0 : ℝ) 1] 0).NeBot := by
    rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one]; infer_instance
  exact le_of_tendsto hlim_t (eventually_nhdsWithin_of_forall hseg_bound)

/-- Every monotone hemicontinuous operator on a convex set is Brézis pseudomonotone. -/
theorem IsBrezisPseudomonotoneOn.of_isMonotoneOn_of_isHemicontinuousOn
    {T : E → StrongDual ℝ E} {s : Set E} (hs : Convex ℝ s)
    (hmono : IsMonotoneOn T s) (hhemi : IsHemicontinuousOn T s) :
    IsBrezisPseudomonotoneOn T s :=
  (IsNetBrezisPseudomonotoneOn.of_isMonotoneOn_of_isHemicontinuousOn hs hmono
    hhemi).isBrezisPseudomonotoneOn

/-- Every weak-net completely continuous operator is net-Brézis pseudomonotone. -/
theorem IsWeakNetCompletelyContinuousOn.isNetBrezisPseudomonotoneOn
    {T : E → StrongDual ℝ E} {s : Set E} (hT : IsWeakNetCompletelyContinuousOn T s) :
    IsNetBrezisPseudomonotoneOn T s := by
  intro α l _ x a hx ha hb hw _ y _
  have hnorm : Tendsto (fun i ↦ T (x i)) l (𝓝 (T a)) := hT hx ha hb hw
  obtain ⟨R, hR⟩ := (hb.union (isBounded_singleton (x := y))).exists_norm_le
  have hdiff : Tendsto (fun i ↦ (T (x i) - T a) (x i - y)) l (𝓝 0) := by
    refine squeeze_zero_norm (a := fun i ↦ ‖T (x i) - T a‖ * (R + R)) (fun i ↦ ?_) ?_
    · calc ‖(T (x i) - T a) (x i - y)‖
          ≤ ‖T (x i) - T a‖ * ‖x i - y‖ := (T (x i) - T a).le_opNorm _
        _ ≤ ‖T (x i) - T a‖ * (R + R) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add
              (hR _ (Or.inl (mem_range_self i))) (hR _ (Or.inr rfl)))
    · simpa only [sub_self, norm_zero, zero_mul] using
        ((hnorm.sub_const (T a)).norm).mul_const (R + R)
  have hweak : Tendsto (fun i ↦ T a (x i - y)) l (𝓝 (T a (a - y))) := by
    simpa only [map_sub] using (tendsto_toWeakSpace_iff.mp hw (T a)).sub_const (T a y)
  have htot : Tendsto (fun i ↦ T (x i) (x i - y)) l (𝓝 (T a (a - y))) := by
    simpa only [sub_apply, sub_add_cancel, zero_add] using hdiff.add hweak
  rw [ereal_liminf_eq_of_tendsto htot]

/-- Every compact continuous linear operator `K : E →L[ℝ] StrongDual ℝ E` is net-Brézis
pseudomonotone on every set `s`. -/
theorem IsNetBrezisPseudomonotoneOn.of_isCompactOperator {K : E →L[ℝ] StrongDual ℝ E}
    (hK : IsCompactOperator K) (s : Set E) : IsNetBrezisPseudomonotoneOn K s :=
  (hK.isWeakNetCompletelyContinuousOn s).isNetBrezisPseudomonotoneOn

/-- Every sequentially completely continuous operator is Brézis pseudomonotone. -/
theorem IsCompletelyContinuousOn.isBrezisPseudomonotoneOn
    {T : E → StrongDual ℝ E} {s : Set E} (hT : IsCompletelyContinuousOn T s) :
    IsBrezisPseudomonotoneOn T s := by
  intro x a hx ha hw _ y _
  have hnorm : Tendsto (fun n ↦ T (x n)) atTop (𝓝 (T a)) := hT hx ha hw
  have hb := isBounded_range_of_tendsto_toWeakSpace hw
  obtain ⟨R, hR⟩ := (hb.union (isBounded_singleton (x := y))).exists_norm_le
  have hdiff : Tendsto (fun n ↦ (T (x n) - T a) (x n - y)) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n ↦ ‖T (x n) - T a‖ * (R + R)) (fun n ↦ ?_) ?_
    · calc ‖(T (x n) - T a) (x n - y)‖
          ≤ ‖T (x n) - T a‖ * ‖x n - y‖ := (T (x n) - T a).le_opNorm _
        _ ≤ ‖T (x n) - T a‖ * (R + R) := by
            gcongr
            exact (norm_sub_le _ _).trans (add_le_add
              (hR _ (Or.inl (mem_range_self n))) (hR _ (Or.inr rfl)))
    · simpa only [sub_self, norm_zero, zero_mul] using
        ((hnorm.sub_const (T a)).norm).mul_const (R + R)
  have hweak : Tendsto (fun n ↦ T a (x n - y)) atTop (𝓝 (T a (a - y))) := by
    simpa only [map_sub] using (tendsto_toWeakSpace_iff.mp hw (T a)).sub_const (T a y)
  have htot : Tendsto (fun n ↦ T (x n) (x n - y)) atTop (𝓝 (T a (a - y))) := by
    simpa only [sub_apply, sub_add_cancel, zero_add] using hdiff.add hweak
  rw [ereal_liminf_eq_of_tendsto htot]

/-- A completely continuous perturbation `T + K` of a Brézis pseudomonotone operator `T` is
Brézis pseudomonotone. -/
theorem IsBrezisPseudomonotoneOn.add_completelyContinuous {T K : E → StrongDual ℝ E} {s : Set E}
    (hT : IsBrezisPseudomonotoneOn T s) (hK : IsCompletelyContinuousOn K s) :
    IsBrezisPseudomonotoneOn (fun x ↦ T x + K x) s :=
  hT.add hK.isBrezisPseudomonotoneOn

/-- A compact-linear perturbation `M + K` of a monotone hemicontinuous operator `M` is
net-Brézis pseudomonotone on every convex set (no separability needed). -/
theorem isNetBrezisPseudomonotoneOn_monotone_add_compact {M : E → StrongDual ℝ E}
    {K : E →L[ℝ] StrongDual ℝ E} {s : Set E} (hs : Convex ℝ s)
    (hM : IsMonotoneOn M s) (hhemi : IsHemicontinuousOn M s) (hK : IsCompactOperator K) :
    IsNetBrezisPseudomonotoneOn (fun x ↦ M x + K x) s :=
  (IsNetBrezisPseudomonotoneOn.of_isMonotoneOn_of_isHemicontinuousOn hs hM hhemi).add
    (IsNetBrezisPseudomonotoneOn.of_isCompactOperator hK s)

/-! ### Helper: continuity of the displacement pairing on compact subsets -/

private theorem continuousOn_pairing_of_demicontinuous_bounded
    {T : E → StrongDual ℝ E} {s K : Set E} (hKs : K ⊆ s)
    (hsemi : IsDemicontinuousOn T s) (hbdd : ∃ M, ∀ x ∈ s, ‖T x‖ ≤ M) (y : E) :
    ContinuousOn (fun x ↦ T x (x - y)) K := by
  obtain ⟨M, hM⟩ := hbdd
  intro x hx
  have h1 : Tendsto (fun z ↦ (T z) (x - y)) (𝓝[K] x) (𝓝 (T x (x - y))) :=
    ((hsemi (hKs hx) (x - y)).mono hKs).tendsto
  have h2 : Tendsto (fun z ↦ T z (z - x)) (𝓝[K] x) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun z ↦ max M 0 * ‖z - x‖) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z hz
      calc ‖T z (z - x)‖ ≤ ‖T z‖ * ‖z - x‖ := (T z).le_opNorm _
        _ ≤ max M 0 * ‖z - x‖ :=
            mul_le_mul_of_nonneg_right ((hM z (hKs hz)).trans (le_max_left _ _)) (norm_nonneg _)
    · have hzx : Tendsto (fun z : E ↦ ‖z - x‖) (𝓝[K] x) (𝓝 0) := by
        have hc : Continuous (fun z : E ↦ ‖z - x‖) := by fun_prop
        simpa only [sub_self, norm_zero] using (hc.continuousWithinAt (s := K) (x := x)).tendsto
      simpa only [mul_zero] using hzx.const_mul (max M 0)
  have hsum : Tendsto (fun z ↦ T z (z - x) + T z (x - y)) (𝓝[K] x) (𝓝 (T x (x - y))) := by
    simpa only [zero_add] using h2.add h1
  change Tendsto (fun z ↦ T z (z - y)) (𝓝[K] x) (𝓝 (T x (x - y)))
  simpa only [← map_add, sub_add_sub_cancel] using hsum

/-! ### Brézis existence theorem (net form: arbitrary reflexive real Banach spaces) -/

/-- **Brézis VI existence on bounded closed convex domains** (`[brezis1968]`, net
pseudomonotonicity, arbitrary reflexive real Banach space, no separability required). -/
@[main_result, cite brezis1968 "Theorem 1, existence for pseudomonotone VIs"
  (relation := generalizes)]
theorem exists_isVISolution_of_netBrezis_bounded [NormedSpace.IsReflexive ℝ E]
    {T : E → StrongDual ℝ E} {s : Set E} (hv : Convex ℝ s) (hne : s.Nonempty)
    (hc : IsClosed s) (hb : IsBounded s)
    (hp : IsNetBrezisPseudomonotoneOn T s) (hd : IsDemicontinuousOn T s)
    (hTb : ∃ M, ∀ x ∈ s, ‖T x‖ ≤ M) :
    ∃ x, IsVISolution T s x := by
  classical
  have : Nonempty s := hne.to_subtype
  have hgal : ∀ F : Finset s, F.Nonempty → ∃ x ∈ convexHull ℝ ((↑) '' (F : Set s) : Set E),
      ∀ y ∈ convexHull ℝ ((↑) '' (F : Set s) : Set E), 0 ≤ T x (y - x) := by
    intro F hF
    let K : Set E := convexHull ℝ ((↑) '' (F : Set s) : Set E)
    have hKsub : K ⊆ s := convexHull_min (by rintro _ ⟨u, -, rfl⟩; exact u.2) hv
    have hKcomp : IsCompact K := by
      have h := (F.image (Subtype.val : s → E)).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
      simpa only [K, Finset.coe_image] using h
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    have hKne : K.Nonempty := (Finset.coe_nonempty.mpr (hF.image Subtype.val)).mono
      (by simpa [Finset.coe_image] using subset_convexHull ℝ ((↑) '' (F : Set s) : Set E))
    exact exists_linearPairing_vi_of_continuousOn hKconv hKcomp hKne
      (F := fun x ↦ (T x).toLinearMap)
      (fun y _ ↦ continuousOn_pairing_of_demicontinuous_bounded hKsub hd hTb y)
  have hfin : ∀ F : Finset s, ∃ x ∈ s, ∀ u ∈ F, 0 ≤ T x ((u : E) - x) := by
    intro F
    rcases F.eq_empty_or_nonempty with rfl | hF
    · exact ⟨hne.some, hne.some_mem, by simp⟩
    · obtain ⟨x, hxK, hxvi⟩ := hgal F hF
      have hKsub : convexHull ℝ ((↑) '' (F : Set s) : Set E) ⊆ s :=
        convexHull_min (by rintro _ ⟨u, -, rfl⟩; exact u.2) hv
      refine ⟨x, hKsub hxK, fun u hu ↦ hxvi u (subset_convexHull ℝ _ ⟨u, hu, rfl⟩)⟩
  choose x hx_mem hx_vi using hfin
  have hcomp : IsCompact (toWeakSpace ℝ E '' s) :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image hb hc hv
  obtain ⟨w, hw_mem, hcl⟩ := hcomp.exists_clusterPt
    (f := map (fun F : Finset s ↦ toWeakSpace ℝ E (x F)) atTop)
    (le_principal_iff.mpr
      (mem_map.mpr (Eventually.of_forall fun F ↦ mem_image_of_mem _ (hx_mem F))))
  obtain ⟨a, ha, rfl⟩ := hw_mem
  let l : Filter (Finset s) :=
    atTop ⊓ comap (fun F : Finset s ↦ toWeakSpace ℝ E (x F)) (𝓝 (toWeakSpace ℝ E a))
  have : l.NeBot := Filter.neBot_iff.mpr fun heq ↦ by
    have hempty : (∅ : Set (Finset s)) ∈ l := heq ▸ Filter.empty_mem_iff_bot.mpr rfl
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_inf_iff.mp hempty
    obtain ⟨W, hW, hWV⟩ := mem_comap.mp hV
    have hfreq : ∃ᶠ F : Finset s in atTop, toWeakSpace ℝ E (x F) ∈ W := by
      have hne' :
          (𝓝 (toWeakSpace ℝ E a) ⊓ map (fun F : Finset s ↦ toWeakSpace ℝ E (x F)) atTop).NeBot :=
        hcl
      exact Filter.frequently_iff.mpr fun {S} hS ↦ by
        have hmem : W ∩ (fun F : Finset s ↦ toWeakSpace ℝ E (x F)) '' S ∈
            𝓝 (toWeakSpace ℝ E a) ⊓ map (fun F : Finset s ↦ toWeakSpace ℝ E (x F)) atTop :=
          Filter.inter_mem_inf hW (image_mem_map hS)
        obtain ⟨_, hwW, F, hFS, rfl⟩ := hne'.nonempty_of_mem hmem
        exact ⟨F, hFS, hwW⟩
    obtain ⟨F, hFU, hwW⟩ := (hfreq.and_eventually hU).exists
    have hmemUV : F ∈ U ∩ V := ⟨hwW, hWV hFU⟩
    exact Set.notMem_empty F (hUV ▸ hmemUV)
  have hle_atTop : l ≤ atTop := inf_le_left
  have hw_tend : Tendsto (fun F : Finset s ↦ toWeakSpace ℝ E (x F)) l (𝓝 (toWeakSpace ℝ E a)) :=
    tendsto_comap.mono_left inf_le_right
  have hx_ev : ∀ᶠ F : Finset s in l, x F ∈ s := Eventually.of_forall hx_mem
  have hx_bdd : IsBounded (range x) := hb.subset fun _ ⟨F, hF⟩ ↦ hF ▸ hx_mem F
  have hsup_a : limsup (fun F : Finset s ↦ (T (x F) (x F - a) : EReal)) l ≤ 0 := by
    refine ereal_limsup_le_of_eventually_le ?_
    have hmem_a : ∀ᶠ F : Finset s in atTop, (⟨a, ha⟩ : s) ∈ F :=
      eventually_atTop.mpr ⟨{⟨a, ha⟩}, fun G hG ↦ hG (Finset.mem_singleton_self _)⟩
    exact (hmem_a.filter_mono hle_atTop).mono fun F hF ↦ by
      have hpos := hx_vi F ⟨a, ha⟩ hF
      rw [← neg_sub (x F) a, map_neg] at hpos
      linarith
  refine ⟨a, ha, fun y hy ↦ ?_⟩
  have hinf := hp hx_ev ha hx_bdd hw_tend hsup_a hy
  have hmem_y : ∀ᶠ F : Finset s in atTop, (⟨y, hy⟩ : s) ∈ F :=
    eventually_atTop.mpr ⟨{⟨y, hy⟩}, fun G hG ↦ hG (Finset.mem_singleton_self _)⟩
  have hupper : liminf (fun F : Finset s ↦ (T (x F) (x F - y) : EReal)) l ≤ 0 :=
    (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
      (ereal_limsup_le_of_eventually_le ((hmem_y.filter_mono hle_atTop).mono
        fun F hF ↦ by
          have hpos := hx_vi F ⟨y, hy⟩ hF
          rw [← neg_sub (x F) y, map_neg] at hpos
          linarith))
  have hle_zero : T a (a - y) ≤ 0 := EReal.coe_le_coe_iff.mp (hinf.trans hupper)
  rw [← neg_sub y a, map_neg] at hle_zero
  linarith

/-- **Brézis coercive VI existence** on unbounded closed convex domains under a single-sphere
outward pairing criterion (`[brezis1968]`, arbitrary reflexive real Banach space, net
pseudomonotonicity). -/
@[main_result, cite brezis1968 "Coercive existence for pseudomonotone VIs"
  (relation := generalizes)]
theorem exists_isVISolution_of_netBrezis_coercive [NormedSpace.IsReflexive ℝ E]
    {T : E → StrongDual ℝ E} {s : Set E} (hv : Convex ℝ s) (hc : IsClosed s)
    {a : E} (ha : a ∈ s) {R : ℝ} (hR : 0 < R)
    (hp : IsNetBrezisPseudomonotoneOn T (s ∩ closedBall a R))
    (hd : IsDemicontinuousOn T (s ∩ closedBall a R))
    (hTb : ∃ M, ∀ x ∈ s ∩ closedBall a R, ‖T x‖ ≤ M)
    (hout : ∀ z ∈ s, dist z a = R → 0 < T z (z - a)) :
    ∃ x, IsVISolution T s x := by
  obtain ⟨x, hx⟩ := exists_isVISolution_of_netBrezis_bounded
    (hv.inter (convex_closedBall a R)) ⟨a, ha, mem_closedBall_self hR.le⟩
    (hc.inter isClosed_closedBall) (isBounded_closedBall.subset inter_subset_right)
    hp hd hTb
  have hball := hx.mem_ball_of_boundary_outward ha hR hout
  exact ⟨x, hx.of_inter_nhds hv
    (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall)⟩

/-- **Brézis coercive VI existence** under asymptotic pairing coercivity (`[brezis1968]`, arbitrary
reflexive real Banach space, net pseudomonotonicity). -/
@[main_result, cite brezis1968 "Asymptotic coercivity for pseudomonotone VIs"
  (relation := generalizes)]
theorem exists_isVISolution_of_netBrezis_pairingCoercive [NormedSpace.IsReflexive ℝ E]
    {T : E → StrongDual ℝ E} {s : Set E} (hv : Convex ℝ s) (hc : IsClosed s)
    {a : E} (ha : a ∈ s)
    (hp : IsNetBrezisPseudomonotoneOn T s)
    (hd : IsDemicontinuousOn T s)
    (hTb : ∀ R > 0, ∃ M, ∀ x ∈ s ∩ closedBall a R, ‖T x‖ ≤ M)
    (hco : IsPairingCoerciveOn T s a) :
    ∃ x, IsVISolution T s x := by
  obtain ⟨R, hR, hout⟩ := hco.exists_radius
  have hp' : IsNetBrezisPseudomonotoneOn T (s ∩ closedBall a R) :=
    fun _ _ _ _ _ hx ha' hb hw hsup _ hy ↦
      hp (hx.mono fun _ hi ↦ hi.1) ha'.1 hb hw hsup hy.1
  have hd' : IsDemicontinuousOn T (s ∩ closedBall a R) :=
    fun _ hx v ↦ (hd hx.1 v).mono inter_subset_left
  exact exists_isVISolution_of_netBrezis_coercive hv hc ha hR hp' hd' (hTb R hR) hout

/-- **Monotone + compact-perturbation coercive VI existence** on arbitrary reflexive real Banach
spaces (`[brezis1968]`, no separability required). -/
@[main_result, cite brezis1968 "Compact perturbation of a monotone coercive VI"
  (relation := generalizes)]
theorem exists_isVISolution_of_monotone_add_compact_coercive [NormedSpace.IsReflexive ℝ E]
    {M : E → StrongDual ℝ E} {K : E →L[ℝ] StrongDual ℝ E} {s : Set E}
    (hv : Convex ℝ s) (hc : IsClosed s) {a : E} (ha : a ∈ s)
    (hM : IsMonotoneOn M s) (hd : IsDemicontinuousOn M s)
    (hMb : ∀ R > 0, ∃ C, ∀ x ∈ s ∩ closedBall a R, ‖M x‖ ≤ C)
    (hK : IsCompactOperator K)
    (hco : IsPairingCoerciveOn (fun x ↦ M x + K x) s a) :
    ∃ x, IsVISolution (fun x ↦ M x + K x) s x := by
  have hp : IsNetBrezisPseudomonotoneOn (fun x ↦ M x + K x) s :=
    isNetBrezisPseudomonotoneOn_monotone_add_compact hv hM (hd.isHemicontinuousOn hv) hK
  have hd' : IsDemicontinuousOn (fun x ↦ M x + K x) s := fun x hx v ↦
    (hd hx v).add ((K.continuous.clm_apply continuous_const).continuousWithinAt)
  have hTb : ∀ R > 0, ∃ C, ∀ x ∈ s ∩ closedBall a R, ‖M x + K x‖ ≤ C := by
    intro R hR
    obtain ⟨C, hC⟩ := hMb R hR
    refine ⟨C + ‖K‖ * (‖a‖ + R), fun x hx ↦ ?_⟩
    have hxnorm : ‖x‖ ≤ ‖a‖ + R := by
      have := hx.2
      rw [mem_closedBall, dist_eq_norm] at this
      calc ‖x‖ = ‖(x - a) + a‖ := by abel_nf
        _ ≤ ‖x - a‖ + ‖a‖ := norm_add_le _ _
        _ ≤ R + ‖a‖ := add_le_add_left this _
        _ = ‖a‖ + R := by ring
    exact (norm_add_le _ _).trans (add_le_add (hC x hx)
      ((K.le_opNorm x).trans (mul_le_mul_of_nonneg_left hxnorm (norm_nonneg K))))
  exact exists_isVISolution_of_netBrezis_pairingCoercive hv hc ha hp hd' hTb hco

/-! ### Classical weak-sequential Brézis existence (separable domains in reflexive Banach spaces) -/

/-- **Classical Brézis weak-sequential VI existence** (`[brezis1968]`) on nonempty bounded closed
convex separable domains in an arbitrary reflexive real Banach space. It differs from the classical
statement by explicitly assuming separability of the domain `s` to extract a weakly convergent
Galerkin subsequence via Eberlein–Šmulian weak sequential compactness. -/
@[main_result, cite brezis1968 "Theorem 1, weak-sequential pseudomonotone VI existence"
  (relation := adapted)]
theorem exists_isVISolution_of_brezis_bounded_separable [NormedSpace.IsReflexive ℝ E]
    {T : E → StrongDual ℝ E} {s : Set E} (hv : Convex ℝ s) (hne : s.Nonempty)
    (hc : IsClosed s) (hb : IsBounded s) (hsep : TopologicalSpace.IsSeparable s)
    (hp : IsBrezisPseudomonotoneOn T s) (hd : IsDemicontinuousOn T s)
    (hTb : ∃ M, ∀ x ∈ s, ‖T x‖ ≤ M) :
    ∃ x, IsVISolution T s x := by
  classical
  -- Pick a countable dense sequence in `s`.
  have hseq : ∃ c : ℕ → E, (∀ n, c n ∈ s) ∧ s ⊆ closure (range c) := by
    have : TopologicalSpace.SeparableSpace s := hsep.separableSpace
    have : Nonempty s := hne.to_subtype
    obtain ⟨A, hAc, hAd⟩ := TopologicalSpace.exists_countable_dense s
    obtain ⟨f, hf⟩ := hAc.exists_eq_range (by
      rcases A.eq_empty_or_nonempty with rfl | hAne
      · exact absurd (by simpa using hAd.closure_eq) (by
          intro h
          have : (⟨hne.some, hne.some_mem⟩ : s) ∈ (∅ : Set s) := h.symm ▸ mem_univ _
          exact this.elim)
      · exact hAne)
    refine ⟨fun n ↦ (f n).1, fun n ↦ (f n).2, fun y hy ↦ ?_⟩
    have hy' : (⟨y, hy⟩ : s) ∈ closure (range f) := by
      rw [← hf, hAd.closure_eq]; exact mem_univ _
    rw [Metric.mem_closure_iff] at hy' ⊢
    intro ε hε
    obtain ⟨u, ⟨n, rfl⟩, hn⟩ := hy' ε hε
    exact ⟨(f n).1, ⟨n, rfl⟩, by simpa only [Subtype.dist_eq] using hn⟩
  obtain ⟨c, hc_mem, hc_dense⟩ := hseq
  obtain ⟨M, hM⟩ := hTb
  let F (n : ℕ) : Finset E := (Finset.range (n + 1)).image c
  have hF_sub (n : ℕ) : (F n : Set E) ⊆ s := by
    intro u hu
    simp only [F, Finset.coe_image, Finset.coe_range, mem_image, mem_Iio] at hu
    obtain ⟨i, -, rfl⟩ := hu
    exact hc_mem i
  have hF_ne (n : ℕ) : (F n).Nonempty := by
    refine ⟨c 0, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ n), rfl⟩⟩
  have hKcomp : ∀ n : ℕ, IsCompact (convexHull ℝ (F n : Set E)) := fun n ↦
    (F n).finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  have hgal : ∀ n : ℕ, ∃ x ∈ convexHull ℝ (F n : Set E),
      ∀ y ∈ convexHull ℝ (F n : Set E), 0 ≤ T x (y - x) := by
    intro n
    let K : Set E := convexHull ℝ (F n : Set E)
    have hKsub : K ⊆ s := convexHull_min (hF_sub n) hv
    have hKconv : Convex ℝ K := convex_convexHull ℝ _
    have hKne : K.Nonempty := (Finset.coe_nonempty.mpr (hF_ne n)).mono
      (subset_convexHull ℝ (F n : Set E))
    exact exists_linearPairing_vi_of_continuousOn hKconv (hKcomp n) hKne
      (F := fun x ↦ (T x).toLinearMap)
      (fun y _ ↦ continuousOn_pairing_of_demicontinuous_bounded hKsub hd ⟨M, hM⟩ y)
  choose x hxK hxvi using hgal
  have hx_mem (n : ℕ) : x n ∈ s := convexHull_min (hF_sub n) hv (hxK n)
  have hxb : IsBounded (range x) := hb.subset fun _ ⟨n, hn⟩ ↦ hn ▸ hx_mem n
  obtain ⟨a, φ, hφ, hw⟩ := NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hxb
  have ha : a ∈ s := hv.mem_of_tendsto_toWeakSpace hc (Eventually.of_forall fun k ↦ hx_mem (φ k)) hw
  -- Approximate `a` in norm by elements `c (j k)` with `j k ≤ φ (ψ k)`.
  have happrox : ∀ k : ℕ, ∃ j : ℕ, ‖c j - a‖ < 1 / ((k : ℝ) + 1) := by
    intro k
    obtain ⟨u, ⟨j, rfl⟩, hj⟩ := Metric.mem_closure_iff.mp (hc_dense ha) (1 / ((k : ℝ) + 1))
      (by positivity)
    exact ⟨j, by simpa only [dist_eq_norm, norm_sub_rev] using hj⟩
  choose j hj using happrox
  have hsub : ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ k, j k ≤ φ (ψ k) := by
    let ψ : ℕ → ℕ := Nat.rec (j 0) fun k prev ↦ max (prev + 1) (j (k + 1))
    refine ⟨ψ,
      strictMono_nat_of_lt_succ fun k ↦ lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _),
      fun k ↦ ?_⟩
    have h1 : j k ≤ ψ k := by
      cases k with
      | zero => exact le_rfl
      | succ k => exact le_max_right _ _
    exact h1.trans (hφ.id_le (ψ k))
  obtain ⟨ψ, hψ, hψj⟩ := hsub
  have hw' : Tendsto (fun k ↦ toWeakSpace ℝ E (x (φ (ψ k)))) atTop (𝓝 (toWeakSpace ℝ E a)) :=
    hw.comp hψ.tendsto_atTop
  have hsup : limsup (fun k ↦ (T (x (φ (ψ k))) (x (φ (ψ k)) - a) : EReal)) atTop ≤ 0 := by
    have hbound : ∀ k : ℕ, T (x (φ (ψ k))) (x (φ (ψ k)) - a) ≤
        max M 0 * (1 / ((k : ℝ) + 1)) := by
      intro k
      have hcm : c (j k) ∈ convexHull ℝ (F (φ (ψ k)) : Set E) :=
        subset_convexHull ℝ _ (Finset.mem_image.mpr
          ⟨j k, Finset.mem_range.mpr (Nat.lt_succ_of_le (hψj k)), rfl⟩)
      have hvi := hxvi (φ (ψ k)) (c (j k)) hcm
      have hle1 : T (x (φ (ψ k))) (x (φ (ψ k)) - c (j k)) ≤ 0 := by
        rw [← neg_sub (x (φ (ψ k))) (c (j k)), map_neg] at hvi; linarith
      have hsplit : T (x (φ (ψ k))) (x (φ (ψ k)) - a) =
          T (x (φ (ψ k))) (x (φ (ψ k)) - c (j k)) + T (x (φ (ψ k))) (c (j k) - a) := by
        rw [← map_add, sub_add_sub_cancel]
      have hle2 : T (x (φ (ψ k))) (c (j k) - a) ≤ max M 0 * (1 / ((k : ℝ) + 1)) := by
        calc T (x (φ (ψ k))) (c (j k) - a)
            ≤ ‖T (x (φ (ψ k)))‖ * ‖c (j k) - a‖ :=
              (le_abs_self _).trans ((T (x (φ (ψ k)))).le_opNorm _)
          _ ≤ max M 0 * (1 / ((k : ℝ) + 1)) := by
              gcongr
              · exact (hM _ (hx_mem _)).trans (le_max_left _ _)
              · exact (hj k).le
      linarith
    have htend : Tendsto (fun k : ℕ ↦ max M 0 * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (max M 0)
    exact (limsup_le_limsup (Eventually.of_forall fun k ↦ EReal.coe_le_coe_iff.mpr (hbound k))
      (by isBoundedDefault) (by isBoundedDefault)).trans (ereal_limsup_eq_of_tendsto htend).le
  have hdense_vi : ∀ m : ℕ, 0 ≤ T a (c m - a) := by
    intro m
    have hinf := hp (fun k ↦ hx_mem (φ (ψ k))) ha hw' hsup (hc_mem m)
    have hev : ∀ᶠ k in atTop, T (x (φ (ψ k))) (x (φ (ψ k)) - c m) ≤ 0 := by
      filter_upwards [eventually_ge_atTop m] with k hk
      have hmk : m ≤ φ (ψ k) := hk.trans ((hψ.id_le k).trans (hφ.id_le (ψ k)))
      have hcm : c m ∈ convexHull ℝ (F (φ (ψ k)) : Set E) :=
        subset_convexHull ℝ _ (Finset.mem_image.mpr
          ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmk), rfl⟩)
      have hvi := hxvi (φ (ψ k)) (c m) hcm
      rw [← neg_sub (x (φ (ψ k))) (c m), map_neg] at hvi
      linarith
    have hupper : liminf (fun k ↦ (T (x (φ (ψ k))) (x (φ (ψ k)) - c m) : EReal)) atTop ≤ 0 :=
      (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault)).trans
        (ereal_limsup_le_of_eventually_le hev)
    have hle : T a (a - c m) ≤ 0 := EReal.coe_le_coe_iff.mp (hinf.trans hupper)
    rw [← neg_sub (c m) a, map_neg] at hle
    linarith
  refine ⟨a, ha, fun y hy ↦ ?_⟩
  have hcl : IsClosed {z : E | 0 ≤ T a (z - a)} :=
    isClosed_le continuous_const ((T a).continuous.comp (continuous_id.sub continuous_const))
  refine hcl.closure_subset_iff.mpr ?_ (hc_dense hy)
  rintro _ ⟨m, rfl⟩
  exact hdense_vi m

/-- **Classical Brézis coercive VI existence** (`[brezis1968]`) on unbounded separable closed convex
domains of an arbitrary reflexive real Banach space under a single-sphere outward pairing
criterion. It differs from the source by explicitly assuming separability of the truncated domain
and a single-sphere outward pairing condition. -/
@[main_result, cite brezis1968 "Coercive weak-sequential pseudomonotone VI existence"
  (relation := adapted)]
theorem exists_isVISolution_of_brezis_coercive_separable [NormedSpace.IsReflexive ℝ E]
    {T : E → StrongDual ℝ E} {s : Set E} (hv : Convex ℝ s) (hc : IsClosed s)
    {a : E} (ha : a ∈ s) {R : ℝ} (hR : 0 < R)
    (hsep : TopologicalSpace.IsSeparable (s ∩ closedBall a R))
    (hp : IsBrezisPseudomonotoneOn T (s ∩ closedBall a R))
    (hd : IsDemicontinuousOn T (s ∩ closedBall a R))
    (hTb : ∃ M, ∀ x ∈ s ∩ closedBall a R, ‖T x‖ ≤ M)
    (hout : ∀ z ∈ s, dist z a = R → 0 < T z (z - a)) :
    ∃ x, IsVISolution T s x := by
  obtain ⟨x, hx⟩ := exists_isVISolution_of_brezis_bounded_separable
    (hv.inter (convex_closedBall a R)) ⟨a, ha, mem_closedBall_self hR.le⟩
    (hc.inter isClosed_closedBall) (isBounded_closedBall.subset inter_subset_right)
    hsep hp hd hTb
  have hball := hx.mem_ball_of_boundary_outward ha hR hout
  exact ⟨x, hx.of_inter_nhds hv
    (mem_of_superset (isOpen_ball.mem_nhds hball) ball_subset_closedBall)⟩

/-- **Classical Brézis pairing-coercive VI existence** (`[brezis1968]`) on unbounded separable
closed convex domains of an arbitrary reflexive real Banach space. It differs from the source by
explicitly assuming separability of `s` and local boundedness on closed balls. -/
@[main_result, cite brezis1968 "Pairing-coercive weak-sequential pseudomonotone VI existence"
  (relation := adapted)]
theorem exists_isVISolution_of_brezis_pairingCoercive_separable [NormedSpace.IsReflexive ℝ E]
    {T : E → StrongDual ℝ E} {s : Set E} (hv : Convex ℝ s) (hc : IsClosed s)
    (hsep : TopologicalSpace.IsSeparable s) {a : E} (ha : a ∈ s)
    (hp : IsBrezisPseudomonotoneOn T s) (hd : IsDemicontinuousOn T s)
    (hTb : ∀ R > 0, ∃ M, ∀ x ∈ s ∩ closedBall a R, ‖T x‖ ≤ M)
    (hco : IsPairingCoerciveOn T s a) :
    ∃ x, IsVISolution T s x := by
  obtain ⟨R, hR, hout⟩ := hco.exists_radius
  have hp' : IsBrezisPseudomonotoneOn T (s ∩ closedBall a R) :=
    fun _ _ hx ha' hw hsup _ hy ↦ hp (fun n ↦ (hx n).1) ha'.1 hw hsup hy.1
  have hd' : IsDemicontinuousOn T (s ∩ closedBall a R) :=
    fun _ hx v ↦ (hd hx.1 v).mono inter_subset_left
  exact exists_isVISolution_of_brezis_coercive_separable hv hc ha hR
    (hsep.mono inter_subset_left) hp' hd' (hTb R hR) hout

end OptimizationDynamics.VI
