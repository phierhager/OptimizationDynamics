/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/BlockCoordinateDescent/Convergence.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026s]).
Changes: shared trajectory limit sets, ordinary coordinate injections and set indicators,
constructed paths from compact initial sublevels, and explicit IsMinOn slice conditions.
-/

module

public import OptimizationDynamics.Dynamics.CyclicBlockCoordinate
public import OptimizationDynamics.Dynamics.LimitSet
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import OptimizationDynamics.Convergence.BlockCoordinate.CyclicBasic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Nonsmooth finite-cycle cluster optimality and stationarity

The objective is a continuous real coupling plus lower-semicontinuous extended-real
coordinate terms. Their values are derived to converge along cluster subsequences;
continuity of the nonsmooth terms is not assumed. Coordinate range closures are compact,
with no finite-dimensionality or ambient completeness assumption.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics

private lemma lowerSemicontinuous_add_of_ne_bot {A : Type*} [TopologicalSpace A]
    {F G : A → EReal} (hF : LowerSemicontinuous F) (hG : LowerSemicontinuous G)
    (hFbot : ∀ x, F x ≠ ⊥) (hGbot : ∀ x, G x ≠ ⊥) :
    LowerSemicontinuous (fun x ↦ F x + G x) :=
  hF.add' hG fun x ↦ EReal.continuousAt_add (.inr (hGbot x)) (.inl (hFbot x))

private lemma sum_ereal_ne_bot {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]
    exact ⟨ha i (Finset.mem_insert_self i s), ih fun j hj ↦ ha j (Finset.mem_insert_of_mem hj)⟩

private lemma mem_ne_top_of_sum_ereal_ne_top {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha_bot : ∀ i ∈ s, a i ≠ ⊥) (hsum : ∑ i ∈ s, a i ≠ ⊤) {i : ι} (hi : i ∈ s) :
    a i ≠ ⊤ := by
  classical
  intro htop
  have hsplit : ∑ j ∈ s, a j = a i + ∑ j ∈ s.erase i, a j := (Finset.add_sum_erase s a hi).symm
  have herase_bot := sum_ereal_ne_bot (s.erase i) fun j hj ↦ ha_bot j (Finset.mem_of_mem_erase hj)
  rw [hsplit, htop, EReal.top_add_of_ne_bot herase_bot] at hsum
  exact hsum rfl

private lemma sum_ereal_toReal {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha_bot : ∀ i ∈ s, a i ≠ ⊥) (ha_top : ∀ i ∈ s, a i ≠ ⊤) :
    ∑ i ∈ s, a i = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) ∧
      (∑ i ∈ s, a i).toReal = ∑ i ∈ s, (a i).toReal := by
  classical
  have hcoe : ∑ i ∈ s, a i = ((∑ i ∈ s, (a i).toReal : ℝ) : EReal) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi, EReal.coe_add,
        EReal.coe_toReal (ha_top i (Finset.mem_insert_self i s))
          (ha_bot i (Finset.mem_insert_self i s)),
        ih (fun j hj ↦ ha_bot j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ ha_top j (Finset.mem_insert_of_mem hj))]
  exact ⟨hcoe, by rw [hcoe, EReal.toReal_coe]⟩

private lemma separable_ne_bot {ι : Type*} [Fintype ι] {E : ι → Type*}
    (f : (∀ i, E i) → ℝ) (g : ∀ i, E i → EReal) (hg_bot : ∀ i y, g i y ≠ ⊥) (z : ∀ i, E i) :
    (f z : EReal) + ∑ i, g i (z i) ≠ ⊥ :=
  EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _, sum_ereal_ne_bot Finset.univ fun i _ ↦ hg_bot i _⟩

private lemma separable_components_finite_of_ne_top {ι : Type*} [Fintype ι] {E : ι → Type*}
    {f : (∀ i, E i) → ℝ} {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) {z : ∀ i, E i}
    (htop : (f z : EReal) + ∑ i, g i (z i) ≠ ⊤) :
    (∀ i, g i (z i) ≠ ⊤) ∧
      ((f z : EReal) + ∑ i, g i (z i)).toReal = f z + ∑ i, (g i (z i)).toReal := by
  have hsum_top : ∑ i, g i (z i) ≠ ⊤ := fun ht ↦ htop (by rw [ht, EReal.coe_add_top (f z)])
  have hgi_top : ∀ i, g i (z i) ≠ ⊤ := fun i ↦
    mem_ne_top_of_sum_ereal_ne_top Finset.univ (fun j _ ↦ hg_bot j _) hsum_top (Finset.mem_univ i)
  have hcoe := (sum_ereal_toReal Finset.univ (fun j _ ↦ hg_bot j _) fun j _ ↦ hgi_top j).1
  exact ⟨hgi_top, by rw [hcoe, ← EReal.coe_add, EReal.toReal_coe]⟩

private lemma separable_update_ne_top {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → EReal} (hg_bot : ∀ j y, g j y ≠ ⊥)
    {z : ∀ j, E j} {i : ι} {y : E i} (hgy : g i y ≠ ⊤) (hz : ∀ j ≠ i, g j (z j) ≠ ⊤) :
    (f (Function.update z i y) : EReal) + ∑ j, g j (Function.update z i y j) ≠ ⊤ := by
  have htop_g : ∀ j, g j (Function.update z i y j) ≠ ⊤ := fun j ↦ by
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using hgy
    · simpa only [Function.update_of_ne hji] using hz j hji
  have hcoe := (sum_ereal_toReal Finset.univ (fun j _ ↦ hg_bot j _) fun j _ ↦ htop_g j).1
  rw [hcoe, ← EReal.coe_add]
  exact EReal.coe_ne_top _

private lemma lowerSemicontinuous_separable {ι : Type*} [Fintype ι] {E : ι → Type*}
    [∀ i, TopologicalSpace (E i)] {f : (∀ i, E i) → ℝ} (hf : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i)) :
    LowerSemicontinuous (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) := by
  have hf_lsc : LowerSemicontinuous (fun z ↦ (f z : EReal)) :=
    (continuous_coe_real_ereal.comp hf).lowerSemicontinuous
  have hsum_lsc : LowerSemicontinuous (fun z : ∀ i, E i ↦ ∑ i, g i (z i)) ∧
      (∀ z : ∀ i, E i, ∑ i, g i (z i) ≠ ⊥) := by
    classical
    suffices h : ∀ s : Finset ι,
        LowerSemicontinuous (fun z : ∀ i, E i ↦ ∑ i ∈ s, g i (z i)) ∧
          (∀ z : ∀ i, E i, ∑ i ∈ s, g i (z i) ≠ ⊥) from h Finset.univ
    intro s
    induction s using Finset.induction_on with
    | empty =>
      exact ⟨by simpa only [Finset.sum_empty] using lowerSemicontinuous_const, fun _ ↦ by simp⟩
    | insert i s hi ih =>
      have hi_lsc : LowerSemicontinuous (fun z : ∀ j, E j ↦ g i (z i)) :=
        (hg_lsc i).comp (continuous_apply i)
      refine ⟨?_, fun z ↦ ?_⟩
      · simpa only [Finset.sum_insert hi] using
          lowerSemicontinuous_add_of_ne_bot hi_lsc ih.1 (fun z ↦ hg_bot i (z i)) ih.2
      · rw [Finset.sum_insert hi, EReal.add_ne_bot_iff]; exact ⟨hg_bot i (z i), ih.2 z⟩
  exact lowerSemicontinuous_add_of_ne_bot hf_lsc hsum_lsc.1 (fun _ ↦ EReal.coe_ne_bot _)
    hsum_lsc.2

private lemma lowerSemicontinuous_bddBelow_real_of_isCompact {α : Type*} [TopologicalSpace α]
    {K : Set α} (hK : IsCompact K) (hne : K.Nonempty) {h : α → EReal}
    (hlsc : LowerSemicontinuous h) (hbot : ∀ y, h y ≠ ⊥) :
    ∃ c : ℝ, ∀ y ∈ K, (c : EReal) ≤ h y := by
  obtain ⟨y₀, _, hy₀_min⟩ := (hlsc.lowerSemicontinuousOn K).exists_isMinOn hne hK
  rw [isMinOn_iff] at hy₀_min
  cases hy₀_eq : h y₀ with
  | bot => exact absurd hy₀_eq (hbot y₀)
  | top => exact ⟨0, fun y hy ↦ le_trans le_top (hy₀_eq ▸ hy₀_min y hy)⟩
  | coe r => exact ⟨r, fun y hy ↦ hy₀_eq ▸ hy₀_min y hy⟩

private lemma add_toReal_le_of_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    {f : (∀ j, E j) → ℝ} {g : ∀ j, E j → EReal} (hg_bot : ∀ j y, g j y ≠ ⊥)
    {z : ∀ j, E j} {i : ι} {a b : E i}
    (hL_top : (f (Function.update z i a) : EReal) + ∑ j, g j (Function.update z i a j) ≠ ⊤)
    (hb_top : g i b ≠ ⊤)
    (hle : (f (Function.update z i a) : EReal) + ∑ j, g j (Function.update z i a j) ≤
      (f (Function.update z i b) : EReal) + ∑ j, g j (Function.update z i b j)) :
    (g i a).toReal ≤ (g i b).toReal +
      (f (Function.update z i b) - f (Function.update z i a)) := by
  have hLa := separable_components_finite_of_ne_top hg_bot hL_top
  have hgz_top : ∀ j ≠ i, g j (z j) ≠ ⊤ := fun j hji ↦ by
    simpa only [Function.update_of_ne hji] using hLa.1 j
  have hR_top := separable_update_ne_top (f := f) hg_bot hb_top hgz_top
  have hLb := separable_components_finite_of_ne_top hg_bot hR_top
  have hcoe := EReal.toReal_le_toReal hle (separable_ne_bot f g hg_bot _) hR_top
  rw [hLa.2, hLb.2] at hcoe
  have hsplit : ∀ c : E i, ∑ j, (g j (Function.update z i c j)).toReal =
      (g i c).toReal + ∑ j ∈ Finset.univ.erase i, (g j (z j)).toReal := fun c ↦ by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase
      hj)]
  rw [hsplit a, hsplit b] at hcoe
  linarith

private lemma dist_update_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, PseudoMetricSpace (E i)] (z : ∀ j, E j) (i : ι) (a b : E i) :
    dist (Function.update z i a) (Function.update z i b) ≤ dist a b := by
  rw [dist_pi_le_iff dist_nonneg]
  intro j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, dist_nonneg]

private lemma tendsto_toReal_of_lowerSemicontinuous_of_eventually_lt {α : Type*}
    [TopologicalSpace α] {h : α → EReal} (hlsc : LowerSemicontinuous h)
    (hbot : ∀ y, h y ≠ ⊥) {y₀ : α} (hy₀_top : h y₀ ≠ ⊤)
    {u : ℕ → α} (hu : Tendsto u atTop (𝓝 y₀)) (hu_top : ∀ k, h (u k) ≠ ⊤)
    (hupper : ∀ ε > (0 : ℝ), ∀ᶠ k in atTop, (h (u k)).toReal < (h y₀).toReal + ε) :
    Tendsto (fun k ↦ (h (u k)).toReal) atTop (𝓝 (h y₀).toReal) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hlsc_ev : ∀ᶠ k in atTop, (((h y₀).toReal - ε : ℝ) : EReal) < h (u k) := by
    let r : ℝ := (h y₀).toReal
    have hr_eq : h y₀ = (r : EReal) := (EReal.coe_toReal hy₀_top (hbot y₀)).symm
    have hlt : ((r - ε : ℝ) : EReal) < h y₀ := by
      rw [hr_eq, EReal.coe_lt_coe_iff]
      linarith
    exact hu.eventually (hlsc y₀ _ hlt)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hlsc_ev.and (hupper ε hε))
  refine ⟨N, fun k hk ↦ ?_⟩
  obtain ⟨hlow, hhigh⟩ := hN k hk
  rw [← EReal.coe_toReal (hu_top k) (hbot (u k)), EReal.coe_lt_coe_iff] at hlow
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_of_isCompact_of_subseq_eq {α : Type*} [TopologicalSpace α]
    [FirstCountableTopology α] {K : Set α} (hK : IsCompact K) {u : ℕ → α} (huK : ∀ k, u k ∈ K)
    {xStar : α}
    (huniq : ∀ (σ : ℕ → ℕ) (yBar : α), StrictMono σ → Tendsto (u ∘ σ) atTop (𝓝 yBar) →
      yBar = xStar) :
    Tendsto u atTop (𝓝 xStar) := by
  by_contra hnot
  rw [tendsto_iff_forall_eventually_mem] at hnot
  push Not at hnot
  obtain ⟨U, hU_nhds, hfreq⟩ := hnot
  obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.1 hU_nhds
  have hfreqV : ∃ᶠ k in atTop, u k ∈ K \ V :=
    hfreq.mono fun k hk ↦ ⟨huK k, fun hkV ↦ hk (hVU hkV)⟩
  obtain ⟨σ, hσ_mono, hσ_mem⟩ := extraction_of_frequently_atTop hfreqV
  obtain ⟨yBar, hyBar_mem, τ, hτ_mono, hlim⟩ := (hK.diff hV_open).tendsto_subseq hσ_mem
  exact hyBar_mem.2 ((huniq (σ ∘ τ) yBar (hσ_mono.comp hτ_mono) hlim).symm ▸ hxV)

private lemma tendsto_phi_prefix_toReal {m : ℕ} {E : Fin (m + 1) → Type*} {X : ∀ i, Set (E i)}
    {f : (∀ i, E i) → ℝ} {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥)
    {x : ℕ → ∀ i, E i} {xStar : ∀ i, E i}
    (hΦ_fin : ∀ k, ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊥ ∧
      ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊤)
    (hx_bcd : IsCyclicBlockCoordinateSequence X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hΦ_lim : Tendsto (fun k ↦ ((f (x k) : EReal) + ∑ i, g i (x k i)).toReal) atTop
      (𝓝 ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal))
    {ψ : ℕ → ℕ} (hψ_top : Tendsto ψ atTop atTop) {r : ℕ} (hr : r ≤ m + 1) :
    Tendsto (fun k ↦ ((f (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) r) : EReal) +
        ∑ i, g i (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) r i)).toReal)
      atTop (𝓝 ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (hΦ_lim.comp ((tendsto_add_atTop_nat 1).comp hψ_top)) (hΦ_lim.comp hψ_top)
    (fun k ↦ ?_) (fun k ↦ ?_)
  · have hbt := IsCyclicBlockCoordinateSequence.prefix_bounds hx_bcd (ψ k) hr
    have htop : ((f (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) r) : EReal) +
        ∑ i, g i (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) r i)) ≠ ⊤ :=
      (hbt.2.trans_lt (lt_top_iff_ne_top.2 (hΦ_fin (ψ k)).2)).ne
    exact EReal.toReal_le_toReal hbt.1 (hΦ_fin (ψ k + 1)).1 htop
  · exact EReal.toReal_le_toReal (IsCyclicBlockCoordinateSequence.prefix_bounds hx_bcd (ψ k) hr).2
      (separable_ne_bot f g hg_bot _) (hΦ_fin (ψ k)).2

private lemma cyclic_subseq_base_facts {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBlockCoordinateSequence X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hcompact : ∀ i, IsCompact (closure (range (fun n ↦ x n i))))
    {xStar : ∀ i, E i} {φ : ℕ → ℕ} (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    (xStar ∈ Set.pi Set.univ X) ∧ (∀ k, Φ (x k) ≠ ⊥ ∧ Φ (x k) ≠ ⊤) ∧
    (Φ xStar ≠ ⊥ ∧ Φ xStar ≠ ⊤) ∧ (∀ i, g i (xStar i) ≠ ⊤) ∧
    (∀ i, Tendsto (fun k ↦ (g i (x (φ (k + 1)) i)).toReal) atTop (𝓝 (g i (xStar i)).toReal)) ∧
    Tendsto (fun k ↦ (Φ (x k)).toReal) atTop (𝓝 (Φ xStar).toReal) := by
  intro Φ
  have hΦ_lsc : LowerSemicontinuous Φ := lowerSemicontinuous_separable hf_cont hg_bot hg_lsc
  have hxStar_pi : xStar ∈ Set.pi Set.univ X :=
    (isClosed_set_pi fun i _ ↦ hX_closed i).mem_of_tendsto hφ_lim
      (Eventually.of_forall fun k ↦ hx_bcd.mem_pi (φ k))
  have hΦ_anti : Antitone (fun k ↦ Φ (x k)) := IsCyclicBlockCoordinateSequence.antitone_obj hx_bcd
  have hΦ_fin : ∀ k, Φ (x k) ≠ ⊥ ∧ Φ (x k) ≠ ⊤ := fun k ↦
    ⟨separable_ne_bot f g hg_bot (x k), ((hΦ_anti (Nat.zero_le k)).trans_lt hx0_top).ne⟩
  have hΦ_xStar_bot : Φ xStar ≠ ⊥ := separable_ne_bot f g hg_bot xStar
  have hΦ_xStar_le0 : Φ xStar ≤ Φ (x 0) := by
    by_contra hgt
    push Not at hgt
    obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
    obtain ⟨k, hk⟩ := (hφ_lim.eventually (hΦ_lsc xStar (t : EReal) ht2)).exists
    exact ht1.not_ge (hk.le.trans (hΦ_anti (Nat.zero_le (φ k))))
  have hΦ_xStar_top : Φ xStar ≠ ⊤ := (hΦ_xStar_le0.trans_lt hx0_top).ne
  have hg_xStar_top : ∀ i, g i (xStar i) ≠ ⊤ :=
    (separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).1
  let Kcoord : ∀ i, Set (E i) := fun i ↦ closure (Set.range (fun k ↦ x k i))
  have hKcoord_comp : ∀ i, IsCompact (Kcoord i) := hcompact
  have hx_mem_K : ∀ k i, x k i ∈ Kcoord i := fun k i ↦ subset_closure ⟨k, rfl⟩
  have hxStar_mem_K : ∀ i, xStar i ∈ Kcoord i := fun i ↦
    isClosed_closure.mem_of_tendsto ((continuous_apply i).tendsto xStar |>.comp hφ_lim)
      (Eventually.of_forall fun k ↦ hx_mem_K (φ k) i)
  let Kprod : Set (∀ i, E i) := Set.pi Set.univ Kcoord
  have hKprod_comp : IsCompact Kprod := isCompact_univ_pi hKcoord_comp
  have hf_unif : UniformContinuousOn f Kprod :=
    hKprod_comp.uniformContinuousOn_of_continuous hf_cont.continuousOn
  have hΦ_bdd_below : ∃ c : ℝ, ∀ k, c ≤ (Φ (x k)).toReal := by
    have hKc : ∀ i, ∃ c : ℝ, ∀ y ∈ Kcoord i, (c : EReal) ≤ g i y := fun i ↦
      lowerSemicontinuous_bddBelow_real_of_isCompact (hKcoord_comp i) ⟨x 0 i, hx_mem_K 0 i⟩
        (hg_lsc i) (hg_bot i)
    choose cg hcg using hKc
    obtain ⟨cf, hcf⟩ := lowerSemicontinuous_bddBelow_real_of_isCompact hKprod_comp
      ⟨x 0, fun i _ ↦ hx_mem_K 0 i⟩ (continuous_coe_real_ereal.comp hf_cont).lowerSemicontinuous
      fun _ ↦ EReal.coe_ne_bot _
    refine ⟨cf + ∑ i, cg i, fun k ↦ ?_⟩
    have hle : ((cf + ∑ i, cg i : ℝ) : EReal) ≤ Φ (x k) := by
      have hcoe : ((∑ i, cg i : ℝ) : EReal) = ∑ i, (cg i : EReal) := by
        clear hcf hcg hΦ_xStar_le0 hx_bcd
        induction (Finset.univ : Finset (Fin (m + 1))) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]
      rw [EReal.coe_add, hcoe]
      exact add_le_add (hcf (x k) fun i _ ↦ hx_mem_K k i)
        (Finset.sum_le_sum fun i _ ↦ hcg i (x k i) (hx_mem_K k i))
    rwa [← EReal.coe_toReal (hΦ_fin k).2 (hΦ_fin k).1, EReal.coe_le_coe_iff] at hle
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_lim : Tendsto (x ∘ ψ) atTop (𝓝 xStar) := hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hψ_pos : ∀ k, 1 ≤ ψ k := fun k ↦
    Nat.succ_le_of_lt ((Nat.zero_le (φ k)).trans_lt (hφ_mono (Nat.lt_succ_self k)))
  have hg_sub_lim : ∀ i, Tendsto (fun k ↦ (g i (x (ψ k) i)).toReal) atTop
      (𝓝 (g i (xStar i)).toReal) := fun i ↦ by
    refine tendsto_toReal_of_lowerSemicontinuous_of_eventually_lt (hg_lsc i) (hg_bot i)
      (hg_xStar_top i) ((continuous_apply i).tendsto xStar |>.comp hψ_lim)
      (fun k ↦ (separable_components_finite_of_ne_top hg_bot (hΦ_fin (ψ k)).2).1 i)
      fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hδ_unif⟩ := Metric.uniformContinuousOn_iff.1 hf_unif ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1
      ((continuous_apply i).tendsto xStar |>.comp hψ_lim) δ hδ
    refine eventually_atTop.2 ⟨N, fun k hk ↦ ?_⟩
    let p : ℕ := ψ k - 1
    have hp_succ : p + 1 = ψ k := Nat.sub_add_cancel (hψ_pos k)
    let w : ∀ j, E j := cyclicBlockPrefix (x p) (x (ψ k)) i.1
    have hw_step : Φ (Function.update w i (x (ψ k) i)) ≤ Φ (Function.update w i (xStar i)) := by
      have hmin := hx_bcd.isMinOn_step p i
      rw [isMinOn_iff] at hmin
      simpa only [w, hp_succ] using hmin (xStar i) (hxStar_pi i (mem_univ i))
    have hLw_top : Φ (Function.update w i (x (ψ k) i)) ≠ ⊤ := by
      have hupd : Function.update w i (x (ψ k) i) = cyclicBlockPrefix (x p) (x (p + 1)) (i.1 + 1)
        := by
        simpa only [w, hp_succ] using update_cyclicBlockPrefix (x p) (x (p + 1)) i
      rw [hupd]
      exact ((IsCyclicBlockCoordinateSequence.prefix_bounds hx_bcd p i.2).2.trans_lt
        (lt_top_iff_ne_top.2 (hΦ_fin p).2)).ne
    have hdiff_g := add_toReal_le_of_update_le hg_bot hLw_top (hg_xStar_top i) hw_step
    have hw_mem_K : ∀ j, w j ∈ Kcoord j := fun j ↦ by
      by_cases hj : j.1 < i.1
      · simpa only [w, cyclicBlockPrefix_apply_of_lt _ _ hj] using hx_mem_K (ψ k) j
      · simpa only [w, cyclicBlockPrefix_apply_of_le _ _ (not_lt.1 hj)] using hx_mem_K p j
    have hupd_mem_K : ∀ a ∈ Kcoord i, Function.update w i a ∈ Kprod := fun a ha j _ ↦ by
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using ha
      · simpa only [Function.update_of_ne hji] using hw_mem_K j
    have hdist_lt : dist (Function.update w i (xStar i)) (Function.update w i (x (ψ k) i)) < δ :=
      (dist_update_le w i (xStar i) (x (ψ k) i)).trans_lt (by rw [dist_comm]; exact hN k hk)
    have hf_lt := hδ_unif _ (hupd_mem_K _ (hxStar_mem_K i)) _
      (hupd_mem_K _ (hx_mem_K (ψ k) i)) hdist_lt
    rw [Real.dist_eq] at hf_lt
    linarith [(abs_lt.1 hf_lt).2]
  have hΦ_sub_lim : Tendsto (fun k ↦ (Φ (x (ψ k))).toReal) atTop (𝓝 (Φ xStar).toReal) := by
    have hf_lim := (hf_cont.tendsto xStar).comp hψ_lim
    have hsum_lim := tendsto_finsetSum Finset.univ fun i _ ↦ hg_sub_lim i
    rw [(separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).2]
    exact (hf_lim.add hsum_lim).congr fun k ↦
      ((separable_components_finite_of_ne_top hg_bot (hΦ_fin (ψ k)).2).2).symm
  have hΦ_full_lim : Tendsto (fun k ↦ (Φ (x k)).toReal) atTop (𝓝 (Φ xStar).toReal) := by
    have hanti_real : Antitone (fun k ↦ (Φ (x k)).toReal) := fun a b hab ↦
      EReal.toReal_le_toReal (hΦ_anti hab) (hΦ_fin b).1 (hΦ_fin a).2
    obtain ⟨c, hc⟩ := hΦ_bdd_below
    have hci := tendsto_atTop_ciInf hanti_real ⟨c, fun _ ⟨k, hk⟩ ↦ hk ▸ hc k⟩
    have h_eq : ⨅ k, (Φ (x k)).toReal = (Φ xStar).toReal := tendsto_nhds_unique
      (hci.comp (hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1))) hΦ_sub_lim
    rwa [h_eq] at hci
  exact ⟨hxStar_pi, hΦ_fin, ⟨hΦ_xStar_bot, hΦ_xStar_top⟩, hg_xStar_top, hg_sub_lim, hΦ_full_lim⟩

private lemma isMinOn_block_of_prefix_tendsto {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥)
    {x : ℕ → ∀ i, E i} {xStar : ∀ i, E i}
    (hΦ_fin : ∀ k, ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊥ ∧
      ((f (x k) : EReal) + ∑ i, g i (x k i)) ≠ ⊤)
    (hΦ_xStar_top : (f xStar : EReal) + ∑ i, g i (xStar i) ≠ ⊤)
    (hx_bcd : IsCyclicBlockCoordinateSequence X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hΦ_lim : Tendsto (fun k ↦ ((f (x k) : EReal) + ∑ i, g i (x k i)).toReal) atTop
      (𝓝 ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal))
    {ψ : ℕ → ℕ} (hψ_top : Tendsto ψ atTop atTop)
    {w : ℕ → ∀ i, E i} {i : Fin (m + 1)}
    (hw_eq : ∀ k, w k = cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) i.1)
    (hw_coord_lim : ∀ j ≠ i, Tendsto (fun k ↦ w k j) atTop (𝓝 (xStar j)))
    (hg_w_lim : ∀ j ≠ i, Tendsto (fun k ↦ (g j (w k j)).toReal) atTop
      (𝓝 (g j (xStar j)).toReal)) :
    IsMinOn (fun y ↦ (f (Function.update xStar i y) : EReal) +
        ∑ j, g j (Function.update xStar i y j)) (X i) (xStar i) := by
  let Φ : (∀ j, E j) → EReal := fun z ↦ (f z : EReal) + ∑ j, g j (z j)
  have hg_xStar_top : ∀ j, g j (xStar j) ≠ ⊤ :=
    (separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).1
  have hw_top : ∀ k (j : Fin (m + 1)), g j (w k j) ≠ ⊤ := fun k j ↦ by
    have hlt_top : Φ (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) i.1) ≠ ⊤ :=
      ((IsCyclicBlockCoordinateSequence.prefix_bounds hx_bcd (ψ k) (Nat.le_of_lt i.2)).2.trans_lt
        (lt_top_iff_ne_top.2 (hΦ_fin (ψ k)).2)).ne
    rw [← hw_eq k] at hlt_top
    exact (separable_components_finite_of_ne_top hg_bot hlt_top).1 j
  rw [isMinOn_iff]
  intro y hyXi
  simp only [Function.update_eq_self]
  by_cases hgy_top : g i y = ⊤
  · have hsum : ∑ j, g j (Function.update xStar i y j) = ⊤ := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self, hgy_top]
      exact EReal.top_add_of_ne_bot (sum_ereal_ne_bot _ fun j _ ↦ hg_bot j _)
    rw [hsum, EReal.coe_add_top]
    exact le_top
  have hLHS_lim := tendsto_phi_prefix_toReal hg_bot hΦ_fin hx_bcd hΦ_lim hψ_top
    (i.2 : i.1 + 1 ≤ m + 1)
  have hupd_lim : Tendsto (fun k ↦ Function.update (w k) i y) atTop
      (𝓝 (Function.update xStar i y)) := by
    rw [tendsto_pi_nhds]
    intro j
    by_cases hji : j = i
    · subst hji; simpa only [Function.update_self] using tendsto_const_nhds
    · simpa only [Function.update_of_ne hji] using hw_coord_lim j hji
  have htop_wy : ∀ k, Φ (Function.update (w k) i y) ≠ ⊤ := fun k ↦
    separable_update_ne_top hg_bot hgy_top fun j _ ↦ hw_top k j
  have htop_xy : Φ (Function.update xStar i y) ≠ ⊤ :=
    separable_update_ne_top hg_bot hgy_top fun j _ ↦ hg_xStar_top j
  have hRHS_lim : Tendsto (fun k ↦ (Φ (Function.update (w k) i y)).toReal) atTop
      (𝓝 (Φ (Function.update xStar i y)).toReal) := by
    have hf_y := (hf_cont.tendsto _).comp hupd_lim
    have hsum_y : Tendsto (fun k ↦ ∑ j, (g j (Function.update (w k) i y j)).toReal) atTop
        (𝓝 (∑ j, (g j (Function.update xStar i y j)).toReal)) := by
      refine tendsto_finsetSum Finset.univ fun j _ ↦ ?_
      by_cases hji : j = i
      · subst hji; simpa only [Function.update_self] using tendsto_const_nhds
      · simpa only [Function.update_of_ne hji] using hg_w_lim j hji
    rw [(separable_components_finite_of_ne_top hg_bot htop_xy).2]
    exact (hf_y.add hsum_y).congr fun k ↦
      ((separable_components_finite_of_ne_top hg_bot (htop_wy k)).2).symm
  have hle_real : (Φ xStar).toReal ≤ (Φ (Function.update xStar i y)).toReal := by
    refine le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall fun k ↦ ?_)
    have hmin := hx_bcd.isMinOn_step (ψ k) i
    rw [isMinOn_iff] at hmin
    have hle := hmin y hyXi
    rw [← hw_eq k] at hle
    have hupd_eq : Function.update (w k) i (x (ψ k + 1) i) =
        cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) (i.1 + 1) := by
      rw [hw_eq k, update_cyclicBlockPrefix]
    dsimp only [Nat.succ_eq_add_one]
    rw [← hupd_eq]
    exact EReal.toReal_le_toReal hle (separable_ne_bot f g hg_bot _) (htop_wy k)
  have hΦ_star_top : Φ xStar ≠ ⊤ := hΦ_xStar_top
  change Φ xStar ≤ Φ (Function.update xStar i y)
  rw [← EReal.coe_toReal hΦ_star_top (separable_ne_bot f g hg_bot xStar),
    ← EReal.coe_toReal htop_xy (separable_ne_bot f g hg_bot _), EReal.coe_le_coe_iff]
  exact hle_real


/-- **Finite-cycle coordinate optimality along a cluster subsequence.**
This differs from [paperlib2026s] by using compact coordinate range closures in arbitrary
metric blocks, shared cyclic dynamics, and explicit canonical slice minimum conditions. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Finite-valued coordinatewise global minima at cluster points")]
theorem cyclicBlockCoordinate_subseq_minima {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBlockCoordinateSequence X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hcompact : ∀ i, IsCompact (closure (range (fun n ↦ x n i))))
    {xStar : ∀ i, E i}
    (huniq : ∀ i, ∀ u ∈ X i, ∀ v ∈ X i,
      IsMinOn (fun y ↦ (f (Function.update xStar i y) : EReal) +
        ∑ j, g j (Function.update xStar i y j)) (X i) u →
      IsMinOn (fun y ↦ (f (Function.update xStar i y) : EReal) +
        ∑ j, g j (Function.update xStar i y j)) (X i) v → u = v)
    {φ : ℕ → ℕ} (hφ_mono : StrictMono φ) (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ (∀ i, IsMinOn (fun y ↦ Φ
      (Function.update xStar i y)) (X i) (xStar i)) := by
  intro Φ
  obtain ⟨hxStar_pi, hΦ_fin, ⟨hΦ_xStar_bot, hΦ_xStar_top⟩, _, hg_sub_lim, hΦ_full_lim⟩ :=
    cyclic_subseq_base_facts hX_closed hf_cont hg_bot hg_lsc hx_bcd hx0_top hcompact hφ_mono
      hφ_lim
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_top : Tendsto ψ atTop atTop :=
    hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hψ_lim : Tendsto (x ∘ ψ) atTop (𝓝 xStar) := hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hΦ_lsc : LowerSemicontinuous Φ := lowerSemicontinuous_separable hf_cont hg_bot hg_lsc
  have hK_comp : ∀ i, IsCompact (closure (Set.range (fun k ↦ x k i))) := hcompact
  have hind : ∀ r : ℕ, r ≤ m + 1 →
      (∀ j : Fin (m + 1), j.1 < r →
        Tendsto (fun k ↦ x (ψ k + 1) j) atTop (𝓝 (xStar j)) ∧
        Tendsto (fun k ↦ (g j (x (ψ k + 1) j)).toReal) atTop (𝓝 (g j (xStar j)).toReal) ∧
        IsMinOn (fun y ↦ Φ (Function.update xStar j y)) (X j) (xStar j)) := by
    intro r
    induction r with
    | zero => intro _ j hj; exact absurd hj (Nat.not_lt_zero _)
    | succ r ih =>
      intro hr
      have ih' := ih (Nat.le_of_succ_le hr)
      let i : Fin (m + 1) := ⟨r, hr⟩
      let w : ℕ → ∀ j, E j := fun k ↦ cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) i.1
      have hw_coord : ∀ j : Fin (m + 1),
          Tendsto (fun k ↦ w k j) atTop (𝓝 (xStar j)) ∧
          Tendsto (fun k ↦ (g j (w k j)).toReal) atTop (𝓝 (g j (xStar j)).toReal) := fun j ↦ by
        by_cases hj : j.1 < r
        · have hij := ih' j hj
          have hcongr : ∀ k, w k j = x (ψ k + 1) j := fun k ↦ cyclicBlockPrefix_apply_of_lt _ _ hj
          exact ⟨hij.1.congr fun k ↦ (hcongr k).symm, hij.2.1.congr fun k ↦ by rw [hcongr k]⟩
        · have hcongr : ∀ k, w k j = x (ψ k) j := fun k ↦
            cyclicBlockPrefix_apply_of_le _ _ (not_lt.1 hj)
          exact ⟨((continuous_apply j).tendsto xStar |>.comp hψ_lim).congr fun k ↦ (hcongr
            k).symm,
            (hg_sub_lim j).congr fun k ↦ by rw [hcongr k]⟩
      have hw_lim : Tendsto w atTop (𝓝 xStar) := tendsto_pi_nhds.2 fun j ↦ (hw_coord j).1
      have hmin_i := isMinOn_block_of_prefix_tendsto hf_cont hg_bot hΦ_fin hΦ_xStar_top hx_bcd
        hΦ_full_lim hψ_top (fun _ ↦ rfl) (fun j _ ↦ (hw_coord j).1) (fun j _ ↦ (hw_coord j).2)
      have hv_lim : Tendsto (fun k ↦ x (ψ k + 1) i) atTop (𝓝 (xStar i)) := by
        refine tendsto_of_isCompact_of_subseq_eq (hK_comp i)
          (fun k ↦ subset_closure ⟨ψ k + 1, rfl⟩) fun σ yBar hσ_mono hσ_lim ↦ ?_
        have hyBar_Xi : yBar ∈ X i := (hX_closed i).mem_of_tendsto hσ_lim
          (Eventually.of_forall fun k ↦ hx_bcd.mem_coord (ψ (σ k) + 1) i)
        have hupd_lim : Tendsto (fun k ↦ cyclicBlockPrefix (x (ψ (σ k))) (x (ψ (σ k) + 1)) (i.1 +
          1))
            atTop (𝓝 (Function.update xStar i yBar)) :=
          ((hw_lim.comp hσ_mono.tendsto_atTop).update i hσ_lim).congr fun k ↦
            update_cyclicBlockPrefix (x (ψ (σ k))) (x (ψ (σ k) + 1)) i
        have hval_lim := tendsto_phi_prefix_toReal hg_bot hΦ_fin hx_bcd hΦ_full_lim
          (hψ_top.comp hσ_mono.tendsto_atTop) (i.2 : i.1 + 1 ≤ m + 1)
        have hle_star : Φ (Function.update xStar i yBar) ≤ Φ xStar := by
          by_contra hgt
          push Not at hgt
          obtain ⟨t, ht1, ht2⟩ := EReal.lt_iff_exists_real_btwn.1 hgt
          have hev_lsc :=
            hupd_lim.eventually (hΦ_lsc (Function.update xStar i yBar) (t : EReal) ht2)
          have hlt_t : (Φ xStar).toReal < t := by
            dsimp only [Φ] at ht1 ⊢
            let r : ℝ := ((f xStar : EReal) + ∑ i, g i (xStar i)).toReal
            have hr_eq : (f xStar : EReal) + ∑ i, g i (xStar i) = (r : EReal) :=
              (EReal.coe_toReal hΦ_xStar_top hΦ_xStar_bot).symm
            rw [hr_eq, EReal.coe_lt_coe_iff] at ht1
            exact ht1
          obtain ⟨k, hkl, hkv⟩ := (hev_lsc.and (hval_lim.eventually (Iio_mem_nhds hlt_t))).exists
          have htop_mid : Φ (cyclicBlockPrefix (x (ψ (σ k))) (x (ψ (σ k) + 1)) (i.1 + 1)) ≠ ⊤ :=
            ((IsCyclicBlockCoordinateSequence.prefix_bounds hx_bcd (ψ (σ k)) (i.2 : i.1 + 1 ≤ m +
              1)).2.trans_lt
              (lt_top_iff_ne_top.2 (hΦ_fin (ψ (σ k))).2)).ne
          change (t : EReal) < Φ (cyclicBlockPrefix _ _ _) at hkl
          rw [← EReal.coe_toReal htop_mid (separable_ne_bot f g hg_bot _),
            EReal.coe_lt_coe_iff] at hkl
          dsimp only [Φ] at hkl
          dsimp only [Function.comp_apply, Nat.succ_eq_add_one] at hkv
          linarith
        have hyBar_min : IsMinOn (fun y ↦ Φ (Function.update xStar i y)) (X i) yBar := by
          rw [isMinOn_iff] at hmin_i ⊢
          intro y hyXi
          exact hle_star.trans (by simpa only [Function.update_eq_self] using hmin_i y hyXi)
        exact huniq i yBar hyBar_Xi (xStar i) (hxStar_pi i (mem_univ i)) hyBar_min hmin_i
      have hgi_lim : Tendsto (fun k ↦ (g i (x (ψ k + 1) i)).toReal) atTop
          (𝓝 (g i (xStar i)).toReal) := by
        have hLHS_lim := tendsto_phi_prefix_toReal hg_bot hΦ_fin hx_bcd hΦ_full_lim hψ_top
          (i.2 : i.1 + 1 ≤ m + 1)
        have hupd_full : Tendsto (fun k ↦ cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) (i.1 + 1))
            atTop (𝓝 xStar) := by
          have hcomp := hw_lim.update i hv_lim
          rw [Function.update_eq_self] at hcomp
          exact hcomp.congr fun k ↦ update_cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) i
        have hdiff := (hLHS_lim.sub ((hf_cont.tendsto xStar).comp hupd_full)).sub
          (tendsto_finsetSum (Finset.univ.erase i) fun j _ ↦ (hw_coord j).2)
        have hstar_eq : (Φ xStar).toReal - f xStar -
            ∑ j ∈ Finset.univ.erase i, (g j (xStar j)).toReal = (g i (xStar i)).toReal := by
          rw [(separable_components_finite_of_ne_top hg_bot hΦ_xStar_top).2,
            ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
          ring
        have hk_eq : ∀ k, (Φ (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) (i.1 + 1))).toReal -
            f (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) (i.1 + 1)) -
            ∑ j ∈ Finset.univ.erase i, (g j (w k j)).toReal = (g i (x (ψ k + 1) i)).toReal := by
          intro k
          have htop_mid : Φ (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) (i.1 + 1)) ≠ ⊤ :=
            ((IsCyclicBlockCoordinateSequence.prefix_bounds hx_bcd (ψ k) (i.2 : i.1 + 1 ≤ m +
              1)).2.trans_lt
              (lt_top_iff_ne_top.2 (hΦ_fin (ψ k)).2)).ne
          have hfin := (separable_components_finite_of_ne_top hg_bot htop_mid).2
          have hupd_eq := (update_cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) i).symm
          have hsum_split : ∑ j, (g j (cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1)) (i.1 + 1)
            j)).toReal =
              (g i (x (ψ k + 1) i)).toReal +
                ∑ j ∈ Finset.univ.erase i, (g j (w k j)).toReal := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hupd_eq, Function.update_self]
            congr 1
            exact Finset.sum_congr rfl fun j hj ↦ by
              rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hfin, hsum_split]; ring
        rw [hstar_eq] at hdiff
        exact hdiff.congr hk_eq
      intro j hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hlt | heq
      · exact ih' j hlt
      · obtain rfl : j = i := Fin.ext heq; exact ⟨hv_lim, hgi_lim, hmin_i⟩
  exact ⟨hxStar_pi, lt_top_iff_ne_top.2 hΦ_xStar_top, hΦ_xStar_bot,
    fun i ↦ (hind (m + 1) le_rfl i i.2).2.2⟩

/-- **Finite-cycle coordinate optimality of every cluster point.**
This differs from [paperlib2026s] by using the existing trajectory limit set and compact
coordinate range closures, without finite-dimensionality or ambient completeness. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Finite-valued coordinatewise global minima at cluster points")]
theorem cyclicBlockCoordinate_cluster_minima {m : ℕ}
    {E : Fin (m + 1) → Type*}
    [∀ i, MetricSpace (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBlockCoordinateSequence X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hcompact : ∀ i, IsCompact (closure (range (fun n ↦ x n i))))
    {xStar : ∀ i, E i}
    (huniq : ∀ i, ∀ u ∈ X i, ∀ v ∈ X i,
      IsMinOn (fun y ↦ (f (Function.update xStar i y) : EReal) +
        ∑ j, g j (Function.update xStar i y j)) (X i) u →
      IsMinOn (fun y ↦ (f (Function.update xStar i y) : EReal) +
        ∑ j, g j (Function.update xStar i y j)) (X i) v → u = v)
    (hclust : xStar ∈ trajectoryLimitSet atTop x) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ (∀ i, IsMinOn (fun y ↦ Φ
      (Function.update xStar i y)) (X i) (xStar i)) := by
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (mem_trajectoryLimitSet.mp hclust).tendsto_subseq
  exact cyclicBlockCoordinate_subseq_minima hX_closed hf_cont hg_bot
    hg_lsc hx_bcd hx0_top hcompact huniq hφ_mono hφ_lim

/-- **Two-block cluster coordinate optimality without uniqueness.**
This differs from [paperlib2026s] by using the shared limit set, compact coordinate range
closures on metric blocks, and canonical slice minima, without a uniqueness hypothesis. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Finite-valued coordinatewise global minima at cluster points")]
theorem twoBlockCoordinate_cluster_minima {E : Fin 2 → Type*}
    [∀ i, MetricSpace (E i)]
    {X : ∀ i, Set (E i)} (hX_closed : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf_cont : Continuous f)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥) (hg_lsc : ∀ i, LowerSemicontinuous (g i))
    {x : ℕ → ∀ i, E i}
    (hx_bcd : IsCyclicBlockCoordinateSequence X (fun z ↦ (f z : EReal) + ∑ i, g i (z i)) x)
    (hx0_top : (f (x 0) : EReal) + ∑ i, g i (x 0 i) < ⊤)
    (hcompact : ∀ i, IsCompact (closure (range (fun n ↦ x n i))))
    {xStar : ∀ i, E i} (hclust : xStar ∈ trajectoryLimitSet atTop x) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    xStar ∈ Set.pi Set.univ X ∧ Φ xStar < ⊤ ∧ Φ xStar ≠ ⊥ ∧ (∀ i, IsMinOn (fun y ↦ Φ
      (Function.update xStar i y)) (X i) (xStar i)) := by
  intro Φ
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := (mem_trajectoryLimitSet.mp hclust).tendsto_subseq
  obtain ⟨hxStar_pi, hΦ_fin, ⟨hΦ_xStar_bot, hΦ_xStar_top⟩, _, hg_sub_lim, hΦ_full_lim⟩ :=
    cyclic_subseq_base_facts hX_closed hf_cont hg_bot hg_lsc hx_bcd hx0_top hcompact hφ_mono
      hφ_lim
  let ψ : ℕ → ℕ := fun k ↦ φ (k + 1)
  have hψ_top : Tendsto ψ atTop atTop := hφ_mono.tendsto_atTop.comp (tendsto_add_atTop_nat 1)
  have hψ_lim : Tendsto (x ∘ ψ) atTop (𝓝 xStar) := hφ_lim.comp (tendsto_add_atTop_nat 1)
  have hψ_pos : ∀ k, 1 ≤ ψ k := fun k ↦
    Nat.succ_le_of_lt ((Nat.zero_le (φ k)).trans_lt (hφ_mono (Nat.lt_succ_self k)))
  have hmin0 := isMinOn_block_of_prefix_tendsto hf_cont hg_bot hΦ_fin hΦ_xStar_top hx_bcd
    hΦ_full_lim hψ_top (i := (0 : Fin 2)) (w := fun k ↦ cyclicBlockPrefix (x (ψ k)) (x (ψ k + 1))
      0)
    (fun _ ↦ rfl)
    (fun j _ ↦ ((continuous_apply j).tendsto xStar |>.comp hψ_lim).congr
      fun k ↦ by simp only [cyclicBlockPrefix_zero, Function.comp_apply])
    (fun j _ ↦ (hg_sub_lim j).congr fun k ↦ by simp only [cyclicBlockPrefix_zero]; rfl)
  let p : ℕ → ℕ := fun k ↦ ψ k - 1
  have hp_succ : ∀ k, p k + 1 = ψ k := fun k ↦ Nat.sub_add_cancel (hψ_pos k)
  have hp_top : Tendsto p atTop atTop := tendsto_atTop_atTop.2 fun N ↦ by
    obtain ⟨K, hK⟩ := tendsto_atTop_atTop.1 hψ_top (N + 1)
    exact ⟨K, fun k hk ↦ Nat.le_sub_of_add_le (hK k hk)⟩
  have hmin1 := isMinOn_block_of_prefix_tendsto hf_cont hg_bot hΦ_fin hΦ_xStar_top hx_bcd
    hΦ_full_lim hp_top (i := (1 : Fin 2)) (w := fun k ↦ cyclicBlockPrefix (x (p k)) (x (p k + 1))
      1)
    (fun _ ↦ rfl)
    (fun j hj ↦ by
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      exact ((continuous_apply (0 : Fin 2)).tendsto xStar |>.comp hψ_lim).congr
        fun k ↦ by simp [hp_succ])
    (fun j hj ↦ by
      have hj0 : j = 0 := by fin_cases j <;> simp_all
      subst hj0
      exact (hg_sub_lim 0).congr fun k ↦ by simp [hp_succ]; rfl)
  refine ⟨hxStar_pi, lt_top_iff_ne_top.2 hΦ_xStar_top, hΦ_xStar_bot, ?_⟩
  intro i
  fin_cases i
  · exact hmin0
  · exact hmin1



private lemma indicator_compl_top_of_mem {A : Type*} {S : Set A} {x : A} (hx : x ∈ S) :
    Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) x = 0 := by
  classical
  simp [hx]

private lemma indicator_compl_top_of_notMem {A : Type*} {S : Set A} {x : A} (hx : x ∉ S) :
    Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) x = ⊤ := by
  classical
  simp [hx]

private lemma indicator_compl_top_ne_bot {A : Type*} (S : Set A) (x : A) :
    Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) x ≠ ⊥ := by
  classical
  by_cases hx : x ∈ S <;> simp [hx]

private lemma add_single_sub_eq_update {ι : Type*} [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (p : ∀ i, E i) (i : ι) (u : E i) :
    p + ContinuousLinearMap.single (R := ℝ) (φ := E) i (u - p i) =
      Function.update p i u := by
  ext j
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji]

private lemma indicator_compl_top_pi_univ {ι : Type*} [Fintype ι] {E : ι → Type*}
    (X : ∀ i, Set (E i)) (z : ∀ i, E i) :
    (Set.pi Set.univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z =
      ∑ i, (X i)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) (z i) := by
  by_cases hz : z ∈ Set.pi Set.univ X
  · rw [indicator_compl_top_of_mem hz]
    exact (Finset.sum_eq_zero fun i _ ↦
      indicator_compl_top_of_mem (hz i (mem_univ i))).symm
  · rw [indicator_compl_top_of_notMem hz]
    simp only [Set.mem_pi, Set.mem_univ, forall_true_left, not_forall] at hz
    obtain ⟨i₀, hi₀⟩ := hz
    classical
    symm
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀),
      indicator_compl_top_of_notMem hi₀]
    exact EReal.top_add_of_ne_bot
      (sum_ereal_ne_bot _ fun j _ ↦ indicator_compl_top_ne_bot (X j) (z j))
private lemma clm_eq_sum_comp_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    (L : (∀ j, E j) →L[ℝ] ℝ) :
    L = ∑ i : ι, (L.comp ((ContinuousLinearMap.single (R := ℝ) (φ := E) i))).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := E) i) := by
  ext v
  simp only [sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  have hv : ∑ i : ι, Pi.single i (v i) = v := by ext j; simp
  rw [← map_sum, hv]

/-- **Regular stationarity from exact coordinate minima.** A differentiable real coupling
and arbitrary extended-real coordinate penalties yield a zero regular subgradient at every
finite feasible coordinate minimum. This differs from [paperlib2026s] by proving regular
stationarity with mere differentiability at the point, shared subdifferentials, standard
coordinate injections and indicators, and explicit slice minima. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Regular stationarity of finite feasible coordinate minima")]
theorem cyclicBlockCoordinate_regular_stationary_of_minima {m : ℕ} {E : Fin (m + 1) → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    {X : ∀ i, Set (E i)} {f : (∀ i, E i) → ℝ} {xStar : ∀ i, E i}
    (hf : DifferentiableAt ℝ f xStar)
    {g : ∀ i, E i → EReal} (hg_bot : ∀ i y, g i y ≠ ⊥)
    (hp : xStar ∈ Set.pi Set.univ X)
    (hmin : ∀ i, IsMinOn
      (fun y ↦ (f (Function.update xStar i y) : EReal) +
        ∑ j, g j (Function.update xStar i y j)) (X i) (xStar i))
    (htop : (f xStar : EReal) + ∑ i, g i (xStar i) ≠ ⊤) :
    (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff
      (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        (Set.pi Set.univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z) xStar := by
  let ψ : ∀ i, E i → EReal := fun i y ↦ g i y + (X i)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) y
  have hobj_eq : (fun z : ∀ i, E i ↦ ((f z : EReal) + ∑ i, g i (z i)) +
        (Set.pi Set.univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z) =
      fun z ↦ (∑ i, ψ i (z i)) + (f z : EReal) := by
    ext z
    rw [indicator_compl_top_pi_univ X z, add_assoc, ← Finset.sum_add_distrib, add_comm (f z :
      EReal)]
  rw [hobj_eq, VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hf.hasFDerivAt,
    zero_sub]
  have h_sum_eq : -fderiv ℝ f xStar =
      ∑ i : Fin (m + 1), (-((fderiv ℝ f xStar).comp ((ContinuousLinearMap.single (R := ℝ) (φ := E)
        i)))).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := E) i) := by
    simpa only [ContinuousLinearMap.neg_comp] using
      clm_eq_sum_comp_single (-fderiv ℝ f xStar)
  rw [h_sum_eq]
  refine VariationalAnalysis.mem_frechetSubdiff_sum_pi fun i ↦ ?_
  have hφ : HasFDerivAt (fun y : E i ↦ xStar + (ContinuousLinearMap.single (R := ℝ) (φ := E) i) (y
    - xStar i))
      ((ContinuousLinearMap.single (R := ℝ) (φ := E) i)) (xStar i) :=
    (((ContinuousLinearMap.single (R := ℝ) (φ := E) i)).hasFDerivAt.comp (xStar i)
      ((hasFDerivAt_id (xStar i)).sub_const (xStar i))).const_add xStar
  have hf_at : HasFDerivAt f (fderiv ℝ f xStar)
      (xStar + (ContinuousLinearMap.single (R := ℝ) (φ := E) i) (xStar i - xStar i)) := by
    simpa only [sub_self, map_zero, add_zero] using hf.hasFDerivAt
  have hslice_deriv := hf_at.comp (xStar i) hφ
  let f_i : E i → ℝ := fun y ↦ f (xStar + (ContinuousLinearMap.single (R := ℝ) (φ := E) i) (y -
    xStar i))
  change HasFDerivAt f_i _ _ at hslice_deriv
  have hf_eq : -((fderiv ℝ f xStar).comp ((ContinuousLinearMap.single (R := ℝ) (φ := E) i))) = 0 -
    fderiv ℝ f_i (xStar i) := by
    rw [zero_sub, hslice_deriv.fderiv]
  rw [hf_eq, ← VariationalAnalysis.mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
    hslice_deriv.differentiableAt.hasFDerivAt]
  have hxStar_Xi : xStar i ∈ X i := hp i (mem_univ i)
  have hgi_top : g i (xStar i) ≠ ⊤ := (separable_components_finite_of_ne_top hg_bot htop).1 i
  have hval_bot : ψ i (xStar i) + (f_i (xStar i) : EReal) ≠ ⊥ :=
    EReal.add_ne_bot_iff.2 ⟨EReal.add_ne_bot_iff.2 ⟨hg_bot i _,
      indicator_compl_top_ne_bot (X i) _⟩, EReal.coe_ne_bot _⟩
  have hval_top : ψ i (xStar i) + (f_i (xStar i) : EReal) ≠ ⊤ := by
    dsimp only [ψ, f_i]
    rw [indicator_compl_top_of_mem hxStar_Xi, add_zero]
    exact EReal.add_ne_top hgi_top (EReal.coe_ne_top _)
  refine VariationalAnalysis.zero_mem_frechetSubdiff_of_isLocalMin
    (f := fun y : E i ↦ ψ i y + (f_i y : EReal)) hval_bot hval_top
    (Eventually.of_forall fun y ↦ ?_)
  by_cases hyXi : y ∈ X i
  · have hblk : (f xStar : EReal) + ∑ j, g j (xStar j) ≤
        (f (Function.update xStar i y) : EReal) + ∑ j, g j (Function.update xStar i y j) :=
      by simpa only [mem_ofPred_eq, Function.update_eq_self] using hmin i hyXi
    rw [← add_single_sub_eq_update xStar i y] at hblk
    have hrest_top : ∀ j ∈ Finset.univ.erase i, g j (xStar j) ≠ ⊤ := fun j _ ↦
      (separable_components_finite_of_ne_top hg_bot htop).1 j
    let c : ℝ := ∑ j ∈ Finset.univ.erase i, (g j (xStar j)).toReal
    have hc : ∑ j ∈ Finset.univ.erase i, g j (xStar j) = (c : EReal) :=
      (sum_ereal_toReal (Finset.univ.erase i) (fun j _ ↦ hg_bot j _) hrest_top).1
    have hL_eq : (f xStar : EReal) + ∑ j, g j (xStar j) =
        (g i (xStar i) + (f_i (xStar i) : EReal)) + (c : EReal) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hc]
      simp only [f_i, sub_self, map_zero, add_zero]; abel
    have hR_eq : (f (xStar + (ContinuousLinearMap.single (R := ℝ) (φ := E) i) (y - xStar i)) :
      EReal) +
          ∑ j, g j ((xStar + (ContinuousLinearMap.single (R := ℝ) (φ := E) i) (y - xStar i)) j) =
        (g i y + (f_i y : EReal)) + (c : EReal) := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      have hcoord_erase : ∑ j ∈ Finset.univ.erase i,
            g j ((xStar + (ContinuousLinearMap.single (R := ℝ) (φ := E) i) (y - xStar i)) j) = (c
              : EReal) := by
        rw [← hc]
        exact Finset.sum_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
      rw [show (xStar + (ContinuousLinearMap.single (R := ℝ) (φ := E) i) (y - xStar i)) i = y by
        simp, hcoord_erase]
      dsimp only [f_i]; abel
    rw [hL_eq, hR_eq] at hblk
    have hle_cancel : g i (xStar i) + (f_i (xStar i) : EReal) ≤ g i y + (f_i y : EReal) := by
      have hadd := add_le_add_right hblk ((-c : ℝ) : EReal)
      have hcancel : ∀ a : EReal, ((-c : ℝ) : EReal) + (a + (c : EReal)) = a := fun a ↦ by
        cases a with
        | bot => simp
        | top => simp
        | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring
      rwa [hcancel, hcancel] at hadd
    simpa only [ψ, indicator_compl_top_of_mem hxStar_Xi,
      indicator_compl_top_of_mem hyXi, add_zero] using hle_cancel
  · dsimp only [ψ]
    rw [indicator_compl_top_of_notMem hyXi,
      EReal.add_top_of_ne_bot (hg_bot i y), EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    exact le_top


section Constructed

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Constructed nonsmooth finite-block path and stationary cluster set.** A compact initial
feasible sublevel supplies the actual trajectory and a nonempty compact limit set. Every
cluster point has finite value and is regularly, hence norm-limiting, stationary.
This differs from [paperlib2026s] by constructing the path and cluster set, using one compact
initial sublevel in arbitrary real normed blocks, and requiring no supplied minimizers,
subgradient, energy limit, cluster point, finite dimension, or completeness. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Constructed cyclic path with nonempty compact regular-stationary limit set")]
theorem cyclicBlockCoordinate_stationary_trajectory_exists
    {X : ∀ i, Set (E i)} (hX : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : Differentiable ℝ f)
    {g : ∀ i, E i → EReal} (hbot : ∀ i y, g i y ≠ ⊥)
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    (p₀ : ∀ i, E i) (hp₀ : p₀ ∈ pi univ X)
    (hstart : (f p₀ : EReal) + ∑ i, g i (p₀ i) < ⊤)
    (hK : IsCompact {z | z ∈ pi univ X ∧
      (f z : EReal) + ∑ i, g i (z i) ≤ (f p₀ : EReal) + ∑ i, g i (p₀ i)})
    (huniq : ∀ p ∈ {z | z ∈ pi univ X ∧
      (f z : EReal) + ∑ i, g i (z i) ≤ (f p₀ : EReal) + ∑ i, g i (p₀ i)},
      ∀ i, ∀ u ∈ X i, ∀ v ∈ X i,
      IsMinOn (fun y ↦ (f (Function.update p i y) : EReal) +
        ∑ j, g j (Function.update p i y j)) (X i) u →
      IsMinOn (fun y ↦ (f (Function.update p i y) : EReal) +
        ∑ j, g j (Function.update p i y j)) (X i) v → u = v) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    let Ψ := fun z ↦ Φ z + (pi univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧ IsCyclicBlockCoordinateSequence X Φ x ∧
      (∀ n, x n ∈ {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀}) ∧
      (trajectoryLimitSet atTop x).Nonempty ∧ IsCompact (trajectoryLimitSet atTop x) ∧
      ∀ p ∈ trajectoryLimitSet atTop x,
        p ∈ {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀} ∧
        (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff Ψ p ∧
        (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Ψ p := by
  intro Φ Ψ
  obtain ⟨x, hx, hseq, hmid⟩ := cyclicBlockCoordinate_trajectory_exists p₀ hp₀
    (lowerSemicontinuous_separable hf.continuous hbot hlsc) hK
  have hmem : ∀ n, x n ∈ {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀} := fun n ↦ by
    change x n ∈ pi univ X ∧ Φ (x n) ≤ Φ p₀
    simpa only [cyclicBlockPrefix_zero] using hmid n 0 (Nat.zero_le (m + 1))
  have hcompact : ∀ i, IsCompact (closure (range (fun n ↦ x n i))) := by
    intro i
    refine (hK.image (continuous_apply i)).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ (hK.image (continuous_apply i)).isClosed
    rintro _ ⟨n, rfl⟩
    exact ⟨x n, hmem n, rfl⟩
  have hsub := trajectoryLimitSet_subset (l := atTop) hK.isClosed
    (Eventually.of_forall hmem)
  refine ⟨x, hx, hseq, hmem,
    trajectoryLimitSet_nonempty hK (Eventually.of_forall hmem),
    isCompact_trajectoryLimitSet hK (Eventually.of_forall hmem), fun p hp ↦ ?_⟩
  have hpK := hsub hp
  obtain ⟨hpX, hptop, _, hmin⟩ := cyclicBlockCoordinate_cluster_minima hX hf.continuous hbot
    hlsc hseq (by simpa only [hx] using hstart) hcompact (huniq p hpK) hp
  have hreg := cyclicBlockCoordinate_regular_stationary_of_minima (hf p) hbot hpX hmin hptop.ne
  exact ⟨hpK, hreg, VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff Ψ p hreg⟩

/-- **Constructed finite-block convergence under uniqueness of limiting stationary points.**
The actual cyclic trajectory converges to a constructed finite stationary point in its
compact initial feasible sublevel. This differs from [paperlib2026s] by constructing the
path and limit using the shared compact unique-cluster theorem, without a supplied limit. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed stationary limit under critical uniqueness")]
theorem cyclicBlockCoordinate_trajectory_tendsto_of_unique_stationary
    {X : ∀ i, Set (E i)} (hX : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : Differentiable ℝ f)
    {g : ∀ i, E i → EReal} (hbot : ∀ i y, g i y ≠ ⊥)
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    (p₀ : ∀ i, E i) (hp₀ : p₀ ∈ pi univ X)
    (hstart : (f p₀ : EReal) + ∑ i, g i (p₀ i) < ⊤)
    (hK : IsCompact {z | z ∈ pi univ X ∧
      (f z : EReal) + ∑ i, g i (z i) ≤ (f p₀ : EReal) + ∑ i, g i (p₀ i)})
    (huniq : ∀ p ∈ {z | z ∈ pi univ X ∧
      (f z : EReal) + ∑ i, g i (z i) ≤ (f p₀ : EReal) + ∑ i, g i (p₀ i)},
      ∀ i, ∀ u ∈ X i, ∀ v ∈ X i,
      IsMinOn (fun y ↦ (f (Function.update p i y) : EReal) +
        ∑ j, g j (Function.update p i y j)) (X i) u →
      IsMinOn (fun y ↦ (f (Function.update p i y) : EReal) +
        ∑ j, g j (Function.update p i y j)) (X i) v → u = v)
    (hcrit : ∀ p ∈ {z | z ∈ pi univ X ∧
      (f z : EReal) + ∑ i, g i (z i) ≤ (f p₀ : EReal) + ∑ i, g i (p₀ i)},
      ∀ q ∈ {z | z ∈ pi univ X ∧
      (f z : EReal) + ∑ i, g i (z i) ≤ (f p₀ : EReal) + ∑ i, g i (p₀ i)},
      (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
        (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
          (pi univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z) p →
      (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff
        (fun z ↦ ((f z : EReal) + ∑ i, g i (z i)) +
          (pi univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z) q → p = q) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    let Ψ := fun z ↦ Φ z + (pi univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧ IsCyclicBlockCoordinateSequence X Φ x ∧
      ∃ p ∈ {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀}, Tendsto x atTop (𝓝 p) ∧
        (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff Ψ p ∧
        (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Ψ p := by
  intro Φ Ψ
  obtain ⟨x, hx, hseq, hmem, hne, _, hstat⟩ :=
    cyclicBlockCoordinate_stationary_trajectory_exists hX hf hbot hlsc p₀ hp₀ hstart hK huniq
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpK, hpreg, hplim⟩ := hstat p hp
  refine ⟨x, hx, hseq, p, hpK, hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hmem) ?_, hpreg, hplim⟩
  intro q hq hqc
  exact hcrit q hq p hpK (hstat q (mem_trajectoryLimitSet.mpr hqc)).2.2 hplim

end Constructed

section TwoBlockConstructed

variable {E : Fin 2 → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Constructed nonsmooth two-block stationary path without uniqueness.** A compact initial
feasible sublevel supplies the actual trajectory and a nonempty compact limit set. Every
cluster point has finite value and is regularly, hence norm-limiting, stationary.
This differs from [paperlib2026s] by constructing the path and cluster set, using one compact
initial sublevel in arbitrary real normed blocks, without any slice uniqueness or supplied minima,
subgradient, energy limit, cluster point, finite dimension, or completeness. -/
@[main_result, cite paperlib2026s (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Constructed cyclic path with nonempty compact regular-stationary limit set")]
theorem twoBlockCoordinate_stationary_trajectory_exists
    {X : ∀ i, Set (E i)} (hX : ∀ i, IsClosed (X i))
    {f : (∀ i, E i) → ℝ} (hf : Differentiable ℝ f)
    {g : ∀ i, E i → EReal} (hbot : ∀ i y, g i y ≠ ⊥)
    (hlsc : ∀ i, LowerSemicontinuous (g i))
    (p₀ : ∀ i, E i) (hp₀ : p₀ ∈ pi univ X)
    (hstart : (f p₀ : EReal) + ∑ i, g i (p₀ i) < ⊤)
    (hK : IsCompact {z | z ∈ pi univ X ∧
      (f z : EReal) + ∑ i, g i (z i) ≤ (f p₀ : EReal) + ∑ i, g i (p₀ i)}) :
    let Φ : (∀ i, E i) → EReal := fun z ↦ (f z : EReal) + ∑ i, g i (z i)
    let Ψ := fun z ↦ Φ z + (pi univ X)ᶜ.indicator (fun _ ↦ (⊤ : EReal)) z
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧ IsCyclicBlockCoordinateSequence X Φ x ∧
      (∀ n, x n ∈ {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀}) ∧
      (trajectoryLimitSet atTop x).Nonempty ∧ IsCompact (trajectoryLimitSet atTop x) ∧
      ∀ p ∈ trajectoryLimitSet atTop x,
        p ∈ {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀} ∧
        (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.frechetSubdiff Ψ p ∧
        (0 : (∀ i, E i) →L[ℝ] ℝ) ∈ VariationalAnalysis.limitingSubdiff Ψ p := by
  intro Φ Ψ
  obtain ⟨x, hx, hseq, hmid⟩ := cyclicBlockCoordinate_trajectory_exists p₀ hp₀
    (lowerSemicontinuous_separable hf.continuous hbot hlsc) hK
  have hmem : ∀ n, x n ∈ {z | z ∈ pi univ X ∧ Φ z ≤ Φ p₀} := fun n ↦ by
    change x n ∈ pi univ X ∧ Φ (x n) ≤ Φ p₀
    simpa only [cyclicBlockPrefix_zero] using hmid n 0 (Nat.zero_le 2)
  have hcompact : ∀ i, IsCompact (closure (range (fun n ↦ x n i))) := by
    intro i
    refine (hK.image (continuous_apply i)).of_isClosed_subset isClosed_closure ?_
    refine closure_minimal ?_ (hK.image (continuous_apply i)).isClosed
    rintro _ ⟨n, rfl⟩
    exact ⟨x n, hmem n, rfl⟩
  have hsub := trajectoryLimitSet_subset (l := atTop) hK.isClosed
    (Eventually.of_forall hmem)
  refine ⟨x, hx, hseq, hmem,
    trajectoryLimitSet_nonempty hK (Eventually.of_forall hmem),
    isCompact_trajectoryLimitSet hK (Eventually.of_forall hmem), fun p hp ↦ ?_⟩
  have hpK := hsub hp
  obtain ⟨hpX, hptop, _, hmin⟩ := twoBlockCoordinate_cluster_minima hX hf.continuous hbot
    hlsc hseq (by simpa only [hx] using hstart) hcompact hp
  have hreg := cyclicBlockCoordinate_regular_stationary_of_minima (hf p) hbot hpX hmin hptop.ne
  exact ⟨hpK, hreg, VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff Ψ p hreg⟩


end TwoBlockConstructed

end OptimizationDynamics
