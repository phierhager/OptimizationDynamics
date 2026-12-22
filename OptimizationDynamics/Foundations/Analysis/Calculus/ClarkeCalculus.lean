/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PaperLib/Optimization/VariationalAnalysis/BanachClarke.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026i]).
Changes: selected joint directional semicontinuity and sum/finite-maximum calculus,
shared Clarke derivative/gradient, existing weak dual and standard simplex, no alternate
weak-star closure or tangent/normal definitions; Lean/mathlib v4.34.1 and provenance.
-/

module

import OptimizationDynamics.Foundations.Analysis.LocallyConvex.WeakDualSeparation
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import Mathlib.Analysis.Normed.Module.WeakDual
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import OptimizationDynamics.Foundations.Topology.SetValued

/-!
# Clarke sum and finite-maximum calculus on real seminormed spaces

Pointwise local Lipschitz continuity gives joint upper semicontinuity of the shared
extended-real directional derivative. A generalized gradient of a sum decomposes into
actual gradients of its summands. A finite maximum admits actual convex weights supported
on active indices and actual gradients of its branches. The proofs use weak-star compactness,
evaluation separation, and compactness of the existing standard simplex.

No finite dimensionality, completeness, or reflexivity is imposed. General sum rules
are inclusions; no equality is asserted for arbitrary locally Lipschitz summands.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace OptimizationDynamics.VariationalAnalysis

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  rw [← Filter.limsup_const (f := l) b, Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma isCompact_toWeakDual_clarkeSubdiff {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (StrongDual.toWeakDual '' clarkeSubdiff f x) := by
  have heq : StrongDual.toWeakDual '' clarkeSubdiff f x =
      (WeakDual.toStrongDual ⁻¹' clarkeSubdiff f x : Set (WeakDual ℝ E)) := by
    ext η
    exact ⟨fun ⟨_, hξ, h⟩ ↦ h ▸ hξ, fun h ↦ ⟨WeakDual.toStrongDual η, h, rfl⟩⟩
  rw [heq]
  exact hf.isCompact_weakDual_clarkeSubdiff

/-- Joint upper semicontinuity of `(x, d) ↦ (clarkeDirDeriv G x d).toReal` under local
`K`-Lipschitz continuity of `G` at `xBar`. -/
theorem IsLocallyLipschitzWithAt.eventually_toReal_clarkeDirDeriv_lt {K : ℝ} {G : E → ℝ}
    {xBar d₀ : E} {a : ℝ} (hG : IsLocallyLipschitzWithAt K G xBar)
    (hlt : (clarkeDirDeriv G xBar d₀).toReal < a) :
    ∀ᶠ p : E × E in 𝓝 (xBar, d₀), (clarkeDirDeriv G p.1 p.2).toReal < a := by
  rcases (isLocallyLipschitzWithAt_iff).1 hG with ⟨hK, U, hU, hlip⟩
  set r : ℝ := (clarkeDirDeriv G xBar d₀).toReal
  let ε : ℝ := (a - r) / 3
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hlt_ereal : clarkeDirDeriv G xBar d₀ < ((r + ε : ℝ) : EReal) := by
    rw [← hG.coe_toReal_clarkeDirDeriv d₀, EReal.coe_lt_coe_iff]; dsimp [r]; linarith
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1
    (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt_ereal))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hP
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod (Filter.inter_mem (interior_mem_nhds.2 hU)
      (Metric.ball_mem_nhds xBar (half_pos hδ)))
      (Metric.ball_mem_nhds d₀ (div_pos hε (by positivity : 0 < K + 1)))]
    with ⟨x, d⟩ ⟨⟨hxU, hx_ball⟩, hd_ball⟩
  have hx_lip : IsLocallyLipschitzWithAt K G x :=
    (isLocallyLipschitzWithAt_iff).2 ⟨hK, U, mem_interior_iff_mem_nhds.1 hxU, hlip⟩
  have hsub : Metric.ball x (δ / 2) ⊆ Metric.ball xBar δ := fun y hy ↦ by
    rw [Metric.mem_ball] at hy hx_ball ⊢
    exact (dist_triangle y x xBar).trans_lt ((add_lt_add hy hx_ball).trans_eq (add_halves δ))
  have hdir_le : clarkeDirDeriv G x d₀ ≤ ((r + ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hδ)) hQ] with q ⟨hq1, hq2⟩
    exact (hPQ (hball (hsub hq1)) hq2).le
  have hd₀_le : (clarkeDirDeriv G x d₀).toReal ≤ r + ε := by
    rwa [← hx_lip.coe_toReal_clarkeDirDeriv d₀, EReal.coe_le_coe_iff] at hdir_le
  have hdiff := (le_abs_self _).trans (hx_lip.abs_toReal_clarkeDirDeriv_sub_le d d₀)
  have hd_dist : ‖d - d₀‖ < ε / (K + 1) := by simpa [Metric.mem_ball, dist_eq_norm] using hd_ball
  have hK_bd : K * ‖d - d₀‖ ≤ ε := (mul_le_mul_of_nonneg_left hd_dist.le hK).trans
    (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
  have ha_eq : r + 3 * ε = a := by dsimp [ε]; ring
  linarith

/-- Joint upper semicontinuity of `clarkeDirDeriv` in `EReal` under `IsLocallyLipschitzAt`. -/
theorem IsLocallyLipschitzAt.eventually_clarkeDirDeriv_lt {G : E → ℝ} {xBar d₀ : E} {a : ℝ}
    (hG : IsLocallyLipschitzAt G xBar) (hlt : clarkeDirDeriv G xBar d₀ < (a : EReal)) :
    ∀ᶠ p : E × E in 𝓝 (xBar, d₀), clarkeDirDeriv G p.1 p.2 < (a : EReal) := by
  obtain ⟨K, hK⟩ := hG
  rcases (isLocallyLipschitzWithAt_iff).1 hK with ⟨hK_nn, U, hU, hlip⟩
  have hlt_real : (clarkeDirDeriv G xBar d₀).toReal < a := by
    rwa [← hK.coe_toReal_clarkeDirDeriv d₀, EReal.coe_lt_coe_iff] at hlt
  have h2 : ∀ᶠ p : E × E in 𝓝 (xBar, d₀), p.1 ∈ interior U := by
    rw [nhds_prod_eq]; exact tendsto_fst.eventually (interior_mem_nhds.2 hU)
  filter_upwards [IsLocallyLipschitzWithAt.eventually_toReal_clarkeDirDeriv_lt hK hlt_real, h2]
    with p hp1 hp2
  have hp_lip : IsLocallyLipschitzWithAt K G p.1 :=
    (isLocallyLipschitzWithAt_iff).2 ⟨hK_nn, U, mem_interior_iff_mem_nhds.1 hp2, hlip⟩
  rwa [← hp_lip.coe_toReal_clarkeDirDeriv p.2, EReal.coe_lt_coe_iff]

/-- **Joint upper semicontinuity of the Clarke directional derivative.** Local Lipschitz
continuity at the base point gives upper semicontinuity in both point and direction.
This differs from [paperlib2026i] by exposing the standard upper-semicontinuity predicate
for the shared extended-real Clarke derivative on the pinned toolchain. -/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem IsLocallyLipschitzAt.upperSemicontinuousAt_clarkeDirDeriv {f : E → ℝ} {x v : E}
    (hf : IsLocallyLipschitzAt f x) :
    UpperSemicontinuousAt (fun p : E × E ↦ clarkeDirDeriv f p.1 p.2) (x, v) := by
  intro a ha
  obtain ⟨b, hb, hba⟩ := EReal.exists_between_coe_real ha
  exact (hf.eventually_clarkeDirDeriv_lt hb).mono fun _ h ↦ h.trans hba

section LipschitzCombinators

omit [NormedSpace ℝ E]

/-- Scalar multiplication preserves `IsLocallyLipschitzAt`. -/
theorem isLocallyLipschitzAt_smul {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x)
    (c : ℝ) : IsLocallyLipschitzAt (c • f) x := by
  obtain ⟨K, hK⟩ := hf
  rcases (isLocallyLipschitzWithAt_iff).1 hK with ⟨hK_nn, U, hU, hlip⟩
  refine (isLocallyLipschitzAt_iff).2 ⟨|c| * K, (isLocallyLipschitzWithAt_iff).2
    ⟨mul_nonneg (abs_nonneg c) hK_nn, U, hU, fun y hy z hz ↦ ?_⟩⟩
  change |c * f y - c * f z| ≤ |c| * K * ‖y - z‖
  rw [← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hlip y hy z hz) (abs_nonneg c)

/-- Difference of two locally Lipschitz functions at `x` is locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_sub {f g : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x)
    (hg : IsLocallyLipschitzAt g x) : IsLocallyLipschitzAt (f - g) x := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- Finite sums of locally Lipschitz functions at `x` are locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_finset_sum {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) :
    IsLocallyLipschitzAt (fun y ↦ ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    exact (isLocallyLipschitzAt_iff).2 ⟨0, (isLocallyLipschitzWithAt_iff).2
      ⟨le_rfl, Set.univ, univ_mem, fun y _ z _ ↦ by simp⟩⟩
  | @insert a s ha ih =>
    have hsum : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hsum]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Finite nonempty suprema of locally Lipschitz functions at `x` are locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_finset_sup' {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x) :
    IsLocallyLipschitzAt (fun y ↦ s.sup' hs fun i ↦ φ i y) x := by
  classical
  have hmem : ∀ i : ι, ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 x,
      i ∈ s → ∀ y ∈ U, ∀ z ∈ U, |φ i y - φ i z| ≤ K * ‖y - z‖ := fun i ↦ by
    by_cases hi : i ∈ s
    · obtain ⟨K, hK⟩ := hφ i hi
      rcases (isLocallyLipschitzWithAt_iff).1 hK with ⟨hK_nn, U, hU, hlip⟩
      exact ⟨K, hK_nn, U, hU, fun _ ↦ hlip⟩
    · exact ⟨0, le_rfl, Set.univ, univ_mem, fun h ↦ absurd h hi⟩
  choose K hK_nn U hU hlip using hmem
  refine (isLocallyLipschitzAt_iff).2 ⟨s.sup' hs K, (isLocallyLipschitzWithAt_iff).2
    ⟨le_trans (hK_nn hs.choose) (Finset.le_sup' K hs.choose_spec),
      ⋂ i ∈ s, U i, (Filter.biInter_mem s.finite_toSet).2 fun i _ ↦ hU i, fun y hy z hz ↦ ?_⟩⟩
  have hone : ∀ u v : E, u ∈ ⋂ i ∈ s, U i → v ∈ ⋂ i ∈ s, U i →
      (s.sup' hs fun i ↦ φ i u) - (s.sup' hs fun i ↦ φ i v) ≤ (s.sup' hs K) * ‖u - v‖ :=
    fun u v hu hv ↦ by
      rw [sub_le_iff_le_add]; refine Finset.sup'_le hs _ fun i hi ↦ ?_
      have hi_bd := hlip i hi u ((mem_iInter₂.1 hu) i hi) v ((mem_iInter₂.1 hv) i hi)
      have hK_le := mul_le_mul_of_nonneg_right (Finset.le_sup' K hi) (norm_nonneg (u - v))
      have hφ_le := Finset.le_sup' (fun j ↦ φ j v) hi
      linarith [(le_abs_self _).trans hi_bd]
  exact abs_sub_le_iff.2 ⟨hone y z hy hz, norm_sub_rev y z ▸ hone z y hz hy⟩

end LipschitzCombinators

/-- Banach-space Clarke sum rule: if `f` and `g` are locally Lipschitz at `x`, then
`clarkeSubdiff (f + g) x ⊆ clarkeSubdiff f x + clarkeSubdiff g x`.
This differs from [paperlib2026i] by reusing existing weak-dual compactness and
evaluation separation, with standard-simplex compact weights on the pinned toolchain. -/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem clarkeSubdiff_add_subset {f g : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) (hg : IsLocallyLipschitzAt g x) :
    clarkeSubdiff (f + g) x ⊆ clarkeSubdiff f x + clarkeSubdiff g x := by
  obtain ⟨Kf, hKf⟩ := hf; obtain ⟨Kg, hKg⟩ := hg
  have hconv : Convex ℝ (clarkeSubdiff f x + clarkeSubdiff g x) :=
    (convex_clarkeSubdiff f x).add (convex_clarkeSubdiff g x)
  have hpre_closed : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
      (clarkeSubdiff f x + clarkeSubdiff g x)) := by
    have hcomp : IsCompact ((StrongDual.toWeakDual '' clarkeSubdiff f x) +
        (StrongDual.toWeakDual '' clarkeSubdiff g x)) := by
      have himg : (StrongDual.toWeakDual '' clarkeSubdiff f x) +
            (StrongDual.toWeakDual '' clarkeSubdiff g x) =
          (fun p : WeakDual ℝ E × WeakDual ℝ E ↦ p.1 + p.2) ''
            ((StrongDual.toWeakDual '' clarkeSubdiff f x) ×ˢ
              (StrongDual.toWeakDual '' clarkeSubdiff g x)) := by ext z; simp [Set.mem_add]
      rw [himg]; exact ((isCompact_toWeakDual_clarkeSubdiff hKf).prod
        (isCompact_toWeakDual_clarkeSubdiff hKg)).image continuous_add
    have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹'
        (clarkeSubdiff f x + clarkeSubdiff g x) =
        (StrongDual.toWeakDual '' clarkeSubdiff f x) +
          (StrongDual.toWeakDual '' clarkeSubdiff g x) := by
      ext η; rw [mem_preimage, Set.mem_add, Set.mem_add]
      refine ⟨fun ⟨a, ha, b, hb, h⟩ ↦ ⟨StrongDual.toWeakDual a, ⟨a, ha, rfl⟩,
          StrongDual.toWeakDual b, ⟨b, hb, rfl⟩, by
            rw [← map_add, h, WeakDual.toWeakDual_toStrongDual]⟩,
        fun ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, h⟩ ↦ ⟨a, ha, b, hb,
          StrongDual.toWeakDual.injective (by simpa [map_add] using h)⟩⟩
    exact heq ▸ hcomp.isClosed
  intro ξ hξ; by_contra hnot
  obtain ⟨v, u, hlt_weak, hu_lt⟩ := WeakDual.exists_eval_strict_sep_of_not_mem
    (hconv.linear_preimage (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap)
    hpre_closed (ξ := StrongDual.toWeakDual ξ) hnot
  change u < ξ v at hu_lt
  have hlt (η : StrongDual ℝ E) (hη : η ∈ clarkeSubdiff f x + clarkeSubdiff g x) :
      η v < u := hlt_weak (StrongDual.toWeakDual η) hη
  obtain ⟨η₁, hη₁, heq₁⟩ := hKf.exists_mem_clarkeSubdiff_apply_eq v
  obtain ⟨η₂, hη₂, heq₂⟩ := hKg.exists_mem_clarkeSubdiff_apply_eq v
  have h12 : η₁ v + η₂ v < u := hlt (η₁ + η₂) (Set.add_mem_add hη₁ hη₂)
  have hξ_le : (ξ v : EReal) ≤ clarkeDirDeriv f x v + clarkeDirDeriv g x v :=
    ((mem_clarkeSubdiff_iff).1 hξ v).trans (clarkeDirDeriv_add_le (.inl hKf.isLocallyLipschitzAt) v)
  rw [← heq₁, ← heq₂, ← EReal.coe_add, EReal.coe_le_coe_iff] at hξ_le
  linarith

/-- Finite-sum Clarke subdifferential inclusion: if each `f i` (`i ∈ s`) is locally Lipschitz at
`x`, any `ξ ∈ clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x` decomposes as `∑ i ∈ s, z i` with
`z i ∈ clarkeSubdiff (f i) x`.
This differs from [paperlib2026i] by reusing existing weak-dual compactness and
evaluation separation, with standard-simplex compact weights on the pinned toolchain. -/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem clarkeSubdiff_finset_sum_subset {ι : Type*} {s : Finset ι} {f : ι → E → ℝ} {x : E}
    (hf : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ clarkeSubdiff (fun y ↦ ∑ i ∈ s, f i y) x) :
    ∃ z : ι → StrongDual ℝ E, (∀ i ∈ s, z i ∈ clarkeSubdiff (f i) x) ∧ ξ = ∑ i ∈ s, z i := by
  classical
  induction s using Finset.induction_on generalizing ξ with
  | empty =>
    have h0 : ξ = 0 := by
      rwa [show (fun y : E ↦ ∑ i ∈ (∅ : Finset ι), f i y) = 0 from rfl,
        clarkeSubdiff_zero, Set.mem_singleton_iff] at hξ
    exact ⟨fun _ ↦ 0, fun _ hi ↦ absurd hi (Finset.notMem_empty _), by simpa using h0⟩
  | @insert a s ha ih =>
    have hfun : (fun y ↦ ∑ i ∈ insert a s, f i y) = f a + fun y ↦ ∑ i ∈ s, f i y := by
      ext y; exact Finset.sum_insert ha
    rw [hfun] at hξ
    have hs_lip : ∀ i ∈ s, IsLocallyLipschitzAt (f i) x :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    obtain ⟨z₀, hz₀, ξ', hξ', hsum⟩ := Set.mem_add.1 <|
      clarkeSubdiff_add_subset (hf a (Finset.mem_insert_self a s))
        (isLocallyLipschitzAt_finset_sum hs_lip) hξ
    obtain ⟨z', hz', rfl⟩ := ih hs_lip hξ'
    refine ⟨fun i ↦ if i = a then z₀ else z' i, fun i hi ↦ ?_, ?_⟩
    · rcases Finset.mem_insert.1 hi with rfl | his
      · simpa using hz₀
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his); simpa [hne] using hz' i his
    · rw [Finset.sum_insert ha, show (if a = a then z₀ else z' a) = z₀ from by simp, ← hsum]
      exact congrArg (z₀ + ·) (Finset.sum_congr rfl fun i hi ↦ by
        simp [show i ≠ a from fun h ↦ ha (h ▸ hi)])

private lemma clarkeDirDeriv_sup'_le {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x) (v : E) :
    (clarkeDirDeriv (fun y ↦ s.sup' hs fun i ↦ φ i y) x v).toReal ≤
      (s.filter fun i ↦ φ i x = s.sup' hs fun j ↦ φ j x).sup'
        (let ⟨i₀, hi₀, heq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
         ⟨i₀, Finset.mem_filter.2 ⟨hi₀, heq.symm⟩⟩)
        fun i ↦ (clarkeDirDeriv (φ i) x v).toReal := by
  classical
  let M : E → ℝ := fun y ↦ s.sup' hs fun i ↦ φ i y
  let I₀ : Finset ι := s.filter fun i ↦ φ i x = M x
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
  have hI₀ : I₀.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀_mem, hi₀_eq.symm⟩⟩
  let m : ℝ := I₀.sup' hI₀ fun i ↦ (clarkeDirDeriv (φ i) x v).toReal
  obtain ⟨KM, hKM⟩ := isLocallyLipschitzAt_finset_sup' hs hφ
  have hcont_lt : ∀ i ∈ s, i ∉ I₀ → ∀ᶠ z in 𝓝 x, φ i z < φ i₀ z := fun i his hiI₀ ↦ by
    have hlt_x : φ i x < φ i₀ x := lt_of_le_of_ne
      ((Finset.le_sup' (fun j ↦ φ j x) his).trans_eq hi₀_eq)
      (fun h ↦ hiI₀ (Finset.mem_filter.2 ⟨his, h.trans hi₀_eq.symm⟩))
    exact (hφ i his).continuousAt.eventually_lt (hφ i₀ hi₀_mem).continuousAt hlt_x
  have hev_active : ∀ᶠ z in 𝓝 x, ∃ i ∈ I₀, M z = φ i z := by
    have hall : ∀ᶠ z in 𝓝 x, ∀ i ∈ s, i ∉ I₀ → φ i z < φ i₀ z :=
      (Filter.eventually_all_finset s).2 fun i hi ↦ by
        by_cases hiI₀ : i ∈ I₀
        · exact Eventually.of_forall fun _ h ↦ absurd hiI₀ h
        · exact (hcont_lt i hi hiI₀).mono fun _ hz _ ↦ hz
    filter_upwards [hall] with z hz
    obtain ⟨j, hjs, hj_eq⟩ := Finset.exists_mem_eq_sup' hs (fun i ↦ φ i z)
    refine ⟨j, Finset.mem_filter.2 ⟨hjs, ?_⟩, hj_eq⟩
    by_contra hj_not
    have hlt := hz j hjs (fun h ↦ hj_not (Finset.mem_filter.1 h).2)
    have hj_le : φ i₀ z ≤ M z := Finset.le_sup' (fun i ↦ φ i z) hi₀_mem
    change M z = φ j z at hj_eq; linarith
  have hcont_shear : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hcont : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v) :=
      continuous_fst.add (continuous_snd.smul continuous_const)
    have h0 : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hq_ev : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      ∀ i ∈ I₀, (φ i (p.1 + p.2 • v) - φ i p.1) / p.2 < m + ε :=
    (Filter.eventually_all_finset I₀).2 fun i hi ↦ by
      obtain ⟨Ki, hKi⟩ := hφ i (Finset.mem_filter.1 hi).1
      have hlt_i : clarkeDirDeriv (φ i) x v < ((m + ε : ℝ) : EReal) := by
        rw [← hKi.coe_toReal_clarkeDirDeriv v, EReal.coe_lt_coe_iff]
        exact lt_add_of_le_of_pos (Finset.le_sup' (fun j ↦ (clarkeDirDeriv (φ j) x v).toReal) hi)
          hε
      exact (eventually_lt_of_limsup_lt (by simpa [clarkeDirDeriv_def] using hlt_i)).mono
        fun _ hp ↦ EReal.coe_lt_coe_iff.1 hp
  have hbd : clarkeDirDeriv M x v ≤ ((m + ε : ℝ) : EReal) := by
    rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [hcont_shear.eventually hev_active, hq_ev,
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p ⟨i, hiI₀, hMi⟩ hqi hp_pos
    have hMi_le : φ i p.1 ≤ M p.1 :=
      Finset.le_sup' (fun j ↦ φ j p.1) (Finset.mem_filter.1 hiI₀).1
    exact EReal.coe_le_coe_iff.2
      ((div_le_div_of_nonneg_right (by linarith) hp_pos.2.le).trans (hqi i hiI₀).le)
  rwa [← hKM.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hbd

/-- Strict descent of all active branches gives strict Clarke descent of a finite maximum.
Inactive branches need no directional sign assumption. This differs from [paperlib2026i]
by exposing a strict-descent consequence of the active-branch bound on the shared derivative. -/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem clarkeDirDeriv_finset_sup'_lt_of_active {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) {φ : ι → E → ℝ} {x v : E}
    (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x)
    (hdesc : ∀ i ∈ s, φ i x = s.sup' hs (fun j ↦ φ j x) →
      clarkeDirDeriv (φ i) x v < 0) :
    clarkeDirDeriv (fun y ↦ s.sup' hs fun i ↦ φ i y) x v < 0 := by
  classical
  obtain ⟨K, hK⟩ := isLocallyLipschitzAt_finset_sup' hs hφ
  rw [← hK.coe_toReal_clarkeDirDeriv v, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
  refine lt_of_le_of_lt (clarkeDirDeriv_sup'_le hs hφ v) ?_
  rw [Finset.sup'_lt_iff]
  intro i hi
  rcases Finset.mem_filter.mp hi with ⟨his, hix⟩
  obtain ⟨Ki, hKi⟩ := hφ i his
  have hlt := hdesc i his hix
  rwa [← hKi.coe_toReal_clarkeDirDeriv v, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at hlt

/-- **Finite-supremum Clarke subdifferential rule**: if `s : Finset ι` is nonempty and each
`φ i` (`i ∈ s`) is locally Lipschitz at `x`, any element of
`clarkeSubdiff (fun y ↦ s.sup' hs (φ · y)) x` is a convex combination of
`z i ∈ clarkeSubdiff (φ i) x` supported on active indices.
This differs from [paperlib2026i] by reusing existing weak-dual compactness and
evaluation separation, with standard-simplex compact weights on the pinned toolchain. -/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem clarkeSubdiff_sup'_subset {ι : Type*} {s : Finset ι} (hs : s.Nonempty)
    {φ : ι → E → ℝ} {x : E} (hφ : ∀ i ∈ s, IsLocallyLipschitzAt (φ i) x) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ clarkeSubdiff (fun y ↦ s.sup' hs fun i ↦ φ i y) x) :
    ∃ (w : ι → ℝ) (z : ι → StrongDual ℝ E),
      (∀ i ∈ s, 0 ≤ w i) ∧ ∑ i ∈ s, w i = 1 ∧
      (∀ i ∈ s, w i * (φ i x - s.sup' hs (fun j ↦ φ j x)) = 0) ∧
      (∀ i ∈ s, z i ∈ clarkeSubdiff (φ i) x) ∧ ξ = ∑ i ∈ s, w i • z i := by
  classical
  let M : E → ℝ := fun y ↦ s.sup' hs fun i ↦ φ i y
  let I₀ : Finset ι := s.filter fun i ↦ φ i x = M x
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := Finset.exists_mem_eq_sup' hs (fun j ↦ φ j x)
  have hI₀ : I₀.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀_mem, hi₀_eq.symm⟩⟩
  let Δ : Set (I₀ → ℝ) :=
    (Set.univ.pi fun _ : I₀ ↦ Set.Icc (0 : ℝ) 1) ∩ {w : I₀ → ℝ | ∑ i : I₀, w i = 1}
  let K_str : Set (StrongDual ℝ E) := {η | ∃ (w : I₀ → ℝ) (z : I₀ → StrongDual ℝ E),
    w ∈ Δ ∧ (∀ i : I₀, z i ∈ clarkeSubdiff (φ i.1) x) ∧ η = ∑ i : I₀, w i • z i}
  have hK_conv : Convex ℝ K_str := by
    rintro _ ⟨w₁, z₁, hw₁, hz₁, rfl⟩ _ ⟨w₂, z₂, hw₂, hz₂, rfl⟩ a b ha hb hab
    let w : I₀ → ℝ := fun i ↦ a * w₁ i + b * w₂ i
    have hw_mem : w ∈ Δ := ⟨fun i _ ↦ ⟨add_nonneg (mul_nonneg ha (hw₁.1 i trivial).1)
        (mul_nonneg hb (hw₂.1 i trivial).1), by
      have h1 := (hw₁.1 i trivial).2; have h2 := (hw₂.1 i trivial).2; nlinarith⟩,
      by change ∑ i : I₀, (a * w₁ i + b * w₂ i) = 1
         rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
         have h1 : ∑ i : I₀, w₁ i = 1 := hw₁.2
         have h2 : ∑ i : I₀, w₂ i = 1 := hw₂.2
         rw [h1, h2, mul_one, mul_one, hab]⟩
    have hz_ex : ∀ i : I₀, ∃ zi ∈ clarkeSubdiff (φ i.1) x,
        w i • zi = (a * w₁ i) • z₁ i + (b * w₂ i) • z₂ i := fun i ↦ by
      rcases eq_or_lt_of_le (hw_mem.1 i trivial).1 with hwi0 | hwi_pos
      · have h1 : a * w₁ i = 0 := by
          have := mul_nonneg ha (hw₁.1 i trivial).1; have := mul_nonneg hb (hw₂.1 i trivial).1
          dsimp [w] at hwi0; linarith
        have h2 : b * w₂ i = 0 := by
          have := mul_nonneg ha (hw₁.1 i trivial).1; have := mul_nonneg hb (hw₂.1 i trivial).1
          dsimp [w] at hwi0; linarith
        exact ⟨z₁ i, hz₁ i, by rw [← hwi0, zero_smul, h1, h2, zero_smul, zero_smul, add_zero]⟩
      · refine ⟨((a * w₁ i) / w i) • z₁ i + ((b * w₂ i) / w i) • z₂ i,
          convex_clarkeSubdiff (φ i.1) x (hz₁ i) (hz₂ i)
            (div_nonneg (mul_nonneg ha (hw₁.1 i trivial).1) hwi_pos.le)
            (div_nonneg (mul_nonneg hb (hw₂.1 i trivial).1) hwi_pos.le)
            (by dsimp [w] at *; rw [← add_div, div_self hwi_pos.ne']), ?_⟩
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hwi_pos.ne',
          mul_div_cancel₀ _ hwi_pos.ne']
    choose z hz_mem hz_eq using hz_ex
    refine ⟨w, z, hw_mem, hz_mem, ?_⟩
    rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul, smul_smul, hz_eq i]
  have hK_closed : IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' K_str) := by
    let W : I₀ → Set (WeakDual ℝ E) := fun i ↦ StrongDual.toWeakDual '' clarkeSubdiff (φ i.1) x
    have hW_comp : ∀ i : I₀, IsCompact (W i) := fun i ↦
      let ⟨_, hKi⟩ := hφ i.1 (Finset.mem_filter.1 i.2).1; isCompact_toWeakDual_clarkeSubdiff hKi
    have hΔ_comp : IsCompact Δ := by
      have heq : Δ = range (fun t : Convexity.StdSimplex ℝ I₀ ↦ ⇑t.weights) := by
        ext w
        rw [Convexity.StdSimplex.range_toFun_comp_weights]
        constructor
        · intro hw
          exact ⟨mem_iInter.mpr fun i ↦ (hw.1 i trivial).1, hw.2⟩
        · rintro ⟨hw, hsum⟩
          have hnn (i : I₀) : 0 ≤ w i := mem_iInter.mp hw i
          refine ⟨fun i _ ↦ ⟨hnn i, ?_⟩, hsum⟩
          have hi := Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i)
          rwa [hsum] at hi
      rw [heq]
      exact isCompact_range
        (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ I₀).continuous
    let Φ : (I₀ → ℝ) × (I₀ → WeakDual ℝ E) → WeakDual ℝ E := fun p ↦ ∑ i : I₀, p.1 i • p.2 i
    have himg_comp : IsCompact (Φ '' (Δ ×ˢ Set.univ.pi W)) :=
      (hΔ_comp.prod (isCompact_univ_pi hW_comp)).image <| continuous_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).smul ((continuous_apply i).comp continuous_snd)
    have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' K_str = Φ '' (Δ ×ˢ Set.univ.pi W) := by
      ext η
      refine ⟨fun ⟨w, z, hw, hz, hsum⟩ ↦ ⟨(w, fun i ↦ StrongDual.toWeakDual (z i)),
          ⟨hw, fun i _ ↦ ⟨z i, hz i, rfl⟩⟩, ?_⟩, fun ⟨⟨w, z⟩, ⟨hw, hz⟩, hsum⟩ ↦ ?_⟩
      · have heval := congrArg StrongDual.toWeakDual hsum
        rw [WeakDual.toWeakDual_toStrongDual, map_sum] at heval; dsimp [Φ]; rw [heval]
        exact Finset.sum_congr rfl fun i _ ↦ (map_smul _ _ _).symm
      · refine ⟨w, fun i ↦ WeakDual.toStrongDual (z i), hw, fun i ↦ ?_, ?_⟩
        · obtain ⟨ηi, hηi, hηi_eq⟩ := hz i trivial
          dsimp only at hηi_eq ⊢; rwa [← hηi_eq, StrongDual.toStrongDual_toWeakDual]
        · apply StrongDual.toWeakDual.injective; rw [WeakDual.toWeakDual_toStrongDual, map_sum]
          dsimp [Φ] at hsum; rw [← hsum]
          exact Finset.sum_congr rfl fun i _ ↦ by
            dsimp only; rw [map_smul, WeakDual.toWeakDual_toStrongDual]
    exact heq ▸ himg_comp.isClosed
  have hξ_mem : ξ ∈ K_str := by
    by_contra hnot
    obtain ⟨v, u, hlt_weak, hu_lt⟩ := WeakDual.exists_eval_strict_sep_of_not_mem
      (hK_conv.linear_preimage (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)).toLinearMap)
      hK_closed (ξ := StrongDual.toWeakDual ξ) hnot
    change u < ξ v at hu_lt
    have hlt (η : StrongDual ℝ E) (hη : η ∈ K_str) : η v < u :=
      hlt_weak (StrongDual.toWeakDual η) hη
    choose zDef hzDef using fun j : I₀ ↦ (hφ j.1 (Finset.mem_filter.1 j.2).1).nonempty_clarkeSubdiff
    have hi_lt : ∀ i : I₀, (clarkeDirDeriv (φ i.1) x v).toReal < u := fun i ↦ by
      obtain ⟨_, hKi⟩ := hφ i.1 (Finset.mem_filter.1 i.2).1
      obtain ⟨η, hη, heq⟩ := hKi.exists_mem_clarkeSubdiff_apply_eq v
      let w : I₀ → ℝ := fun j ↦ if j = i then 1 else 0
      let z : I₀ → StrongDual ℝ E := fun j ↦ if j = i then η else zDef j
      have hsep := hlt η ⟨w, z, ⟨fun j _ ↦ by dsimp [w]; split_ifs <;> norm_num,
        by dsimp [w]; simp⟩, fun j ↦ by dsimp [z]; split_ifs with h; exacts [h ▸ hη, hzDef j],
        by simp_rw [show ∀ j : I₀, w j • z j = if j = i then η else 0 from
          fun j ↦ by dsimp [w, z]; split_ifs <;> simp]; simp⟩
      rw [← heq, EReal.toReal_coe]; exact hsep
    have hsup_lt : (I₀.sup' hI₀ fun i ↦ (clarkeDirDeriv (φ i) x v).toReal) < u :=
      (Finset.sup'_lt_iff hI₀).2 fun i hi ↦ hi_lt ⟨i, hi⟩
    obtain ⟨_, hKM⟩ := isLocallyLipschitzAt_finset_sup' hs hφ
    have hξ_le : ξ v ≤ (clarkeDirDeriv M x v).toReal := by
      have hv := (mem_clarkeSubdiff_iff).1 hξ v
      rwa [← hKM.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff] at hv
    linarith [clarkeDirDeriv_sup'_le hs hφ v]
  obtain ⟨w₀, z₀, hw₀, hz₀, hsum₀⟩ := hξ_mem
  choose zFallback hzFallback using fun i : ι ↦ show ∃ ζ : StrongDual ℝ E,
      i ∈ s → ζ ∈ clarkeSubdiff (φ i) x by
    by_cases hi : i ∈ s
    · obtain ⟨ζ, hζ⟩ := (hφ i hi).nonempty_clarkeSubdiff; exact ⟨ζ, fun _ ↦ hζ⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  let w : ι → ℝ := fun i ↦ if hi : i ∈ I₀ then w₀ ⟨i, hi⟩ else 0
  let z : ι → StrongDual ℝ E := fun i ↦ if hi : i ∈ I₀ then z₀ ⟨i, hi⟩ else zFallback i
  refine ⟨w, z, fun i _ ↦ ?_, ?_, fun i _ ↦ ?_, fun i his ↦ ?_, ?_⟩
  · dsimp [w]; split_ifs with hi; exacts [(hw₀.1 ⟨i, hi⟩ trivial).1, le_rfl]
  · calc ∑ i ∈ s, w i = ∑ i ∈ I₀, w i := (Finset.sum_subset (Finset.filter_subset _ s)
          fun i _ hi ↦ dite_eq_right (fun h ↦ absurd h hi)).symm
      _ = ∑ i : I₀, w₀ i := by
          rw [← Finset.sum_coe_sort I₀]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [w, i.2]
      _ = 1 := hw₀.2
  · dsimp [w]; split_ifs with hi
    · rw [(Finset.mem_filter.1 hi).2, sub_self, mul_zero]
    · rw [zero_mul]
  · dsimp [z]; split_ifs with hi; exacts [hz₀ ⟨i, hi⟩, hzFallback i his]
  · rw [hsum₀]
    calc ∑ i : I₀, w₀ i • z₀ i = ∑ i ∈ I₀, w i • z i := by
          rw [← Finset.sum_coe_sort I₀]
          exact Finset.sum_congr rfl fun i _ ↦ by simp [w, z, i.2]
      _ = ∑ i ∈ s, w i • z i := Finset.sum_subset (Finset.filter_subset _ s)
          fun i _ hi ↦ by dsimp [w]; rw [dite_eq_right (fun h ↦ absurd h hi), zero_smul]

/-- **Weak-star upper hemicontinuity of Clarke gradients.** Pointwise local Lipschitz
continuity gives a common weak-star compact ball for nearby gradients; the shared closed
graph then supplies upper hemicontinuity in the existing weak dual. No finite dimension,
completeness, reflexivity, or countability assumption on the weak-star topology is needed. -/
@[main_result, folklore]
theorem IsLocallyLipschitzAt.upperHemicontinuousAt_weakDual_clarkeSubdiff
    {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    UpperHemicontinuousAt
      (fun y ↦ (WeakDual.toStrongDual ⁻¹' clarkeSubdiff f y : Set (WeakDual ℝ E))) x := by
  obtain ⟨K, hK⟩ := hf
  obtain ⟨hK_nn, U, hU, hlip⟩ := isLocallyLipschitzWithAt_iff.mp hK
  apply Correspondence.upperHemicontinuousAt_of_isClosed_graph_of_eventually_subset_isCompact
    (isClosed_graph_weakDual_clarkeSubdiff f) (WeakDual.isCompact_closedBall
      (0 : StrongDual ℝ E) K)
  filter_upwards [interior_mem_nhds.mpr hU] with y hy
  intro η hη
  have hylip : IsLocallyLipschitzWithAt K f y := isLocallyLipschitzWithAt_iff.mpr
    ⟨hK_nn, U, mem_interior_iff_mem_nhds.mp hy, hlip⟩
  simpa [Metric.mem_closedBall, dist_zero_right] using
    hylip.norm_le_of_mem_clarkeSubdiff (ξ := WeakDual.toStrongDual η) hη

end OptimizationDynamics.VariationalAnalysis
