/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PaperLib/Optimization/VariationalAnalysis/BanachClarke.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026i]).
Changes: guarded Clarke tangent and dual normal on shared definitions, direct pairing
inequalities without a second polar object, contingent bridges and exact distance
penalization using the constructed sum rule; Lean/mathlib v4.34.1 and provenance.
-/

module

import Mathlib.Analysis.Normed.Module.WeakDual
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeCalculus
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone

/-!
# Clarke tangent and dual normal geometry and constrained stationarity

The distance-based Clarke tangent cone requires closure membership, since mathlib's
distance to the empty set is zero. It is closed, convex, positively homogeneous and
contained in the existing contingent cone. On convex sets at feasible points the cones
agree. The polar inequalities define dual Clarke normals directly, with weak-star closed
values and exact convex normal agreement. A locally Lipschitz constrained minimum yields
actual generalized-gradient and normal witnesses through exact distance penalization.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace OptimizationDynamics.VariationalAnalysis

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma limsup_slice_le_clarkeDirDeriv {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      clarkeDirDeriv f x v := by
  rw [clarkeDirDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))

private lemma isLocallyLipschitzWithAt_infDist {E : Type*} [SeminormedAddCommGroup E]
    (S : Set E) (x : E) : IsLocallyLipschitzWithAt 1 (fun z : E ↦ Metric.infDist z S) x :=
  (isLocallyLipschitzWithAt_iff).2 ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul, dist_eq_norm, Real.dist_eq] using
      (Metric.lipschitz_infDist_pt S).dist_le_mul y z⟩

private lemma clarkeDirDeriv_congr_nhds {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f g : E → ℝ} {x : E} (hfg : f =ᶠ[𝓝 x] g) (v : E) :
    clarkeDirDeriv f x v = clarkeDirDeriv g x v := by
  have h1 : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), f p.1 = g p.1 := tendsto_fst.eventually hfg
  have hcont : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have htend : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    have hlim : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
      simpa using hcont.tendsto (x, (0 : ℝ))
    exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  exact Filter.limsup_congr <| (h1.and (htend.eventually hfg)).mono fun p ⟨hp1, hp2⟩ ↦ by
    rw [hp1, hp2]

section DistClarkeTangentCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The distance-based Clarke tangent cone `T_C(S, x)`: directions `v` with `x ∈ closure S` and
`(infDist · S)°(x; v) = 0`. Guards against Mathlib's totalized `Metric.infDist _ ∅ = 0`. -/
def distClarkeTangentCone (S : Set E) (x : E) : Set E :=
  {v : E | x ∈ closure S ∧ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v = 0}

/-- Definitional unfolding of `PaperLib.VariationalAnalysis.distClarkeTangentCone`. -/
theorem distClarkeTangentCone_def (S : Set E) (x : E) :
    distClarkeTangentCone S x =
      {v : E | x ∈ closure S ∧ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v = 0} := rfl

/-- Membership characterization for `PaperLib.VariationalAnalysis.distClarkeTangentCone`. -/
@[simp, grind =] theorem mem_distClarkeTangentCone_iff {S : Set E} {x v : E} :
    v ∈ distClarkeTangentCone S x ↔
      x ∈ closure S ∧ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v = 0 := Iff.rfl

/-- Any element of `distClarkeTangentCone S x` forces `x ∈ closure S`. -/
theorem mem_closure_of_mem_distClarkeTangentCone {S : Set E} {x v : E}
    (hv : v ∈ distClarkeTangentCone S x) : x ∈ closure S := hv.1

/-- The distance Clarke tangent cone to the empty set is empty. -/
theorem distClarkeTangentCone_empty (x : E) : distClarkeTangentCone (∅ : Set E) x = ∅ := by
  ext v; simp

/-- Outside `closure S`, `distClarkeTangentCone S x` is empty. -/
theorem distClarkeTangentCone_of_notMem_closure {S : Set E} {x : E} (hx : x ∉ closure S) :
    distClarkeTangentCone S x = ∅ := by ext v; simp [hx]

/-- Zero belongs to `distClarkeTangentCone S x` if and only if `x ∈ closure S`. -/
theorem zero_mem_distClarkeTangentCone_iff {S : Set E} {x : E} :
    (0 : E) ∈ distClarkeTangentCone S x ↔ x ∈ closure S := by simp [clarkeDirDeriv_zero_right]

/-- Replacing `S` by `closure S` does not change `distClarkeTangentCone S x`. -/
theorem distClarkeTangentCone_closure (S : Set E) (x : E) :
    distClarkeTangentCone (closure S) x = distClarkeTangentCone S x := by
  ext v; simp [Metric.infDist_closure]

/-- At `x ∈ closure S`, `(infDist · S)°(x; v) ≥ 0` in every direction `v`. -/
theorem nonneg_clarkeDirDeriv_infDist_of_mem_closure {S : Set E} {x : E}
    (hx : x ∈ closure S) (v : E) :
    0 ≤ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v := by
  refine le_trans ?_ (limsup_slice_le_clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v)
  refine ereal_le_limsup_of_eventually_le ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  rw [Metric.infDist_zero_of_mem_closure hx, sub_zero, EReal.coe_nonneg]
  exact div_nonneg Metric.infDist_nonneg ht.le

/-- At `x ∈ closure S`, `v ∈ distClarkeTangentCone S x` iff `(infDist · S)°(x; v) ≤ 0`. -/
theorem mem_distClarkeTangentCone_iff_le_zero {S : Set E} {x : E} (hx : x ∈ closure S) {v : E} :
    v ∈ distClarkeTangentCone S x ↔
      clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v ≤ 0 := by
  rw [mem_distClarkeTangentCone_iff, and_iff_right hx]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (nonneg_clarkeDirDeriv_infDist_of_mem_closure hx v)⟩

/-- `distClarkeTangentCone S x` is closed under nonnegative scalar multiplication. -/
theorem smul_mem_distClarkeTangentCone {S : Set E} {x v : E} {c : ℝ} (hc : 0 ≤ c)
    (hv : v ∈ distClarkeTangentCone S x) : c • v ∈ distClarkeTangentCone S x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_distClarkeTangentCone_iff.2 hv.1
  · exact ⟨hv.1, by rw [clarkeDirDeriv_smul_right_of_pos _ x v hc_pos, hv.2, mul_zero]⟩

/-- `distClarkeTangentCone S x` is closed under addition. -/
theorem add_mem_distClarkeTangentCone {S : Set E} {x u v : E}
    (hu : u ∈ distClarkeTangentCone S x) (hv : v ∈ distClarkeTangentCone S x) :
    u + v ∈ distClarkeTangentCone S x := by
  rw [mem_distClarkeTangentCone_iff_le_zero hu.1]
  calc clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x (u + v)
      ≤ clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x u +
          clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v :=
        (isLocallyLipschitzWithAt_infDist S x).clarkeDirDeriv_add_le u v
    _ = 0 := by rw [hu.2, hv.2, add_zero]

/-- `distClarkeTangentCone S x` is convex.

This differs from [paperlib2026i] through the shared Clarke derivative, direct pairing
inequalities, and contingent-cone interfaces on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem convex_distClarkeTangentCone (S : Set E) (x : E) :
    Convex ℝ (distClarkeTangentCone S x) :=
  fun _ hu _ hv _ _ ha hb _ ↦
    add_mem_distClarkeTangentCone (smul_mem_distClarkeTangentCone ha hu)
      (smul_mem_distClarkeTangentCone hb hv)

/-- `distClarkeTangentCone S x` is closed in `E`. -/
theorem isClosed_distClarkeTangentCone (S : Set E) (x : E) :
    IsClosed (distClarkeTangentCone S x) := by
  by_cases hx : x ∈ closure S
  · let h : E → ℝ := fun v ↦ (clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v).toReal
    have hcont : Continuous h := (LipschitzWith.of_dist_le_mul (K := 1) fun a b ↦ by
      simpa [Real.dist_eq, dist_eq_norm] using
        (isLocallyLipschitzWithAt_infDist S x).abs_toReal_clarkeDirDeriv_sub_le a b).continuous
    have heq : distClarkeTangentCone S x = h ⁻¹' {(0 : ℝ)} := by
      ext v; rw [mem_distClarkeTangentCone_iff, and_iff_right hx, mem_preimage, mem_singleton_iff]
      have hcoe := (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv v
      exact ⟨fun h0 ↦ by dsimp [h]; rw [h0, EReal.toReal_zero],
        fun h0 ↦ by dsimp [h] at h0; rw [← hcoe, h0, EReal.coe_zero]⟩
    exact heq ▸ isClosed_singleton.preimage hcont
  · rw [distClarkeTangentCone_of_notMem_closure hx]; exact isClosed_empty

/-- A distance Clarke tangent direction has vanishing positive-time distance ratio. -/
theorem tendsto_infDist_div_of_mem_distClarkeTangentCone {S : Set E} {x v : E}
    (hv : v ∈ distClarkeTangentCone S x) :
    Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • v) S / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
  rcases hv with ⟨hx, hv⟩
  refine Metric.tendsto_nhds.2 fun ε hε ↦ ?_
  have hlt : Filter.limsup
      (fun t : ℝ ↦ (((Metric.infDist (x + t • v) S - Metric.infDist x S) / t : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) < (ε : EReal) := by
    refine (limsup_slice_le_clarkeDirDeriv (fun y : E ↦ Metric.infDist y S) x v).trans_lt ?_
    rw [hv]; exact EReal.coe_pos.2 hε
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), eventually_lt_of_limsup_lt hlt]
    with t ht ht_lt
  rw [Metric.infDist_zero_of_mem_closure hx, sub_zero, EReal.coe_lt_coe_iff] at ht_lt
  rwa [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg Metric.infDist_nonneg ht.le)]

/-- The guarded distance Clarke cone is contained in the existing contingent cone.

This differs from [paperlib2026i] through the shared Clarke derivative, direct pairing
inequalities, and contingent-cone interfaces on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem distClarkeTangentCone_subset_posTangentConeAt (S : Set E) (x : E) :
    distClarkeTangentCone S x ⊆ posTangentConeAt S x := by
  intro v hv
  exact mem_posTangentConeAt_of_tendsto_infDist_div hv.1
    (tendsto_infDist_div_of_mem_distClarkeTangentCone hv)

/-- For a convex set `S` and `x, y ∈ S`, the chord `y - x` belongs to `distClarkeTangentCone S x`.
-/
theorem sub_mem_distClarkeTangentCone_of_convex {S : Set E} (hS : Convex ℝ S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ distClarkeTangentCone S x := by
  rw [mem_distClarkeTangentCone_iff_le_zero (subset_closure hx)]
  have hbound : ∀ δ > (0 : ℝ),
      clarkeDirDeriv (fun z : E ↦ Metric.infDist z S) x (y - x) ≤ ((2 * δ : ℝ) : EReal) := by
    intro δ hδ; rw [clarkeDirDeriv_def]; refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x hδ) (Ioo_mem_nhdsGT zero_lt_one)]
      with p ⟨hp_ball, ht0, ht1⟩
    have hzx : ‖p.1 - x‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hp_ball
    obtain ⟨s, hs, hds⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
      (lt_add_of_pos_right (Metric.infDist p.1 S) (mul_pos ht0 hδ))
    have hs' : (1 - p.2) • s + p.2 • y ∈ S :=
      hS hs hy (sub_nonneg.2 ht1.le) ht0.le (sub_add_cancel 1 p.2)
    have hdiff : (p.1 + p.2 • (y - x)) - ((1 - p.2) • s + p.2 • y) =
        (1 - p.2) • (p.1 - s) + p.2 • (p.1 - x) := by module
    have hinf_le : Metric.infDist (p.1 + p.2 • (y - x)) S ≤
        (1 - p.2) * dist p.1 s + p.2 * ‖p.1 - x‖ := by
      refine (Metric.infDist_le_dist_of_mem hs').trans ?_
      rw [dist_eq_norm, hdiff]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht1.le),
        Real.norm_of_nonneg ht0.le, dist_eq_norm]
    have h1 : (1 - p.2) * dist p.1 s ≤ Metric.infDist p.1 S + p.2 * δ := by
      calc (1 - p.2) * dist p.1 s
          ≤ (1 - p.2) * (Metric.infDist p.1 S + p.2 * δ) :=
            mul_le_mul_of_nonneg_left hds.le (sub_nonneg.2 ht1.le)
        _ = (1 - p.2) * Metric.infDist p.1 S + (1 - p.2) * (p.2 * δ) := by ring
        _ ≤ Metric.infDist p.1 S + p.2 * δ :=
          add_le_add (mul_le_of_le_one_left Metric.infDist_nonneg (sub_le_self 1 ht0.le))
            (mul_le_of_le_one_left (mul_nonneg ht0.le hδ.le) (sub_le_self 1 ht0.le))
    have h2 : p.2 * ‖p.1 - x‖ ≤ p.2 * δ := mul_le_mul_of_nonneg_left hzx.le ht0.le
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht0]; linarith
  rw [← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv (y - x), EReal.coe_nonpos]
  exact le_of_forall_pos_le_add fun ε hε ↦ by
    have h := hbound (ε / 2) (half_pos hε)
    rw [show 2 * (ε / 2) = ε by ring,
      ← (isLocallyLipschitzWithAt_infDist S x).coe_toReal_clarkeDirDeriv (y - x),
      EReal.coe_le_coe_iff] at h
    linarith

/-- For a convex set `S` and `x ∈ S`, `distClarkeTangentCone S x = posTangentConeAt S x`.

This differs from [paperlib2026i] through the shared Clarke derivative, direct pairing
inequalities, and contingent-cone interfaces on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem distClarkeTangentCone_eq_posTangentConeAt_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) : distClarkeTangentCone S x = posTangentConeAt S x := by
  refine Subset.antisymm (distClarkeTangentCone_subset_posTangentConeAt S x) ?_
  rw [posTangentConeAt_eq_closure_cone_of_convex hS hx]
  refine closure_minimal ?_ (isClosed_distClarkeTangentCone S x)
  rintro _ ⟨t, ht, y, hy, rfl⟩
  exact smul_mem_distClarkeTangentCone ht (sub_mem_distClarkeTangentCone_of_convex hS hx hy)

/-- For a convex feasible set, a Clarke tangent descent direction gives one feasible
chord direction that remains a Clarke descent direction at all nearby feasible points.

This differs from [paperlib2026i] through the shared Clarke derivative, direct pairing
inequalities, and contingent-cone interfaces on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem eventually_exists_mem_distClarkeTangentCone_lt_of_convex {Ω : Set E} (hΩ : Convex ℝ Ω)
    {xBar : E} (hxBar : xBar ∈ Ω) {G : E → ℝ} (hG : IsLocallyLipschitzAt G xBar)
    {dBar : E} (hdBar : dBar ∈ distClarkeTangentCone Ω xBar)
    (hlt : clarkeDirDeriv G xBar dBar < 0) :
    ∃ y ∈ Ω, ∀ᶠ x in 𝓝[Ω] xBar,
      y - x ∈ distClarkeTangentCone Ω x ∧ clarkeDirDeriv G x (y - x) < 0 := by
  have hev := IsLocallyLipschitzAt.eventually_clarkeDirDeriv_lt hG (a := 0) (by simpa using hlt)
  rw [nhds_prod_eq] at hev
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := Filter.eventually_prod_iff.1 hev
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hP
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.mem_nhds_iff.1 hQ
  have hcl : dBar ∈ closure {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ Ω, v = t • (y - xBar)} := by
    rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex hΩ hxBar,
      posTangentConeAt_eq_closure_cone_of_convex hΩ hxBar] at hdBar
    exact hdBar
  obtain ⟨d', ⟨t, ht_nn, y, hyΩ, rfl⟩, hd'_ball⟩ := Metric.mem_closure_iff.1 hcl r₂ hr₂
  have hd'_mem : t • (y - xBar) ∈ Metric.ball dBar r₂ :=
    Metric.mem_ball.2 (dist_comm dBar _ ▸ hd'_ball)
  have ht_pos : 0 < t := by
    refine lt_of_le_of_ne ht_nn ?_
    rintro rfl
    have h0 := hPQ (hball₁ (Metric.mem_ball_self hr₁))
      (hball₂ (by rwa [zero_smul] at hd'_mem))
    dsimp only at h0; rw [clarkeDirDeriv_zero_right] at h0; exact lt_irrefl 0 h0
  refine ⟨y, hyΩ, ?_⟩
  have hcont : Continuous (fun x : E ↦ t • (y - x)) :=
    continuous_const.smul (continuous_const.sub continuous_id)
  have hnhds : ∀ᶠ x in 𝓝 xBar, t • (y - x) ∈ Metric.ball dBar r₂ :=
    (hcont.tendsto xBar).eventually (Metric.isOpen_ball.mem_nhds hd'_mem)
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Filter.inter_mem (Metric.ball_mem_nhds xBar hr₁) hnhds)]
    with x hxΩ ⟨hx_ball, htx_ball⟩
  refine ⟨sub_mem_distClarkeTangentCone_of_convex hΩ hxΩ hyΩ, ?_⟩
  have hlt_t := hPQ (hball₁ hx_ball) (hball₂ htx_ball)
  rw [clarkeDirDeriv_smul_right_of_pos G x (y - x) ht_pos] at hlt_t
  by_contra hnot; push Not at hnot
  exact not_lt_of_ge (mul_nonneg (EReal.coe_nonneg.2 ht_pos.le) hnot) (by simpa using hlt_t)

/-- Corollary of `eventually_exists_mem_distClarkeTangentCone_lt_of_convex`: near `xBar` in `Ω`,
there exists a tangent descent direction `d ∈ distClarkeTangentCone Ω x` with `G°(x; d) < 0`. -/
theorem eventually_exists_distClarkeTangentCone_clarkeDirDeriv_lt_of_convex {Ω : Set E}
    (hΩ : Convex ℝ Ω) {xBar : E} (hxBar : xBar ∈ Ω) {G : E → ℝ} (hG : IsLocallyLipschitzAt G xBar)
    {dBar : E} (hdBar : dBar ∈ distClarkeTangentCone Ω xBar)
    (hlt : clarkeDirDeriv G xBar dBar < 0) :
    ∀ᶠ x in 𝓝[Ω] xBar, ∃ d ∈ distClarkeTangentCone Ω x, clarkeDirDeriv G x d < 0 :=
  let ⟨y, _, hy⟩ := eventually_exists_mem_distClarkeTangentCone_lt_of_convex hΩ hxBar hG hdBar hlt
  hy.mono fun _ h ↦ ⟨y - _, h⟩

/-- The dual Clarke normal cone, with explicit closure feasibility and nonpositive
pairing against the guarded distance Clarke tangent. -/
def dualClarkeNormalCone (S : Set E) (x : E) : Set (StrongDual ℝ E) :=
  {ξ | x ∈ closure S ∧ ∀ v ∈ distClarkeTangentCone S x, ξ v ≤ 0}

/-- Definitional unfolding of the dual Clarke normal cone. -/
theorem dualClarkeNormalCone_def (S : Set E) (x : E) :
    dualClarkeNormalCone S x =
      {ξ : StrongDual ℝ E | x ∈ closure S ∧ ∀ v ∈ distClarkeTangentCone S x, ξ v ≤ 0} := rfl

/-- Membership in the dual Clarke normal cone. -/
@[simp, grind =] theorem mem_dualClarkeNormalCone_iff {S : Set E} {x : E} {ξ : StrongDual ℝ E} :
    ξ ∈ dualClarkeNormalCone S x ↔
      x ∈ closure S ∧ ∀ v ∈ distClarkeTangentCone S x, ξ v ≤ 0 := Iff.rfl

/-- Outside the closure the dual Clarke normal cone is empty. -/
theorem dualClarkeNormalCone_of_notMem_closure {S : Set E} {x : E} (hx : x ∉ closure S) :
    dualClarkeNormalCone S x = ∅ := by ext ξ; simp [hx]

/-- The empty set has no dual Clarke normal at any point. -/
@[simp] theorem dualClarkeNormalCone_empty (x : E) :
    dualClarkeNormalCone (∅ : Set E) x = ∅ := by ext ξ; simp

/-- Zero is a dual Clarke normal exactly on the closure. -/
theorem zero_mem_dualClarkeNormalCone_iff {S : Set E} {x : E} :
    (0 : StrongDual ℝ E) ∈ dualClarkeNormalCone S x ↔ x ∈ closure S := by simp

/-- Dual Clarke normals are closed under addition. -/
theorem add_mem_dualClarkeNormalCone {S : Set E} {x : E} {ξ₁ ξ₂ : StrongDual ℝ E}
    (h₁ : ξ₁ ∈ dualClarkeNormalCone S x) (h₂ : ξ₂ ∈ dualClarkeNormalCone S x) :
    ξ₁ + ξ₂ ∈ dualClarkeNormalCone S x :=
  ⟨h₁.1, fun v hv ↦ add_nonpos (h₁.2 v hv) (h₂.2 v hv)⟩

/-- Dual Clarke normals are closed under nonnegative scalar multiplication. -/
theorem smul_mem_dualClarkeNormalCone {S : Set E} {x : E} {c : ℝ} {ξ : StrongDual ℝ E}
    (hc : 0 ≤ c) (hξ : ξ ∈ dualClarkeNormalCone S x) : c • ξ ∈ dualClarkeNormalCone S x :=
  ⟨hξ.1, fun v hv ↦ mul_nonpos_of_nonneg_of_nonpos hc (hξ.2 v hv)⟩

/-- The dual Clarke normal cone is convex. -/
theorem convex_dualClarkeNormalCone (S : Set E) (x : E) :
    Convex ℝ (dualClarkeNormalCone S x) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦
    add_mem_dualClarkeNormalCone (smul_mem_dualClarkeNormalCone ha h₁)
      (smul_mem_dualClarkeNormalCone hb h₂)

/-- The dual Clarke normal cone is weak-star closed. No metrizability is assumed.

This differs from [paperlib2026i] through the shared Clarke derivative, direct pairing
inequalities, and contingent-cone interfaces on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem isClosed_preimage_toStrongDual_dualClarkeNormalCone (S : Set E) (x : E) :
    IsClosed ((WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' dualClarkeNormalCone S x) := by
  by_cases hx : x ∈ closure S
  · have heq : (WeakDual.toStrongDual (𝕜 := ℝ) (E := E)) ⁻¹' dualClarkeNormalCone S x =
        ⋂ v ∈ distClarkeTangentCone S x, {η : WeakDual ℝ E | η v ≤ 0} := by
      ext η; simp [hx, WeakDual.toStrongDual_apply]
    rw [heq]
    exact isClosed_biInter fun v _ ↦ isClosed_Iic.preimage (WeakDual.eval_continuous v)
  · rw [dualClarkeNormalCone_of_notMem_closure hx, preimage_empty]; exact isClosed_empty

/-- The dual Clarke normal cone is closed for the dual norm as well. -/
theorem isClosed_dualClarkeNormalCone (S : Set E) (x : E) :
    IsClosed (dualClarkeNormalCone S x) :=
  (isClosed_preimage_toStrongDual_dualClarkeNormalCone S x).preimage
    NormedSpace.Dual.toWeakDual_continuous

/-- Taking closure of the feasible set preserves dual Clarke normals. -/
theorem dualClarkeNormalCone_closure (S : Set E) (x : E) :
    dualClarkeNormalCone (closure S) x = dualClarkeNormalCone S x := by
  ext ξ; simp [distClarkeTangentCone_closure]

/-- Every regular normal is a dual Clarke normal, using the actual contingent polarity. -/
@[main_result, folklore]
theorem frechetNormalCone_subset_dualClarkeNormalCone (S : Set E) (x : E) :
    frechetNormalCone S x ⊆ dualClarkeNormalCone S x := by
  intro ξ hξ
  exact ⟨subset_closure hξ.1, fun v hv ↦
    apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt hξ
      (distClarkeTangentCone_subset_posTangentConeAt S x hv)⟩

/-- For a convex set `S` and `x ∈ S`, `ξ ∈ dualClarkeNormalCone S x` iff `ξ (y - x) ≤ 0` for all
`y ∈ S`.

This differs from [paperlib2026i] through the shared Clarke derivative, direct pairing
inequalities, and contingent-cone interfaces on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem mem_dualClarkeNormalCone_iff_of_convex {S : Set E} (hS : Convex ℝ S) {x : E}
    (hx : x ∈ S) {ξ : StrongDual ℝ E} :
    ξ ∈ dualClarkeNormalCone S x ↔ ∀ y ∈ S, ξ (y - x) ≤ 0 := by
  rw [mem_dualClarkeNormalCone_iff, and_iff_right (subset_closure hx)]
  refine ⟨fun h y hy ↦ h (y - x) (sub_mem_distClarkeTangentCone_of_convex hS hx hy),
    fun h v hv ↦ ?_⟩
  rw [distClarkeTangentCone_eq_posTangentConeAt_of_convex hS hx,
    posTangentConeAt_eq_closure_cone_of_convex hS hx] at hv
  refine (closure_minimal ?_ (isClosed_Iic.preimage ξ.continuous)) hv
  rintro _ ⟨t, ht, y, hy, rfl⟩
  change ξ (t • (y - x)) ≤ 0
  rw [map_smul, smul_eq_mul]
  exact mul_nonpos_of_nonneg_of_nonpos ht (h y hy)

end DistClarkeTangentCone

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Constrained nonsmooth Fermat optimality via exact distance penalization**: if `x ∈ S`,
`f : E → ℝ` is locally Lipschitz at `x`, and `IsLocalMinOn f S x`, then
`0 ∈ clarkeSubdiff f x + dualClarkeNormalCone S x`.

This differs from [paperlib2026i] through the shared Clarke derivative, direct pairing
inequalities, and contingent-cone interfaces on pinned Lean/mathlib v4.34.1.
-/
@[main_result, cite paperlib2026i (relation := adapted)]
theorem zero_mem_clarkeSubdiff_add_dualClarkeNormalCone_of_isLocalMinOn {S : Set E} {f : E → ℝ}
    {x : E} (hx : x ∈ S) (hf : IsLocallyLipschitzAt f x) (hmin : IsLocalMinOn f S x) :
    (0 : StrongDual ℝ E) ∈ clarkeSubdiff f x + dualClarkeNormalCone S x := by
  obtain ⟨K, hK0, U, hU, hlip⟩ :=
    (isLocallyLipschitzAt_iff).1 hf |>.imp fun K hK ↦ (isLocallyLipschitzWithAt_iff).1 hK
  have hmin_nhds : ∀ᶠ y in 𝓝 x, y ∈ S → f x ≤ f y := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin; exact hmin
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hU hmin_nhds)
  have hψ_min : IsLocalMin (f + K • (fun y : E ↦ Metric.infDist y S)) x := by
    rw [IsLocalMin, IsMinFilter]
    refine Filter.mem_of_superset (Metric.ball_mem_nhds x (div_pos hr (by norm_num : (0 : ℝ) < 3)))
      fun y hy ↦ ?_
    have hy_norm : dist y x < r / 3 := Metric.mem_ball.1 hy
    change f x + K * Metric.infDist x S ≤ f y + K * Metric.infDist y S
    rw [Metric.infDist_zero_of_mem hx, mul_zero, add_zero]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    let δ : ℝ := min (r / 3) (ε / (K + 1))
    obtain ⟨s, hs, hds⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
      (lt_add_of_pos_right (Metric.infDist y S) (lt_min (by positivity) (by positivity) : 0 < δ))
    have hs_ball : s ∈ Metric.ball x r := by
      rw [Metric.mem_ball]; have h1 := dist_triangle s y x; rw [dist_comm s y] at h1
      linarith [Metric.infDist_le_dist_of_mem (x := y) hx, min_le_left (r / 3) (ε / (K + 1))]
    have hy_ball : y ∈ Metric.ball x r := Metric.ball_subset_ball (by linarith : r / 3 ≤ r) hy
    have hfx_le_fs : f x ≤ f s := (hball hs_ball).2 hs
    have hfy_diff : f s - f y ≤ K * dist y s := by
      rw [dist_comm, dist_eq_norm]
      exact (le_abs_self _).trans (hlip s (hball hs_ball).1 y (hball hy_ball).1)
    have hKδ : K * δ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_right _ _) hK0).trans
      (by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith)
    nlinarith
  have hdist_lip : IsLocallyLipschitzAt (fun y : E ↦ Metric.infDist y S) x :=
    (isLocallyLipschitzWithAt_infDist S x).isLocallyLipschitzAt
  have hsub := clarkeSubdiff_add_subset hf (isLocallyLipschitzAt_smul hdist_lip K)
    (zero_mem_clarkeSubdiff_of_isLocalMin hψ_min)
  rw [clarkeSubdiff_smul hdist_lip K] at hsub
  obtain ⟨ξ, hξ, _, ⟨η, hη, rfl⟩, hsum⟩ := Set.mem_add.1 hsub
  refine Set.mem_add.2 ⟨ξ, hξ, K • η, smul_mem_dualClarkeNormalCone hK0
    ⟨subset_closure hx, fun v hv ↦ ?_⟩, hsum⟩
  have hv0 := (mem_clarkeSubdiff_iff).1 hη v; rwa [hv.2, EReal.coe_nonpos] at hv0

/-- When `x ∈ Ω`, `G x < 0`, and `G` is continuous at `x`, the dual Clarke normal cone of
`Ω ∩ {y | G y ≤ 0}` at `x` equals `dualClarkeNormalCone Ω x`. -/
theorem dualClarkeNormalCone_inter_le_zero_eq_of_lt {Ω : Set E} {G : E → ℝ} {x : E}
    (hx : x ∈ Ω) (hxG : G x < 0) (hG : ContinuousAt G x) :
    dualClarkeNormalCone (Ω ∩ {y : E | G y ≤ 0}) x = dualClarkeNormalCone Ω x := by
  set S : Set E := Ω ∩ {y : E | G y ≤ 0}
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hG.eventually (gt_mem_nhds hxG)).mono fun _ hy ↦ hy.le)
  have hxS : x ∈ S := ⟨hx, hxG.le⟩
  have hnhds_eq : (fun y : E ↦ Metric.infDist y S) =ᶠ[𝓝 x] (fun y : E ↦ Metric.infDist y Ω) :=
    Filter.eventually_of_mem (Metric.ball_mem_nhds x (div_pos hr (by norm_num : (0 : ℝ) < 3)))
      fun y hy ↦ by
      have hy_dist : dist y x < r / 3 := Metric.mem_ball.1 hy
      refine le_antisymm ?_ (Metric.infDist_le_infDist_of_subset inter_subset_left ⟨x, hxS⟩)
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨z, hzΩ, hdz⟩ := (Metric.infDist_lt_iff ⟨x, hx⟩).1
        (lt_add_of_pos_right (Metric.infDist y Ω)
          (lt_min hε (div_pos hr (by norm_num : (0 : ℝ) < 3))))
      have hz_ball : z ∈ Metric.ball x r := by
        rw [Metric.mem_ball]; have h1 := dist_triangle z y x; rw [dist_comm z y] at h1
        linarith [Metric.infDist_le_dist_of_mem (x := y) hx, min_le_right ε (r / 3)]
      have h_le : Metric.infDist y S ≤ dist y z :=
        Metric.infDist_le_dist_of_mem ⟨hzΩ, hball hz_ball⟩
      linarith [min_le_left ε (r / 3)]
  have htan : distClarkeTangentCone S x = distClarkeTangentCone Ω x := by
    ext v; simp only [mem_distClarkeTangentCone_iff, subset_closure hxS, subset_closure hx,
      true_and, clarkeDirDeriv_congr_nhds hnhds_eq v]
  ext ξ
  change (x ∈ closure S ∧ ∀ v ∈ distClarkeTangentCone S x, ξ v ≤ 0) ↔
    (x ∈ closure Ω ∧ ∀ v ∈ distClarkeTangentCone Ω x, ξ v ≤ 0)
  simp only [subset_closure hxS, subset_closure hx, true_and, htan]

end OptimizationDynamics.VariationalAnalysis
