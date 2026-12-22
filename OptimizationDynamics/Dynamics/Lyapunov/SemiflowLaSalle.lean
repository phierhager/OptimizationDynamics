/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.LimitSet
public import OptimizationDynamics.Foundations.Analysis.ODE.Flow
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Slope
import OptimizationDynamics.Foundations.Analysis.ODE.Nagumo
import OptimizationDynamics.Meta.Provenance

/-!
# General semiflow LaSalle invariance (`3.12`)

Formalizes LaSalle's invariance principle for continuous nonnegative-time semiflows
`ϕ : Flow NNReal X` (`[lasalle1960]`):
1. Semiflow omega-limit set `semiflowOmegaLimit ϕ x`, nonemptiness, compactness, and strict
   forward surjectivity `ϕ t '' semiflowOmegaLimit ϕ x = semiflowOmegaLimit ϕ x` on compact
   forward-invariant sets of Hausdorff spaces (`semiflow_omegaLimit_isForwardInvariant`).
2. Largest strictly invariant subset `largestSemiflowInvariant ϕ A` (`ϕ t '' M = M`).
3. Nonsmooth continuous Lyapunov / Dini orbital-dissipation theorem (`diniOrbital_antitone`) and
   semiflow LaSalle invariance (`semiflow_omegaLimit_subset_largestInvariant`) using `Nagumo`
   Dini comparison `ODE.le_of_lower_dini_nonpos`, plus metric `infDist` attraction
   (`semiflow_infDist_tendsto_zero`) and specialization to `ODE.globalLipschitzSemiflow`.
-/

@[expose] public section

open Filter Metric Set Topology

namespace OptimizationDynamics

section Semiflow

variable {X : Type*} [TopologicalSpace X]

/-- Forward omega-limit set of a continuous nonnegative-time semiflow `ϕ : Flow NNReal X`
starting from `x : X`. -/
def semiflowOmegaLimit (ϕ : Flow NNReal X) (x : X) : Set X :=
  trajectoryLimitSet atTop (fun t : NNReal ↦ ϕ t x)

lemma isClosed_semiflowOmegaLimit (ϕ : Flow NNReal X) (x : X) :
    IsClosed (semiflowOmegaLimit ϕ x) :=
  isClosed_trajectoryLimitSet atTop (fun t : NNReal ↦ ϕ t x)

lemma mem_semiflowOmegaLimit_iff {ϕ : Flow NNReal X} {x y : X} :
    y ∈ semiflowOmegaLimit ϕ x ↔
      ∀ T : NNReal, ∀ U : Set X, y ∈ U → IsOpen U → ∃ t ≥ T, ϕ t x ∈ U := by
  simp only [semiflowOmegaLimit, mem_trajectoryLimitSet, mapClusterPt_iff_frequently,
    Filter.frequently_atTop]
  constructor
  · intro hy T U hyU hU
    exact hy U (hU.mem_nhds hyU) T
  · intro hy U hU T
    obtain ⟨V, hVU, hV_op, hyV⟩ := _root_.mem_nhds_iff.mp hU
    obtain ⟨t, ht, htx⟩ := hy T V hyV hV_op
    exact ⟨t, ht, hVU htx⟩

lemma semiflowOmegaLimit_subset_of_invariant {ϕ : Flow NNReal X} {K : Set X} {x : X}
    (hK : IsClosed K) (hKx : x ∈ K) (hmap : ∀ t : NNReal, MapsTo (ϕ t) K K) :
    semiflowOmegaLimit ϕ x ⊆ K :=
  trajectoryLimitSet_subset hK (Eventually.of_forall fun t ↦ hmap t hKx)

lemma mapsTo_semiflowOmegaLimit (ϕ : Flow NNReal X) (x : X) (t : NNReal) :
    MapsTo (ϕ t) (semiflowOmegaLimit ϕ x) (semiflowOmegaLimit ϕ x) := by
  intro y hy
  rw [mem_semiflowOmegaLimit_iff] at hy ⊢
  intro T U hφy hU
  have hcont : Continuous (ϕ t) := ϕ.cont'.comp (continuous_const.prodMk continuous_id)
  obtain ⟨s, hs, hs_mem⟩ := hy T ((ϕ t) ⁻¹' U) hφy (hU.preimage hcont)
  refine ⟨t + s, le_add_of_nonneg_of_le zero_le hs, ?_⟩
  simpa [ϕ.map_add] using hs_mem

/-- **Semiflow omega-limit compactness and strict invariance** ([lasalle1960]).
If `ϕ : Flow NNReal X` maps a compact closed set `K` into itself (`x ∈ K`), then
`semiflowOmegaLimit ϕ x` is nonempty, compact, closed, and satisfies
`ϕ t '' semiflowOmegaLimit ϕ x = semiflowOmegaLimit ϕ x` for every `t : NNReal`. -/
@[main_result, cite lasalle1960
  "Section 1, Compactness and strict invariance of semiflow omega-limit sets"]
theorem semiflow_omegaLimit_isForwardInvariant [T2Space X] (ϕ : Flow NNReal X)
    {K : Set X} {x : X} (hK : IsCompact K) (hKx : x ∈ K)
    (hmap : ∀ t : NNReal, MapsTo (ϕ t) K K) :
    (semiflowOmegaLimit ϕ x).Nonempty ∧
    IsCompact (semiflowOmegaLimit ϕ x) ∧
    IsClosed (semiflowOmegaLimit ϕ x) ∧
    ∀ t : NNReal, ϕ t '' semiflowOmegaLimit ϕ x = semiflowOmegaLimit ϕ x := by
  have hne : (semiflowOmegaLimit ϕ x).Nonempty :=
    trajectoryLimitSet_nonempty hK (Eventually.of_forall fun t ↦ hmap t hKx)
  have hcomp : IsCompact (semiflowOmegaLimit ϕ x) :=
    isCompact_trajectoryLimitSet hK (Eventually.of_forall fun t ↦ hmap t hKx)
  refine ⟨hne, hcomp, isClosed_semiflowOmegaLimit ϕ x, fun t ↦
    Subset.antisymm (mapsTo_semiflowOmegaLimit ϕ x t).image_subset fun y hy ↦ ?_⟩
  let ℱ : Filter NNReal := atTop ⊓ 𝓟 (Ici t) ⊓ comap (fun s : NNReal ↦ ϕ s x) (𝓝 y)
  have hℱ_ne : ℱ.NeBot := by
    dsimp only [ℱ]
    rw [inf_comm, Filter.neBot_iff]
    intro hbot
    obtain ⟨V, hVy, S, hS, hVS⟩ := Filter.inf_eq_bot_iff.mp hbot
    obtain ⟨W, hWy, hWV⟩ := mem_comap.mp hVy
    obtain ⟨U, hUW, hU_op, hUy⟩ := _root_.mem_nhds_iff.mp hWy
    have hS1 : ∃ T : NNReal, t ≤ T ∧ Ici T ⊆ S := by
      have hS' : S ∈ atTop ⊓ 𝓟 (Ici t) := hS
      rw [mem_inf_principal] at hS'
      obtain ⟨T, hT⟩ := mem_atTop_sets.mp hS'
      exact ⟨max T t, le_max_right _ _, fun s hs ↦
        hT s ((le_max_left T t).trans hs) ((le_max_right T t).trans hs)⟩
    obtain ⟨T, -, hTS⟩ := hS1
    obtain ⟨s, hs, hφs⟩ := mem_semiflowOmegaLimit_iff.mp hy T U hUy hU_op
    have hfalse := Set.ext_iff.mp hVS s
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and] at hfalse
    exact hfalse (hWV (hUW hφs)) (hTS hs)
  let 𝒢 : Filter X := Filter.map (fun s : NNReal ↦ ϕ (s - t) x) ℱ
  have : ℱ.NeBot := hℱ_ne
  have : 𝒢.NeBot := hℱ_ne.map _
  have h𝒢_le : 𝒢 ≤ 𝓟 K :=
    le_principal_iff.mpr (Filter.mem_map.mpr (Eventually.of_forall fun s ↦ hmap (s - t) hKx))
  obtain ⟨z, -, hz_cl⟩ := hK.exists_clusterPt h𝒢_le
  have hz_om : z ∈ semiflowOmegaLimit ϕ x := by
    rw [mem_semiflowOmegaLimit_iff]
    intro T U hzU hU
    have hV : (fun s : NNReal ↦ ϕ (s - t) x) '' Ici (T + t) ∈ 𝒢 :=
      Filter.image_mem_map (mem_inf_of_left (mem_inf_of_left (Ici_mem_atTop (T + t))))
    obtain ⟨w, hwU, s, hs, rfl⟩ := (clusterPt_iff_nonempty.mp hz_cl) (hU.mem_nhds hzU) hV
    exact ⟨s - t, le_tsub_of_add_le_right hs, hwU⟩
  have hcont_t : Continuous (ϕ t) := ϕ.cont'.comp (continuous_const.prodMk continuous_id)
  have hφ_cl : ClusterPt (ϕ t z) (Filter.map (ϕ t) 𝒢) :=
    hz_cl.map hcont_t.continuousAt tendsto_map
  have h_map_le : Filter.map (ϕ t) 𝒢 ≤ 𝓝 y := by
    have h1 : Filter.map (fun s : NNReal ↦ ϕ t (ϕ (s - t) x)) ℱ ≤ 𝓝 y := by
      have h_eq : (fun s : NNReal ↦ ϕ t (ϕ (s - t) x)) =ᶠ[ℱ] (fun s ↦ ϕ s x) := by
        have hIt : Ici t ∈ ℱ := mem_inf_of_left (mem_inf_of_right (mem_principal_self _))
        refine Filter.Eventually.mono hIt fun s hs ↦ ?_
        dsimp only
        rw [← ϕ.map_add, add_tsub_cancel_of_le hs]
      exact (tendsto_comap.mono_left inf_le_right).congr' h_eq.symm
    simpa [𝒢, Filter.map_map, Function.comp_def] using h1
  exact ⟨z, hz_om, eq_of_nhds_neBot (hφ_cl.mono h_map_le)⟩

/-- Largest strictly invariant subset of `A ⊆ X` under the semiflow `ϕ : Flow NNReal X`:
points belonging to some subset `I ⊆ A` with `ϕ t '' I = I` for all `t : NNReal`. -/
def largestSemiflowInvariant (ϕ : Flow NNReal X) (A : Set X) : Set X :=
  {x ∈ A | ∃ I ⊆ A, x ∈ I ∧ ∀ t : NNReal, ϕ t '' I = I}

lemma largestSemiflowInvariant_subset (ϕ : Flow NNReal X) (A : Set X) :
    largestSemiflowInvariant ϕ A ⊆ A :=
  fun _ hx ↦ hx.1

lemma subset_largestSemiflowInvariant {ϕ : Flow NNReal X} {A I : Set X}
    (hIA : I ⊆ A) (hinv : ∀ t : NNReal, ϕ t '' I = I) :
    I ⊆ largestSemiflowInvariant ϕ A :=
  fun _ hx ↦ ⟨hIA hx, I, hIA, hx, hinv⟩

lemma largestSemiflowInvariant_eq (ϕ : Flow NNReal X) (A : Set X) (t : NNReal) :
    ϕ t '' largestSemiflowInvariant ϕ A = largestSemiflowInvariant ϕ A := by
  ext y
  constructor
  · rintro ⟨x, ⟨-, I, hIA, hxI, hinv⟩, rfl⟩
    have hyI : ϕ t x ∈ I := hinv t ▸ mem_image_of_mem (ϕ t) hxI
    exact ⟨hIA hyI, I, hIA, hyI, hinv⟩
  · rintro ⟨-, I, hIA, hyI, hinv⟩
    have hy_im : y ∈ ϕ t '' I := (hinv t).symm ▸ hyI
    obtain ⟨x, hxI, hxy⟩ := hy_im
    exact ⟨x, ⟨hIA hxI, I, hIA, hxI, hinv⟩, hxy⟩

/-- Lower Dini orbital dissipation predicate for a continuous Lyapunov function `V : X → ℝ`
and nonnegative dissipation functional `W : X → ℝ` along `ϕ : Flow NNReal X` on `K`:
for every `x ∈ K`, `ε > 0`, and `δ > 0`, there exists `h ∈ Ioo 0 δ` such that
`V (ϕ (Real.toNNReal h) x) - V x ≤ (-W x + ε) * h`. -/
def DiniOrbitalDissipation (ϕ : Flow NNReal X) (V W : X → ℝ) (K : Set X) : Prop :=
  ∀ x ∈ K, ∀ ε > 0, ∀ δ > 0, ∃ h ∈ Ioo 0 δ,
    V (ϕ (Real.toNNReal h) x) - V x ≤ (-W x + ε) * h

lemma diniOrbital_antitone {ϕ : Flow NNReal X} {V W : X → ℝ} {K : Set X}
    (hV : ContinuousOn V K) (hW_nn : ∀ y ∈ K, 0 ≤ W y)
    (hdiss : DiniOrbitalDissipation ϕ V W K)
    {x : X} (hxK : ∀ t : NNReal, ϕ t x ∈ K) :
    Antitone (fun t : NNReal ↦ V (ϕ t x)) := by
  intro t₁ t₂ h₁₂
  let T : ℝ := (t₂ : ℝ) - (t₁ : ℝ)
  have hT : 0 ≤ T := sub_nonneg.mpr h₁₂
  let g : ℝ → ℝ := fun s ↦ V (ϕ s.toNNReal (ϕ t₁ x))
  have hg_cont : ContinuousOn g (Icc 0 T) := by
    have h1 : Continuous (fun s : ℝ ↦ ϕ s.toNNReal (ϕ t₁ x)) :=
      ϕ.cont'.comp (continuous_real_toNNReal.prodMk continuous_const)
    exact hV.comp h1.continuousOn fun s _ ↦ by
      rw [← ϕ.map_add]
      exact hxK _
  have hg_dini : ∀ s ∈ Ico 0 T, ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, g (s + h) ≤ g s + ε * h := by
    intro s hs ε hε δ hδ
    let τ : NNReal := s.toNNReal
    let y : X := ϕ (τ + t₁) x
    have hyK : y ∈ K := hxK (τ + t₁)
    obtain ⟨h, hh, hstep⟩ := hdiss y hyK ε hε δ hδ
    refine ⟨h, hh, ?_⟩
    have h_eq1 : g s = V y := by
      dsimp only [g, y, τ]
      rw [← ϕ.map_add]
    have h_eq2 : g (s + h) = V (ϕ h.toNNReal y) := by
      dsimp only [g, y, τ]
      rw [Real.toNNReal_add hs.1 hh.1.le, add_comm s.toNNReal h.toNNReal, ϕ.map_add, ϕ.map_add]
    rw [h_eq1, h_eq2]
    have hW0 := hW_nn y hyK
    nlinarith [hh.1, hstep]
  have hle := ODE.le_of_lower_dini_nonpos hg_cont hg_dini T ⟨hT, le_rfl⟩
  have hg0 : g 0 = V (ϕ t₁ x) := by simp [g, ϕ.map_zero]
  have hgT : g T = V (ϕ t₂ x) := by
    dsimp only [g]
    have h_sum : T.toNNReal + t₁ = t₂ := by
      ext; simp [T, max_eq_left hT]
    rw [← ϕ.map_add, h_sum]
  rw [hg0, hgT] at hle
  exact hle

lemma lyapunov_const_on_semiflowOmegaLimit {ϕ : Flow NNReal X} {V : X → ℝ}
    {K : Set X} {x : X} (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K)
    (hmap : ∀ t : NNReal, MapsTo (ϕ t) K K)
    (hV : ContinuousOn V K) (hanti : Antitone (fun t : NNReal ↦ V (ϕ t x))) :
    ∃ c : ℝ, ∀ y ∈ semiflowOmegaLimit ϕ x, V y = c := by
  have horb : ∀ t : NNReal, ϕ t x ∈ K := fun t ↦ hmap t hKx
  have hbdd_K : BddBelow (V '' K) := (hK.image_of_continuousOn hV).bddBelow
  have hbdd : BddBelow (range fun t : NNReal ↦ V (ϕ t x)) :=
    hbdd_K.mono (by rintro _ ⟨t, rfl⟩; exact mem_image_of_mem V (horb t))
  let c := ⨅ t : NNReal, V (ϕ t x)
  have hlim : Tendsto (fun t : NNReal ↦ V (ϕ t x)) atTop (𝓝 c) :=
    tendsto_atTop_ciInf hanti hbdd
  refine ⟨c, fun y hy ↦ ?_⟩
  have hyK : y ∈ K := semiflowOmegaLimit_subset_of_invariant hK_cl hKx hmap hy
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  rw [Metric.tendsto_atTop] at hlim
  obtain ⟨T, hT⟩ := hlim (ε / 2) (by positivity)
  obtain ⟨U, hU_op, hyU, hUV⟩ := mem_nhdsWithin.mp
    ((hV y hyK) (Metric.ball_mem_nhds (V y) (by positivity : 0 < ε / 2)))
  obtain ⟨t, ht, htx⟩ := mem_semiflowOmegaLimit_iff.mp hy T U hyU hU_op
  have h1 : dist (V (ϕ t x)) (V y) < ε / 2 := Metric.mem_ball.mp (hUV ⟨htx, horb t⟩)
  have h2 : dist (V (ϕ t x)) c < ε / 2 := hT t ht
  exact ((dist_triangle_left (V y) c (V (ϕ t x))).trans_lt (by linarith)).le

/-- **General semiflow LaSalle invariance principle** ([lasalle1960]).
Let `ϕ : Flow NNReal X` preserve a compact closed subset `K` of a Hausdorff space `X` (`x ∈ K`),
and let `V : X → ℝ` be continuous on `K` satisfying Dini orbital dissipation `W ≥ 0` on `K`
(`DiniOrbitalDissipation ϕ V W K`). Then:
1. `V` is constant on `semiflowOmegaLimit ϕ x`.
2. Every `y ∈ semiflowOmegaLimit ϕ x` satisfies `W y = 0`.
3. `semiflowOmegaLimit ϕ x ⊆ largestSemiflowInvariant ϕ {y ∈ K | W y = 0}`. -/
@[main_result, cite lasalle1960
  "Section 1, Theorem 1, General semiflow LaSalle invariance principle"]
theorem semiflow_omegaLimit_subset_largestInvariant [T2Space X] {ϕ : Flow NNReal X}
    {V W : X → ℝ} {K : Set X} {x : X} (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K)
    (hmap : ∀ t : NNReal, MapsTo (ϕ t) K K)
    (hV : ContinuousOn V K) (hW_nn : ∀ y ∈ K, 0 ≤ W y)
    (hdiss : DiniOrbitalDissipation ϕ V W K) :
    (∃ c : ℝ, ∀ y ∈ semiflowOmegaLimit ϕ x, V y = c) ∧
    (∀ y ∈ semiflowOmegaLimit ϕ x, W y = 0) ∧
    semiflowOmegaLimit ϕ x ⊆ largestSemiflowInvariant ϕ {y ∈ K | W y = 0} := by
  have horb : ∀ t : NNReal, ϕ t x ∈ K := fun t ↦ hmap t hKx
  have hanti := diniOrbital_antitone hV hW_nn hdiss horb
  obtain ⟨c, hc⟩ := lyapunov_const_on_semiflowOmegaLimit hK hK_cl hKx hmap hV hanti
  have h_inv := semiflow_omegaLimit_isForwardInvariant ϕ hK hKx hmap
  have hW0 : ∀ y ∈ semiflowOmegaLimit ϕ x, W y = 0 := by
    intro y hy
    have hyK : y ∈ K := semiflowOmegaLimit_subset_of_invariant hK_cl hKx hmap hy
    have hW_le : W y ≤ 0 := by
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨h, hh, hstep⟩ := hdiss y hyK ε hε 1 zero_lt_one
      have hyh_om : ϕ h.toNNReal y ∈ semiflowOmegaLimit ϕ x :=
        mapsTo_semiflowOmegaLimit ϕ x h.toNNReal hy
      rw [hc _ hyh_om, hc _ hy, sub_self] at hstep
      have hdiv : 0 ≤ -W y + ε := by nlinarith [hh.1, hstep]
      linarith
    exact le_antisymm hW_le (hW_nn y hyK)
  have hsub : semiflowOmegaLimit ϕ x ⊆ {y ∈ K | W y = 0} := fun y hy ↦
    ⟨semiflowOmegaLimit_subset_of_invariant hK_cl hKx hmap hy, hW0 y hy⟩
  exact ⟨⟨c, hc⟩, hW0, subset_largestSemiflowInvariant hsub h_inv.2.2.2⟩

/-- Neighborhood trapping corollary of `semiflow_omegaLimit_subset_largestInvariant`:
every open neighborhood of `largestSemiflowInvariant ϕ {y ∈ K | W y = 0}` contains `ϕ t x`
for all sufficiently large `t : NNReal`. -/
lemma semiflow_eventually_mem_largestInvariant [T2Space X] {ϕ : Flow NNReal X}
    {V W : X → ℝ} {K U : Set X} {x : X} (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K)
    (hmap : ∀ t : NNReal, MapsTo (ϕ t) K K)
    (hV : ContinuousOn V K) (hW_nn : ∀ y ∈ K, 0 ≤ W y)
    (hdiss : DiniOrbitalDissipation ϕ V W K)
    (hU_op : IsOpen U) (hU_sub : largestSemiflowInvariant ϕ {y ∈ K | W y = 0} ⊆ U) :
    ∀ᶠ t : NNReal in atTop, ϕ t x ∈ U := by
  have h_sub := (semiflow_omegaLimit_subset_largestInvariant hK hK_cl hKx hmap hV hW_nn hdiss).2.2
  exact eventually_mem_of_trajectoryLimitSet_subset hK (Eventually.of_forall fun t ↦ hmap t hKx)
    hU_op (h_sub.trans hU_sub)

end Semiflow

section MetricAndODE

/-- Metric attraction to the largest invariant zero-dissipation set (`[lasalle1960]`):
`Metric.infDist (ϕ t x) (largestSemiflowInvariant ϕ {y ∈ K | W y = 0}) → 0` as `t → ∞`. -/
theorem semiflow_infDist_tendsto_zero {X : Type*} [MetricSpace X] {ϕ : Flow NNReal X}
    {V W : X → ℝ} {K : Set X} {x : X} (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K)
    (hmap : ∀ t : NNReal, MapsTo (ϕ t) K K)
    (hV : ContinuousOn V K) (hW_nn : ∀ y ∈ K, 0 ≤ W y)
    (hdiss : DiniOrbitalDissipation ϕ V W K) :
    Tendsto (fun t : NNReal ↦
      Metric.infDist (ϕ t x) (largestSemiflowInvariant ϕ {y ∈ K | W y = 0})) atTop (𝓝 0) := by
  have h_inv := semiflow_omegaLimit_isForwardInvariant ϕ hK hKx hmap
  have h_sub := (semiflow_omegaLimit_subset_largestInvariant hK hK_cl hKx hmap hV hW_nn hdiss).2.2
  have h_lim := trajectoryLimitSet_inf_dist_tendsto (l := (atTop : Filter NNReal))
    (x := fun t : NNReal ↦ ϕ t x) hK (Eventually.of_forall fun t ↦ hmap t hKx)
  refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg) (fun t ↦ ?_) h_lim
  exact Metric.infDist_le_infDist_of_subset h_sub h_inv.1

/-- Differentiable Lyapunov functions with directional dissipation `V' x (f x) ≤ -W x`
along a globally Lipschitz ODE `x' = f x` satisfy `DiniOrbitalDissipation` along
`ODE.globalLipschitzSemiflow hf`. -/
lemma diniOrbitalDissipation_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : NNReal} (hf : LipschitzWith L f)
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {W : E → ℝ} {K : Set E}
    (hV : ∀ x ∈ K, HasFDerivAt V (V' x) x) (hdec : ∀ x ∈ K, V' x (f x) ≤ -W x) :
    DiniOrbitalDissipation (ODE.globalLipschitzSemiflow hf) V W K := by
  intro x hx ε hε δ hδ
  have hder_traj : HasDerivAt (fun t : ℝ ↦ ODE.globalLipschitzFlow hf t x) (f x) 0 := by
    have h0 := ODE.globalLipschitzFlow_isIntegralCurve hf x 0
    simpa [(ODE.globalLipschitzFlow hf).map_zero' x] using h0
  have hder_V : HasDerivAt (fun t : ℝ ↦ V (ODE.globalLipschitzFlow hf t x)) (V' x (f x)) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (((ODE.globalLipschitzFlow hf).map_zero' x).symm ▸ hV x hx)
      hder_traj
  have hlim : Tendsto (slope (fun t : ℝ ↦ V (ODE.globalLipschitzFlow hf t x)) 0)
      (𝓝[≠] (0 : ℝ)) (𝓝 (V' x (f x))) :=
    hasDerivAt_iff_tendsto_slope.mp hder_V
  obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhdsWithin_iff.mp
    (hlim (Metric.ball_mem_nhds (V' x (f x)) hε))
  let h := min (δ / 2) (η / 2)
  have hh0 : 0 < h := lt_min (by positivity) (by positivity)
  refine ⟨h, ⟨hh0, (min_le_left _ _).trans_lt (by linarith)⟩, ?_⟩
  have hh_in : h ∈ Metric.ball (0 : ℝ) η ∩ ({(0 : ℝ)}ᶜ : Set ℝ) :=
    ⟨Metric.mem_ball.mpr (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
      exact (min_le_right _ _).trans_lt (by linarith)), hh0.ne'⟩
  have h_quot : (V (ODE.globalLipschitzFlow hf h x) - V x) / h < V' x (f x) + ε := by
    have hball := Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hη_ball hh_in)
    rw [slope_def_field, sub_zero, (ODE.globalLipschitzFlow hf).map_zero' x] at hball
    linarith [(abs_lt.mp hball).2]
  have h_flow : (ODE.globalLipschitzSemiflow hf) h.toNNReal x =
      ODE.globalLipschitzFlow hf h x := by
    change (ODE.globalLipschitzFlow hf) (h.toNNReal : ℝ) x = ODE.globalLipschitzFlow hf h x
    rw [Real.coe_toNNReal h hh0.le]
  rw [h_flow]
  have h1 := (div_lt_iff₀ hh0).mp h_quot
  have h2 := hdec x hx
  nlinarith

/-- End-to-end LaSalle attraction specialization to globally Lipschitz ODEs on real Banach
spaces via `ODE.globalLipschitzSemiflow` and `semiflow_infDist_tendsto_zero`. -/
theorem globalLipschitzSemiflow_lasalle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : NNReal} (hf : LipschitzWith L f)
    {V : E → ℝ} {V' : E → E →L[ℝ] ℝ} {W : E → ℝ} {K : Set E} {x : E}
    (hK : IsCompact K) (hK_cl : IsClosed K) (hKx : x ∈ K)
    (hinv : ∀ t : NNReal, MapsTo (ODE.globalLipschitzSemiflow hf t) K K)
    (hV_cont : ContinuousOn V K) (hV : ∀ y ∈ K, HasFDerivAt V (V' y) y)
    (hW_nn : ∀ y ∈ K, 0 ≤ W y) (hdec : ∀ y ∈ K, V' y (f y) ≤ -W y) :
    Tendsto (fun t : NNReal ↦ Metric.infDist (ODE.globalLipschitzFlow hf t x)
      (largestSemiflowInvariant (ODE.globalLipschitzSemiflow hf) {y ∈ K | W y = 0}))
      atTop (𝓝 0) :=
  semiflow_infDist_tendsto_zero hK hK_cl hKx hinv hV_cont hW_nn
    (diniOrbitalDissipation_of_hasFDerivAt hf hV hdec)

end MetricAndODE

end OptimizationDynamics

