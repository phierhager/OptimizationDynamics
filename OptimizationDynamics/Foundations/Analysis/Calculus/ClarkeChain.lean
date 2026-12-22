/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected scalar-outer chain proofs from ScalarChainRule.lean and the linear-inner bound
from ClarkeIntegral/Contact.lean in Google DeepMind formal-papers, commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026m], [paperlib2026n]).
Changes: shared Clarke objects and pinned v4.34.1, no Lipschitz requirement for the
extended linear-inner bound, local general strict-inner construction by weak-star
compact image separation, and exact equivalence transport. No new dual/gradient objects.
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
public import Mathlib.Analysis.Calculus.Deriv.Basic
import OptimizationDynamics.Foundations.Analysis.LocallyConvex.WeakDualSeparation
import OptimizationDynamics.Meta.Provenance

/-!
# Clarke chain calculus on real normed and seminormed spaces

Exact scalar-outer and continuous-linear-equivalence rules use the shared extended-real
derivative. Strict vector-valued inner differentiation gives an actual generalized-gradient
pullback inclusion through weak-star compactness and evaluation separation, with no finite
dimensionality, completeness or reflexivity. General chains are inclusions.
-/

@[expose] public section

open Filter Set
open scoped Topology Pointwise NNReal

namespace OptimizationDynamics.VariationalAnalysis

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma limsup_ereal_eq_of_sub_tendsto_zero {α : Type*} {l : Filter α}
    {u w : α → ℝ} (h0 : Tendsto (fun p ↦ u p - w p) l (𝓝 0)) :
    Filter.limsup (fun p ↦ (u p : EReal)) l = Filter.limsup (fun p ↦ (w p : EReal)) l := by
  have hle : ∀ (a b : α → ℝ), Tendsto (fun p ↦ a p - b p) l (𝓝 0) →
      Filter.limsup (fun p ↦ (a p : EReal)) l ≤ Filter.limsup (fun p ↦ (b p : EReal)) l := by
    intro a b hab
    have hdecomp : (fun p ↦ (a p : EReal)) =
        (fun p ↦ (b p : EReal)) + (fun p ↦ ((a p - b p : ℝ) : EReal)) := by
      ext p
      change (a p : EReal) = (b p : EReal) + ((a p - b p : ℝ) : EReal)
      rw [← EReal.coe_add, add_sub_cancel]
    rw [hdecomp]
    rcases eq_or_ne l ⊥ with rfl | hne
    · simp
    · have : l.NeBot := ⟨hne⟩
      have hlim0 : Filter.limsup (fun p ↦ ((a p - b p : ℝ) : EReal)) l = 0 :=
        ((continuous_coe_real_ereal.tendsto 0).comp hab).limsup_eq
      refine (EReal.limsup_add_le (.inr (by rw [hlim0]; exact EReal.zero_ne_top))
        (.inr (by rw [hlim0]; exact EReal.zero_ne_bot))).trans ?_
      rw [hlim0, add_zero]
  exact le_antisymm (hle u w h0) (hle w u (by simpa only [neg_sub, neg_zero] using h0.neg))

section Seminormed

variable {E F : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
/-- Composition with a map Lipschitz on a neighborhood preserves the shared pointwise
local Lipschitz predicate. The inner map may have vector values. -/
theorem IsLocallyLipschitzAt.comp_of_lipschitzOnWith {f : F → ℝ} {g : E → F} {x : E}
    (hf : IsLocallyLipschitzAt f (g x)) {K : ℝ≥0} {U : Set E}
    (hU : U ∈ 𝓝 x) (hg : LipschitzOnWith K g U) : IsLocallyLipschitzAt (f ∘ g) x := by
  obtain ⟨Kf, hKf, V, hV, hfb⟩ := hf
  have hc : ContinuousAt g x := hg.continuousOn.continuousAt hU
  refine ⟨Kf * K, mul_nonneg hKf K.coe_nonneg, U ∩ g ⁻¹' V,
    inter_mem hU (hc.preimage_mem_nhds hV), ?_⟩
  intro y hy z hz
  have hgb := hg.dist_le_mul y hy.1 z hz.1
  rw [dist_eq_norm, dist_eq_norm] at hgb
  calc
    |(f ∘ g) y - (f ∘ g) z| ≤ Kf * ‖g y - g z‖ := hfb _ hy.2 _ hz.2
    _ ≤ Kf * (K * ‖y - z‖) := mul_le_mul_of_nonneg_left hgb hKf
    _ = (Kf * K) * ‖y - z‖ := by ring

/-- The extended-real linear-inner chain bound generalizes [paperlib2026n] by requiring
no local Lipschitz hypotheses, including when directional derivatives are infinite. -/
@[main_result, cite paperlib2026n (relation := generalizes)]
theorem clarkeDirDeriv_comp_continuousLinearMap_le (f : F → ℝ) (L : E →L[ℝ] F) (x v : E) :
    clarkeDirDeriv (f ∘ L) x v ≤ clarkeDirDeriv f (L x) (L v) := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  have hmap : Tendsto (fun p : E × ℝ ↦ (L p.1, p.2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (L x) ×ˢ 𝓝[>] (0 : ℝ)) :=
    (L.continuous.tendsto x).prodMap tendsto_id
  simpa only [Function.comp_apply, map_add, map_smul] using
    limsup_comp_le_of_tendsto hmap
      (fun p : F × ℝ ↦ (((f (p.1 + p.2 • L v) - f p.1) / p.2 : ℝ) : EReal))

/-- Continuous linear equivalences transport the extended Clarke derivative exactly,
for every real function, without local Lipschitz or finiteness assumptions. -/
@[main_result, folklore]
theorem clarkeDirDeriv_comp_continuousLinearEquiv (f : F → ℝ) (e : E ≃L[ℝ] F) (x v : E) :
    clarkeDirDeriv (f ∘ e) x v = clarkeDirDeriv f (e x) (e v) := by
  refine le_antisymm (clarkeDirDeriv_comp_continuousLinearMap_le f e.toContinuousLinearMap x v) ?_
  simpa only [Function.comp_def, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply,
    ContinuousLinearEquiv.symm_apply_apply] using
    clarkeDirDeriv_comp_continuousLinearMap_le (f ∘ e) e.symm.toContinuousLinearMap (e x) (e v)

/-- Exact actual-gradient pullback along a continuous linear equivalence for arbitrary
real functions. This uses the shared extended-real Clarke gradient. -/
@[main_result, folklore]
theorem clarkeSubdiff_comp_continuousLinearEquiv (f : F → ℝ) (e : E ≃L[ℝ] F) (x : E) :
    clarkeSubdiff (f ∘ e) x =
      (fun η : StrongDual ℝ F ↦ η.comp e.toContinuousLinearMap) '' clarkeSubdiff f (e x) := by
  ext ξ
  constructor
  · intro hξ
    refine ⟨ξ.comp e.symm.toContinuousLinearMap, ?_, ?_⟩
    · intro w
      have h := hξ (e.symm w)
      simpa only [clarkeDirDeriv_comp_continuousLinearEquiv,
        ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearEquiv.coe_coe] using h
    · apply ContinuousLinearMap.ext
      intro v
      simp
  · rintro ⟨η, hη, rfl⟩ v
    rw [clarkeDirDeriv_comp_continuousLinearEquiv]
    exact hη (e v)

end Seminormed

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A strict vector-valued inner derivative and pointwise local Lipschitz outer function
supply local Lipschitz continuity of their composition. -/
theorem IsLocallyLipschitzAt.comp_hasStrictFDerivAt {f : F → ℝ} {g : E → F}
    {L : E →L[ℝ] F} {x : E} (hf : IsLocallyLipschitzAt f (g x))
    (hg : HasStrictFDerivAt g L x) : IsLocallyLipschitzAt (f ∘ g) x := by
  obtain ⟨K, U, hU, hLip⟩ := hg.exists_lipschitzOnWith
  exact hf.comp_of_lipschitzOnWith hU hLip

/-- Strict inner differentiation gives the Clarke directional chain inclusion on arbitrary
real normed spaces. Only local Lipschitz continuity of the outer real function is needed. -/
@[main_result, folklore]
theorem clarkeDirDeriv_comp_le_of_hasStrictFDerivAt {f : F → ℝ} {g : E → F}
    {L : E →L[ℝ] F} {x : E} (hf : IsLocallyLipschitzAt f (g x))
    (hg : HasStrictFDerivAt g L x) (v : E) :
    clarkeDirDeriv (f ∘ g) x v ≤ clarkeDirDeriv f (g x) (L v) := by
  obtain ⟨K, hK, U, hU, hLip⟩ := hf
  have ht : Tendsto (fun p : E × ℝ ↦ p.2) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  have hline : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x) := by
    simpa using (tendsto_fst.add (ht.smul tendsto_const_nhds))
  have hpair : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := hline.prodMk_nhds tendsto_fst
  have hgline := hg.continuousAt.tendsto.comp hline
  have hgbase : Tendsto (fun p : E × ℝ ↦ g p.1)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (g x)) := hg.continuousAt.tendsto.comp tendsto_fst
  have hga : Tendsto (fun p : E × ℝ ↦ g p.1 + p.2 • L v)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (g x)) := by
    simpa using hgbase.add (ht.smul tendsto_const_nhds)
  have herr : Tendsto (fun p : E × ℝ ↦
      (f (g (p.1 + p.2 • v)) - f (g p.1)) / p.2 -
        (f (g p.1 + p.2 • L v) - f (g p.1)) / p.2)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := Metric.tendsto_nhds.mpr fun δ hδ ↦ by
    let ε : ℝ := δ / ((K + 1) * (‖v‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    filter_upwards [hpair.eventually (hg.isLittleO.bound hε), hgline.eventually hU,
      hga.eventually hU, prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
      with p hbd hgl hga' hp
    have ht0 : 0 < p.2 := hp.2
    change ‖g (p.1 + p.2 • v) - g p.1 - L (p.1 + p.2 • v - p.1)‖ ≤
      ε * ‖p.1 + p.2 • v - p.1‖ at hbd
    rw [add_sub_cancel_left, L.map_smul, norm_smul, Real.norm_of_nonneg ht0.le] at hbd
    have hLip' := hLip (g (p.1 + p.2 • v)) hgl (g p.1 + p.2 • L v) hga'
    have hnorm : g (p.1 + p.2 • v) - (g p.1 + p.2 • L v) =
        g (p.1 + p.2 • v) - g p.1 - p.2 • L v := by abel
    rw [hnorm] at hLip'
    rw [Real.dist_eq, sub_zero, show
      (f (g (p.1 + p.2 • v)) - f (g p.1)) / p.2 -
        (f (g p.1 + p.2 • L v) - f (g p.1)) / p.2 =
          (f (g (p.1 + p.2 • v)) - f (g p.1 + p.2 • L v)) / p.2 by ring,
      abs_div, abs_of_pos ht0]
    calc
      |f (g (p.1 + p.2 • v)) - f (g p.1 + p.2 • L v)| / p.2
          ≤ (K * ‖g (p.1 + p.2 • v) - g p.1 - p.2 • L v‖) / p.2 :=
        div_le_div_of_nonneg_right hLip' ht0.le
      _ ≤ (K * (ε * (p.2 * ‖v‖))) / p.2 := by gcongr
      _ = ε * (K * ‖v‖) := by field_simp
      _ < ε * ((K + 1) * (‖v‖ + 1)) :=
        mul_lt_mul_of_pos_left (by nlinarith [norm_nonneg v]) hε
      _ = δ := div_mul_cancel₀ _ (by positivity)
  calc
    clarkeDirDeriv (f ∘ g) x v = Filter.limsup
        (fun p : E × ℝ ↦ (((f (g p.1 + p.2 • L v) - f (g p.1)) / p.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := limsup_ereal_eq_of_sub_tendsto_zero herr
    _ ≤ clarkeDirDeriv f (g x) (L v) := by
      rw [clarkeDirDeriv_def]
      exact limsup_comp_le_of_tendsto (hg.continuousAt.tendsto.prodMap tendsto_id)
        (fun p : F × ℝ ↦ (((f (p.1 + p.2 • L v) - f p.1) / p.2 : ℝ) : EReal))

/-- Actual outer-gradient representation of every Clarke gradient of a composition with a
strictly differentiable inner map. Weak-star compactness supplies the outer dual witness;
finite dimension, reflexivity and completeness are unnecessary. -/
@[main_result, folklore]
theorem clarkeSubdiff_comp_subset_of_hasStrictFDerivAt {f : F → ℝ} {g : E → F}
    {L : E →L[ℝ] F} {x : E} (hf : IsLocallyLipschitzAt f (g x))
    (hg : HasStrictFDerivAt g L x) :
    clarkeSubdiff (f ∘ g) x ⊆
      (fun η : StrongDual ℝ F ↦ η.comp L) '' clarkeSubdiff f (g x) := by
  obtain ⟨K, hK⟩ := hf
  let A : StrongDual ℝ F →ₗ[ℝ] StrongDual ℝ E :=
    ((ContinuousLinearMap.compL ℝ E F ℝ).flip L).toLinearMap
  let W : WeakDual ℝ F →ₗ[ℝ] WeakDual ℝ E :=
    StrongDual.toWeakDual.toLinearMap.comp (A.comp WeakDual.toStrongDual.toLinearMap)
  have hW : Continuous W := WeakDual.continuous_of_continuous_eval fun v ↦ by
    change Continuous (fun η : WeakDual ℝ F ↦ η (L v))
    exact WeakDual.eval_continuous (L v)
  let S : Set (WeakDual ℝ E) :=
    W '' (WeakDual.toStrongDual ⁻¹' clarkeSubdiff f (g x) : Set (WeakDual ℝ F))
  have hSc : IsCompact S := hK.isCompact_weakDual_clarkeSubdiff.image hW
  have hSconv : Convex ℝ S :=
    ((convex_clarkeSubdiff f (g x)).linear_preimage
      WeakDual.toStrongDual.toLinearMap).linear_image W
  intro ξ hξ
  have hmem : StrongDual.toWeakDual ξ ∈ S := by
    by_contra hnot
    obtain ⟨v, a, hsep, haξ⟩ :=
      WeakDual.exists_eval_strict_sep_of_not_mem hSconv hSc.isClosed hnot
    change a < ξ v at haξ
    obtain ⟨η, hη, hηv⟩ := hK.exists_mem_clarkeSubdiff_apply_eq (L v)
    have hηa : η (L v) < a :=
      hsep (W (StrongDual.toWeakDual η)) ⟨StrongDual.toWeakDual η, hη, rfl⟩
    have hξb := (hξ v).trans (clarkeDirDeriv_comp_le_of_hasStrictFDerivAt ⟨K, hK⟩ hg v)
    rw [← hηv, EReal.coe_le_coe_iff] at hξb
    linarith
  obtain ⟨η, hη, hWη⟩ := hmem
  refine ⟨WeakDual.toStrongDual η, hη, ?_⟩
  exact StrongDual.toWeakDual.injective hWη

end Normed

section ScalarOuter

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Clarke directional derivative chain rule for strictly differentiable scalar outer maps.** If
`φ : E → ℝ` is locally Lipschitz at `x` on a real seminormed space `E` and `F : ℝ → ℝ` has strict
derivative `f'` at `φ x`, then `clarkeDirDeriv (F ∘ φ) x v = clarkeDirDeriv (f' • φ) x v` for every
`v : E`.
This differs from [paperlib2026m] through the shared local Lipschitz predicate and
extended-real Clarke derivative on the pinned Lean/mathlib toolchain.
-/
@[main_result, cite paperlib2026m (relation := adapted)]
theorem clarkeDirDeriv_comp_of_hasStrictDerivAt {F : ℝ → ℝ} {f' : ℝ} {φ : E → ℝ} {x : E}
    (hφ : IsLocallyLipschitzAt φ x) (hF : HasStrictDerivAt F f' (φ x)) (v : E) :
    clarkeDirDeriv (F ∘ φ) x v = clarkeDirDeriv (f' • φ) x v := by
  have hφ_cont : ContinuousAt φ x := hφ.continuousAt
  obtain ⟨K, hK_nn, U, hU, hK_lip⟩ := hφ
  have hdiff_tendsto : Tendsto
      (fun p : E × ℝ ↦
        (F (φ (p.1 + p.2 • v)) - F (φ p.1)) / p.2 -
          f' * ((φ (p.1 + p.2 • v) - φ p.1) / p.2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let δ : ℝ := ε / (K * ‖v‖ + 1)
    have hδ_pos : 0 < δ := div_pos hε (by positivity)
    have hstrict := (hasDerivAtFilter_iff_isLittleO.1 hF).bound hδ_pos
    obtain ⟨η, hη_pos, hη⟩ := Metric.mem_nhds_iff.1 hstrict
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hU
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hφ_cont η hη_pos
    let r : ℝ := min r₁ r₂
    have hr : 0 < r := lt_min hr₁ hr₂
    filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr))
      (Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < 2 * (‖v‖ + 1))))] with p ⟨hy, ht₀, ht₁⟩
    have hy_r : p.1 ∈ Metric.ball x r := Metric.ball_subset_ball (half_le_self hr.le) hy
    have hyt_r : p.1 + p.2 • v ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, show p.1 + p.2 • v - x = p.2 • v + (p.1 - x) by abel]
      have hy' : ‖p.1 - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
      have htv : ‖p.2 • v‖ < r / 2 := by
        rw [norm_smul, Real.norm_of_nonneg ht₀.le]
        calc p.2 * ‖v‖ ≤ p.2 * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
          _ < (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht₁ (by positivity)
          _ = r / 2 := by field_simp
      exact (norm_add_le _ _).trans_lt ((add_lt_add htv hy').trans_eq (add_halves r))
    have hlip_bd : |φ (p.1 + p.2 • v) - φ p.1| ≤ K * (p.2 * ‖v‖) := by
      have h := hK_lip (p.1 + p.2 • v)
        (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hyt_r))
        p.1 (hball₁ (Metric.ball_subset_ball (min_le_left _ _) hy_r))
      rwa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le] at h
    have hφ1_lt : dist (φ p.1) (φ x) < η :=
      hball₂ (Metric.ball_subset_ball (min_le_right _ _) hy_r)
    have hφ2_lt : dist (φ (p.1 + p.2 • v)) (φ x) < η :=
      hball₂ (Metric.ball_subset_ball (min_le_right _ _) hyt_r)
    have hprod_mem : (φ (p.1 + p.2 • v), φ p.1) ∈ Metric.ball (φ x, φ x) η := by
      rw [Metric.mem_ball, Prod.dist_eq]
      exact max_lt hφ2_lt hφ1_lt
    have hF_bd : |F (φ (p.1 + p.2 • v)) - F (φ p.1) -
        f' * (φ (p.1 + p.2 • v) - φ p.1)| ≤ δ * |φ (p.1 + p.2 • v) - φ p.1| := by
      have h := hη hprod_mem
      simpa [Real.norm_eq_abs, smul_eq_mul, mul_comm] using h
    rw [Real.dist_eq, sub_zero,
      show (F (φ (p.1 + p.2 • v)) - F (φ p.1)) / p.2 -
          f' * ((φ (p.1 + p.2 • v) - φ p.1) / p.2) =
        (F (φ (p.1 + p.2 • v)) - F (φ p.1) - f' * (φ (p.1 + p.2 • v) - φ p.1)) / p.2 by ring,
      abs_div, abs_of_pos ht₀]
    have hq_le : |φ (p.1 + p.2 • v) - φ p.1| / p.2 ≤ K * ‖v‖ := by
      rw [div_le_iff₀ ht₀]
      linarith
    calc |F (φ (p.1 + p.2 • v)) - F (φ p.1) - f' * (φ (p.1 + p.2 • v) - φ p.1)| / p.2
        ≤ (δ * |φ (p.1 + p.2 • v) - φ p.1|) / p.2 := div_le_div_of_nonneg_right hF_bd ht₀.le
      _ = δ * (|φ (p.1 + p.2 • v) - φ p.1| / p.2) := mul_div_assoc δ _ _
      _ ≤ δ * (K * ‖v‖) := mul_le_mul_of_nonneg_left hq_le hδ_pos.le
      _ < δ * (K * ‖v‖ + 1) := mul_lt_mul_of_pos_left (lt_add_one _) hδ_pos
      _ = ε := div_mul_cancel₀ ε (by positivity)
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
  refine limsup_ereal_eq_of_sub_tendsto_zero (hdiff_tendsto.congr fun p ↦ ?_)
  simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- **Clarke generalized gradient chain rule for strictly differentiable scalar outer maps.** If
`φ : E → ℝ` is locally Lipschitz at `x` on a real seminormed space `E` and `F : ℝ → ℝ` has strict
derivative `f'` at `φ x`, then `clarkeSubdiff (F ∘ φ) x = f' • clarkeSubdiff φ x`.
This differs from [paperlib2026m] through the shared local Lipschitz predicate and
extended-real Clarke derivative on the pinned Lean/mathlib toolchain.
-/
@[main_result, cite paperlib2026m (relation := adapted)]
theorem clarkeSubdiff_comp_of_hasStrictDerivAt {F : ℝ → ℝ} {f' : ℝ} {φ : E → ℝ} {x : E}
    (hφ : IsLocallyLipschitzAt φ x) (hF : HasStrictDerivAt F f' (φ x)) :
    clarkeSubdiff (F ∘ φ) x = f' • clarkeSubdiff φ x := by
  have heq : clarkeSubdiff (F ∘ φ) x = clarkeSubdiff (f' • φ) x := by
    ext ξ
    simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_comp_of_hasStrictDerivAt hφ hF]
  rw [heq, clarkeSubdiff_smul hφ f']

end ScalarOuter

end OptimizationDynamics.VariationalAnalysis
