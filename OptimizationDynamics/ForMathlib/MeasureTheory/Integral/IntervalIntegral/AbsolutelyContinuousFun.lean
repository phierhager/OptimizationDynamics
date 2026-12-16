/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

/-! # Banach-valued primitives and composition of absolutely continuous curves

These extensions use mathlib's standard absolute-continuity predicate. The Banach-valued
primitive is controlled by the real primitive of the norm. Composition uses the existing
compact-set Lipschitz theorem, so no convexity of the curve's image is needed.
-/

@[expose] public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace AbsolutelyContinuousOnInterval

/-- Pairing two absolutely continuous metric-space curves preserves absolute continuity. -/
theorem prodMk {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ (f t, g t)) a b := by
  apply squeeze_zero (fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_
    (by simpa using Tendsto.add hf hg)
  intro I
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun _ _ ↦ max_le_add_of_nonneg
    (dist_nonneg : 0 ≤ dist _ _) dist_nonneg

/-- Absolute continuity transfers to a function whose increments are bounded by those of
an absolutely continuous function. -/
theorem of_dist_le {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : ℝ → X} {g : ℝ → Y} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hfg : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (f x) (f y) ≤ dist (g x) (g y)) :
    AbsolutelyContinuousOnInterval f a b := by
  refine squeeze_zero' (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ dist_nonneg) ?_ hg
  rw [eventually_inf_principal]
  filter_upwards with I hI
  exact Finset.sum_le_sum fun i hi ↦
    hfg _ (hI.1 i hi).1 _ (hI.1 i hi).2

/-- A map that is `C¹` at every point of an absolutely continuous curve's image preserves
absolute continuity. The image need not be convex. -/
theorem comp_of_contDiffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {g : ℝ → E} {φ : E → F} {a b : ℝ}
    (hg : AbsolutelyContinuousOnInterval g a b)
    (hφ : ∀ z ∈ g '' uIcc a b, ContDiffAt ℝ 1 φ z) :
    AbsolutelyContinuousOnInterval (φ ∘ g) a b := by
  have hloc : LocallyLipschitzOn (g '' uIcc a b) φ := by
    intro z hz
    obtain ⟨K, s, hs, hLip⟩ := (hφ z hz).exists_lipschitzOnWith
    exact ⟨K, s, mem_nhdsWithin_of_mem_nhds hs, hLip⟩
  obtain ⟨K, hLip⟩ :=
    hloc.exists_lipschitzOnWith_of_compact (isCompact_uIcc.image_of_continuousOn hg.continuousOn)
  exact hLip.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hg

end AbsolutelyContinuousOnInterval

/-- **Absolute continuity of a Banach-valued primitive.** Integrating a Bochner integrable
function from any base point in the interval gives an absolutely continuous curve. -/
@[main_result, folklore]
theorem IntervalIntegrable.absolutelyContinuousOnInterval_intervalIntegral_banach
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {a b c : ℝ} (h : IntervalIntegrable f volume a b) (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x ↦ ∫ v in c..x, f v) a b := by
  apply (h.norm.absolutelyContinuousOnInterval_intervalIntegral hc).of_dist_le
  intro x hx y hy
  have hcx := h.mono_set (uIcc_subset_uIcc hc hx)
  have hcy := h.mono_set (uIcc_subset_uIcc hc hy)
  rw [dist_eq_norm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hcx hcy,
    intervalIntegral.integral_interval_sub_left hcx.norm hcy.norm]
  exact intervalIntegral.norm_integral_le_abs_integral_norm
