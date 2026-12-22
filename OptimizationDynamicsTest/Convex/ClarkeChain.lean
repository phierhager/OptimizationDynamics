/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeChain
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeCalculus
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGraph
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Actual chain witnesses, strict inclusion, and the Lipschitz hypothesis

An infinite-dimensional inner map produces an actual outer dual witness. Cancelling two
absolute values along a diagonal proves that the chain inclusion can be strict. A square
map composed with a square root proves the necessity of outer local Lipschitz continuity.
Nonlinear scalar outer maps check negative and zero multipliers at a cusp.
-/

noncomputable section

open Filter Set Topology
open scoped Pointwise ENNReal
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamicsTest.ClarkeChain

private abbrev E := lp (fun _ : ℕ ↦ ℝ) 1
private def coordinate : StrongDual ℝ E := lp.evalCLM ℝ (fun _ : ℕ ↦ ℝ) 1 0

-- The outer witness is constructed through the chain theorem, on an infinite-dimensional source.
example : ∃ η ∈ clarkeSubdiff (fun r : ℝ ↦ ‖r‖) 0,
    η 1 = 1 ∧ η.comp coordinate = coordinate := by
  have hmem : coordinate ∈ clarkeSubdiff ((fun r : ℝ ↦ ‖r‖) ∘ coordinate) 0 := by
    apply mem_clarkeSubdiff_of_subgradient
    intro y
    simpa using Real.le_norm_self (coordinate y)
  have hf : IsLocallyLipschitzAt (fun r : ℝ ↦ ‖r‖) (coordinate 0) := by
    simpa only [map_zero] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
  obtain ⟨η, hη, heq⟩ := clarkeSubdiff_comp_subset_of_hasStrictFDerivAt
    (g := coordinate) (x := (0 : E)) hf coordinate.hasStrictFDerivAt hmem
  have hone : coordinate (lp.single 1 0 (1 : ℝ)) = 1 := by
    change lp.single (E := fun _ : ℕ ↦ ℝ) 1 0 (1 : ℝ) 0 = 1
    simp
  have hval := DFunLike.congr_fun heq (lp.single 1 0 (1 : ℝ))
  change η (coordinate (lp.single 1 0 (1 : ℝ))) = coordinate (lp.single 1 0 (1 : ℝ)) at hval
  rw [hone] at hval
  exact ⟨η, hη, hval, heq⟩

private def diagonal : ℝ →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.id ℝ ℝ).prod (ContinuousLinearMap.id ℝ ℝ)
private def outer (p : ℝ × ℝ) : ℝ := |p.1| - |p.2|
private def outerGradient : StrongDual ℝ (ℝ × ℝ) :=
  ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ

private lemma outer_lip : IsLocallyLipschitzAt outer 0 := by
  have habs : IsLocallyLipschitzAt (abs : ℝ → ℝ) 0 := by
    simpa [Real.norm_eq_abs] using (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt
  have hfst := habs.comp_hasStrictFDerivAt
    (g := (ContinuousLinearMap.fst ℝ ℝ ℝ : ℝ × ℝ → ℝ)) (x := 0)
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt
  have hsnd := habs.comp_hasStrictFDerivAt
    (g := (ContinuousLinearMap.snd ℝ ℝ ℝ : ℝ × ℝ → ℝ)) (x := 0)
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt
  exact isLocallyLipschitzAt_sub hfst hsnd

private lemma outer_gradient_mem : outerGradient ∈ clarkeSubdiff outer 0 := by
  let t : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have ht : Tendsto t atTop (𝓝 (0 : ℝ)) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpoints : Tendsto (fun n ↦ (t n, -t n)) atTop (𝓝 (0 : ℝ × ℝ)) := by
    convert! ht.prodMk_nhds ht.neg using 1
    simp
    rfl
  apply mem_clarkeSubdiff_of_tendsto_apply hpoints
    (Eventually.of_forall fun n ↦ ?_) (fun _ ↦ tendsto_const_nhds)
  have hp : 0 < t n := by dsimp [t]; positivity
  have hm : -t n < 0 := neg_lt_zero.mpr hp
  have hfst := ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasStrictFDerivAt (x := (t n, -t n))).abs_of_pos hp
  have hsnd := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasStrictFDerivAt (x := (t n, -t n))).abs_of_neg hm
  have hderiv : HasStrictFDerivAt outer outerGradient (t n, -t n) := by
    convert! hfst.sub hsnd using 1
    simp [outerGradient]
  rw [hderiv.clarkeSubdiff_eq_singleton]
  exact mem_singleton _

-- Both inner and outer maps meet the hypotheses, but equality of the chain sets fails.
example : clarkeSubdiff (outer ∘ diagonal) 0 ⊂
    (fun η : StrongDual ℝ (ℝ × ℝ) ↦ η.comp diagonal) '' clarkeSubdiff outer 0 := by
  refine ⟨clarkeSubdiff_comp_subset_of_hasStrictFDerivAt outer_lip diagonal.hasStrictFDerivAt, ?_⟩
  intro hreverse
  have hmem := hreverse (mem_image_of_mem (fun η ↦ η.comp diagonal) outer_gradient_mem)
  have hzero : outer ∘ diagonal = (0 : ℝ → ℝ) := by ext x; simp [outer, diagonal]
  rw [hzero, clarkeSubdiff_zero, mem_singleton_iff] at hmem
  have hval := DFunLike.congr_fun hmem 1
  norm_num [outerGradient, diagonal] at hval

private lemma strict_square : HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : StrongDual ℝ ℝ) 0 := by
  convert (hasStrictDerivAt_pow 2 (0 : ℝ)).hasStrictFDerivAt using 1
  exact ContinuousLinearMap.ext fun v ↦ by simp

-- A strict inner derivative alone does not suffice: sqrt(norm(x^2)) = norm(x).
example : HasStrictFDerivAt (fun x : ℝ ↦ x ^ 2) (0 : StrongDual ℝ ℝ) 0 ∧
    ¬ IsLocallyLipschitzAt (fun r : ℝ ↦ Real.sqrt ‖r‖) 0 ∧
    ¬ (clarkeSubdiff ((fun r : ℝ ↦ Real.sqrt ‖r‖) ∘ fun x : ℝ ↦ x ^ 2) 0 ⊆
      (fun η : StrongDual ℝ ℝ ↦ η.comp (0 : StrongDual ℝ ℝ)) ''
        clarkeSubdiff (fun r : ℝ ↦ Real.sqrt ‖r‖) 0) := by
  refine ⟨strict_square, not_isLocallyLipschitzAt_sqrt_norm_zero, ?_⟩
  intro hsubset
  have hcomp : ((fun r : ℝ ↦ Real.sqrt ‖r‖) ∘ fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ ‖x‖ := by
    ext x
    simp [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg x), Real.sqrt_sq_eq_abs]
  have hid : ContinuousLinearMap.id ℝ ℝ ∈
      clarkeSubdiff ((fun r : ℝ ↦ Real.sqrt ‖r‖) ∘ fun x : ℝ ↦ x ^ 2) 0 := by
    rw [hcomp, clarkeSubdiff_norm_zero]
    simp
  obtain ⟨η, _, hη⟩ := hsubset hid
  have h1 := DFunLike.congr_fun hη 1
  norm_num at h1

private def shiftedNorm (x : ℝ) : ℝ := ‖x‖ + 1

private lemma shiftedNorm_lip : IsLocallyLipschitzAt shiftedNorm 0 := by
  refine ⟨1, zero_le_one, univ, univ_mem, fun y _ z _ ↦ ?_⟩
  simpa [shiftedNorm] using abs_norm_sub_norm_le y z

private lemma shiftedNorm_gradient :
    clarkeSubdiff shiftedNorm 0 = clarkeSubdiff (fun x : ℝ ↦ ‖x‖) 0 := by
  have hF : HasStrictDerivAt (fun r : ℝ ↦ r + 1) 1 ‖(0 : ℝ)‖ := by
    convert! (hasStrictDerivAt_id (0 : ℝ)).add_const 1 using 1
    simp
  have h := clarkeSubdiff_comp_of_hasStrictDerivAt
    (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt hF
  change clarkeSubdiff (fun x : ℝ ↦ ‖x‖ + 1) 0 = clarkeSubdiff (fun x : ℝ ↦ ‖x‖) 0
  convert! h using 1
  simp

-- A nonlinear outer map has negative derivative at the positive shifted cusp.
example : (2 : ℝ) • ContinuousLinearMap.id ℝ ℝ ∈
    clarkeSubdiff ((fun r : ℝ ↦ -(r ^ 2)) ∘ shiftedNorm) 0 := by
  have hF : HasStrictDerivAt (fun r : ℝ ↦ -(r ^ 2)) (-2) (shiftedNorm 0) := by
    convert! (hasStrictDerivAt_pow 2 (1 : ℝ)).neg using 1 <;> simp [shiftedNorm]
  rw [clarkeSubdiff_comp_of_hasStrictDerivAt shiftedNorm_lip hF, shiftedNorm_gradient]
  refine ⟨-ContinuousLinearMap.id ℝ ℝ, ?_, ?_⟩
  · rw [clarkeSubdiff_norm_zero]
    simp
  · apply ContinuousLinearMap.ext
    intro x
    simp

-- Zero outer derivative collapses a nonsmooth inner gradient to the singleton zero.
example : clarkeSubdiff ((fun r : ℝ ↦ r ^ 2) ∘ fun x : ℝ ↦ ‖x‖) 0 = {0} := by
  have hF : HasStrictDerivAt (fun r : ℝ ↦ r ^ 2) 0 ‖(0 : ℝ)‖ := by
    simpa using hasStrictDerivAt_pow 2 (0 : ℝ)
  rw [clarkeSubdiff_comp_of_hasStrictDerivAt
    (isLocallyLipschitzWithAt_norm (0 : ℝ)).isLocallyLipschitzAt hF]
  rw [Set.zero_smul_set (isLocallyLipschitzWithAt_norm (0 : ℝ)).nonempty_clarkeSubdiff]
  rfl

end OptimizationDynamicsTest.ClarkeChain
