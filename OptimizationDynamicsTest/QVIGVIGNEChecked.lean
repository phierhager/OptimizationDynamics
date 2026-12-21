/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import Mathlib.Analysis.InnerProductSpace.l2Space
import OptimizationDynamics.Game.GNEQVIEquivalence
import OptimizationDynamics.VI.GeneralizedVI
import OptimizationDynamics.VI.QuasiVI

/-!
# Regression tests for `7.04` (QVI), `7.05` (GVI), and `7.12` (GNE–QVI Equivalence)

Covers:
1. Infinite-dimensional `ℓ²(ℕ)` moving-ball projection-Lipschitz QVI (`7.04`).
2. Non-singleton set-valued GVI on `ℝ` via `banachConvexSubdiff (fun x ↦ |x|)` at `x = 0` (`7.05`).
3. Two-player quadratic Rosen normalized GNE with distinct weights `r = (1, 2)` (`7.12`).
4. Axiom footprint verification (`#print axioms`) on all 18 `@[main_result]` theorems.
-/

open OptimizationDynamics OptimizationDynamics.VI OptimizationDynamics.Game Set
open scoped InnerProductSpace ENNReal

section QVIWitness

/-- Infinite-dimensional `ℓ²(ℕ)` moving-obstacle QVI witness:
`K x = closedBall ((1/4) • x) 1` and `F = id`. -/
noncomputable example :
    ∃! x : lp (fun _ : ℕ ↦ ℝ) 2,
      IsQVISolution (fun u ↦ innerSL ℝ u) (fun u ↦ Metric.closedBall ((1 / 4 : ℝ) • u) 1) x := by
  let H := lp (fun _ : ℕ ↦ ℝ) 2
  let K : H → Set H := fun u ↦ Metric.closedBall ((1 / 4 : ℝ) • u) 1
  have hproj : ∀ (c z : H), metricProjection (Metric.closedBall c 1) z =
      if ‖z - c‖ ≤ 1 then z else c + (1 / ‖z - c‖) • (z - c) := by
    intro c z
    have hP := isMetricProjection_metricProjection (Metric.nonempty_closedBall.mpr zero_le_one)
      Metric.isClosed_closedBall.isComplete (convex_closedBall c 1)
    by_cases hle : ‖z - c‖ ≤ 1
    · rw [show (if ‖z - c‖ ≤ 1 then z else c + (1 / ‖z - c‖) • (z - c)) = z by simp [hle]]
      refine (hP.eq_of_inner_le_zero (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)
        fun u _ ↦ ?_)
      simp
    · rw [show (if ‖z - c‖ ≤ 1 then z else c + (1 / ‖z - c‖) • (z - c)) =
        c + (1 / ‖z - c‖) • (z - c) by simp [hle]]
      have hpos : 0 < ‖z - c‖ := lt_trans zero_lt_one (lt_of_not_ge hle)
      have hmem : c + (1 / ‖z - c‖) • (z - c) ∈ Metric.closedBall c 1 := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (by positivity)]
        field_simp
        exact le_rfl
      refine hP.eq_of_inner_le_zero hmem fun u hu ↦ ?_
      have hu_norm : ‖u - c‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
      have hdir : z - (c + (1 / ‖z - c‖) • (z - c)) =
          (1 - 1 / ‖z - c‖) • (z - c) := by
        calc z - (c + (1 / ‖z - c‖) • (z - c))
            = (z - c) - (1 / ‖z - c‖) • (z - c) := by abel
          _ = (1 - 1 / ‖z - c‖) • (z - c) := by rw [sub_smul, one_smul]
      have hu_dir : u - (c + (1 / ‖z - c‖) • (z - c)) =
          (u - c) - (1 / ‖z - c‖) • (z - c) := by abel
      rw [hdir, hu_dir, real_inner_smul_left, inner_sub_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have hcs : ⟪z - c, u - c⟫_ℝ ≤ ‖z - c‖ * ‖u - c‖ := real_inner_le_norm _ _
      have hcoef : 0 < 1 - 1 / ‖z - c‖ := by
        rw [sub_pos, div_lt_one hpos]
        exact lt_of_not_ge hle
      have hterm : ⟪z - c, u - c⟫_ℝ - 1 / ‖z - c‖ * ‖z - c‖ ^ 2 ≤ 0 := by
        have hsq : 1 / ‖z - c‖ * ‖z - c‖ ^ 2 = ‖z - c‖ := by field_simp
        rw [hsq]
        nlinarith
      exact mul_nonpos_of_nonneg_of_nonpos hcoef.le hterm
  have hPlip : ∀ x y z : H,
      ‖metricProjection (K x) z - metricProjection (K y) z‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
    intro x y z
    have htrans : ∀ c : H, metricProjection (Metric.closedBall c 1) z =
        c + metricProjection (Metric.closedBall (0 : H) 1) (z - c) := by
      intro c
      rw [hproj c z, hproj 0 (z - c), sub_zero]
      split_ifs <;> abel
    have hP0_ne : ∀ u v : H,
        ‖metricProjection (Metric.closedBall (0 : H) 1) u -
          metricProjection (Metric.closedBall (0 : H) 1) v‖ ≤ ‖u - v‖ := by
      intro u v
      have hP0 := isMetricProjection_metricProjection (Metric.nonempty_closedBall.mpr zero_le_one)
        (Metric.isClosed_closedBall (x := (0 : H)) (ε := 1)).isComplete (convex_closedBall 0 1)
      have h1 := hP0.firmlyNonexpansive u v
      have h2 := real_inner_le_norm (metricProjection (Metric.closedBall (0 : H) 1) u -
        metricProjection (Metric.closedBall (0 : H) 1) v) (u - v)
      by_cases h0 : ‖metricProjection (Metric.closedBall (0 : H) 1) u -
          metricProjection (Metric.closedBall (0 : H) 1) v‖ = 0
      · rw [h0]; exact norm_nonneg _
      · have hp : 0 < ‖metricProjection (Metric.closedBall (0 : H) 1) u -
            metricProjection (Metric.closedBall (0 : H) 1) v‖ :=
          lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        nlinarith
    dsimp [K]
    rw [htrans ((1 / 4 : ℝ) • x), htrans ((1 / 4 : ℝ) • y)]
    have hre : ((1 / 4 : ℝ) • x + metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • x)) -
        ((1 / 4 : ℝ) • y + metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • y)) =
        (1 / 4 : ℝ) • (x - y) +
        (metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • x) -
         metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • y)) := by
      rw [smul_sub]; abel
    rw [hre]
    calc ‖(1 / 4 : ℝ) • (x - y) +
            (metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • x) -
             metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • y))‖
        ≤ ‖(1 / 4 : ℝ) • (x - y)‖ +
          ‖metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • x) -
           metricProjection (Metric.closedBall 0 1) (z - (1 / 4 : ℝ) • y)‖ := norm_add_le _ _
      _ ≤ ‖(1 / 4 : ℝ) • (x - y)‖ + ‖(z - (1 / 4 : ℝ) • x) - (z - (1 / 4 : ℝ) • y)‖ :=
          add_le_add le_rfl (hP0_ne _ _)
      _ = (1 / 4 : ℝ) * ‖x - y‖ + (1 / 4 : ℝ) * ‖x - y‖ := by
          have : (z - (1 / 4 : ℝ) • x) - (z - (1 / 4 : ℝ) • y) = (1 / 4 : ℝ) • (y - x) := by
            rw [smul_sub]; abel
          rw [this, norm_smul, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4),
            norm_sub_rev y x]
      _ = (1 / 2 : ℝ) * ‖x - y‖ := by ring
  exact qvi_exists_unique_projection_lipschitz_hilbert K
    (fun _ ↦ Metric.nonempty_closedBall.mpr zero_le_one)
    (fun _ ↦ Metric.isClosed_closedBall)
    (fun _ ↦ convex_closedBall _ _)
    (F := id) (μ := 1) (L := 1) (κ := 1 / 2) (α := 1)
    (by norm_num) (by norm_num)
    (fun x y ↦ by simp)
    (fun x y ↦ by simp)
    hPlip
    (by norm_num)
    (by norm_num)

end QVIWitness

section GVIWitness

/-- Non-singleton set-valued GVI witness on `ℝ`: `T = ∂|·|`, `K = [-1, 1]`,
solved uniquely at `x = 0` with `0 ∈ ∂|·|(0) = [-1, 1]`. -/
example : IsGVISolution (banachConvexSubdiff (fun x : ℝ ↦ |x|)) (Icc (-1) 1) 0 ∧
    IsMinOn (fun x : ℝ ↦ |x|) (Icc (-1) 1) 0 := by
  have hsol : IsGVISolution (banachConvexSubdiff (fun x : ℝ ↦ |x|)) (Icc (-1) 1) 0 :=
    ⟨⟨by norm_num, by norm_num⟩, 0, fun y ↦ by simp [abs_nonneg], fun _ _ ↦ by simp⟩
  exact ⟨hsol, (gvi_convex_subdiff_implies_is_min_on hsol).2⟩

/-- Uniqueness witness: `T(x) = {id}` is `1`-strongly monotone on `ℝ`, so `GVI(T, [0, 1])` has at
most one solution. -/
example : ∀ x y : ℝ,
    IsGVISolution (fun u : ℝ ↦ {u • ContinuousLinearMap.id ℝ ℝ}) (Icc 0 1) x →
    IsGVISolution (fun u : ℝ ↦ {u • ContinuousLinearMap.id ℝ ℝ}) (Icc 0 1) y →
    x = y := by
  intro x y hx hy
  refine gvi_unique_of_strongly_monotone (μ := 1) (by norm_num) ?_ hx hy
  intro a _ b _ f hf g hg
  simp only [mem_singleton_iff] at hf hg
  subst hf; subst hg
  simp only [sub_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  nlinarith

end GVIWitness

section GNEWitness

/-- Two-player normalized GNE witness on `ℝ` with distinct weights `r = (1, 2)` and shared
constraint `x 0 + x 1 - 1 ≤ 0`, verifying `normalized_gne_iff_weighted_ve_of_slater`. -/
example :
    ∃ x : Fin 2 → ℝ,
      let S : SharedConstraintGame (Fin 2) (fun _ ↦ ℝ) :=
        { base :=
            { strategies := fun _ ↦ Icc 0 2
              loss := fun i y ↦ (1 / 2 : ℝ) * (y i) ^ 2 }
          coupling := {y | ∀ _ : Fin 1, y 0 + y 1 - 1 ≤ 0} }
      S.IsNormalizedGNE (K := Fin 1) (fun _ y ↦ y 0 + y 1 - 1) ![1, 2] x := by
  let S : SharedConstraintGame (Fin 2) (fun _ ↦ ℝ) :=
    { base :=
        { strategies := fun _ ↦ Icc 0 2
          loss := fun i y ↦ (1 / 2 : ℝ) * (y i) ^ 2 }
      coupling := {y | ∀ _ : Fin 1, y 0 + y 1 - 1 ≤ 0} }
  refine ⟨0, ?_⟩
  have hconv_base : Convex ℝ S.base.profiles := convex_pi fun _ _ ↦ convex_Icc 0 2
  have hg_conv : ∀ k : Fin 1, ConvexOn ℝ S.base.profiles (fun y : Fin 2 → ℝ ↦ y 0 + y 1 - 1) := by
    intro _
    refine ⟨hconv_base, fun a _ b _ c d _ _ hcd ↦ ?_⟩
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  have hg_diff : ∀ (k : Fin 1) (y : Fin 2 → ℝ),
      DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0 + z 1 - 1) y := by
    intro _ y
    have h0 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 0) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).differentiableAt
    have h1 : DifferentiableAt ℝ (fun z : Fin 2 → ℝ ↦ z 1) y :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1).differentiableAt
    exact (h0.add h1).sub (differentiableAt_const 1)
  have hdiff : ∀ i : Fin 2, DifferentiableAt ℝ (fun z : ℝ ↦ S.base.loss i (deviate 0 i z)) 0 := by
    intro i
    change DifferentiableAt ℝ (fun z : ℝ ↦ (1 / 2 : ℝ) * (deviate (0 : Fin 2 → ℝ) i z i) ^ 2) 0
    simp only [deviate_same, sq]
    exact (differentiableAt_id.mul differentiableAt_id).const_mul (1 / 2 : ℝ)
  refine (normalized_gne_iff_weighted_ve_of_slater S (fun _ y ↦ y 0 + y 1 - 1) ![1, 2]
    rfl hconv_base hg_conv hg_diff
    ⟨0, fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num⟩ hdiff).mpr ?_
  refine ⟨⟨fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun _ ↦ by norm_num⟩, fun y _ ↦ ?_⟩
  change 0 ≤ (∑ i : Fin 2, ((S.base.scaleLoss ![1, 2]).individualGradient i 0).comp
    (ContinuousLinearMap.proj i)) (y - 0)
  have hgrad : ∀ i : Fin 2, (S.base.scaleLoss ![1, 2]).individualGradient i 0 = 0 := by
    intro i
    change fderiv ℝ
      (fun z : ℝ ↦ (![1, 2] i : ℝ) * ((1 / 2 : ℝ) * (deviate (0 : Fin 2 → ℝ) i z i) ^ 2)) 0 = 0
    simp only [deviate_same, sq]
    have hd := ((hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)).mul (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ))).const_mul
      (1 / 2 : ℝ) |>.const_mul (![1, 2] i : ℝ)
    simpa [mul_zero, zero_mul] using hd.fderiv
  simp [hgrad]

end GNEWitness

#print axioms OptimizationDynamics.VI.qvi_exists_compact_tvs
#print axioms OptimizationDynamics.VI.qvi_exists_mosco_reflexive
#print axioms OptimizationDynamics.VI.qvi_exists_unique_projection_lipschitz_hilbert
#print axioms OptimizationDynamics.VI.qvi_solution_weak_limit_of_mosco
#print axioms OptimizationDynamics.VI.gvi_minty_iff_stampacchia
#print axioms OptimizationDynamics.VI.gvi_unique_of_strongly_monotone
#print axioms OptimizationDynamics.VI.gvi_solution_set_convex_of_monotone
#print axioms OptimizationDynamics.VI.gvi_exists_compact_tvs_kyfan
#print axioms OptimizationDynamics.VI.gvi_exists_monotone_reflexive_bounded
#print axioms OptimizationDynamics.VI.gvi_exists_monotone_coercive_reflexive
#print axioms OptimizationDynamics.VI.gvi_convex_subdiff_implies_is_min_on
#print axioms OptimizationDynamics.Game.gne_iff_qvi_banach
#print axioms OptimizationDynamics.Game.gne_iff_nonsmooth_qvi_banach
#print axioms OptimizationDynamics.Game.gne_iff_normal_cone_inclusion
#print axioms OptimizationDynamics.Game.normalized_gne_iff_weighted_ve_of_slater
#print axioms OptimizationDynamics.Game.exists_normalized_gne_reflexive
#print axioms OptimizationDynamics.Game.exists_unique_normalized_gne_strongly_monotone_hilbert
#print axioms OptimizationDynamics.Game.exists_gne_reflexive_coupled_mosco
