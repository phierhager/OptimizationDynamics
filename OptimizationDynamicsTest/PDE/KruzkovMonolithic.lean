/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic

/-!
# Regression tests for 1D and `d`-D unconditional Kružkov (1970) Theorem 1

Directly invokes:
1. `kruzkov_uniqueness_monolithic` (1D, `t₀ = 0`, `t₁ = 3`, zero `hG_cont`, zero `hint_t_*`,
   zero `hkato`, zero `hflux_drop`) on `sin (x - 2 * t)` vs `sin (min (x - 2 * t) 7)`.
2. `kruzkov_l1_contraction_nd` (`d = 2` Euclidean ball domain-of-dependence uniqueness) on
   `sin (x 0 - 2 * t)` vs `sin (min (x 0 - 2 * t) 4)` for `f(u) = u • (2, 0)`.
-/

open MeasureTheory Set Filter Metric
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic
open OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovMonolithicTests

/-- Direct zero-gap invocation of `kruzkov_uniqueness_monolithic` from `t₀ = 0` to `t₁ = 3`
with zero `hG_cont`, `hint_t_α`, `hint_t_kato`, `hkato`, or `hflux_drop` hypotheses. -/
example :
    (fun x ↦ Real.sin (x - 2 * (3 : ℝ))) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
      (fun x ↦ Real.sin (min (x - 2 * (3 : ℝ)) 7)) := by
  let g₁ : ℝ → ℝ := Real.sin
  let g₂ : ℝ → ℝ := fun z ↦ Real.sin (min z 7)
  let u : ℝ → ℝ → ℝ := fun t x ↦ g₁ (x - 2 * t)
  let v : ℝ → ℝ → ℝ := fun t x ↦ g₂ (x - 2 * t)
  have hg₂_cont : Continuous g₂ := Real.continuous_sin.comp (continuous_id.min continuous_const)
  have hu : IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 u :=
    linear_advection_isKruzkovEntropySolution 2 (by norm_num) Real.continuous_sin
  have hv : IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 v :=
    linear_advection_isKruzkovEntropySolution 2 (by norm_num) hg₂_cont
  have hu_cont2 : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    Real.continuous_sin.comp (continuous_snd.sub (continuous_const.mul continuous_fst))
  have hv_cont2 : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) :=
    hg₂_cont.comp (continuous_snd.sub (continuous_const.mul continuous_fst))
  have hf : ∀ a b : ℝ, |2 * a - 2 * b| ≤ 2 * |a - b| := fun a b ↦ by
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul]; norm_num
  have hcont_l1 : ∀ (w : ℝ → ℝ → ℝ) (hwc : Continuous fun p : ℝ × ℝ ↦ w p.1 p.2)
      (hwb : ∀ t x, |w t x| ≤ 1) (s : ℝ), s ∈ Icc (0 : ℝ) 5 → ∀ a b : ℝ,
      Tendsto (fun t ↦ ∫ x in a..b, |w t x - w s x|) (𝓝[Icc 0 5] s) (𝓝 0) := by
    intro w hwc hwb s _ a b
    have hct : Continuous (fun t : ℝ ↦ ∫ x in a..b, |w t x - w s x|) :=
      intervalIntegral.continuous_of_dominated_interval (bound := fun _ ↦ (2 : ℝ))
        (fun t ↦ ((hwc.comp (continuous_const.prodMk continuous_id)).sub
          (hwc.comp (continuous_const.prodMk continuous_id))).abs.aestronglyMeasurable)
        (fun t ↦ Eventually.of_forall fun x _ ↦ by
          rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (w t x) (w s x), hwb t x, hwb s x])
        intervalIntegrable_const
        (Eventually.of_forall fun x _ ↦
          ((hwc.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs)
    simpa [sub_self, abs_zero, intervalIntegral.integral_zero] using
      (hct.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Icc 0 5))
  have hG_zero : ∫ x in (0 - 1 - 2 * (3 - (0 : ℝ)))..(0 + 1 + 2 * (3 - 0)),
      |u 0 x - v 0 x| = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by norm_num)] at hx
    dsimp [u, v, g₁, g₂]
    rw [show x - 2 * (0 : ℝ) = x by ring, min_eq_left (by linarith [hx.2])]; simp
  have hres := (kruzkov_uniqueness_monolithic hu hv
    hu_cont2.aestronglyMeasurable hv_cont2.aestronglyMeasurable
    (fun t _ ↦ (hu_cont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t _ ↦ (hv_cont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)
    (hcont_l1 u hu_cont2 (fun _ _ ↦ Real.abs_sin_le_one _))
    (hcont_l1 v hv_cont2 (fun _ _ ↦ Real.abs_sin_le_one _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf).2 hG_zero
  simpa using hres

/-- Direct zero-gap invocation of 2D Kružkov (1970) Theorem 1 (`kruzkov_l1_contraction_nd`,
`d = 2`) on two distinct bounded 2D traveling waves for `∂_t u + 2 ∂_{x₀} u = 0`! -/
example :
    (fun x : SpaceND 2 ↦ Real.sin (x 0 - 2 * (1 : ℝ))) =ᵐ[
        volume.restrict (closedBall (0 : SpaceND 2) 1)]
      (fun x : SpaceND 2 ↦ Real.sin (min (x 0 - 2 * (1 : ℝ)) 4)) := by
  let c : SpaceND 2 := EuclideanSpace.single 0 (2 : ℝ)
  have hc_norm : ‖c‖ = 2 := by
    dsimp [c]; simp
  let g₁ : SpaceND 2 → ℝ := fun z ↦ Real.sin (z 0)
  let g₂ : SpaceND 2 → ℝ := fun z ↦ Real.sin (min (z 0) 4)
  have hg₁_cont : Continuous g₁ := Real.continuous_sin.comp (EuclideanSpace.proj 0).continuous
  have hg₂_cont : Continuous g₂ :=
    Real.continuous_sin.comp ((EuclideanSpace.proj 0).continuous.min continuous_const)
  let u : ℝ → SpaceND 2 → ℝ := fun t x ↦ g₁ (x - t • c)
  let v : ℝ → SpaceND 2 → ℝ := fun t x ↦ g₂ (x - t • c)
  have hu := kruzkov_nd_linear_advection_isEntropySolution c (T := 2) (by norm_num) hg₁_cont
  have hv := kruzkov_nd_linear_advection_isEntropySolution c (T := 2) (by norm_num) hg₂_cont
  have hu_cont2 : Continuous (fun p : ℝ × SpaceND 2 ↦ u p.1 p.2) :=
    hg₁_cont.comp (continuous_snd.sub (continuous_fst.smul continuous_const))
  have hv_cont2 : Continuous (fun p : ℝ × SpaceND 2 ↦ v p.1 p.2) :=
    hg₂_cont.comp (continuous_snd.sub (continuous_fst.smul continuous_const))
  have hf : ∀ r s : ℝ, ‖r • c - s • c‖ ≤ 2 * |r - s| := fun r s ↦ by
    rw [show r • c - s • c = (r - s) • c by module, norm_smul, Real.norm_eq_abs, hc_norm]; ring_nf
    exact le_rfl
  have hcont_l1 : ∀ (w : ℝ → SpaceND 2 → ℝ) (hwc : Continuous fun p : ℝ × SpaceND 2 ↦ w p.1 p.2)
      (hwb : ∀ t x, |w t x| ≤ 1) (s : ℝ), s ∈ Icc (0 : ℝ) 2 → ∀ K : ℝ,
      Tendsto (fun t ↦ ∫ x in closedBall (0 : SpaceND 2) K, |w t x - w s x|)
        (𝓝[Icc 0 2] s) (𝓝 0) := by
    intro w hwc hwb s _ K
    have hct : Continuous (fun t : ℝ ↦ ∫ x in closedBall (0 : SpaceND 2) K, |w t x - w s x|) :=
      continuous_of_dominated
        (bound := fun _ ↦ (2 : ℝ))
        (fun t ↦ ((hwc.comp (continuous_const.prodMk continuous_id)).sub
          (hwc.comp (continuous_const.prodMk continuous_id))).abs.aestronglyMeasurable)
        (fun t ↦ Eventually.of_forall fun x ↦ by
          rw [Real.norm_eq_abs, abs_abs]; linarith [abs_sub (w t x) (w s x), hwb t x, hwb s x])
        (integrableOn_const (isCompact_closedBall (0 : SpaceND 2) K).measure_lt_top.ne)
        (Eventually.of_forall fun x ↦
          ((hwc.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs)
    simpa [sub_self, abs_zero, integral_zero] using
      (hct.continuousAt (x := s)).tendsto.mono_left (nhdsWithin_le_nhds (s := Icc 0 2))
  have hinit : u 0 =ᵐ[volume.restrict (closedBall (0 : SpaceND 2) (1 + 2 * (1 - 0)))] v 0 := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
    rw [mem_closedBall, dist_zero_right] at hx
    have hx0 : x 0 ≤ 4 := by
      have h1 : |x 0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x (0 : Fin 2)
      linarith [le_abs_self (x 0)]
    dsimp [u, v, g₁, g₂]
    simp [min_eq_left hx0]
  have hres := (kruzkov_l1_contraction_nd (x₀ := 0) (R := 1) (t₀ := 0) (t₁ := 1)
    hu hv hu_cont2.aestronglyMeasurable hv_cont2.aestronglyMeasurable
    (fun t _ ↦ (hu_cont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun t _ ↦ (hv_cont2.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (by norm_num : (0 : ℝ) ≤ 1)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)
    (fun _ _ ↦ Eventually.of_forall fun _ ↦ Real.abs_sin_le_one _)
    (hcont_l1 u hu_cont2 (fun _ _ ↦ Real.abs_sin_le_one _))
    (hcont_l1 v hv_cont2 (fun _ _ ↦ Real.abs_sin_le_one _))
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf).2 hinit
  filter_upwards [hres] with x hx
  simpa [u, v, g₁, g₂, c, Pi.sub_apply, Pi.smul_apply, PiLp.single_apply] using hx

end KruzkovMonolithicTests
