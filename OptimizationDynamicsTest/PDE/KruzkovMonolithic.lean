/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic

/-!
# Regression tests for the monolithic unconditional Kružkov uniqueness theorem

Directly invokes `kruzkov_uniqueness_monolithic` on two distinct bounded traveling-wave
`IsKruzkovEntropySolution` solutions of linear advection `f(u) = 2 * u`:
`u(t, x) = Real.sin (x - 2 * t)` and `v(t, x) = Real.sin (min (x - 2 * t) 4)`,
which agree identically on the backward characteristic cone `[-5, 5]` at `t₀ = 1` and therefore
must agree a.e. on `[-1, 1]` at `t₁ = 3`!
-/

open MeasureTheory Set Filter
open scoped Topology
open OptimizationDynamics.PDE.ConservationLaws.KruzkovMonolithic
open OptimizationDynamics.PDE.ConservationLaws.KruzkovGlobalUniqueness
open OptimizationDynamics.PDE.ConservationLaws.KruzkovTheoremComplete
open OptimizationDynamics.PDE.ConservationLaws.KruzkovEndToEnd
open OptimizationDynamics.PDE.ConservationLaws.KruzkovUniqueness
open OptimizationDynamics.PDE.ConservationLaws

section KruzkovMonolithicTests

/-- Direct zero-gap invocation of `kruzkov_uniqueness_monolithic` on two distinct bounded
non-constant `IsKruzkovEntropySolution` traveling waves for `f(u) = 2 * u`! -/
example :
    (fun x ↦ Real.sin (x - 2 * (3 : ℝ))) =ᵐ[volume.restrict (Ioc (-1 : ℝ) 1)]
      (fun x ↦ Real.sin (min (x - 2 * (3 : ℝ)) 4)) := by
  let g₁ : ℝ → ℝ := Real.sin
  let g₂ : ℝ → ℝ := fun z ↦ Real.sin (min z 4)
  let u : ℝ → ℝ → ℝ := fun t x ↦ g₁ (x - 2 * t)
  let v : ℝ → ℝ → ℝ := fun t x ↦ g₂ (x - 2 * t)
  have hg₂_cont : Continuous g₂ := Real.continuous_sin.comp (continuous_id.min continuous_const)
  have hu : IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 u :=
    linear_advection_isKruzkovEntropySolution 2 (by norm_num) Real.continuous_sin
  have hv : IsKruzkovEntropySolution (fun z ↦ 2 * z) 5 v :=
    linear_advection_isKruzkovEntropySolution 2 (by norm_num) hg₂_cont
  have hu_cont : Continuous (fun p : ℝ × ℝ ↦ u p.1 p.2) :=
    Real.continuous_sin.comp (continuous_snd.sub (continuous_const.mul continuous_fst))
  have hv_cont : Continuous (fun p : ℝ × ℝ ↦ v p.1 p.2) :=
    hg₂_cont.comp (continuous_snd.sub (continuous_const.mul continuous_fst))
  have hu_meas : Measurable (fun p : ℝ × ℝ ↦ u p.1 p.2) := hu_cont.measurable
  have hv_meas : Measurable (fun p : ℝ × ℝ ↦ v p.1 p.2) := hv_cont.measurable
  have hf : ∀ a b : ℝ, |2 * a - 2 * b| ≤ 2 * |a - b| := fun a b ↦ by
    rw [show 2 * a - 2 * b = 2 * (a - b) by ring, abs_mul]; norm_num
  have hzero_t : ∀ t : ℝ, t ∈ Icc (1 : ℝ) 3 →
      ∀ x ∈ Icc (-(1 + 2 * (3 - t))) (1 + 2 * (3 - t)), u t x = v t x := fun t ht x hx ↦ by
    dsimp [u, v, g₁, g₂]
    have hle : x - 2 * t ≤ 4 := by linarith [ht.1, ht.2, hx.2]
    rw [min_eq_left hle]
  have hG_zero : ∫ x in (0 - 1 - 2 * (3 - (1 : ℝ)))..(0 + 1 + 2 * (3 - 1)),
      |u 1 x - v 1 x| = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ ↦ 0) fun x hx ↦ ?_,
      intervalIntegral.integral_zero]
    rw [uIcc_of_le (by norm_num)] at hx
    have h := hzero_t 1 ⟨le_rfl, by norm_num⟩ x ⟨by linarith [hx.1], by linarith [hx.2]⟩
    simp [h]
  -- Continuity of `G(t) = ∫_{a(t)}^{b(t)} |u(t, x) - v(t, x)| dx` via change of variables
  -- `x = (a(t) + b(t))/2 + ((b(t) - a(t))/2) * s = (1 + 2*(3 - t)) * s` on `s ∈ [-1, 1]`!
  have hG_cont : Continuous (fun t : ℝ ↦
      ∫ x in (0 - 1 - 2 * (3 - t))..(0 + 1 + 2 * (3 - t)), |u t x - v t x|) := by
    have heq : (fun t : ℝ ↦
        ∫ x in (0 - 1 - 2 * (3 - t))..(0 + 1 + 2 * (3 - t)), |u t x - v t x|) =
        fun t : ℝ ↦ (1 + 2 * (3 - t)) *
          ∫ s in (-1 : ℝ)..1, |u t ((1 + 2 * (3 - t)) * s) - v t ((1 + 2 * (3 - t)) * s)| := by
      funext t
      by_cases hz : 1 + 2 * (3 - t) = 0
      · rw [show 0 - 1 - 2 * (3 - t) = 0 by linarith, show 0 + 1 + 2 * (3 - t) = 0 by linarith,
          intervalIntegral.integral_same, hz, zero_mul]
      · have h := intervalIntegral.integral_comp_mul_left
          (fun x ↦ |u t x - v t x|) (a := -1) (b := 1) hz
        have heq1 : (1 + 2 * (3 - t)) * (-1) = 0 - 1 - 2 * (3 - t) := by ring
        have heq2 : (1 + 2 * (3 - t)) * 1 = 0 + 1 + 2 * (3 - t) := by ring
        rw [heq1, heq2, smul_eq_mul] at h
        have := congrArg ((1 + 2 * (3 - t)) * ·) h
        rw [← mul_assoc, mul_inv_cancel₀ hz, one_mul] at this
        exact this.symm
    rw [heq]
    refine (by fun_prop : Continuous fun t : ℝ ↦ 1 + 2 * (3 - t)).mul ?_
    refine intervalIntegral.continuous_of_dominated_interval
      (bound := fun _ ↦ (2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
    · intro t
      exact ((hu_cont.comp (continuous_const.prodMk (continuous_const.mul continuous_id))).sub
        (hv_cont.comp (continuous_const.prodMk (continuous_const.mul continuous_id)))
        ).abs.aestronglyMeasurable
    · intro t; refine Eventually.of_forall fun s _ ↦ ?_
      rw [Real.norm_eq_abs, abs_abs]
      linarith [abs_sub (u t ((1 + 2 * (3 - t)) * s)) (v t ((1 + 2 * (3 - t)) * s)),
        Real.abs_sin_le_one ((1 + 2 * (3 - t)) * s - 2 * t),
        Real.abs_sin_le_one (min ((1 + 2 * (3 - t)) * s - 2 * t) 4)]
    · refine Eventually.of_forall fun s _ ↦ ?_
      exact ((hu_cont.comp (continuous_id.prodMk
          ((by fun_prop : Continuous fun t : ℝ ↦ 1 + 2 * (3 - t)).mul continuous_const))).sub
        (hv_cont.comp (continuous_id.prodMk
          ((by fun_prop : Continuous fun t : ℝ ↦ 1 + 2 * (3 - t)).mul continuous_const)))).abs
  have hint_t_α : ∀ (η : ℝ) (hη : 0 < η), 2 * η < 3 - 1 → ∀ a b : ℝ,
      let ψ := coneTimeTest (T := 5) 1 3 0 1 2 η
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη (by norm_num)
      let α' := fun t ↦ if t ∈ Icc (1 : ℝ) (1 + η) then -smoothRampDeriv η (t - 1)
                        else if t ∈ Icc (3 - η) 3 then smoothRampDeriv η (t - (3 - η))
                        else 0
      IntervalIntegrable (fun t ↦ α' t *
        ∫ x in (-ψ.R)..ψ.R, |u t x - v t x| * coneCutoff 0 1 2 3 η t x) volume a b := by
    intro η hη hsep a b ψ α'
    have hF_cont : Continuous (fun t : ℝ ↦
        ∫ x in (-ψ.R)..ψ.R, |u t x - v t x| * coneCutoff 0 1 2 3 η t x) := by
      have hβc : Continuous (fun p : ℝ × ℝ ↦ coneCutoff 0 1 2 3 η p.1 p.2) := by
        unfold coneCutoff
        exact ((contDiff_smoothRamp hη).continuous.comp (by fun_prop)).mul
          ((contDiff_smoothRamp hη).continuous.comp (by fun_prop))
      have hprod_cont : Continuous (fun p : ℝ × ℝ ↦
          |u p.1 p.2 - v p.1 p.2| * coneCutoff 0 1 2 3 η p.1 p.2) :=
        ((hu_cont.sub hv_cont).abs).mul hβc
      refine intervalIntegral.continuous_of_dominated_interval
        (bound := fun _ ↦ (2 : ℝ)) ?_ ?_ intervalIntegrable_const ?_
      · intro t
        exact (hprod_cont.comp
          ((continuous_const (y := t)).prodMk continuous_id)).aestronglyMeasurable
      · intro t; refine Eventually.of_forall fun x _ ↦ ?_
        rw [Real.norm_eq_abs, abs_mul, abs_abs,
          abs_of_nonneg (coneCutoff_nonneg hη _ _ _ _ _ _)]
        have hb : |u t x - v t x| ≤ 2 := by
          linarith [abs_sub (u t x) (v t x),
            Real.abs_sin_le_one (x - 2 * t),
            Real.abs_sin_le_one (min (x - 2 * t) 4)]
        have hc1 := coneCutoff_le_one hη 0 1 2 3 t x
        have hc0 := coneCutoff_nonneg hη 0 1 2 3 t x
        calc |u t x - v t x| * coneCutoff 0 1 2 3 η t x
            ≤ 2 * 1 := mul_le_mul hb hc1 hc0 (by norm_num)
          _ = 2 := by ring
      · refine Eventually.of_forall fun x _ ↦ ?_
        have hu_t : Continuous (fun t ↦ u t x) :=
          Real.continuous_sin.comp (continuous_const.sub (continuous_const.mul continuous_id))
        have hv_t : Continuous (fun t ↦ v t x) :=
          hg₂_cont.comp (continuous_const.sub (continuous_const.mul continuous_id))
        have hβ_t : Continuous (fun t ↦ coneCutoff 0 1 2 3 η t x) := by
          unfold coneCutoff
          exact ((contDiff_smoothRamp hη).continuous.comp (by fun_prop)).mul
            ((contDiff_smoothRamp hη).continuous.comp (by fun_prop))
        exact (hu_t.sub hv_t).abs.mul hβ_t
    have hα'_cont : Continuous α' :=
      ((contDiff_timeCutoff hη 1 3).continuous_deriv (by decide)).congr fun t ↦
        (hasDerivAt_timeCutoff_disjoint (t₀ := 1) (t₁ := 3) (t := t) hη hsep).deriv
    exact (hα'_cont.mul hF_cont).intervalIntegrable a b
  have hint_t_kato : ∀ (η : ℝ) (hη : 0 < η), 2 * η < 3 - 1 →
      let ψ := coneTimeTest (T := 5) 1 3 0 1 2 η
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) hη (by norm_num)
      IntervalIntegrable (fun t ↦ ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux (fun z ↦ 2 * z) (v t x) (u t x) * ψ.dx t x)) volume 0 5 := by
    intro η hη _hsep ψ
    have hrew : (fun t : ℝ ↦ ∫ x in (-ψ.R)..ψ.R,
        (kruzkovEntropy (v t x) (u t x) * ψ.dt t x +
          kruzkovEntropyFlux (fun z ↦ 2 * z) (v t x) (u t x) * ψ.dx t x)) =
        fun t : ℝ ↦ ∫ x in Ioc (-ψ.R) ψ.R,
          |u t x - v t x| * (ψ.dt t x + 2 * ψ.dx t x) := by
      funext t
      rw [intervalIntegral.integral_of_le (by linarith [ψ.hR_pos])]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun x _ ↦ ?_
      rw [kruzkovEntropyFlux_linear]; unfold kruzkovEntropy; ring
    rw [hrew, intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 5)]
    have hint_c : Continuous (fun p : ℝ × ℝ ↦
        |u p.1 p.2 - v p.1 p.2| * (ψ.dt p.1 p.2 + 2 * ψ.dx p.1 p.2)) :=
      (hu_cont.sub hv_cont).abs.mul (ψ.continuous_dt.add (continuous_const.mul ψ.continuous_dx))
    have hi_prod : Integrable (fun p : ℝ × ℝ ↦
        |u p.1 p.2 - v p.1 p.2| * (ψ.dt p.1 p.2 + 2 * ψ.dx p.1 p.2))
        ((volume.restrict (Ioc (0 : ℝ) 5)).prod (volume.restrict (Ioc (-ψ.R) ψ.R))) := by
      have hi := hint_c.continuousOn.integrableOn_compact
        (μ := (volume : Measure (ℝ × ℝ)))
        (isCompact_Icc.prod isCompact_Icc (s := Icc (0 : ℝ) 5) (t := Icc (-ψ.R) ψ.R))
      rw [Measure.prod_restrict]
      exact hi.mono_set (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact hi_prod.integral_prod_left
  have hres := (kruzkov_uniqueness_monolithic hu hv hu_meas hv_meas (le_of_lt one_pos)
    (fun _ _ ↦ Real.abs_sin_le_one _) (fun _ _ ↦ Real.abs_sin_le_one _)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hf
    hG_cont hint_t_α hint_t_kato).2 hG_zero
  rw [show (0 - 1 : ℝ) = -1 by norm_num, show (0 + 1 : ℝ) = 1 by norm_num] at hres
  exact hres

end KruzkovMonolithicTests
