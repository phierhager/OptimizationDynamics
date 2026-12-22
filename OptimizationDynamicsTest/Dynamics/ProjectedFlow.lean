/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.ProjectedFlow
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import Mathlib.Tactic.NormNum

/-! # Actual constrained cubic dynamics beyond globally Lipschitz fields -/

noncomputable section

open Filter Function MeasureTheory Metric Set OptimizationDynamics
open OptimizationDynamics.VariationalAnalysis
open scoped Topology

namespace OptimizationDynamicsTest.ProjectedFlow

private def cube (x : ℝ) := x ^ 3

private lemma cube_continuous : Continuous cube := continuous_id.pow 3

private lemma cube_monotone : (SetValuedOperator.ofFunction cube).IsMonotone := by
  intro x y u v hu hv
  change u = x ^ 3 at hu
  change v = y ^ 3 at hv
  subst u
  subst v
  rw [Real.inner_apply]
  have hm : Monotone (fun x : ℝ ↦ x ^ 3) := (show Odd 3 by decide).strictMono_pow.monotone
  rcases le_total x y with hxy | hyx
  · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hm hxy)) (sub_nonpos.mpr hxy)
  · exact mul_nonneg (sub_nonneg.mpr (hm hyx)) (sub_nonneg.mpr hyx)

-- The field lies outside the previously constructed globally Lipschitz ODE regime.
example : ¬ ∃ L : NNReal, LipschitzWith L cube := by
  rintro ⟨L, hL⟩
  let x : ℝ := (L : ℝ) + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hh := hL.dist_le_mul x 0
  have hh' : x ^ 3 ≤ (L : ℝ) * x := by
    simpa only [cube, Real.dist_eq, zero_pow (by decide : 3 ≠ 0), sub_zero,
      abs_pow, abs_of_pos hx] using hh
  rw [pow_succ] at hh'
  have hs := le_of_mul_le_mul_right hh' hx
  dsimp [x] at hs
  nlinarith [L.coe_nonneg, sq_nonneg (L : ℝ)]

private def C : Set ℝ := Icc 1 2

private lemma C_nonempty : C.Nonempty := ⟨1, by norm_num [C]⟩
private lemma C_closed : IsClosed C := isClosed_Icc
private lemma C_convex : Convex ℝ C := convex_Icc 1 2

private def actual (t p : ℝ) :=
  projectedEvolution C_nonempty C_closed C_convex cube_monotone cube_continuous t p

private lemma one_vi : IsVISolution (fun x ↦ innerSL ℝ (cube x)) C 1 := by
  apply isVISolution_innerSL_iff_neg_mem_normalCone.mpr
  refine ⟨by norm_num [C], innerSL_mem_normalCone_iff.mpr ?_⟩
  intro y hy
  rw [Real.inner_apply]
  norm_num [cube]
  linarith [hy.1]

-- The actual path sticks to the lower constraint although the original negative field is nonzero.
example {t : ℝ} (ht : 0 ≤ t) : actual t 1 = 1 :=
  projectedEvolution_fixed_of_vi C_nonempty C_closed C_convex cube_monotone cube_continuous
    one_vi ht

example : -cube 1 ≠ (0 : ℝ) := by norm_num [cube]

example {t : ℝ} (ht : 0 ≤ t) {p : ℝ} (hp : p ∈ C) : actual t p ∈ C :=
  projectedEvolution_mem C_nonempty C_closed C_convex cube_monotone cube_continuous hp ht

example {t p q : ℝ} (hp : p ∈ C) (hq : q ∈ C) :
    dist (actual t p) (actual t q) ≤ dist p q :=
  projectedEvolution_contraction C_nonempty C_closed C_convex cube_monotone cube_continuous hp hq t

example {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hp : p ∈ C) :
    actual (a + b) p = actual a (actual b p) :=
  projectedEvolution_add C_nonempty C_closed C_convex cube_monotone cube_continuous hp ha hb

private lemma velocity_two : metricProjection (posTangentConeAt C (2 : ℝ)) (-cube 2) = -8 := by
  change metricProjection (posTangentConeAt (Icc (1 : ℝ) 2) 2) (-cube 2) = -8
  rw [posTangentConeAt_Icc_right (by norm_num : (1 : ℝ) < 2)]
  norm_num [cube]
  apply (isMetricProjection_metricProjection (s := Iic (0 : ℝ)) ⟨0, by simp⟩
    isClosed_Iic.isComplete (convex_Iic 0)).apply_of_mem
  norm_num

-- The path from the upper endpoint is nonstationary and follows the actual projected equation.
example : ¬ ∀ t ≥ (0 : ℝ), actual t 2 = 2 := by
  intro hconstant
  have hspec := projectedEvolution_spec C_nonempty C_closed C_convex cube_monotone cube_continuous
    (show (2 : ℝ) ∈ C by norm_num [C])
  have hder : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      HasDerivAt (fun r ↦ actual r 2) (-8) t := by
    have hsub : Ioc (0 : ℝ) 1 ⊆ Ioi 0 := fun _ hr ↦ hr.1
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hspec.2.1.2.2,
      ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht htI
    have hval := hconstant t htI.1.le
    change HasDerivAt (fun r ↦ actual r 2)
      (metricProjection (posTangentConeAt C (actual t 2)) (-cube (actual t 2))) t at ht
    rwa [hval, velocity_two] at ht
  have hfalse : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1), False := by
    filter_upwards [hder, ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht htI
    have heq : (fun r ↦ actual r 2) =ᶠ[𝓝 t] fun _ ↦ (2 : ℝ) := by
      filter_upwards [Ioi_mem_nhds htI.1] with r hr
      exact hconstant r hr.le
    have hz := (hasDerivAt_const t (2 : ℝ)).congr_of_eventuallyEq heq
    have hh := ht.unique hz
    norm_num at hh
  have hz := ae_iff.mp hfalse
  norm_num [Measure.restrict_apply_univ] at hz

-- Feasibility is an essential initial-state hypothesis.
example : (0 : ℝ) ∉ C := by norm_num [C]

end OptimizationDynamicsTest.ProjectedFlow
