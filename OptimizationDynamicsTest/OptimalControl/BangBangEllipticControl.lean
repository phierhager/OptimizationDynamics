/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.BangBangEllipticControl
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Tests for bang-bang and directional-sparsity elliptic PDE control -/

@[expose] public section

open MeasureTheory Set OptimizationDynamics.OptimalControl.BangBangEllipticControl

example {ε : ℝ} (hε : 0 < ε) :
    (volume { x : ℝ | x ∈ Icc (0 : ℝ) 1 ∧ |x - 1 / 2| ≤ ε }).toReal ≤ 2 * ε :=
  linear_adjoint_casas_measure hε

example :
    ((-(1 : ℝ) + 1) / 2) ∈ Ioo (-1 : ℝ) 1 ∧
    (0 : ℝ) * ((-(1 : ℝ) + 1) / 2) = (0 : ℝ) * (-1) ∧
    (0 : ℝ) * ((-(1 : ℝ) + 1) / 2) = (0 : ℝ) * 1 ∧
    (-(1 : ℝ) + 1) / 2 ≠ -1 ∧ (-(1 : ℝ) + 1) / 2 ≠ 1 :=
  singular_arc_nonunique_counterexample (a := -1) (b := 1) (by norm_num)

example (p₁ p₂ : ℝ) :
    let op := fun p ↦ OptimizationDynamics.OptimalControl.Sparse.clampBox (-1) 1
      ((2 : ℝ)⁻¹ * OptimizationDynamics.OptimalControl.Sparse.softThresh 1 (-p))
    |op p₁ - op p₂| ≤ (2 : ℝ)⁻¹ * |p₁ - p₂| :=
  bb_softThresh_lipschitz (by norm_num) (by norm_num) (by norm_num) p₁ p₂

open OptimizationDynamics.OptimalControl.Sparse
open scoped ENNReal InnerProductSpace

/-- Concrete `L²([0, 1])` tracking control problem with adjoint `p(x) = 2 (x - 1/2)` and exact
bang-bang minimizer `u*(x) = if x < 1/2 then 1 else -1`, exercising
`casas_elliptic_tracking_growth_kappa1` end-to-end with zero assumed `hbb`. -/
theorem bang_bang_1d_tracking_growth_test :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let S : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ContinuousLinearMap.id ℝ _
    let uStarFn : ℝ → ℝ := fun x ↦ if x < 1 / 2 then 1 else -1
    let ydFn : ℝ → ℝ := fun x ↦ uStarFn x - 2 * (x - 1 / 2)
    have hu_m : MemLp uStarFn 2 μ :=
      MemLp.of_bound
        ((measurable_const.ite (measurableSet_lt measurable_id measurable_const)
          measurable_const).aestronglyMeasurable) 1
        (Filter.Eventually.of_forall fun x ↦ by dsimp [uStarFn]; split_ifs <;> norm_num)
    have hlin_m : MemLp (fun x : ℝ ↦ 2 * (x - 1 / 2)) 2 μ :=
      MemLp.of_bound
        (continuous_const.mul (continuous_id.sub continuous_const)).aestronglyMeasurable 1 (by
          filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [hx.1], by linarith [hx.2]⟩)
    have hy_m : MemLp ydFn 2 μ := hu_m.sub hlin_m
    let uStar : Lp ℝ 2 μ := hu_m.toLp uStarFn
    let yd : Lp ℝ 2 μ := hy_m.toLp ydFn
    (∀ u ∈ boxAdmissible (-1) 1,
      (8 : ℝ)⁻¹ * (∫ x, |u x - uStar x| ∂μ) ^ 2 + (1 / 2 : ℝ) * ‖u - uStar‖ ^ 2 ≤
        sparseObj S yd 0 0 u - sparseObj S yd 0 0 uStar) ∧
    (∀ u ∈ boxAdmissible (-1) 1, sparseObj S yd 0 0 u ≤ sparseObj S yd 0 0 uStar → u = uStar) := by
  intro μ S uStarFn ydFn hu_m _ hy_m uStar yd
  have huStar_adm : uStar ∈ boxAdmissible (-1) 1 := by
    filter_upwards [MemLp.coeFn_toLp hu_m] with x hx
    change uStar x ∈ Icc (-1 : ℝ) 1; rw [hx]; dsimp [uStarFn]; split_ifs <;> norm_num
  have hp_ae : ∀ᵐ x ∂μ, (sparseAdjoint S yd uStar) x = 2 * (x - 1 / 2) := by
    have hadj : sparseAdjoint S yd uStar = uStar - yd := by
      apply ext_inner_right ℝ; intro w
      simp [sparseAdjoint, S, ContinuousLinearMap.adjoint_id]
    rw [hadj]
    filter_upwards [Lp.coeFn_sub uStar yd, MemLp.coeFn_toLp hu_m, MemLp.coeFn_toLp hy_m]
      with x hsub h1 h2
    rw [hsub, Pi.sub_apply, h1, h2]; dsimp [ydFn]; ring
  have hmin : ∀ v ∈ boxAdmissible (-1) 1, sparseObj S yd 0 0 uStar ≤ sparseObj S yd 0 0 v := by
    intro v hv
    have hexp := sparseObj_exact_expansion S yd 0 0 uStar v
    have hvi : 0 ≤ ⟪sparseAdjoint S yd uStar, v - uStar⟫_ℝ := by
      rw [L2.inner_def]
      refine integral_nonneg_of_ae ?_
      filter_upwards [hp_ae, Lp.coeFn_sub v uStar, MemLp.coeFn_toLp hu_m, hv]
        with x hpx hsub hux hvx
      change 0 ≤ ⟪(sparseAdjoint S yd uStar) x, (v - uStar) x⟫_ℝ
      rw [hpx, hsub, Pi.sub_apply, hux, RCLike.inner_apply, conj_trivial]
      dsimp [uStarFn]; split_ifs with hlt
      · exact mul_nonneg_of_nonpos_of_nonpos (by linarith [hvx.2]) (by linarith)
      · exact mul_nonneg (by linarith [hvx.1]) (by linarith [not_lt.mp hlt])
    linarith [hexp, hvi, sq_nonneg ‖S (v - uStar)‖]
  have hmeas : ∀ ε : ℝ, 0 < ε →
      (μ { x | |(sparseAdjoint S yd uStar) x| ≤ ε }).toReal ≤ 1 * ε := fun ε hε ↦ by
    have heq : μ { x | |(sparseAdjoint S yd uStar) x| ≤ ε } =
        μ { x | |2 * (x - 1 / 2)| ≤ ε } :=
      measure_congr (by filter_upwards [hp_ae] with x hx; simp [hx])
    rw [heq, one_mul]
    have hsub : { x : ℝ | |2 * (x - 1 / 2)| ≤ ε } ⊆ Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2) :=
      fun x hx ↦ by
        have := abs_le.mp (show |2 * (x - 1 / 2)| ≤ ε from hx)
        exact ⟨by linarith, by linarith⟩
    have hvol : μ { x | |2 * (x - 1 / 2)| ≤ ε } ≤ volume (Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2)) :=
      (Measure.restrict_apply_le _ _).trans (measure_mono hsub)
    calc (μ { x | |2 * (x - 1 / 2)| ≤ ε }).toReal
        ≤ (volume (Icc (1 / 2 - ε / 2) (1 / 2 + ε / 2))).toReal :=
            ENNReal.toReal_mono (by simp [Real.volume_Icc]) hvol
      _ = ε := by rw [Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have ⟨hg, hu⟩ := casas_elliptic_tracking_growth_kappa1 S yd (a := -1) (b := 1) (C := 1)
    (by norm_num) zero_lt_one huStar_adm hmin hmeas
  refine ⟨fun u hmem ↦ ?_, hu⟩
  have h := hg u hmem
  norm_num [S] at h ⊢
  exact h
