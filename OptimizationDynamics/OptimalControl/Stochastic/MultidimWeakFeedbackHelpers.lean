/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.PSeries
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
public import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple
public import OptimizationDynamics.Probability.Multidim.NonautonomousSDE
import OptimizationDynamics.OptimalControl.Stochastic.MultidimDynkin
import OptimizationDynamics.OptimalControl.Stochastic.MultidimRelaxedAvg

/-! # Auxiliary Moment and Girsanov Itô-Shift Lemmas (`16.08`)

This module supplies the radial fourth-moment cutoff `radialFourthCutoff`, the uniform SDE
fourth-moment estimate `sde_fourth_moment_bound`, and the Girsanov Itô-integral shift identity
`girsanov_ito_shift_ae` used by `MultidimWeakFeedback`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section WeakFeedbackHelpers

set_option maxHeartbeats 800000 in
-- needed for chained HasFDerivAt and operator-norm bounds in radialFourthCutoff
/-- Smooth bounded radial fourth-moment cutoff
`f_R(x) = ((1 + ‖x‖²) / (1 + ‖x‖² / R²))²` for `R ≥ 1`.
Pointwise `1 ≤ f_R(x) ≤ R⁴`, `f_R(x) ↑ (1 + ‖x‖²)²` as `R → ∞`, and
`½ D²f_R(x)[h, h] ≤ (6 q_R(x) / v_R(x)²) ‖h‖²` uniformly in `R ≥ 1`. -/
def radialFourthCutoff (d : ℕ) (R : ℝ) (hR : 1 ≤ R) : MultiItoSmoothData d :=
  let ε : ℝ := R⁻¹ ^ 2
  let α : ℝ := 1 - ε
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hε_pos : 0 < ε := by positivity
  have hε_le : ε ≤ 1 := by
    have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    nlinarith [inv_nonneg.mpr hR_pos.le]
  have hα_nn : 0 ≤ α := sub_nonneg.mpr hε_le
  have hα_le : α ≤ 1 := by linarith
  let v (x : MultiState d) : ℝ := 1 + ε * ‖x‖ ^ 2
  let q (x : MultiState d) : ℝ := R ^ 2 * (1 - α * (v x)⁻¹)
  let f (x : MultiState d) : ℝ := (q x) ^ 2
  let innerCLM : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ) :=
    { toFun := innerSL ℝ
      map_add' := map_add (innerSL ℝ)
      map_smul' := fun r x ↦ by
        ext y; simp [innerSL_apply_apply]
      cont := (innerSL ℝ).continuous }
  let lin (x : MultiState d) : MultiState d →L[ℝ] ℝ := innerCLM x
  let dq (x : MultiState d) : MultiState d →L[ℝ] ℝ :=
    (2 * α / (v x) ^ 2) • lin x
  let d2q (x : MultiState d) : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ) :=
    (2 * α / (v x) ^ 2) • innerCLM -
    (8 * α * ε / (v x) ^ 3) • (lin x).smulRight (lin x)
  let fx (x : MultiState d) : MultiState d →L[ℝ] ℝ := (2 * q x) • dq x
  let fxx (x : MultiState d) : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ) :=
    (2 : ℝ) • (dq x).smulRight (dq x) + (2 * q x) • d2q x
  have hv_ge (x : MultiState d) : 1 ≤ v x := by
    dsimp only [v]; linarith [mul_nonneg hε_pos.le (sq_nonneg ‖x‖)]
  have hv_pos (x : MultiState d) : 0 < v x := lt_of_lt_of_le zero_lt_one (hv_ge x)
  have hv_cont : Continuous v := continuous_const.add (continuous_const.mul (continuous_norm.pow 2))
  have hq_cont : Continuous q :=
    continuous_const.mul (continuous_const.sub (continuous_const.mul
      (hv_cont.inv₀ fun x ↦ (hv_pos x).ne')))
  have hlin_cont : Continuous lin := innerCLM.continuous
  have hlin_norm (x : MultiState d) : ‖lin x‖ = ‖x‖ := innerSL_apply_norm ℝ x
  have hq_le (x : MultiState d) : 0 ≤ q x ∧ q x ≤ R ^ 2 := by
    have hinv_nn : 0 ≤ (v x)⁻¹ := inv_nonneg.mpr (hv_pos x).le
    have hinv_le : (v x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (hv_ge x)
    have h1 : α * (v x)⁻¹ ≤ 1 := (mul_le_mul_of_nonneg_left hinv_le hα_nn).trans (by linarith)
    exact ⟨mul_nonneg (sq_nonneg R) (sub_nonneg.mpr h1),
      by have : 0 ≤ α * (v x)⁻¹ := mul_nonneg hα_nn hinv_nn; nlinarith [sq_nonneg R]⟩
  have hxv_bd (x : MultiState d) : ‖x‖ / v x ≤ R := by
    rw [div_le_iff₀ (hv_pos x)]
    have hsq := sq_nonneg (R⁻¹ * ‖x‖ - 1)
    have hmul : 2 * R⁻¹ * ‖x‖ ≤ 1 + ε * ‖x‖ ^ 2 := by
      have hsq' : (R⁻¹ * ‖x‖) ^ 2 - 2 * R⁻¹ * ‖x‖ + 1 ≥ 0 := by nlinarith [hsq]
      dsimp only [ε]; rw [mul_pow] at hsq'; linarith
    have := mul_le_mul_of_nonneg_left hmul hR_pos.le
    have hcancel : R * (2 * R⁻¹ * ‖x‖) = 2 * ‖x‖ := by field_simp [hR_pos.ne']
    rw [hcancel] at this; dsimp only [v]; linarith [norm_nonneg x]
  have h_hd_norm_sq (x : MultiState d) : HasFDerivAt (fun y : MultiState d ↦ ‖y‖ ^ 2)
      ((2 : ℝ) • lin x) x := by
    have h1 : HasFDerivAt (fun y : MultiState d ↦ ⟪y, y⟫)
        ((lin x) + (lin x)) x := by
      have hi := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
      refine hi.congr_fderiv ?_
      ext h
      simp [lin, innerCLM, innerSL_apply_apply, real_inner_comm]
    simpa [real_inner_self_eq_norm_sq, two_smul] using h1
  have h_hd_v (x : MultiState d) : HasFDerivAt v ((2 * ε) • lin x) x := by
    have h1 := (h_hd_norm_sq x).const_mul ε |>.const_add 1
    simpa [v, smul_smul, mul_comm, mul_left_comm, mul_assoc] using h1
  have h_hd_vinv (x : MultiState d) :
      HasFDerivAt (fun y ↦ (v y)⁻¹) ((-(2 * ε / (v x) ^ 2)) • lin x) x := by
    have h1 := (hasDerivAt_inv (hv_pos x).ne').comp_hasFDerivAt x (h_hd_v x)
    refine h1.congr_fderiv ?_
    ext h; simp [smul_eq_mul]; ring
  have h_hd_q (x : MultiState d) : HasFDerivAt q (dq x) x := by
    have h1 := ((h_hd_vinv x).const_mul α).const_sub 1 |>.const_mul (R ^ 2)
    convert h1 using 1; ext h
    simp only [dq, FunLike.coe_smul, Pi.smul_apply, neg_apply, smul_eq_mul]
    have hR2ε : R ^ 2 * ε = 1 := by dsimp only [ε]; field_simp [hR_pos.ne']
    calc (2 * α / (v x) ^ 2) * (lin x h)
        = (R ^ 2 * ε) * ((2 * α / (v x) ^ 2) * (lin x h)) := by rw [hR2ε, one_mul]
      _ = R ^ 2 * -(α * (-(2 * ε / (v x) ^ 2) * (lin x h))) := by ring
  have h_hd_dq (x : MultiState d) : HasFDerivAt dq (d2q x) x := by
    have hcoef : HasFDerivAt (fun y ↦ 2 * α / (v y) ^ 2)
        ((-(8 * α * ε / (v x) ^ 3)) • lin x) x := by
      have h1 : HasFDerivAt (fun y ↦ (v y)⁻¹ ^ 2)
          ((2 * (v x)⁻¹) • ((-(2 * ε / (v x) ^ 2)) • lin x)) x := by
        convert (h_hd_vinv x).pow 2 using 1
        ext h; simp [smul_eq_mul]
      have h2 := h1.const_mul (2 * α)
      convert h2 using 1
      · ext y; simp [div_eq_mul_inv, inv_pow]
      · ext h; simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
        field_simp [(hv_pos x).ne']; ring
    have hlin_fd : HasFDerivAt lin innerCLM x := innerCLM.hasFDerivAt
    have hprod := hcoef.smul hlin_fd
    convert hprod using 1
    ext h k
    simp only [d2q, FunLike.coe_sub, FunLike.coe_smul,
      Pi.sub_apply, Pi.smul_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    ring
  have hsmr_cont : Continuous (fun p : (MultiState d →L[ℝ] ℝ) × (MultiState d →L[ℝ] ℝ) ↦
      p.1.smulRight p.2) :=
    (ContinuousLinearMap.smulRightL ℝ (MultiState d) (MultiState d →L[ℝ] ℝ)).continuous₂
  have hdq_cont : Continuous dq :=
    (continuous_const.div (hv_cont.pow 2) fun x ↦ pow_ne_zero 2 (hv_pos x).ne').smul hlin_cont
  have hd2q_cont : Continuous d2q :=
    ((continuous_const.div (hv_cont.pow 2) fun x ↦ pow_ne_zero 2 (hv_pos x).ne').smul
      continuous_const).sub
    ((continuous_const.div (hv_cont.pow 3) fun x ↦ pow_ne_zero 3 (hv_pos x).ne').smul
      (hsmr_cont.comp (hlin_cont.prodMk hlin_cont)))
  have hfx_cont : Continuous fx := (continuous_const.mul hq_cont).smul hdq_cont
  have hfxx_cont : Continuous fxx :=
    have h1 : Continuous fun x ↦ (2 : ℝ) • (dq x).smulRight (dq x) :=
      (hsmr_cont.comp (hdq_cont.prodMk hdq_cont)).const_smul (2 : ℝ)
    have h2 : Continuous fun x ↦ (2 * q x) • d2q x :=
      (continuous_const.mul hq_cont).smul hd2q_cont
    h1.add h2
  have hdq_bd (x : MultiState d) : ‖dq x‖ ≤ 2 * R := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), hlin_norm]
    have h1 : ‖x‖ / (v x) ^ 2 ≤ R :=
      (div_le_div_of_nonneg_left (norm_nonneg x) (hv_pos x)
        (by nlinarith [hv_ge x])).trans (hxv_bd x)
    calc 2 * α / (v x) ^ 2 * ‖x‖ = 2 * α * (‖x‖ / (v x) ^ 2) := by ring
      _ ≤ 2 * 1 * R := mul_le_mul (by linarith) h1 (by positivity) (by norm_num)
      _ = 2 * R := by ring
  have hd2q_bd (x : MultiState d) : ‖d2q x‖ ≤ 10 := by
    refine (norm_sub_le _ _).trans ?_
    have h1 : ‖(2 * α / (v x) ^ 2) • innerCLM‖ ≤ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h_op : ‖innerCLM‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
          simp [innerCLM, innerSL_apply_norm]
      have h_c : 2 * α / (v x) ^ 2 ≤ 2 :=
        (div_le_self (by linarith) (by nlinarith [hv_ge x])).trans (by linarith)
      exact (mul_le_mul h_c h_op (norm_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 : ‖(8 * α * ε / (v x) ^ 3) • (lin x).smulRight (lin x)‖ ≤ 8 := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity),
        ContinuousLinearMap.norm_smulRight_apply, hlin_norm]
      have h_ev : ε * ‖x‖ ^ 2 ≤ v x := by dsimp only [v]; linarith
      have h_c : ε * (‖x‖ * ‖x‖) / (v x) ^ 3 ≤ 1 := by
        rw [div_le_one (pow_pos (hv_pos x) 3)]
        calc ε * (‖x‖ * ‖x‖) = ε * ‖x‖ ^ 2 := by ring
          _ ≤ v x := h_ev
          _ ≤ (v x) ^ 3 := by nlinarith [hv_ge x]
      calc 8 * α * ε / (v x) ^ 3 * (‖x‖ * ‖x‖)
          = 8 * α * (ε * (‖x‖ * ‖x‖) / (v x) ^ 3) := by ring
        _ ≤ 8 * 1 * 1 := mul_le_mul (by linarith) h_c (by positivity) (by norm_num)
        _ = 8 := by ring
    linarith
  let B : ℝ := 28 * R ^ 3
  have hB_nn : 0 ≤ B := by positivity
  { f := fun _ x ↦ f x
    ft := fun _ _ ↦ 0
    fx := fun _ x ↦ fx x
    fxx := fun _ x ↦ fxx x
    hasDerivAt_t := fun _ x ↦ hasDerivAt_const _ _
    hasFDerivAt_x := fun _ x ↦ by
      have h := (h_hd_q x).pow 2
      simpa [f, fx, smul_smul, mul_comm, mul_left_comm, mul_assoc] using h
    hasFDerivAt_xx := fun _ x ↦ by
      have h1 := ((h_hd_q x).const_mul 2).smul (h_hd_dq x)
      convert h1 using 1
      ext h k
      simp only [fxx, add_apply, smul_apply,
        ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
    continuous_ft := continuous_const
    continuous_fx := hfx_cont.comp continuous_snd
    continuous_fxx := hfxx_cont.comp continuous_snd
    bound := B
    bound_nonneg := hB_nn
    ft_bound := fun _ _ ↦ by simpa using hB_nn
    fx_bound := fun _ x ↦ by
      dsimp only [fx]
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (hq_le x).1)]
      have h1 : 2 * q x * ‖dq x‖ ≤ 2 * R ^ 2 * (2 * R) :=
        mul_le_mul (by linarith [(hq_le x).2]) (hdq_bd x) (norm_nonneg _) (by positivity)
      exact h1.trans (by dsimp only [B]; nlinarith [sq_nonneg R])
    fxx_bound := fun _ x ↦ by
      dsimp only [fxx]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖(2 : ℝ) • (dq x).smulRight (dq x)‖ ≤ 8 * R ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
          ContinuousLinearMap.norm_smulRight_apply]
        have := mul_le_mul (hdq_bd x) (hdq_bd x) (norm_nonneg _) (by positivity)
        linarith
      have h2 : ‖(2 * q x) • d2q x‖ ≤ 20 * R ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) (hq_le x).1)]
        have := mul_le_mul (by linarith [(hq_le x).2] : 2 * q x ≤ 2 * R ^ 2) (hd2q_bd x)
          (norm_nonneg _) (by positivity)
        linarith
      have hR23 : R ^ 2 ≤ R ^ 3 := by nlinarith [sq_nonneg R]
      dsimp only [B]; linarith }

lemma radialFourthCutoff_val_eq {d : ℕ} (R : ℝ) (hR : 1 ≤ R) (t : ℝ)
    (x : MultiState d) :
    (radialFourthCutoff d R hR).f t x = ((1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) ^ 2 := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hv_pos : 0 < 1 + R⁻¹ ^ 2 * ‖x‖ ^ 2 := by positivity
  dsimp only [radialFourthCutoff]
  congr 1; field_simp [hR_pos.ne', hv_pos.ne']; ring

lemma radialFourthCutoff_val_bounds {d : ℕ} (R : ℝ) (hR : 1 ≤ R) (t : ℝ)
    (x : MultiState d) :
    1 ≤ (radialFourthCutoff d R hR).f t x ∧
    (radialFourthCutoff d R hR).f t x ≤ (1 + ‖x‖ ^ 2) ^ 2 ∧
    (radialFourthCutoff d R hR).f t x ≤ R ^ 4 := by
  rw [radialFourthCutoff_val_eq]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hε_le : R⁻¹ ^ 2 ≤ 1 := by
    have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    nlinarith [inv_nonneg.mpr hR_pos.le]
  have hv_pos : 0 < 1 + R⁻¹ ^ 2 * ‖x‖ ^ 2 := by positivity
  have hv_ge : 1 ≤ 1 + R⁻¹ ^ 2 * ‖x‖ ^ 2 := by linarith [mul_nonneg (sq_nonneg R⁻¹) (sq_nonneg ‖x‖)]
  have hq_ge : 1 ≤ (1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) := by
    rw [one_le_div hv_pos]; nlinarith [sq_nonneg ‖x‖]
  have hq_le1 : (1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) ≤ 1 + ‖x‖ ^ 2 :=
    div_le_self (by positivity) hv_ge
  have hq_leR : (1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) ≤ R ^ 2 := by
    rw [div_le_iff₀ hv_pos]
    have h1 : R ^ 2 * (R⁻¹ ^ 2 * ‖x‖ ^ 2) = ‖x‖ ^ 2 := by field_simp [hR_pos.ne']
    nlinarith [sq_nonneg (R - 1), hR]
  refine ⟨by nlinarith, pow_le_pow_left₀ (by positivity) hq_le1 2, ?_⟩
  have := pow_le_pow_left₀ (by positivity) hq_leR 2
  linarith [show (R ^ 2) ^ 2 = R ^ 4 by ring]

lemma radialFourthCutoff_hess_le {d : ℕ} (R : ℝ) (hR : 1 ≤ R) (t : ℝ)
    (x h : MultiState d) :
    (1 / 2 : ℝ) * ∑ a : Fin d, ∑ b' : Fin d,
        (radialFourthCutoff d R hR).fxx t x (basisVec d a) (basisVec d b') * h a * h b' ≤
      6 * ((1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) ^ 2 * ‖h‖ ^ 2 := by
  have hsum_eq : ∑ a : Fin d, ∑ b' : Fin d,
      (radialFourthCutoff d R hR).fxx t x (basisVec d a) (basisVec d b') * h a * h b' =
      (radialFourthCutoff d R hR).fxx t x h h := by
    have hh : h = ∑ a : Fin d, (h a) • basisVec d a := by
      ext i
      simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
        smul_eq_mul, basisVec, PiLp.single_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    conv_rhs => rw [hh]
    simp only [map_sum, map_smul, sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b' _ ↦ by ring
  rw [hsum_eq]
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  let ε : ℝ := R⁻¹ ^ 2
  let α : ℝ := 1 - ε
  let v : ℝ := 1 + ε * ‖x‖ ^ 2
  let q : ℝ := (1 + ‖x‖ ^ 2) / v
  have hv_ge : 1 ≤ v := by
    dsimp only [v, ε]; linarith [mul_nonneg (sq_nonneg R⁻¹) (sq_nonneg ‖x‖)]
  have hv_pos : 0 < v := lt_of_lt_of_le zero_lt_one hv_ge
  have hε_le : ε ≤ 1 := by
    have : R⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hR
    dsimp only [ε]; nlinarith [inv_nonneg.mpr hR_pos.le]
  have hα_nn : 0 ≤ α := sub_nonneg.mpr hε_le
  have hα_le : α ≤ 1 := by dsimp only [α]; linarith [sq_nonneg R⁻¹]
  have hq_eq : R ^ 2 * (1 - α * v⁻¹) = q := by
    dsimp only [q, α, v, ε]; field_simp [hR_pos.ne', hv_pos.ne']; ring
  have hq_nn : 0 ≤ q := by dsimp only [q]; positivity
  have heval : (1 / 2 : ℝ) * (radialFourthCutoff d R hR).fxx t x h h =
      (2 * α / v ^ 2 * ⟪x, h⟫) ^ 2 +
      q * (2 * α / v ^ 2 * ‖h‖ ^ 2 - 8 * α * ε / v ^ 3 * ⟪x, h⟫ ^ 2) := by
    dsimp only [radialFourthCutoff]
    simp only [add_apply, sub_apply, smul_apply,
      ContinuousLinearMap.smulRight_apply, smul_eq_mul,
      ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
      innerSL_apply_apply, real_inner_self_eq_norm_sq]
    rw [show R ^ 2 * (1 - (1 - R⁻¹ ^ 2) * (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)⁻¹) = q from hq_eq]
    dsimp only [α, v, ε]; ring
  rw [heval]
  have hdrop : 0 ≤ q * (8 * α * ε / v ^ 3 * ⟪x, h⟫ ^ 2) := by
    dsimp only [ε]; positivity
  have hterm0 : q * (2 * α / v ^ 2 * ‖h‖ ^ 2 - 8 * α * ε / v ^ 3 * ⟪x, h⟫ ^ 2) ≤
      q * (2 * α / v ^ 2 * ‖h‖ ^ 2) := by linarith [hdrop]
  have hcs : ⟪x, h⟫ ^ 2 ≤ (1 + ‖x‖ ^ 2) * ‖h‖ ^ 2 := by
    have h1 := real_inner_mul_inner_self_le x h
    have h2 : ⟪x, h⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖h‖ ^ 2 := by
      simpa [real_inner_self_eq_norm_sq, sq] using h1
    linarith [sq_nonneg ‖h‖]
  have hterm1 : (2 * α / v ^ 2 * ⟪x, h⟫) ^ 2 ≤ 4 * q / v ^ 2 * ‖h‖ ^ 2 := by
    have hα2 : α ^ 2 ≤ 1 := by nlinarith
    have hq_v : 1 + ‖x‖ ^ 2 = q * v := by dsimp only [q]; field_simp [hv_pos.ne']
    calc (2 * α / v ^ 2 * ⟪x, h⟫) ^ 2
        = 4 * α ^ 2 / v ^ 4 * ⟪x, h⟫ ^ 2 := by ring
      _ ≤ 4 * 1 / v ^ 4 * ((1 + ‖x‖ ^ 2) * ‖h‖ ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) hcs
            (sq_nonneg _) (by positivity)
      _ = 4 * q / v ^ 3 * ‖h‖ ^ 2 := by rw [hq_v]; field_simp [hv_pos.ne']
      _ ≤ 4 * q / v ^ 2 * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_left (by positivity) (by positivity) (by nlinarith)) (sq_nonneg _)
  have hterm2 : q * (2 * α / v ^ 2 * ‖h‖ ^ 2) ≤ 2 * q / v ^ 2 * ‖h‖ ^ 2 := by
    have : 2 * α / v ^ 2 ≤ 2 / v ^ 2 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    calc q * (2 * α / v ^ 2 * ‖h‖ ^ 2) = q * (2 * α / v ^ 2) * ‖h‖ ^ 2 := by ring
      _ ≤ q * (2 / v ^ 2) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this hq_nn) (sq_nonneg _)
      _ = 2 * q / v ^ 2 * ‖h‖ ^ 2 := by ring
  calc (2 * α / v ^ 2 * ⟪x, h⟫) ^ 2 +
        q * (2 * α / v ^ 2 * ‖h‖ ^ 2 - 8 * α * ε / v ^ 3 * ⟪x, h⟫ ^ 2)
      ≤ 4 * q / v ^ 2 * ‖h‖ ^ 2 + 2 * q / v ^ 2 * ‖h‖ ^ 2 := add_le_add hterm1 (hterm0.trans hterm2)
    _ = 6 * q / v ^ 2 * ‖h‖ ^ 2 := by ring

set_option maxHeartbeats 800000 in
-- needed to assemble Dynkin's formula and Gronwall bounds for the fourth-moment cutoff
/-- Uniform fourth-moment bound `𝔼[(1 + ‖X_t‖²)²] ≤ (1 + ‖x₀‖²)² exp(K T)` for any driftless
Lipschitz multidimensional SDE via `radialFourthCutoff`, `multidim_controlled_dynkin_td`,
`multidim_integral_gronwall_le`, and Fatou's lemma. -/
theorem sde_fourth_moment_bound {d m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsOrthogonalFilteredBrownian W ℱ P)
    (T : ℝ≥0) (σ : ℝ≥0 → MultiState d → Fin m → MultiState d) {Lσ Mσ : ℝ≥0}
    (hσ_lip : ∀ t j, LipschitzWith Lσ (fun x ↦ σ t x j))
    (hσ_bd : ∀ t ≤ T, ∀ j, ‖σ t 0 j‖ ≤ (Mσ : ℝ))
    (D₀ : NonautonomousMultiSDEData ℱ P d m)
    (hD₀_drift : ∀ t ω x a, D₀.drift t ω x a = 0)
    (hD₀_diff : ∀ t ≤ T, ∀ ω x j, D₀.diff t ω x j = σ t x j)
    (x₀ : MultiState d) {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 P ℱ T} {HZ : Fin d → Fin m → PredictableL2 P ℱ T}
    (hX : IsMultiSDESolution hW T D₀ (fun _ ↦ x₀) X bZ HZ) :
    let K : ℝ := 12 * (m : ℝ) * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2)
    ∀ t ≤ T, ∫⁻ ω, ENNReal.ofReal ((1 + ‖X t ω‖ ^ 2) ^ 2) ∂P ≤
      ENNReal.ofReal ((1 + ‖x₀‖ ^ 2) ^ 2 * Real.exp (K * (t : ℝ))) := by
  intro K t ht
  let C_det : ControlledMultiSDEData ℱ P d m ℝ :=
    { drift := fun t ω x _ ↦ D₀.drift t ω x
      diff := fun t ω x _ j ↦ D₀.diff t ω x j
      driftLip := D₀.driftLip
      diffLip := D₀.diffLip
      drift_lipschitz := fun t ω _ ↦ D₀.drift_lipschitz t ω
      diff_lipschitz := fun t ω _ j ↦ D₀.diff_lipschitz t ω j
      drift_predictable := fun hX' _ ↦ D₀.drift_predictable hX'
      diff_predictable := fun hX' _ j ↦ D₀.diff_predictable hX' j
      drift_zero_memLp := fun T' _ _ ↦ D₀.drift_zero_memLp T'
      diff_zero_memLp := fun T' _ _ j ↦ D₀.diff_zero_memLp T' j }
  let u0 : AdmissibleControl ℱ ℝ (fun _ _ ↦ (Set.univ : Set ℝ)) :=
    ⟨fun _ _ ↦ 0, stronglyMeasurable_const, fun _ _ ↦ Set.mem_univ 0⟩
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have h_R_bd (R : ℝ) (hR : 1 ≤ R) :
      ∫ ω, (radialFourthCutoff d R hR).f (t : ℝ) (X t ω) ∂P ≤
        (1 + ‖x₀‖ ^ 2) ^ 2 * Real.exp (K * (t : ℝ)) := by
    have h_gen_fn : ∀ (F : MultiItoSmoothData d),
        (∀ s : ℝ≥0, ∀ x : MultiState d, 0 ≤ F.f (s : ℝ) x ∧ F.f (s : ℝ) x ≤ R ^ 4) →
        (∀ r : ℝ≥0, r ≤ T → ∀ x : MultiState d,
          F.ft (r : ℝ) x = 0 ∧
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (r : ℝ) x (basisVec d a) (basisVec d b') * σ r x j a * σ r x j b' ≤
            K * F.f (r : ℝ) x) →
        F.f 0 x₀ ≤ (1 + ‖x₀‖ ^ 2) ^ 2 →
        ∫ ω, F.f (t : ℝ) (X t ω) ∂P ≤ (1 + ‖x₀‖ ^ 2) ^ 2 * Real.exp (K * (t : ℝ)) := by
      intro F hF_bd_pt hF_gen hF0_le
      let g (s : ℝ≥0) : ℝ := ∫ ω, F.f (s : ℝ) (X s ω) ∂P
      have hg_meas : AEStronglyMeasurable g (timeMeasureT T) :=
        (F.continuous_f.comp_stronglyMeasurable
          ((continuous_fst_stronglyPredictable ℱ).prodMk hX.predictable)
          |>.mono ℱ.predictable_le_prod).integral_prod_right.aestronglyMeasurable
      have h_gr := multidim_integral_gronwall_le (T := T) (f := g)
        (α := (1 + ‖x₀‖ ^ 2) ^ 2) (K := K) (B := R ^ 4)
        (sq_nonneg _) hK_nn (by positivity)
        (fun s _ ↦ integral_nonneg fun ω ↦ (hF_bd_pt s (X s ω)).1)
        (fun s _ ↦ (integral_mono_of_nonneg (ae_of_all _ fun ω ↦ (hF_bd_pt s (X s ω)).1)
          (integrable_const (R ^ 4)) (ae_of_all _ fun ω ↦ (hF_bd_pt s (X s ω)).2)).trans
          (by simp [probReal_univ]))
        hg_meas
        (fun s hs ↦ by
          have hdyn := multidim_controlled_dynkin_td hW T F C_det u0
            stronglyMeasurable_const (memLp_const x₀) hX bot_le hs
          have h0_eq : ∀ᵐ ω ∂P, X 0 ω = x₀ := by
            filter_upwards [hX.equation] with ω hω
            have h := hω 0 bot_le
            have h0 := multiItoIntegralAt_zero hW T HZ ω
            have hd0 : multiDriftProcess T ℱ bZ 0 ω = 0 := by
              ext a; simp [multiDriftProcess, scalarDriftMod, scalarDriftSimple_zero,
                tendsto_const_nhds.limUnder_eq]
            rw [h, multiItoProcess, h0, hd0, add_zero, add_zero]
          have hF_i (r : ℝ≥0) : Integrable (fun ω ↦ F.f (r : ℝ) (X r ω)) P :=
            Integrable.of_bound
              ((F.continuous_f.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
                ((hX.predictable.mono ℱ.predictable_le_prod).comp_measurable
                  (measurable_const.prodMk measurable_id))).aestronglyMeasurable
              (R ^ 4) (ae_of_all _ fun ω ↦ by
                rw [Real.norm_of_nonneg (hF_bd_pt r (X r ω)).1]; exact (hF_bd_pt r (X r ω)).2)
          have h_lhs : ∫ ω, (F.f (s : ℝ) (X s ω) - F.f (0 : ℝ) (X 0 ω)) ∂P = g s - F.f 0 x₀ := by
            rw [integral_sub (f := fun ω ↦ F.f (s : ℝ) (X s ω))
              (g := fun ω ↦ F.f (0 : ℝ) (X 0 ω)) (hF_i s) (hF_i 0)]
            exact congrArg (g s - ·) ((integral_congr_ae (h0_eq.mono fun ω hω ↦ by rw [hω])).trans
              (by simp [probReal_univ]))
          have h_rhs_prod : Integrable (fun z : ℝ≥0 × Ω ↦ K * F.f (z.1 : ℝ) (X z.1 z.2))
              ((timeMeasure.restrict (Ioc 0 s)).prod P) := by
            have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) s)) :=
              ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
            exact Integrable.of_bound
              (stronglyMeasurable_const.mul (F.continuous_f.comp_stronglyMeasurable
                ((continuous_fst_stronglyPredictable ℱ |>.mono ℱ.predictable_le_prod).prodMk
                  (hX.predictable.mono ℱ.predictable_le_prod)))).aestronglyMeasurable
              (K * R ^ 4) (ae_of_all _ fun z ↦ by
                rw [Real.norm_of_nonneg (mul_nonneg hK_nn (hF_bd_pt z.1 (X z.1 z.2)).1)]
                exact mul_le_mul_of_nonneg_left (hF_bd_pt z.1 (X z.1 z.2)).2 hK_nn)
          have h_rhs_le : ∫ ω, ∫ r in Ioc (0 : ℝ≥0) s,
                (F.ft (r : ℝ) (X r ω) +
                  (∑ a : Fin d, F.fx (r : ℝ) (X r ω) (basisVec d a) *
                    C_det.drift r ω (X r ω) (u0.control r ω) a) +
                  (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
                    F.fxx (r : ℝ) (X r ω) (basisVec d a) (basisVec d b') *
                      C_det.diff r ω (X r ω) (u0.control r ω) j a *
                      C_det.diff r ω (X r ω) (u0.control r ω) j b') ∂timeMeasure ∂P ≤
              K * ∫ r in Ioc (0 : ℝ≥0) s, g r ∂timeMeasure := by
            have h_pw_le : ∀ ω, ∀ r ∈ Ioc (0 : ℝ≥0) s,
                (F.ft (r : ℝ) (X r ω) +
                  (∑ a : Fin d, F.fx (r : ℝ) (X r ω) (basisVec d a) *
                    C_det.drift r ω (X r ω) (u0.control r ω) a) +
                  (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
                    F.fxx (r : ℝ) (X r ω) (basisVec d a) (basisVec d b') *
                      C_det.diff r ω (X r ω) (u0.control r ω) j a *
                      C_det.diff r ω (X r ω) (u0.control r ω) j b') ≤
                K * F.f (r : ℝ) (X r ω) := fun ω r hr ↦ by
              have ⟨hft, hgen⟩ := hF_gen r (hr.2.trans hs) (X r ω)
              have hdr : ∀ a, C_det.drift r ω (X r ω) (u0.control r ω) a = 0 := fun a ↦
                hD₀_drift r ω (X r ω) a
              have hdf : ∀ j, C_det.diff r ω (X r ω) (u0.control r ω) j = σ r (X r ω) j := fun j ↦
                hD₀_diff r (hr.2.trans hs) ω (X r ω) j
              simp only [hft, hdr, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hdf]
              exact hgen
            have h_in_i (ω : Ω) : IntegrableOn (fun r : ℝ≥0 ↦ K * F.f (r : ℝ) (X r ω))
                (Ioc (0 : ℝ≥0) s) timeMeasure := by
              have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) s)) :=
                ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
              exact Integrable.of_bound
                (stronglyMeasurable_const.mul (F.continuous_f.comp_stronglyMeasurable
                  (NNReal.continuous_coe.stronglyMeasurable.prodMk
                    ((hX.predictable.mono ℱ.predictable_le_prod).comp_measurable
                      measurable_prodMk_right)))).aestronglyMeasurable
                (K * R ^ 4) (ae_of_all _ fun r ↦ by
                  rw [Real.norm_of_nonneg (mul_nonneg hK_nn (hF_bd_pt r (X r ω)).1)]
                  exact mul_le_mul_of_nonneg_left (hF_bd_pt r (X r ω)).2 hK_nn)
            let lhsFn (z : ℝ≥0 × Ω) : ℝ :=
              F.ft (z.1 : ℝ) (X z.1 z.2) +
                (∑ a : Fin d, F.fx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) *
                  C_det.drift z.1 z.2 (X z.1 z.2) (u0.control z.1 z.2) a) +
                (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
                  F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') *
                    C_det.diff z.1 z.2 (X z.1 z.2) (u0.control z.1 z.2) j a *
                    C_det.diff z.1 z.2 (X z.1 z.2) (u0.control z.1 z.2) j b'
            have h_lhs_sm : StronglyMeasurable[ℱ.predictable] lhsFn := by
              let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
              have hsm_pair : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ ((z.1 : ℝ), X z.1 z.2)) :=
                (continuous_fst_stronglyPredictable ℱ).prodMk hX.predictable
              refine ((F.continuous_ft.comp_stronglyMeasurable hsm_pair).add
                (Finset.stronglyMeasurable_fun_sum _ fun a _ ↦
                  (((ContinuousLinearMap.apply ℝ ℝ (basisVec d a)).continuous.comp
                    F.continuous_fx).comp_stronglyMeasurable hsm_pair).mul
                    (((EuclideanSpace.proj (𝕜 := ℝ) a).continuous.comp_stronglyMeasurable
                      (C_det.drift_predictable hX.predictable u0.predictable))))).add ?_
              refine stronglyMeasurable_const.mul (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
                Finset.stronglyMeasurable_fun_sum _ fun a _ ↦
                  Finset.stronglyMeasurable_fun_sum _ fun b' _ ↦ ?_)
              have hfxx_sm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                  F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')) :=
                ((ContinuousLinearMap.apply ℝ ℝ (basisVec d b')).continuous.comp
                  ((ContinuousLinearMap.apply ℝ (MultiState d →L[ℝ] ℝ)
                    (basisVec d a)).continuous.comp F.continuous_fxx)).comp_stronglyMeasurable
                  hsm_pair
              have hdiff_sm (c : Fin d) : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                  C_det.diff z.1 z.2 (X z.1 z.2) (u0.control z.1 z.2) j c) :=
                (EuclideanSpace.proj (𝕜 := ℝ) c).continuous.comp_stronglyMeasurable
                  (C_det.diff_predictable hX.predictable u0.predictable j)
              exact (hfxx_sm.mul (hdiff_sm a)).mul (hdiff_sm b')
            have h_lhs_prod : Integrable lhsFn ((timeMeasure.restrict (Ioc 0 s)).prod P) := by
              have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT T).prod P) :=
                memLp_of_memLp_trim ℱ.predictable_le_prod hX.memLp
              have hX_sq : Integrable (fun z : ℝ≥0 × Ω ↦ 1 + ‖X z.1 z.2‖ ^ 2)
                  ((timeMeasure.restrict (Ioc 0 s)).prod P) := by
                have : IsFiniteMeasure ((timeMeasure.restrict (Ioc (0 : ℝ≥0) s)).prod P) := by
                  have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) s)) :=
                    ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
                  infer_instance
                exact (integrable_const (1 : ℝ)).add
                  ((hX_prod.mono_measure (Measure.prod_mono
                    (Measure.restrict_mono (Ioc_subset_Ioc_right hs) le_rfl) le_rfl))
                    |>.norm.integrable_sq)
              let C_R : ℝ := (1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 * F.bound *
                (2 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2))
              refine (hX_sq.const_mul C_R).mono'
                (h_lhs_sm.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
              have hmem_s : ∀ᵐ z ∂((timeMeasure.restrict (Ioc 0 s)).prod P),
                  z.1 ∈ Ioc (0 : ℝ≥0) s := by
                rw [ae_iff]
                have heq : {z : ℝ≥0 × Ω | z.1 ∉ Ioc (0 : ℝ≥0) s} =
                    (Ioc (0 : ℝ≥0) s)ᶜ ×ˢ Set.univ := by ext z; simp
                rw [heq, Measure.prod_prod, Measure.restrict_apply measurableSet_Ioc.compl,
                  Set.compl_inter_self, measure_empty, zero_mul]
              filter_upwards [hmem_s] with z hz
              dsimp only [lhsFn]
              have hft : F.ft (z.1 : ℝ) (X z.1 z.2) = 0 := (hF_gen z.1 (hz.2.trans hs) _).1
              have hdr : ∀ a, C_det.drift z.1 z.2 (X z.1 z.2) (u0.control z.1 z.2) a = 0 :=
                fun a ↦ hD₀_drift z.1 z.2 (X z.1 z.2) a
              have hdf : ∀ j, C_det.diff z.1 z.2 (X z.1 z.2) (u0.control z.1 z.2) j =
                  σ z.1 (X z.1 z.2) j :=
                fun j ↦ hD₀_diff z.1 (hz.2.trans hs) z.2 (X z.1 z.2) j
              simp only [hft, hdr, mul_zero, Finset.sum_const_zero, add_zero, zero_add, hdf]
              rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
              have hσ_sq (j : Fin m) : ‖σ z.1 (X z.1 z.2) j‖ ^ 2 ≤
                  2 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) * (1 + ‖X z.1 z.2‖ ^ 2) := by
                have hl := (hσ_lip z.1 j).dist_le_mul (X z.1 z.2) 0
                rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
                have ht' := norm_add_le (σ z.1 (X z.1 z.2) j - σ z.1 0 j) (σ z.1 0 j)
                rw [sub_add_cancel] at ht'
                have hnb : ‖σ z.1 (X z.1 z.2) j‖ ≤ (Mσ : ℝ) + (Lσ : ℝ) * ‖X z.1 z.2‖ := by
                  linarith [hσ_bd z.1 (hz.2.trans hs) j]
                have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
                have h0 := sq_nonneg ((Mσ : ℝ) - (Lσ : ℝ) * ‖X z.1 z.2‖)
                rw [sub_sq] at h0; rw [add_sq] at hsq
                have hm1 : (Mσ : ℝ) ^ 2 ≤ max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) := le_max_left _ _
                have hm2 : (Lσ : ℝ) ^ 2 ≤ max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) := le_max_right _ _
                nlinarith [sq_nonneg ‖X z.1 z.2‖]
              have hbasis_norm (a : Fin d) : ‖basisVec d a‖ ≤ 1 := by
                rw [basisVec]; simp [PiLp.norm_single]
              have hcoord_le (v : MultiState d) (a : Fin d) : |v a| ≤ ‖v‖ := by
                simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v a
              have hsum_bd : |∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
                  F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') *
                    σ z.1 (X z.1 z.2) j a * σ z.1 (X z.1 z.2) j b'| ≤
                  ∑ j : Fin m, (d : ℝ) ^ 2 * F.bound * ‖σ z.1 (X z.1 z.2) j‖ ^ 2 := by
                refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
                refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
                calc ∑ a : Fin d, |∑ b' : Fin d,
                        F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') *
                          σ z.1 (X z.1 z.2) j a * σ z.1 (X z.1 z.2) j b'|
                    ≤ ∑ a : Fin d, ∑ b' : Fin d, F.bound * ‖σ z.1 (X z.1 z.2) j‖ ^ 2 :=
                      Finset.sum_le_sum fun a _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
                        (Finset.sum_le_sum fun b' _ ↦ by
                          rw [abs_mul, abs_mul]
                          have hfx_le : |F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')|
                              ≤ F.bound := by
                            rw [← Real.norm_eq_abs]
                            calc ‖F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')‖
                                ≤ ‖F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a)‖ * ‖basisVec d b'‖ :=
                                  ContinuousLinearMap.le_opNorm _ _
                              _ ≤ (‖F.fxx (z.1 : ℝ) (X z.1 z.2)‖ * ‖basisVec d a‖) *
                                    ‖basisVec d b'‖ :=
                                  mul_le_mul_of_nonneg_right
                                    (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
                              _ ≤ (F.bound * 1) * 1 :=
                                  mul_le_mul (mul_le_mul (F.fxx_bound _ _) (hbasis_norm a)
                                    (norm_nonneg _) F.bound_nonneg) (hbasis_norm b')
                                    (norm_nonneg _) (by linarith [F.bound_nonneg])
                              _ = F.bound := by ring
                          calc |F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b')| *
                                  |σ z.1 (X z.1 z.2) j a| * |σ z.1 (X z.1 z.2) j b'|
                              ≤ F.bound * ‖σ z.1 (X z.1 z.2) j‖ * ‖σ z.1 (X z.1 z.2) j‖ :=
                                mul_le_mul (mul_le_mul hfx_le (hcoord_le _ a) (abs_nonneg _)
                                  F.bound_nonneg) (hcoord_le _ b') (abs_nonneg _)
                                  (mul_nonneg F.bound_nonneg (norm_nonneg _))
                            _ = F.bound * ‖σ z.1 (X z.1 z.2) j‖ ^ 2 := by ring)
                  _ = (d : ℝ) ^ 2 * F.bound * ‖σ z.1 (X z.1 z.2) j‖ ^ 2 := by simp [sq]; ring
              calc (1 / 2 : ℝ) * |∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
                      F.fxx (z.1 : ℝ) (X z.1 z.2) (basisVec d a) (basisVec d b') *
                        σ z.1 (X z.1 z.2) j a * σ z.1 (X z.1 z.2) j b'|
                  ≤ (1 / 2 : ℝ) * ∑ j : Fin m, (d : ℝ) ^ 2 * F.bound *
                      (2 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) * (1 + ‖X z.1 z.2‖ ^ 2)) :=
                    mul_le_mul_of_nonneg_left (hsum_bd.trans (Finset.sum_le_sum fun j _ ↦
                      mul_le_mul_of_nonneg_left (hσ_sq j) (by positivity [F.bound_nonneg])))
                      (by norm_num)
                _ = C_R * (1 + ‖X z.1 z.2‖ ^ 2) := by
                    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                      C_R]; ring
            calc _ ≤ ∫ ω, ∫ r in Ioc (0 : ℝ≥0) s, K * F.f (r : ℝ) (X r ω) ∂timeMeasure ∂P := by
                  refine integral_mono_ae h_lhs_prod.integral_prod_right
                    h_rhs_prod.integral_prod_right ?_
                  filter_upwards [h_lhs_prod.prod_left_ae] with ω hω_int
                  exact setIntegral_mono_on hω_int (h_in_i ω) measurableSet_Ioc (h_pw_le ω)
              _ = K * ∫ r in Ioc (0 : ℝ≥0) s, g r ∂timeMeasure := by
                  rw [← MeasureTheory.integral_integral_swap h_rhs_prod]
                  simp_rw [integral_const_mul]; rfl
          change ∫ ω, (F.f (s : ℝ) (X s ω) - F.f (0 : ℝ) (X 0 ω)) ∂P = _ at hdyn
          have h_comb : g s - F.f 0 x₀ ≤ K * ∫ r in Ioc (0 : ℝ≥0) s, g r ∂timeMeasure :=
            h_lhs.symm.trans_le (hdyn.le.trans h_rhs_le)
          linarith [h_comb, hF0_le])
      exact (h_gr t ht).trans
        (mul_le_mul_of_nonneg_right (by rfl) (Real.exp_pos _).le)
    refine h_gen_fn (radialFourthCutoff d R hR)
      (fun s x ↦ ⟨by linarith [(radialFourthCutoff_val_bounds R hR (s : ℝ) x).1],
        (radialFourthCutoff_val_bounds R hR (s : ℝ) x).2.2⟩)
      (fun r hr x ↦ ⟨rfl, ?_⟩)
      (radialFourthCutoff_val_bounds R hR 0 x₀).2.1
    have hsum_le : (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        (radialFourthCutoff d R hR).fxx (r : ℝ) x (basisVec d a) (basisVec d b') *
          σ r x j a * σ r x j b' ≤
        ∑ j : Fin m,
          6 * ((1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) /
            (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) ^ 2 * ‖σ r x j‖ ^ 2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ ↦
        radialFourthCutoff_hess_le R hR (r : ℝ) x (σ r x j)
    refine hsum_le.trans ?_
    have hσ_sq (j : Fin m) : ‖σ r x j‖ ^ 2 ≤
        2 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) * (1 + ‖x‖ ^ 2) := by
      have hl := (hσ_lip r j).dist_le_mul x 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hl
      have ht' := norm_add_le (σ r x j - σ r 0 j) (σ r 0 j)
      rw [sub_add_cancel] at ht'
      have hnb : ‖σ r x j‖ ≤ (Mσ : ℝ) + (Lσ : ℝ) * ‖x‖ := by linarith [hσ_bd r hr j]
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hnb 2
      have h0 := sq_nonneg ((Mσ : ℝ) - (Lσ : ℝ) * ‖x‖)
      rw [sub_sq] at h0; rw [add_sq] at hsq
      have hm1 : (Mσ : ℝ) ^ 2 ≤ max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) := le_max_left _ _
      have hm2 : (Lσ : ℝ) ^ 2 ≤ max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) := le_max_right _ _
      nlinarith [sq_nonneg ‖x‖]
    calc ∑ j : Fin m, 6 * ((1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) /
            (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) ^ 2 * ‖σ r x j‖ ^ 2
        ≤ ∑ _j : Fin m,
            12 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) * (radialFourthCutoff d R hR).f (r : ℝ) x := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hv_ge : 1 ≤ 1 + R⁻¹ ^ 2 * ‖x‖ ^ 2 :=
            le_add_of_nonneg_right (mul_nonneg (sq_nonneg R⁻¹) (sq_nonneg ‖x‖))
          have hv_pos : 0 < 1 + R⁻¹ ^ 2 * ‖x‖ ^ 2 := lt_of_lt_of_le zero_lt_one hv_ge
          calc 6 * ((1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) /
                  (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) ^ 2 * ‖σ r x j‖ ^ 2
              ≤ 6 * ((1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) /
                  (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2) ^ 2 *
                  (2 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) * (1 + ‖x‖ ^ 2)) :=
                mul_le_mul_of_nonneg_left (hσ_sq j) (by positivity)
            _ = 12 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) *
                  ((radialFourthCutoff d R hR).f (r : ℝ) x / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) := by
                rw [show (radialFourthCutoff d R hR).f (r : ℝ) x =
                    ((1 + ‖x‖ ^ 2) / (1 + R⁻¹ ^ 2 * ‖x‖ ^ 2)) ^ 2 from
                  radialFourthCutoff_val_eq R hR (r : ℝ) x]
                field_simp [hv_pos.ne']; ring
            _ ≤ 12 * max ((Mσ : ℝ) ^ 2) ((Lσ : ℝ) ^ 2) *
                  (radialFourthCutoff d R hR).f (r : ℝ) x :=
                mul_le_mul_of_nonneg_left
                  (div_le_self (by linarith [(radialFourthCutoff_val_bounds R hR (r : ℝ) x).1])
                    hv_ge) (by positivity)
      _ = K * (radialFourthCutoff d R hR).f (r : ℝ) x := by simp [K]; ring
  -- Apply Fatou's lemma as `R = n + 1 → ∞`
  have hlim (ω : Ω) : Tendsto (fun n : ℕ ↦
      ENNReal.ofReal ((radialFourthCutoff d ((n : ℝ) + 1) (by linarith)).f (t : ℝ) (X t ω)))
      atTop (𝓝 (ENNReal.ofReal ((1 + ‖X t ω‖ ^ 2) ^ 2))) := by
    refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ ^ 2) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa [one_div] using h1.pow 2
    have hden : Tendsto (fun n : ℕ ↦ 1 + ((n : ℝ) + 1)⁻¹ ^ 2 * ‖X t ω‖ ^ 2) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add (hinv.mul tendsto_const_nhds)
    have hq := (tendsto_const_nhds (x := 1 + ‖X t ω‖ ^ 2)).div hden one_ne_zero
    simp_rw [radialFourthCutoff_val_eq]
    simpa [div_one] using hq.pow 2
  have hmeas_n (n : ℕ) : AEMeasurable (fun ω ↦
      ENNReal.ofReal ((radialFourthCutoff d ((n : ℝ) + 1) (by linarith)).f (t : ℝ) (X t ω))) P :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((radialFourthCutoff d ((n : ℝ) + 1) (by linarith)).continuous_f.comp
        (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
        ((hX.predictable.mono ℱ.predictable_le_prod).comp_measurable
          (measurable_const.prodMk measurable_id))).aemeasurable
  calc ∫⁻ ω, ENNReal.ofReal ((1 + ‖X t ω‖ ^ 2) ^ 2) ∂P
      = ∫⁻ ω, liminf (fun n : ℕ ↦
          ENNReal.ofReal ((radialFourthCutoff d ((n : ℝ) + 1) (by linarith)).f (t : ℝ) (X t ω)))
          atTop ∂P := lintegral_congr fun ω ↦ (hlim ω).liminf_eq.symm
    _ ≤ liminf (fun n : ℕ ↦ ∫⁻ ω,
          ENNReal.ofReal ((radialFourthCutoff d ((n : ℝ) + 1) (by linarith)).f (t : ℝ) (X t ω)) ∂P)
          atTop := lintegral_liminf_le' hmeas_n
    _ ≤ ENNReal.ofReal ((1 + ‖x₀‖ ^ 2) ^ 2 * Real.exp (K * (t : ℝ))) := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb ↦ ?_
        obtain ⟨n, hn⟩ := hb.exists
        have hF_i : Integrable (fun ω ↦
            (radialFourthCutoff d ((n : ℝ) + 1) (by linarith)).f (t : ℝ) (X t ω)) P :=
          Integrable.of_bound
            (((radialFourthCutoff d ((n : ℝ) + 1) (by linarith)).continuous_f.comp
              (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
              ((hX.predictable.mono ℱ.predictable_le_prod).comp_measurable
                (measurable_const.prodMk measurable_id))).aestronglyMeasurable
            (((n : ℝ) + 1) ^ 4) (ae_of_all _ fun ω ↦ by
              have hbd := radialFourthCutoff_val_bounds ((n : ℝ) + 1) (by linarith) (t : ℝ) (X t ω)
              rw [Real.norm_of_nonneg (by linarith [hbd.1])]; exact hbd.2.2)
        refine hn.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal hF_i
          (ae_of_all _ fun ω ↦ by
            have h1 := (radialFourthCutoff_val_bounds ((n : ℝ) + 1) (by linarith) (t : ℝ) (X t ω)).1
            exact le_trans zero_le_one h1)]
        exact ENNReal.ofReal_le_ofReal (h_R_bd ((n : ℝ) + 1) (by linarith))

/-- Girsanov transformation of an Itô integral for a predictable integrand that is `L²` under both
`P` and the Girsanov measure `Q` (with bounded drift `θ`):
`∫₀ᵗ H dW = ∫₀ᵗ H dWt + ∫₀ᵗ H θ ds` `Q`-a.s. -/
theorem girsanov_ito_shift_ae {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P Q : Measure Ω} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ℱ : Filtration ℝ≥0 mΩ} {W Wt : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
    (hB : IsFilteredPreBrownian W ℱ P) (hB_m : ∀ u, Measurable (W u))
    (hB_c : ∀ ω, Continuous (fun u ↦ W u ω))
    (hBt : IsFilteredPreBrownian Wt ℱ Q) (hBt_m : ∀ u, Measurable (Wt u))
    (hBt_c : ∀ ω, Continuous (fun u ↦ Wt u ω))
    (hQ_ac : Q ≪ P)
    {θ : ℝ≥0 → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hθ_pred : IsStronglyPredictable ℱ θ)
    (hθ_bd : ∀ᵐ z ∂(trimMeasureT (μ := Q) T ℱ), |θ z.1 z.2| ≤ M)
    (hWt_eq : ∀ᵐ ω ∂Q, ∀ t ≤ T,
      Wt t ω = W t ω - ∫ s in Ioc (0 : ℝ≥0) t, θ s ω ∂timeMeasure)
    (hP : PredictableL2 P ℱ T) (hQ : PredictableL2 Q ℱ T)
    {h_raw : ℝ≥0 → Ω → ℝ} (hh_sm : IsStronglyPredictable ℱ h_raw)
    (hh_P : ⇑hP =ᵐ[trimMeasureT (μ := P) T ℱ] Function.uncurry h_raw)
    (hh_Q : ⇑hQ =ᵐ[trimMeasureT (μ := Q) T ℱ] Function.uncurry h_raw)
    {t : ℝ≥0} (ht : t ≤ T) :
    ∀ᵐ ω ∂Q,
      itoContinuousMod T hB_m hP t ω =
        itoContinuousMod T hBt_m hQ t ω +
          ∫ s in Ioc (0 : ℝ≥0) t, h_raw s ω * θ s ω ∂timeMeasure := by
  let μd : Measure Ω := (1 / 2 : ℝ≥0∞) • (P + Q)
  have h_inv2 : (1 / 2 : ℝ≥0∞) * 2 = 1 := by
    rw [one_div, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]
  have : IsProbabilityMeasure μd := ⟨by
    simp only [μd, Measure.smul_apply, Measure.add_apply, smul_eq_mul, measure_univ]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num, h_inv2]⟩
  have hP_le : P ≤ (2 : ℝ≥0∞) • μd := fun s ↦ by
    simp only [μd, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    calc P s ≤ P s + Q s := le_self_add
      _ = 1 * (P s + Q s) := (one_mul _).symm
      _ = (2 * (1 / 2 : ℝ≥0∞)) * (P s + Q s) := by rw [mul_comm 2, h_inv2]
      _ = 2 * (1 / 2 * (P s + Q s)) := mul_assoc _ _ _
  have hQ_le : Q ≤ (2 : ℝ≥0∞) • μd := fun s ↦ by
    simp only [μd, Measure.smul_apply, Measure.add_apply, smul_eq_mul]
    calc Q s ≤ P s + Q s := le_add_self
      _ = 1 * (P s + Q s) := (one_mul _).symm
      _ = (2 * (1 / 2 : ℝ≥0∞)) * (P s + Q s) := by rw [mul_comm 2, h_inv2]
      _ = 2 * (1 / 2 * (P s + Q s)) := mul_assoc _ _ _
  have htrim_P_le : trimMeasureT (μ := P) T ℱ ≤ (2 : ℝ≥0∞) • trimMeasureT (μ := μd) T ℱ :=
    Measure.le_intro fun s hs _ ↦ by
      rw [Measure.smul_apply, smul_eq_mul, trimMeasureT, trimMeasureT,
        trim_measurableSet_eq ℱ.predictable_le_prod hs,
        trim_measurableSet_eq ℱ.predictable_le_prod hs]
      have h1 := Measure.prod_mono (le_rfl : timeMeasureT T ≤ timeMeasureT T) hP_le s
      simpa [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul] using h1
  have htrim_Q_le : trimMeasureT (μ := Q) T ℱ ≤ (2 : ℝ≥0∞) • trimMeasureT (μ := μd) T ℱ :=
    Measure.le_intro fun s hs _ ↦ by
      rw [Measure.smul_apply, smul_eq_mul, trimMeasureT, trimMeasureT,
        trim_measurableSet_eq ℱ.predictable_le_prod hs,
        trim_measurableSet_eq ℱ.predictable_le_prod hs]
      have h1 := Measure.prod_mono (le_rfl : timeMeasureT T ≤ timeMeasureT T) hQ_le s
      simpa [Measure.prod_smul_right, Measure.smul_apply, smul_eq_mul] using h1
  have h_raw_mem_d : MemLp (Function.uncurry h_raw) 2 (trimMeasureT (μ := μd) T ℱ) := by
    have h1 : MemLp (Function.uncurry h_raw) 2 (trimMeasureT (μ := P) T ℱ) :=
      (Lp.memLp hP).ae_eq hh_P
    have h2 : MemLp (Function.uncurry h_raw) 2 (trimMeasureT (μ := Q) T ℱ) :=
      (Lp.memLp hQ).ae_eq hh_Q
    rw [memLp_iff]
    have htr : trimMeasureT (μ := μd) T ℱ =
        (1 / 2 : ℝ≥0∞) • (trimMeasureT (μ := P) T ℱ + trimMeasureT (μ := Q) T ℱ) := by
      refine @Measure.ext _ ℱ.predictable _ _ fun s hs ↦ ?_
      have hsp := ℱ.predictable_le_prod s hs
      rw [trimMeasureT, trim_measurableSet_eq ℱ.predictable_le_prod hs,
        Measure.smul_apply, Measure.add_apply, trimMeasureT, trimMeasureT,
        trim_measurableSet_eq ℱ.predictable_le_prod hs,
        trim_measurableSet_eq ℱ.predictable_le_prod hs, smul_eq_mul,
        Measure.prod_apply hsp, Measure.prod_apply hsp, Measure.prod_apply hsp]
      have hadd_f : ∀ t : ℝ≥0, μd (Prod.mk t ⁻¹' s) =
          (1 / 2 : ℝ≥0∞) * (P (Prod.mk t ⁻¹' s) + Q (Prod.mk t ⁻¹' s)) := fun _ ↦ rfl
      simp_rw [hadd_f]
      rw [lintegral_const_mul' _ _ (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤),
        lintegral_add_left (measurable_measure_prodMk_left hsp)]
    rw [htr, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    · simp only [ENNReal.toReal_ofNat, lintegral_smul_measure, lintegral_add_measure, smul_eq_mul]
      have hfinP := h1.eLpNorm_lt_top
      have hfinQ := h2.eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)] at hfinP hfinQ
      · have hLP : ∫⁻ z, ‖Function.uncurry h_raw z‖ₑ ^ (2 : ℝ) ∂trimMeasureT (μ := P) T ℱ < ⊤ :=
          by
          by_contra hinf; push Not at hinf
          simp only [ENNReal.toReal_ofNat, top_le_iff.mp hinf] at hfinP
          norm_num at hfinP
        have hLQ : ∫⁻ z, ‖Function.uncurry h_raw z‖ₑ ^ (2 : ℝ) ∂trimMeasureT (μ := Q) T ℱ < ⊤ :=
          by
          by_contra hinf; push Not at hinf
          simp only [ENNReal.toReal_ofNat, top_le_iff.mp hinf] at hfinQ
          norm_num at hfinQ
        exact ENNReal.rpow_lt_top_of_nonneg (by positivity)
          (ENNReal.mul_ne_top (by norm_num) (ENNReal.add_ne_top.mpr ⟨hLP.ne, hLQ.ne⟩))
      · exact hh_sm.aestronglyMeasurable
      · exact hh_sm.aestronglyMeasurable
    · exact hh_sm.aestronglyMeasurable
  let Hdom : PredictableL2 μd ℱ T := h_raw_mem_d.toLp (Function.uncurry h_raw)
  have h_approx (n : ℕ) : ∃ V : TBoundedSP T ℱ,
      ‖simpleAssemblyT (μ := μd) T ℱ V - Hdom‖ < 1 / ((n : ℝ) + 1) ^ 2 := by
    have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) ^ 2 := by positivity
    obtain ⟨V, hV⟩ := (simpleAssemblyT_denseRange (μ := μd) T ℱ).exists_dist_lt Hdom hpos
    rw [dist_comm, dist_eq_norm] at hV; exact ⟨V, hV⟩
  choose V hV using h_approx
  have hsum_inv4 : Summable (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) ^ 4) := by
    have h0 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 4)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 4)
    exact ((summable_nat_add_iff 1).mpr h0).congr fun n ↦ by push_cast; rw [one_div]
  have hV_l2_le (μ' : Measure Ω) [IsProbabilityMeasure μ']
      (hle : trimMeasureT (μ := μ') T ℱ ≤ (2 : ℝ≥0∞) • trimMeasureT (μ := μd) T ℱ)
      (hμ' : PredictableL2 μ' ℱ T)
      (hμ'_eq : ⇑hμ' =ᵐ[trimMeasureT (μ := μ') T ℱ] Function.uncurry h_raw) (n : ℕ) :
      ‖simpleAssemblyT (μ := μ') T ℱ (V n) - hμ'‖ ^ 2 ≤ 2 / ((n : ℝ) + 1) ^ 4 := by
    have hL2 {m : MeasurableSpace (ℝ≥0 × Ω)} (ν : Measure (ℝ≥0 × Ω)) (g : Lp ℝ 2 ν) :
        ‖g‖ ^ 2 = ∫ z, (g z) ^ 2 ∂ν := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
    rw [hL2 (m := ℱ.predictable) (trimMeasureT (μ := μ') T ℱ) _]
    have h1 : ∫ z, ((simpleAssemblyT (μ := μ') T ℱ (V n) - hμ') z) ^ 2
          ∂trimMeasureT (μ := μ') T ℱ =
        (∫⁻ z, ENNReal.ofReal (((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2)
          ∂trimMeasureT (μ := μ') T ℱ).toReal := by
      have hi : Integrable (fun z ↦ ((simpleAssemblyT (μ := μ') T ℱ (V n) - hμ') z) ^ 2)
          (trimMeasureT (μ := μ') T ℱ) :=
        (Lp.memLp (simpleAssemblyT (μ := μ') T ℱ (V n) - hμ')).integrable_sq
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μ') T ℱ (V n)) hμ',
        coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := μ') T ℱ) (V n), hμ'_eq]
        with z hs h2 h3
      rw [hs, Pi.sub_apply]
      have h2' : simpleAssemblyT (μ := μ') T ℱ (V n) z = (V n).val z.1 z.2 := h2
      rw [h2', h3]; rfl
    have h2 : (∫⁻ z, ENNReal.ofReal (((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2)
          ∂trimMeasureT (μ := μd) T ℱ).toReal =
        ‖simpleAssemblyT (μ := μd) T ℱ (V n) - Hdom‖ ^ 2 := by
      rw [hL2]
      have hi : Integrable (fun z ↦ ((simpleAssemblyT (μ := μd) T ℱ (V n) - Hdom) z) ^ 2)
          (trimMeasureT (μ := μd) T ℱ) :=
        (Lp.memLp (simpleAssemblyT (μ := μd) T ℱ (V n) - Hdom)).integrable_sq
      rw [← ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      congr 1; refine lintegral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μd) T ℱ (V n)) Hdom,
        coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := μd) T ℱ) (V n),
        h_raw_mem_d.coeFn_toLp] with z hs h2 h3
      rw [hs, Pi.sub_apply]
      have h2' : simpleAssemblyT (μ := μd) T ℱ (V n) z = (V n).val z.1 z.2 := h2
      rw [h2', h3]; rfl
    have hlt_top : ∫⁻ z, ENNReal.ofReal (((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2)
        ∂trimMeasureT (μ := μd) T ℱ ≠ ⊤ := by
      have hi : Integrable (fun z ↦ ((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2)
          (trimMeasureT (μ := μd) T ℱ) :=
        (Lp.memLp (simpleAssemblyT (μ := μd) T ℱ (V n) - Hdom)).integrable_sq.congr (by
          filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := μd) T ℱ (V n)) Hdom,
            coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := μd) T ℱ) (V n),
            h_raw_mem_d.coeFn_toLp] with z hs h2 h3
          rw [hs, Pi.sub_apply]
          have h2' : simpleAssemblyT (μ := μd) T ℱ (V n) z = (V n).val z.1 z.2 := h2
          rw [h2', h3]; rfl)
      rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
      exact ENNReal.ofReal_ne_top
    rw [h1]
    calc (∫⁻ z, ENNReal.ofReal (((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2)
            ∂trimMeasureT (μ := μ') T ℱ).toReal
        ≤ (2 * ∫⁻ z, ENNReal.ofReal (((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2)
            ∂trimMeasureT (μ := μd) T ℱ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) hlt_top)
            (by simpa [lintegral_smul_measure] using lintegral_mono' hle le_rfl)
      _ = 2 * ‖simpleAssemblyT (μ := μd) T ℱ (V n) - Hdom‖ ^ 2 := by
          rw [ENNReal.toReal_mul, h2]; norm_num
      _ ≤ 2 * (1 / ((n : ℝ) + 1) ^ 2) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hV n).le 2) (by norm_num)
      _ = 2 / ((n : ℝ) + 1) ^ 4 := by
          rw [one_div, inv_pow, ← pow_mul]; norm_num; rw [div_eq_mul_inv]
  have h_bc_ito {μ' : Measure Ω} [IsProbabilityMeasure μ']
      {B : ℝ≥0 → Ω → ℝ} (hBm : IsFilteredPreBrownian B ℱ μ')
      (hBmeas : ∀ u, Measurable (B u)) (hBcont : ∀ ω, Continuous (fun u ↦ B u ω))
      (hle : trimMeasureT (μ := μ') T ℱ ≤ (2 : ℝ≥0∞) • trimMeasureT (μ := μd) T ℱ)
      (hμ' : PredictableL2 μ' ℱ T)
      (hμ'_eq : ⇑hμ' =ᵐ[trimMeasureT (μ := μ') T ℱ] Function.uncurry h_raw) :
      ∀ᵐ ω ∂μ', Tendsto (fun n ↦ itoSimpleProcess hBmeas (V n).val t ω)
        atTop (𝓝 (itoContinuousMod T hBmeas hμ' t ω)) := by
    let err (n : ℕ) (ω : Ω) : ℝ :=
      itoSimpleProcess hBmeas (V n).val t ω - itoContinuousMod T hBmeas hμ' t ω
    have h_ae_eq (n : ℕ) : err n =ᵐ[μ'] fun ω ↦
        itoProcessCLM hBm T t hBmeas (simpleAssemblyT (μ := μ') T ℱ (V n) - hμ') ω := by
      have h1 : (itoProcessCLM hBm T t hBmeas (simpleAssemblyT (μ := μ') T ℱ (V n))) =ᵐ[μ']
          itoSimpleProcess hBmeas (V n).val t := by
        rw [itoProcessCLM_simpleAssemblyT hBm T t hBmeas (V n)]
        exact (memLp_itoSimpleProcess hBm hBmeas (V n).val t).coeFn_toLp
      have h2 := itoContinuousMod_modification hBm T hBmeas hBcont hμ' ht
      have h3 := (itoProcessCLM hBm T t hBmeas).map_sub (simpleAssemblyT (μ := μ') T ℱ (V n)) hμ'
      filter_upwards [h1, h2, Lp.coeFn_sub
        (itoProcessCLM hBm T t hBmeas (simpleAssemblyT (μ := μ') T ℱ (V n)))
        (itoProcessCLM hBm T t hBmeas hμ')] with ω h1ω h2ω hsubω
      dsimp only [err]; rw [← h1ω, h2ω, ← Pi.sub_apply, ← hsubω, ← h3]
    have hts : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal ((err n ω) ^ 2) ∂μ' < ⊤ := by
      rw [lintegral_tsum (f := fun n ω ↦ ENNReal.ofReal ((err n ω) ^ 2)) fun n ↦
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((Lp.stronglyMeasurable _).aemeasurable.congr (h_ae_eq n).symm |>.pow_const 2)]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n : ℕ ↦
          ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 4)) fun n ↦ ?_) ?_
      · have hi : Integrable (fun ω ↦ (err n ω) ^ 2) μ' :=
          (Lp.memLp _).norm.integrable_sq.congr ((h_ae_eq n).mono fun ω hω ↦ by
            dsimp only; rw [hω, Real.norm_eq_abs, sq_abs])
        rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h_eq : ∫ ω, (err n ω) ^ 2 ∂μ' =
            ‖itoProcessCLM hBm T t hBmeas (simpleAssemblyT (μ := μ') T ℱ (V n) - hμ')‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def]
          exact integral_congr_ae ((h_ae_eq n).mono fun ω hω ↦ by
            dsimp only; rw [hω]; simp only [RCLike.inner_apply, conj_trivial]; ring)
        rw [h_eq]
        exact (pow_le_pow_left₀ (norm_nonneg _)
          (itoProcessCLM_norm_le hBm T t hBmeas _) 2).trans
          (hV_l2_le μ' hle hμ' hμ'_eq n)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((hsum_inv4.mul_left 2).congr fun n ↦ by ring)]
        exact ENNReal.ofReal_lt_top
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((Lp.stronglyMeasurable _).aemeasurable.congr (h_ae_eq n).symm |>.pow_const 2)) hts.ne]
      with ω hω
    have htend0 : Tendsto (fun n ↦ (err n ω) ^ 2) atTop (𝓝 0) :=
      ((ENNReal.summable_toReal hω.ne).congr fun n ↦
        ENNReal.toReal_ofReal (sq_nonneg _)).tendsto_atTop_zero
    have h0 := (Real.continuous_sqrt.tendsto 0).comp htend0
    rw [Real.sqrt_zero] at h0
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact h0.congr fun n ↦ by dsimp only [err, Function.comp_def]; rw [Real.sqrt_sq_eq_abs]; rfl
  have h_ito_P : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ itoSimpleProcess hB_m (V n).val t ω)
      atTop (𝓝 (itoContinuousMod T hB_m hP t ω)) :=
    ae_iff.mpr (hQ_ac (ae_iff.mp (h_bc_ito hB hB_m hB_c htrim_P_le hP hh_P)))
  have h_ito_Q : ∀ᵐ ω ∂Q, Tendsto (fun n ↦ itoSimpleProcess hBt_m (V n).val t ω)
      atTop (𝓝 (itoContinuousMod T hBt_m hQ t ω)) :=
    h_bc_ito hBt hBt_m hBt_c htrim_Q_le hQ hh_Q
  have hθ_slice : ∀ᵐ ω ∂Q, ∀ᵐ s ∂(timeMeasure.restrict (Ioc 0 t)), |θ s ω| ≤ M := by
    have hθ_prod : ∀ᵐ z ∂((timeMeasureT T).prod Q), |θ z.1 z.2| ≤ M := by
      rw [ae_iff]
      have hm : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | ¬ |θ z.1 z.2| ≤ M} :=
        (continuous_abs.comp_stronglyMeasurable hθ_pred).measurable measurableSet_Iic |>.compl
      have h0 : trimMeasureT (μ := Q) T ℱ {z | ¬ |θ z.1 z.2| ≤ M} = 0 := ae_iff.mp hθ_bd
      rwa [trimMeasureT, trim_measurableSet_eq ℱ.predictable_le_prod hm] at h0
    exact (Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hθ_prod)).mono fun ω hω ↦
        ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc_right ht) hω
  have h_drift_Q : ∀ᵐ ω ∂Q, Tendsto (fun n ↦
      ∫ s in Ioc (0 : ℝ≥0) t, (V n).val s ω * θ s ω ∂timeMeasure)
      atTop (𝓝 (∫ s in Ioc (0 : ℝ≥0) t, h_raw s ω * θ s ω ∂timeMeasure)) := by
    have hts : ∫⁻ ω, ∑' n : ℕ, ENNReal.ofReal
        (∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure) ∂Q < ⊤ := by
      have hV_sm (n : ℕ) : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (V n).val z.1 z.2) :=
        ((V n).val.isStronglyPredictable).mono ℱ.predictable_le_prod
      rw [lintegral_tsum (f := fun n ω ↦ ENNReal.ofReal
        (∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure)) fun n ↦
        ENNReal.measurable_ofReal.comp_aemeasurable
          ((((hV_sm n).sub (hh_sm.mono ℱ.predictable_le_prod)).pow 2)
            |>.integral_prod_left (μ := timeMeasure.restrict (Ioc 0 t))).aemeasurable]
      refine lt_of_le_of_lt (ENNReal.tsum_le_tsum (g := fun n : ℕ ↦
          ENNReal.ofReal (2 / ((n : ℝ) + 1) ^ 4)) fun n ↦ ?_) ?_
      · have hdiff_eq : (fun z : ℝ≥0 × Ω ↦ ((simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z) ^ 2)
            =ᵐ[(timeMeasureT T).prod Q] fun z ↦ ((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2 := by
          have h1 : ∀ᵐ z ∂trimMeasureT (μ := Q) T ℱ,
              (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z = (V n).val z.1 z.2 - h_raw z.1 z.2 := by
            filter_upwards [Lp.coeFn_sub (simpleAssemblyT (μ := Q) T ℱ (V n)) hQ,
              coeFn_simpleAssemblyOfMeasure T ℱ (trimMeasureT (μ := Q) T ℱ) (V n), hh_Q]
              with z hs h2 h3
            rw [hs, Pi.sub_apply]
            have h2' : simpleAssemblyT (μ := Q) T ℱ (V n) z = (V n).val z.1 z.2 := h2
            rw [h2', h3]; rfl
          have hm : MeasurableSet[ℱ.predictable]
              {z : ℝ≥0 × Ω | (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z ≠
                (V n).val z.1 z.2 - h_raw z.1 z.2} := by
            let : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
            have hsm : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦
                (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z -
                  ((V n).val z.1 z.2 - h_raw z.1 z.2)) :=
              (Lp.stronglyMeasurable (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ)).sub
                ((V n).val.isStronglyPredictable.sub hh_sm)
            have h := hsm.measurable (measurableSet_singleton (0 : ℝ)).compl
            have heq : {z : ℝ≥0 × Ω | (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z ≠
                (V n).val z.1 z.2 - h_raw z.1 z.2} =
                (fun z : ℝ≥0 × Ω ↦ (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z -
                  ((V n).val z.1 z.2 - h_raw z.1 z.2)) ⁻¹' {0}ᶜ := by
              ext z; simp [sub_eq_zero]
            exact heq ▸ h
          have h0 : trimMeasureT (μ := Q) T ℱ
              {z : ℝ≥0 × Ω | (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z ≠
                (V n).val z.1 z.2 - h_raw z.1 z.2} = 0 := ae_iff.mp h1
          have h0' : ((timeMeasureT T).prod Q)
              {z : ℝ≥0 × Ω | (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z ≠
                (V n).val z.1 z.2 - h_raw z.1 z.2} = 0 := by
            have := trim_measurableSet_eq (μ := (timeMeasureT T).prod Q) ℱ.predictable_le_prod hm
            exact this.symm.trans h0
          exact (ae_iff.mpr h0').mono fun z hz ↦ by dsimp only; rw [hz]
        have hsq_i : Integrable (fun z : ℝ≥0 × Ω ↦ ((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2)
            ((timeMeasureT T).prod Q) :=
          (memLp_prod_of_lp T ℱ (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ)).integrable_sq.congr
            hdiff_eq
        have h_in_i : Integrable (fun ω ↦
            ∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure) Q :=
          (hsq_i.mono_measure (Measure.prod_mono
            (Measure.restrict_mono (Ioc_subset_Ioc_right ht) le_rfl) le_rfl)).integral_prod_right
        rw [← ofReal_integral_eq_lintegral_ofReal h_in_i
          (ae_of_all _ fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hle1 : ∫ ω, ∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure ∂Q
            ≤ ∫ z, ((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2 ∂((timeMeasureT T).prod Q) := by
          rw [MeasureTheory.integral_prod_symm _ hsq_i]
          exact integral_mono_ae h_in_i hsq_i.integral_prod_right
            (hsq_i.prod_left_ae.mono fun ω hω ↦ setIntegral_mono_set hω
              (ae_of_all _ fun _ ↦ sq_nonneg _) (Eventually.of_forall (Ioc_subset_Ioc_right ht)))
        have htr : ∫ z, ((V n).val z.1 z.2 - h_raw z.1 z.2) ^ 2 ∂((timeMeasureT T).prod Q) =
            ‖simpleAssemblyT (μ := Q) T ℱ (V n) - hQ‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_congr_ae hdiff_eq,
            integral_trim (μ := (timeMeasureT T).prod Q) ℱ.predictable_le_prod
              (f := fun z ↦ ((simpleAssemblyT (μ := Q) T ℱ (V n) - hQ) z) ^ 2)
              ((Lp.stronglyMeasurable (simpleAssemblyT (μ := Q) T ℱ (V n) - hQ)).pow 2)]
          exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
        exact hle1.trans (htr.symm ▸ hV_l2_le Q htrim_Q_le hQ hh_Q n)
      · rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
          ((hsum_inv4.mul_left 2).congr fun n ↦ by ring)]
        exact ENNReal.ofReal_lt_top
    have hV_sm (n : ℕ) : StronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (V n).val z.1 z.2) :=
      (V n).val.isStronglyPredictable.mono ℱ.predictable_le_prod
    have hh_int_ω : ∀ᵐ ω ∂Q, IntegrableOn (fun s ↦ (h_raw s ω) ^ 2) (Ioc 0 t) timeMeasure := by
      have hdiff_eq : (fun z : ℝ≥0 × Ω ↦ (hQ z) ^ 2) =ᵐ[(timeMeasureT T).prod Q]
          fun z ↦ (h_raw z.1 z.2) ^ 2 := by
        have hm : MeasurableSet[ℱ.predictable] {z | hQ z ≠ h_raw z.1 z.2} := by
          have h := ((Lp.stronglyMeasurable hQ).sub hh_sm).measurable
            (MeasurableSet.singleton (0 : ℝ)).compl
          convert h using 1; ext z; simp [sub_eq_zero]; rfl
        have h0 : trimMeasureT (μ := Q) T ℱ {z | hQ z ≠ h_raw z.1 z.2} = 0 :=
          ae_iff.mp hh_Q
        have h0' : ((timeMeasureT T).prod Q) {z | hQ z ≠ h_raw z.1 z.2} = 0 := by
          have := trim_measurableSet_eq (μ := (timeMeasureT T).prod Q) ℱ.predictable_le_prod hm
          exact this.symm.trans h0
        exact (ae_iff.mpr h0').mono fun z hz ↦ by dsimp only; rw [hz]
      have hsq : Integrable (fun z : ℝ≥0 × Ω ↦ (h_raw z.1 z.2) ^ 2) ((timeMeasureT T).prod Q) :=
        (memLp_prod_of_lp T ℱ hQ).integrable_sq.congr hdiff_eq
      exact hsq.prod_left_ae.mono fun ω hω ↦ IntegrableOn.mono_set hω (Ioc_subset_Ioc_right ht)
    filter_upwards [ae_lt_top' (AEMeasurable.tsum fun n ↦
      ENNReal.measurable_ofReal.comp_aemeasurable
        ((((hV_sm n).sub (hh_sm.mono ℱ.predictable_le_prod)).pow 2)
          |>.integral_prod_left (μ := timeMeasure.restrict (Ioc 0 t))).aemeasurable) hts.ne,
      hθ_slice, hh_int_ω] with ω hω hθω hhω
    have htend0 : Tendsto (fun n ↦
        ∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure) atTop (𝓝 0) :=
      ((ENNReal.summable_toReal hω.ne).congr fun n ↦
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)).tendsto_atTop_zero
    have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
      ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
    have hh_lp : MemLp (fun s ↦ h_raw s ω) 2 (timeMeasure.restrict (Ioc 0 t)) :=
      (memLp_two_iff_integrable_sq ((hh_sm.mono ℱ.predictable_le_prod).comp_measurable
        measurable_prodMk_right).aestronglyMeasurable).mpr hhω
    have hθ_lp : MemLp (fun s ↦ θ s ω) 2 (timeMeasure.restrict (Ioc 0 t)) :=
      MemLp.of_bound ((hθ_pred.mono ℱ.predictable_le_prod).comp_measurable
        measurable_prodMk_right).aestronglyMeasurable M
        (hθω.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
      have hmul : Tendsto (fun n ↦ (M * Real.sqrt (t : ℝ)) *
          Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure))
          atTop (𝓝 0) := by
        have h0 := (Real.continuous_sqrt.tendsto 0).comp htend0
        rw [Real.sqrt_zero] at h0
        simpa [mul_zero] using (tendsto_const_nhds (x := M * Real.sqrt (t : ℝ))).mul h0
      exact hmul)
    have hV_lp : MemLp (fun s ↦ (V n).val s ω) 2 (timeMeasure.restrict (Ioc 0 t)) :=
      let ⟨B, hB_bd⟩ := (V n).val.bounded_value
      let ⟨B0, hB0_bd⟩ := (V n).val.bounded_valueBot
      MemLp.of_bound ((hV_sm n).comp_measurable measurable_prodMk_right).aestronglyMeasurable
        (max B0 0 + (V n).val.value.support.card * max B 0) (ae_of_all _ fun s ↦ by
          rw [SimpleProcess.apply_eq]
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · by_cases hs0 : s ∈ ({⊥} : Set ℝ≥0)
            · rw [Set.indicator_of_mem hs0]; exact (hB0_bd ω).trans (le_max_left _ _)
            · rw [Set.indicator_of_notMem hs0, norm_zero]; exact le_max_right _ _
          · rw [Finsupp.sum]
            refine (norm_sum_le _ _).trans ?_
            calc ∑ p ∈ (V n).val.value.support,
                    ‖(Ioc p.1 p.2).indicator (fun _ ↦ (V n).val.value p ω) s‖
                ≤ ∑ _p ∈ (V n).val.value.support, max B 0 :=
                  Finset.sum_le_sum fun p hp ↦ by
                    by_cases hp' : s ∈ Ioc p.1 p.2
                    · rw [Set.indicator_of_mem hp']; exact (hB_bd p hp ω).trans (le_max_left _ _)
                    · rw [Set.indicator_of_notMem hp', norm_zero]; exact le_max_right _ _
              _ = _ := by simp)
    rw [Real.norm_eq_abs, ← integral_sub (f := fun s ↦ (V n).val s ω * θ s ω)
      (g := fun s ↦ h_raw s ω * θ s ω)
      (hV_lp.integrable_mul hθ_lp) (hh_lp.integrable_mul hθ_lp)]
    have hd_lp := (hV_lp.sub hh_lp).abs
    calc |∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω * θ s ω - h_raw s ω * θ s ω) ∂timeMeasure|
        ≤ ∫ s in Ioc (0 : ℝ≥0) t, |(V n).val s ω - h_raw s ω| * |θ s ω| ∂timeMeasure := by
          refine abs_integral_le_integral_abs.trans (le_of_eq (setIntegral_congr_fun
            measurableSet_Ioc fun s _ ↦ by rw [← sub_mul, abs_mul]))
      _ ≤ ∫ s in Ioc (0 : ℝ≥0) t, M * |(V n).val s ω - h_raw s ω| ∂timeMeasure :=
          integral_mono_ae ((hd_lp.integrable_mul hθ_lp.abs).congr (ae_of_all _ fun _ ↦ rfl))
            ((hd_lp.integrable one_le_two).const_mul M)
            (hθω.mono fun s hs ↦ by
              calc |(V n).val s ω - h_raw s ω| * |θ s ω|
                  ≤ |(V n).val s ω - h_raw s ω| * M :=
                    mul_le_mul_of_nonneg_left hs (abs_nonneg _)
                _ = M * |(V n).val s ω - h_raw s ω| := mul_comm _ M)
      _ = M * ∫ s in Ioc (0 : ℝ≥0) t, |(V n).val s ω - h_raw s ω| ∂timeMeasure :=
          integral_const_mul _ _
      _ ≤ M * (Real.sqrt (t : ℝ) *
            Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure)) := by
          refine mul_le_mul_of_nonneg_left ?_ hM
          have hcs := MathFin.sq_integral_le_measureReal_mul hd_lp
          simp only [Measure.restrict_apply_univ,
            MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
            ENNReal.toReal_ofReal t.coe_nonneg] at hcs
          have hcs' : (∫ s in Ioc (0 : ℝ≥0) t, |(V n).val s ω - h_raw s ω| ∂timeMeasure) ^ 2 ≤
              (t : ℝ) * ∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure := by
            simpa only [Pi.abs_apply, Pi.sub_apply, sq_abs] using hcs
          rw [← Real.sqrt_mul t.coe_nonneg]
          exact Real.le_sqrt_of_sq_le hcs'
      _ = (M * Real.sqrt (t : ℝ)) *
            Real.sqrt (∫ s in Ioc (0 : ℝ≥0) t, ((V n).val s ω - h_raw s ω) ^ 2 ∂timeMeasure) := by
          ring
  -- Combine simple-process identity `itoSimple W (V n) t = itoSimple Wt (V n) t + ∫ V n θ`
  filter_upwards [h_ito_P, h_ito_Q, h_drift_Q, hWt_eq, hθ_slice] with ω hiP hiQ hdQ hWtω hθω
  have hsimple (n : ℕ) : itoSimpleProcess hB_m (V n).val t ω =
      itoSimpleProcess hBt_m (V n).val t ω +
        ∫ s in Ioc (0 : ℝ≥0) t, (V n).val s ω * θ s ω ∂timeMeasure := by
    have hθ_int_t : IntegrableOn (fun s ↦ θ s ω) (Ioc (0 : ℝ≥0) t) timeMeasure := by
      have hθ_m : Measurable (fun s ↦ θ s ω) :=
        ((hθ_pred.mono ℱ.predictable_le_prod).comp_measurable measurable_prodMk_right).measurable
      have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
        ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
      exact Integrable.of_bound hθ_m.aestronglyMeasurable M
        (hθω.mono fun _ h ↦ by simpa [Real.norm_eq_abs] using h)
    rw [itoSimpleProcess_apply, itoSimpleProcess_apply, Finsupp.sum, Finsupp.sum]
    have h_int_V : ∫ s in Ioc (0 : ℝ≥0) t, (V n).val s ω * θ s ω ∂timeMeasure =
        ∑ p ∈ (V n).val.value.support,
          (V n).val.value p ω * ∫ s in Ioc (min p.1 t) (min p.2 t), θ s ω ∂timeMeasure := by
      have h_eq : (fun s : ℝ≥0 ↦ (V n).val s ω * θ s ω) =ᵐ[timeMeasure.restrict (Ioc 0 t)]
          fun s ↦ ∑ p ∈ (V n).val.value.support,
            (Ioc p.1 p.2).indicator (fun r ↦ (V n).val.value p ω * θ r ω) s := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [SimpleProcess.apply_eq, Set.indicator_of_notMem (by simp [hs.1.ne']), zero_add,
          Finsupp.sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : s ∈ Ioc p.1 p.2 <;> simp [hp]
      rw [integral_congr_ae h_eq, integral_finsetSum _ fun p _ ↦
        (hθ_int_t.const_mul _).indicator measurableSet_Ioc]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [setIntegral_indicator measurableSet_Ioc, integral_const_mul]
      congr 1
      have hle_p : p.1 ≤ p.2 := (V n).val.le_of_mem_support_value p hp
      have hinter : Ioc (0 : ℝ≥0) t ∩ Ioc p.1 p.2 = Ioc (min p.1 t) (min p.2 t) := by
        ext s; simp only [mem_inter_iff, mem_Ioc, min_lt_iff, le_min_iff]
        constructor
        · rintro ⟨⟨_, ht'⟩, ⟨h1, h2⟩⟩
          exact ⟨Or.inl h1, h2, ht'⟩
        · rintro ⟨h1, h2, ht'⟩
          rcases h1 with h1 | h1
          · exact ⟨⟨lt_of_le_of_lt zero_le h1, ht'⟩, ⟨h1, h2⟩⟩
          · exact absurd (lt_of_lt_of_le h1 (le_refl _)) (not_lt.mpr ht')
      rw [hinter]
    rw [h_int_V, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hle_p : p.1 ≤ p.2 := (V n).val.le_of_mem_support_value p hp
    have hmin_le : min p.1 t ≤ min p.2 t := min_le_min_right t hle_p
    have h1 := hWtω (min p.1 t) ((min_le_right _ _).trans ht)
    have h2 := hWtω (min p.2 t) ((min_le_right _ _).trans ht)
    have hsp : ∫ s in Ioc (0 : ℝ≥0) (min p.2 t), θ s ω ∂timeMeasure =
        (∫ s in Ioc (0 : ℝ≥0) (min p.1 t), θ s ω ∂timeMeasure) +
        (∫ s in Ioc (min p.1 t) (min p.2 t), θ s ω ∂timeMeasure) := by
      rw [← setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
        (hθ_int_t.mono_set (Ioc_subset_Ioc_right (min_le_right _ _)))
        (hθ_int_t.mono_set fun s hs ↦ ⟨lt_of_le_of_lt bot_le hs.1,
          hs.2.trans (min_le_right _ _)⟩),
        Set.Ioc_union_Ioc_eq_Ioc (show (0 : ℝ≥0) ≤ min p.1 t from bot_le) hmin_le]
    rw [h1, h2, hsp]; ring
  exact tendsto_nhds_unique hiP ((hiQ.add hdQ).congr fun n ↦ (hsimple n).symm)

end WeakFeedbackHelpers

end OptimizationDynamics.OptimalControl.Stochastic
