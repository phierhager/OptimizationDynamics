/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Parabolic
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.NormNum

/-!
# Regression tests for parabolic variational PDEs and optimal control (`24.04`)

1. Explicit verification of the generated semigroup `semigroup t c = Real.exp (-t) * c` on
   `V = H = ℝ` via `hasDerivAt_semigroup_of_mem`, yielding exact closed-form parabolic state,
   backward adjoint, nonzero boundary gradient on `K = Iic 0`, and variational inequality
   optimality (`isMinOn_reducedObjective_iff`).
2. Nonsymmetric 2D coercive variational system (`V = H = EuclideanSpace ℝ (Fin 2)`) checking
   `semigroup_adjoint` and `parabolic_state_adjoint_duality`.
3. Infinite-dimensional separable Hilbert space instantiation (`lp (fun _ : ℕ ↦ ℝ) 2`) for
   `existsUnique_parabolic_optimal_control` and `parabolic_optimal_control_perturbation`.
4. Axiom verification (`#print axioms`) confirming only standard Lean axioms.
-/

noncomputable section

open Filter MeasureTheory Set
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic
open OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.ParabolicControl

section ScalarExactParabolic

private def idOp : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ

private theorem idOp_dense : DenseRange idOp := denseRange_id

private def scalarForm : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := innerSL ℝ

private theorem scalarForm_coercive : IsCoercive scalarForm := by
  refine ⟨1, one_pos, fun v ↦ ?_⟩
  change 1 * |v| * |v| ≤ v * v
  nlinarith only [sq_abs v]

private theorem scalar_in_operator (v : ℝ) :
    v ∈ parabolicOperator idOp scalarForm v :=
  ⟨v, rfl, fun _ ↦ rfl⟩

private theorem scalar_semigroup_eq_exp {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    semigroup idOp scalarForm idOp_dense scalarForm_coercive t x = Real.exp (-t) * x := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [semigroup_zero]
  let f (s : ℝ) : ℝ :=
    Real.exp (-(t - s)) * semigroup idOp scalarForm idOp_dense scalarForm_coercive s x
  have hf_cont : ContinuousOn f (Icc 0 t) := by
    have h1 : ContinuousOn (fun s ↦ Real.exp (-(t - s))) (Icc 0 t) :=
      (Real.continuous_exp.comp (continuous_const.sub continuous_id).neg).continuousOn
    have h2 : ContinuousOn
        (fun s ↦ semigroup idOp scalarForm idOp_dense scalarForm_coercive s x) (Icc 0 t) :=
      (continuousOn_semigroup_apply idOp scalarForm idOp_dense scalarForm_coercive x).mono
        fun _ hs ↦ hs.1
    exact h1.mul h2
  have hf_deriv : ∀ s ∈ Ioo 0 t, HasDerivAt f 0 s := by
    intro s hs
    have hS : HasDerivAt
        (fun r ↦ semigroup idOp scalarForm idOp_dense scalarForm_coercive r x)
        (-semigroup idOp scalarForm idOp_dense scalarForm_coercive s x) s := by
      have hd := (hasDerivAt_semigroup_of_mem idOp scalarForm idOp_dense scalarForm_coercive
        (scalar_in_operator x) hs.1).1
      exact hd
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-(t - r))) (Real.exp (-(t - s))) s := by
      have hl : HasDerivAt (fun r : ℝ ↦ -(t - r)) 1 s :=
        ((hasDerivAt_id s).sub_const t).congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp; ring)
      simpa using hl.exp
    have hmul := hexp.mul hS
    convert hmul using 1
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto ht_pos hf_deriv
    intervalIntegrable_const
    ((hf_cont 0 (left_mem_Icc.mpr ht_pos.le)).mono_left
      (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT ht_pos)))
    ((hf_cont t (right_mem_Icc.mpr ht_pos.le)).mono_left
      (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT ht_pos)))
  rw [intervalIntegral.integral_zero] at hftc
  have hf0 : f 0 = Real.exp (-t) * x := by simp [f, semigroup_zero]
  have hft : f t = semigroup idOp scalarForm idOp_dense scalarForm_coercive t x := by
    simp [f]
  linarith only [hftc, hf0, hft]

private def constLp : ℝ →L[ℝ] Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_const u).toLp (fun _ ↦ u)
      map_add' := fun u v ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_const (u + v) :
            MemLp (fun _ : ℝ ↦ u + v) 2 (volume.restrict (Icc 0 1))),
          MemLp.coeFn_toLp (memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))),
          MemLp.coeFn_toLp (memLp_const v :
            MemLp (fun _ : ℝ ↦ v) 2 (volume.restrict (Icc 0 1))),
          Lp.coeFn_add ((memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u))
            ((memLp_const v :
              MemLp (fun _ : ℝ ↦ v) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ v))]
          with t h1 h2 h3 hadd
        rw [h1, hadd, Pi.add_apply, h2, h3]
      map_smul' := fun c u ↦ by
        apply Lp.ext
        filter_upwards [MemLp.coeFn_toLp (memLp_const (c • u) :
            MemLp (fun _ : ℝ ↦ c • u) 2 (volume.restrict (Icc 0 1))),
          MemLp.coeFn_toLp (memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))),
          Lp.coeFn_smul c ((memLp_const u :
            MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u))]
          with t h1 h2 hsm
        rw [RingHom.id_apply, h1, hsm, Pi.smul_apply, h2] }
    1
    (fun u ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
        ← real_inner_self_eq_norm_sq, L2.inner_def]
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hc : (fun _ : ℝ ↦ u) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          ((memLp_const u : MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp
            (fun _ ↦ u)) :=
        (MemLp.coeFn_toLp _).symm
      have hcongr :
          (fun t : ℝ ↦ ⟪((memLp_const u :
              MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u)) t,
            ((memLp_const u :
              MemLp (fun _ : ℝ ↦ u) 2 (volume.restrict (Icc 0 1))).toLp (fun _ ↦ u)) t⟫_ℝ)
            =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun _ ↦ u ^ 2 := by
        filter_upwards [hc] with t ht
        rw [← ht]
        change u * u = u ^ 2
        ring
      rw [MeasureTheory.integral_congr_ae hcongr, MeasureTheory.integral_const]
      simp [Measure.real, Real.volume_Icc])

private theorem scalar_zero_state_zero (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Parabolic.state idOp scalarForm idOp_dense scalarForm_coercive constLp 0 0 0 t = 0 := by
  have huniq := Parabolic.state_unique idOp scalarForm idOp_dense scalarForm_coercive
    constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : ℝ) zero_le_one (0 : ℝ)
    (y := fun _ ↦ (0 : ℝ))
  have his : IsWeakParabolicSolution idOp scalarForm 1 0
      (fun s ↦ (constLp (0 : ℝ) + 0) s) (fun _ ↦ 0) := by
    refine ⟨continuousOn_const, rfl, fun s hs φ w₀ _ ↦ ?_⟩
    have hcongr : ∫ r in (0 : ℝ)..s, ⟪(constLp (0 : ℝ) + 0 : Lp ℝ 2 _) r, φ⟫_ℝ = 0 := by
      have hae : (constLp (0 : ℝ) + (0 : Lp ℝ 2 _) : Lp ℝ 2 _) =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
          0 := by
        rw [map_zero, add_zero]
        exact Lp.coeFn_zero _ 2 (volume.restrict (Icc (0 : ℝ) 1))
      refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
      rw [uIoc_of_le hs.1, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)) hae] with r hr
      rw [hr]
      simp
    rw [hcongr]
    simp
  exact (huniq his ht).symm

private theorem scalar_constrained_boundary_optimum :
    IsMinOn (Parabolic.reducedObjective idOp scalarForm idOp_dense scalarForm_coercive
      (T := (1 : ℝ)) zero_le_one constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : ℝ)
      (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ)
      idOp (1 : ℝ) (1 : ℝ)) (Iic (0 : ℝ)) (0 : ℝ) := by
  refine (Parabolic.isMinOn_reducedObjective_iff idOp scalarForm idOp_dense scalarForm_coercive
    (T := (1 : ℝ)) zero_le_one constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : ℝ)
    (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ) idOp (1 : ℝ) (1 : ℝ)
    (convex_Iic 0) zero_le_one (mem_Iic.mpr le_rfl)).mpr fun v hv ↦ ?_
  have hst : Parabolic.state idOp scalarForm idOp_dense scalarForm_coercive constLp 0 0 0 1 = 0 :=
    scalar_zero_state_zero 1 (right_mem_Icc.mpr zero_le_one)
  have h_adj_nonpos :
      0 ≤ ⟪constLp.adjoint (Parabolic.adjointStateL2 idOp scalarForm idOp_dense scalarForm_coercive
        (T := (1 : ℝ)) zero_le_one constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : ℝ)
        (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ) idOp (1 : ℝ) (0 : ℝ)),
        v - 0⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def]
    have hconst := MemLp.coeFn_toLp (memLp_const (v - 0) :
      MemLp (fun _ : ℝ ↦ v - 0) 2 (volume.restrict (Icc (0 : ℝ) 1)))
    have hadj_ae := Parabolic.adjointStateL2_ae_eq idOp scalarForm idOp_dense scalarForm_coercive
      (T := (1 : ℝ)) zero_le_one constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : ℝ)
      (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ) idOp (1 : ℝ) (0 : ℝ)
    have hcongr :
        (fun t : ℝ ↦ ⟪Parabolic.adjointStateL2 idOp scalarForm idOp_dense scalarForm_coercive
            (T := (1 : ℝ)) zero_le_one constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)))
            (0 : ℝ) (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ) idOp (1 : ℝ)
            (0 : ℝ) t, constLp (v - 0) t⟫_ℝ)
          =ᵐ[volume.restrict (Icc (0 : ℝ) 1)]
        fun t : ℝ ↦ (-Real.exp (-(1 - t))) * (v - 0) := by
      filter_upwards [hadj_ae, hconst, ae_restrict_mem measurableSet_Icc] with t hat hct ht
      have hconst_pt : constLp (v - 0) t = v - 0 := hct
      rw [hat, hconst_pt]
      have hadj_val : Parabolic.adjointState idOp scalarForm idOp_dense scalarForm_coercive
          (T := (1 : ℝ)) zero_le_one constLp (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1))) (0 : ℝ)
          (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ) (0 : ℝ) idOp (1 : ℝ) (0 : ℝ) t =
          -Real.exp (-(1 - t)) := by
        dsimp [Parabolic.adjointState]
        have hadj_idOp : idOp.adjoint = idOp := ContinuousLinearMap.adjoint_id (𝕜 := ℝ) (E := ℝ)
        have hid0 : idOp (0 : ℝ) = 0 := by simp [idOp]
        have hid01 : idOp (0 - (1 : ℝ)) = (-1 : ℝ) := by simp [idOp]
        rw [hst, hadj_idOp, hid0, hid01]
        have hzero_lp :
            ((ContinuousLinearMap.adjoint (0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ))
              ((0 : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) →L[ℝ] ℝ)
                (Parabolic.stateL2 idOp scalarForm idOp_dense scalarForm_coercive constLp 0 0
                  zero_le_one 0) - 0)) = 0 := by simp
        rw [hzero_lp]
        let zlp : Lp ℝ 2 (volume.restrict (Icc (0 : ℝ) 1)) := 0
        let zf : ℝ → ℝ := zlp
        have hback := backwardAdjoint_eq_mildSolution_reverse idOp scalarForm idOp_dense
          scalarForm_coercive 1 (-1 : ℝ) zf t
        rw [hback]
        dsimp [mildSolution]
        have hsrc_ae : zf =ᵐ[volume.restrict (Icc (0 : ℝ) 1)] 0 :=
          Lp.coeFn_zero _ 2 (volume.restrict (Icc (0 : ℝ) 1))
        have hint0 :
            ∫ s in (0 : ℝ)..(1 - t), semigroup idOp scalarForm.flip idOp_dense
              (isCoercive_flip scalarForm scalarForm_coercive) ((1 - t) - s) (zf (1 - s)) = 0 := by
          have hsub :
              ∫ s in (0 : ℝ)..(1 - t), semigroup idOp scalarForm.flip idOp_dense
                (isCoercive_flip scalarForm scalarForm_coercive) ((1 - t) - s) (zf (1 - s)) =
              ∫ r in t..1, semigroup idOp scalarForm.flip idOp_dense
                (isCoercive_flip scalarForm scalarForm_coercive) (r - t) (zf r) := by
            have hc := intervalIntegral.integral_comp_sub_left
              (fun r ↦ semigroup idOp scalarForm.flip idOp_dense
                (isCoercive_flip scalarForm scalarForm_coercive) (r - t) (zf r))
              (1 : ℝ) (a := (0 : ℝ)) (b := 1 - t)
            simpa [sub_right_comm, sub_sub_cancel] using hc
          rw [hsub]
          refine (intervalIntegral.integral_congr_ae ?_).trans intervalIntegral.integral_zero
          rw [uIoc_of_le ht.2, ← ae_restrict_iff' measurableSet_Ioc]
          filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht.1)) hsrc_ae] with r hr
          rw [hr, Pi.zero_apply, map_zero]
        rw [hint0, add_zero]
        have harg : semigroup idOp scalarForm.flip idOp_dense
            (isCoercive_flip scalarForm scalarForm_coercive) (1 - t) (-1 : ℝ) =
            semigroup idOp scalarForm idOp_dense scalarForm_coercive (1 - t) (-1 : ℝ) := by
          have hsub : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
          have := semigroup_adjoint idOp scalarForm idOp_dense scalarForm_coercive (1 - t)
          have hadj_id : (semigroup idOp scalarForm idOp_dense scalarForm_coercive
              (1 - t)).adjoint = semigroup idOp scalarForm idOp_dense scalarForm_coercive
              (1 - t) := by
            refine ContinuousLinearMap.ext fun x ↦ ext_inner_right ℝ fun y ↦ ?_
            rw [ContinuousLinearMap.adjoint_inner_left, scalar_semigroup_eq_exp hsub,
              scalar_semigroup_eq_exp hsub]
            simp only [RCLike.inner_apply, conj_trivial]
            ring
          rw [this] at hadj_id
          have hflip := congrArg (fun T : ℝ →L[ℝ] ℝ ↦ T (-1)) hadj_id
          simpa only [adjointSemigroup] using hflip
        rw [harg, scalar_semigroup_eq_exp (sub_nonneg.mpr ht.2)]
        ring
      rw [hadj_val]
      simp only [RCLike.inner_apply, conj_trivial]
      ring
    rw [MeasureTheory.integral_congr_ae hcongr]
    refine MeasureTheory.integral_nonneg fun t ↦ ?_
    have hv0 : v - 0 ≤ 0 := by simpa using hv
    exact mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr (Real.exp_pos _).le) hv0
  simpa only [smul_zero, add_zero] using h_adj_nonpos

end ScalarExactParabolic

section Nonsymmetric2D

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

private theorem nonsymmA_bound (x y : R2) :
    |2 * x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + 3 * x 1 * y 1| ≤ 7 * ‖x‖ * ‖y‖ := by
  have h0x : |x 0| ≤ ‖x‖ := PiLp.norm_apply_le x 0
  have h1x : |x 1| ≤ ‖x‖ := PiLp.norm_apply_le x 1
  have h0y : |y 0| ≤ ‖y‖ := PiLp.norm_apply_le y 0
  have h1y : |y 1| ≤ ‖y‖ := PiLp.norm_apply_le y 1
  have hb (u v : ℝ) (hu : |u| ≤ ‖x‖) (hv : |v| ≤ ‖y‖) : |u * v| ≤ ‖x‖ * ‖y‖ := by
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) (norm_nonneg _)
  have h00 := hb (x 0) (y 0) h0x h0y
  have h01 := hb (x 0) (y 1) h0x h1y
  have h10 := hb (x 1) (y 0) h1x h0y
  have h11 := hb (x 1) (y 1) h1x h1y
  have h2 : |2 * x 0 * y 0| ≤ 2 * (‖x‖ * ‖y‖) := by
    rw [mul_assoc, abs_mul, show |(2 : ℝ)| = 2 by norm_num]
    linarith [h00]
  have h3 : |3 * x 1 * y 1| ≤ 3 * (‖x‖ * ‖y‖) := by
    rw [mul_assoc, abs_mul, show |(3 : ℝ)| = 3 by norm_num]
    linarith [h11]
  have hsub : |2 * x 0 * y 0 + x 0 * y 1 - x 1 * y 0| ≤
      |2 * x 0 * y 0 + x 0 * y 1| + |x 1 * y 0| := by
    simpa using abs_sub_le (2 * x 0 * y 0 + x 0 * y 1) 0 (x 1 * y 0)
  calc |2 * x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + 3 * x 1 * y 1|
    _ ≤ |2 * x 0 * y 0 + x 0 * y 1 - x 1 * y 0| + |3 * x 1 * y 1| := abs_add_le _ _
    _ ≤ (|2 * x 0 * y 0 + x 0 * y 1| + |x 1 * y 0|) + |3 * x 1 * y 1| :=
      add_le_add hsub le_rfl
    _ ≤ ((|2 * x 0 * y 0| + |x 0 * y 1|) + |x 1 * y 0|) + |3 * x 1 * y 1| :=
      add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl
    _ ≤ ((2 * (‖x‖ * ‖y‖) + ‖x‖ * ‖y‖) + ‖x‖ * ‖y‖) + 3 * (‖x‖ * ‖y‖) :=
      add_le_add (add_le_add (add_le_add h2 h01) h10) h3
    _ = 7 * ‖x‖ * ‖y‖ := by ring

private def nonsymmA : R2 →L[ℝ] R2 →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ LinearMap.mkContinuous
        { toFun := fun y ↦ 2 * x 0 * y 0 + x 0 * y 1 - x 1 * y 0 + 3 * x 1 * y 1
          map_add' := fun y₁ y₂ ↦ by simp; ring
          map_smul' := fun c y ↦ by simp; ring }
        (7 * ‖x‖)
        (fun y ↦ nonsymmA_bound x y)
      map_add' := fun x₁ x₂ ↦ by ext y; simp; ring
      map_smul' := fun c x ↦ by ext y; simp; ring }
    7
    (fun x ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun y ↦ nonsymmA_bound x y)

private theorem nonsymmA_coercive : IsCoercive nonsymmA := by
  refine ⟨2, by norm_num, fun x ↦ ?_⟩
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
  change 2 * ‖x‖ * ‖x‖ ≤ 2 * x 0 * x 0 + x 0 * x 1 - x 1 * x 0 + 3 * x 1 * x 1
  nlinarith [hnorm, sq_nonneg (x 1)]

private theorem nonsymmA_isNonsymm :
    nonsymmA (EuclideanSpace.single 0 1) (EuclideanSpace.single 1 1) ≠
      nonsymmA (EuclideanSpace.single 1 1) (EuclideanSpace.single 0 1) := by
  simp [nonsymmA]
  norm_num

private theorem nonsymm_duality (T : ℝ) (hT : 0 ≤ T) (y₀ pT : R2) :
    ⟪pT, mildSolution (ContinuousLinearMap.id ℝ R2) nonsymmA denseRange_id nonsymmA_coercive
        y₀ (fun _ ↦ 0) T⟫_ℝ =
      ⟪backwardAdjoint (ContinuousLinearMap.id ℝ R2) nonsymmA denseRange_id nonsymmA_coercive
        T pT (fun _ ↦ 0) 0, y₀⟫_ℝ := by
  have hd := parabolic_state_adjoint_duality (ContinuousLinearMap.id ℝ R2) nonsymmA denseRange_id
    nonsymmA_coercive hT y₀ pT (integrableOn_zero) (integrableOn_zero)
  simp only [inner_zero_left, inner_zero_right, intervalIntegral.integral_zero] at hd
  linarith only [hd]

end Nonsymmetric2D

section InfiniteDimHilbert

private abbrev SeqHilbert := lp (fun _ : ℕ ↦ ℝ) 2

private theorem infdim_parabolic_control_exists_unique
    {T : ℝ} (hT : 0 ≤ T)
    (a : SeqHilbert →L[ℝ] SeqHilbert →L[ℝ] ℝ) (ha : IsCoercive a)
    (B : SeqHilbert →L[ℝ] Lp SeqHilbert 2 (volume.restrict (Icc 0 T)))
    (f : Lp SeqHilbert 2 (volume.restrict (Icc 0 T))) (y₀ yd yT : SeqHilbert)
    (C : Lp SeqHilbert 2 (volume.restrict (Icc 0 T)) →L[ℝ] SeqHilbert)
    (CT : SeqHilbert →L[ℝ] SeqHilbert) :
    ∃! u, u ∈ (Metric.closedBall (0 : SeqHilbert) 1) ∧
      IsMinOn (Parabolic.reducedObjective (ContinuousLinearMap.id ℝ SeqHilbert) a
        denseRange_id ha hT B f y₀ C yd CT yT 1) (Metric.closedBall (0 : SeqHilbert) 1) u :=
  Parabolic.existsUnique_parabolic_optimal_control (ContinuousLinearMap.id ℝ SeqHilbert) a
    denseRange_id ha hT B f y₀ C yd CT yT 1 (convex_closedBall 0 1) Metric.isClosed_closedBall
    (Metric.nonempty_closedBall.mpr zero_le_one) one_pos

end InfiniteDimHilbert

#print axioms OptimizationDynamics.PDE.Parabolic.parabolicOperator_isMaximallyMonotone
#print axioms OptimizationDynamics.PDE.Parabolic.semigroup_adjoint
#print axioms OptimizationDynamics.PDE.Parabolic.semigroup_energy_identity
#print axioms OptimizationDynamics.PDE.Parabolic.continuousOn_mildSolution
#print axioms OptimizationDynamics.PDE.Parabolic.mildSolution_isWeakParabolicSolution
#print axioms OptimizationDynamics.PDE.Parabolic.eqOn_mildSolution_of_isWeakParabolicSolution
#print axioms OptimizationDynamics.PDE.Parabolic.parabolic_state_adjoint_duality
#print axioms OptimizationDynamics.OptimalControl.Parabolic.hasFDerivAt_reducedObjective
#print axioms OptimizationDynamics.OptimalControl.Parabolic.isMinOn_reducedObjective_iff
#print axioms OptimizationDynamics.OptimalControl.Parabolic.existsUnique_parabolic_optimal_control
#print axioms OptimizationDynamics.OptimalControl.Parabolic.parabolic_optimal_control_perturbation

end OptimizationDynamicsTest.ParabolicControl
