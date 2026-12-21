/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.Semilinear
public import OptimizationDynamics.OptimalControl.SobolevElliptic
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.StrongMonotone
public import OptimizationDynamics.Game.Equilibrium

/-!
# General infinite-dimensional nonlinear control and nonpotential PDE Nash games

Deepens roadmap entries `24.12` (infinite-dimensional dynamical/semilinear optimal
control) and `24.13` (general nonpotential PDE-constrained Nash games):

1. **Differentiable semilinear parabolic optimal control** (`24.04`, `24.12`):
   connects `hasFDerivAt_semilinearStateBCF` and `semilinear_linearized_adjoint_duality`
   to construct the backward semilinear parabolic adjoint `p(u)`, compute the exact
   Fréchet derivative `B^* p(u) + α u` of the space–time + terminal tracking objective,
   and prove the first-order necessary variational inequality on arbitrary convex `K ⊆ U`.
2. **Nonpotential separate-observation affine-PDE Nash games** (`24.13`):
   finitely many players share a single state `y(u) = y₀ + ∑ j, S j (u j)` while having
   distinct observation operators `C i : Y →L[ℝ] Z i`, distinct targets `z i`, and
   distinct regularization weights `α i > 0`. Under explicit diagonal dominance of the
   coupling matrix `M_{ij} = ‖C i‖² ‖S i‖ ‖S j‖`, we prove strong monotonicity of the
   pseudo-gradient on `PiLp 2 U`, establish existence and uniqueness of the Nash
   equilibrium via `VI.existsUnique_isVISolution_of_isStronglyMonotoneOn`, and specialize
   to concrete **elliptic `BoxH1Zero`**, **parabolic heat `BoxH1Zero`**, and **coupled
   per-player adjoint PDE** Nash systems.
3. **Semilinear 1D elliptic PDE Nash games** (`24.13`):
   characterizes unilateral Nash optimality for finitely many players sharing the
   monotone semilinear state `-κ y'' + c₀ y + φ(y) = f₀ + ∑ j, B j (u j)` via the
   coupled nonlinear state and per-player linearized elliptic adjoint PDE system.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset WithLp
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic
open OptimizationDynamics.OptimalControl.SobolevElliptic
open scoped InnerProductSpace BoundedContinuousFunction NNReal

namespace OptimizationDynamics.OptimalControl.SemilinearEvolutionNash

section SemilinearParabolicControl

variable {V H U : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
  (hι_dense : DenseRange ι) (ha : IsCoercive a)
  {T : ℝ} (hT : 0 ≤ T) (y₀ : H)
  (B : U →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T)))
  (f : Lp H 2 (volume.restrict (Icc 0 T)))
  {L : ℝ≥0} {N : H → H} (hN : LipschitzWith L N)
  (DN : H → H →L[ℝ] H) (hDN_cont : Continuous DN) (hDN_bound : ∀ x : H, ‖DN x‖ ≤ (L : ℝ))
  (yd : Icc 0 T →ᵇ H) (yT : H) (α : ℝ)

/-- Tracking objective for the semilinear parabolic optimal control problem:
`(1/2) ∫₀ᵀ ‖y(u)(t) - y_d(t)‖² dt + (1/2) ‖y(u)(T) - y_T‖² + (α/2) ‖u‖²`. -/
def semilinearParabolicObjective (u : U) : ℝ :=
  let y := semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B u + f)) hN
  (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖y t - yd (projIcc 0 T hT t)‖ ^ 2) +
    (1 / 2 : ℝ) * ‖y T - yT‖ ^ 2 +
    α / 2 * ‖u‖ ^ 2

/-- Backward semilinear parabolic adjoint state `p(u)` associated with control `u`,
solving `p' - A^* p - DN(y(u))^* p = -(y(u) - y_d)` with terminal condition
`p(T) = y(u)(T) - y_T`. -/
def semilinearParabolicAdjoint (u : U) (t : ℝ) : H :=
  let y := semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B u + f)) hN
  let DNt : ℝ → H →L[ℝ] H := fun s ↦ DN (y s)
  have hDNt_b : ∀ s ∈ Icc 0 T, ‖DNt s‖ ≤ (L : ℝ) := fun s _ ↦ hDN_bound (y s)
  have hDNt_c : ContinuousOn DNt (Icc 0 T) :=
    hDN_cont.comp_continuousOn (continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
      (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
      (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous))
  have hr : IntegrableOn (fun s ↦ y s - yd (projIcc 0 T hT s)) (Icc 0 T) :=
    ((continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
        (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
        (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous)).sub
      (yd.continuous.comp continuous_projIcc).continuousOn).integrableOn_Icc
  semilinearBackwardAdjoint ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c (y T - yT) hr t

/-- Bounded linear map sending `z : Icc 0 T →ᵇ H` to its `L²(0, T; H)` class. -/
def bcfToL2 : (Icc 0 T →ᵇ H) →L[ℝ] Lp H 2 (volume.restrict (Icc 0 T)) :=
  have hmem : ∀ z : Icc 0 T →ᵇ H,
      MemLp (fun t ↦ z (projIcc 0 T hT t)) 2 (volume.restrict (Icc 0 T)) := fun z ↦
    MemLp.of_bound (μ := volume.restrict (Icc 0 T))
      ((z.continuous.comp continuous_projIcc).aestronglyMeasurable) ‖z‖
      (Eventually.of_forall fun t ↦ z.norm_coe_le_norm _)
  LinearMap.mkContinuous
    { toFun := fun z ↦ (hmem z).toLp _
      map_add' := fun z₁ z₂ ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem (z₁ + z₂)).coeFn_toLp, (hmem z₁).coeFn_toLp,
          (hmem z₂).coeFn_toLp, Lp.coeFn_add ((hmem z₁).toLp _) ((hmem z₂).toLp _)]
          with t ht1 ht2 ht3 ht4
        rw [ht1, ht4, Pi.add_apply, ht2, ht3]; rfl
      map_smul' := fun c z ↦ by
        refine Lp.ext ?_
        filter_upwards [(hmem (c • z)).coeFn_toLp, (hmem z).coeFn_toLp,
          Lp.coeFn_smul c ((hmem z).toLp _)] with t ht1 ht2 ht3
        simp only [RingHom.id_apply] at ht3 ⊢
        rw [ht1, ht3, Pi.smul_apply, ht2]; rfl }
    (Real.sqrt T) fun z ↦ by
      refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))).mp ?_
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, Real.sq_sqrt hT]
      have hm := hmem z
      have hcongr : (fun t ↦ ⟪(hm.toLp _ : ℝ → H) t, (hm.toLp _ : ℝ → H) t⟫_ℝ) =ᵐ[
          volume.restrict (Icc 0 T)] fun t ↦ ‖z (projIcc 0 T hT t)‖ ^ 2 := by
        filter_upwards [hm.coeFn_toLp] with t ht
        rw [ht, real_inner_self_eq_norm_sq]
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      rw [integral_congr_ae hcongr]
      calc ∫ t in Icc 0 T, ‖z (projIcc 0 T hT t)‖ ^ 2
          ≤ ∫ _ in Icc 0 T, ‖z‖ ^ 2 := by
            refine setIntegral_mono_on (hm.norm.integrable_sq) (integrable_const _)
              measurableSet_Icc fun t _ ↦ ?_
            exact sq_le_sq.mpr (by
              simpa [abs_of_nonneg (norm_nonneg _)] using z.norm_coe_le_norm _)
        _ = T * ‖z‖ ^ 2 := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Icc,
              ENNReal.toReal_ofReal (by linarith), sub_zero]

omit [CompleteSpace U] in
private lemma semilinearParabolicObjective_eq (u : U) :
    semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN yd yT α u =
      (1 / 2 : ℝ) * ‖bcfToL2 hT (semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u - yd)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u
          ⟨T, right_mem_Icc.mpr hT⟩ - yT‖ ^ 2 +
        α / 2 * ‖u‖ ^ 2 := by
  dsimp [semilinearParabolicObjective]
  have h1 : ‖bcfToL2 hT (semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u - yd)‖ ^ 2 =
      ∫ t in (0 : ℝ)..T,
        ‖semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B u + f)) hN t -
          yd (projIcc 0 T hT t)‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def, intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    let z := semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u - yd
    have hm : MemLp (fun t ↦ z (projIcc 0 T hT t)) 2 (volume.restrict (Icc 0 T)) :=
      MemLp.of_bound ((z.continuous.comp continuous_projIcc).aestronglyMeasurable) ‖z‖
        (Eventually.of_forall fun t ↦ z.norm_coe_le_norm _)
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [hm.coeFn_toLp, ae_restrict_mem measurableSet_Icc] with t ht htI
    change ⟪(hm.toLp _ : ℝ → H) t, (hm.toLp _ : ℝ → H) t⟫_ℝ = _
    rw [ht, real_inner_self_eq_norm_sq]
    have hpr : projIcc 0 T hT t = ⟨t, htI⟩ := projIcc_of_mem hT htI
    simp [z, semilinearStateBCF, hpr]
    rfl
  rw [h1]
  rfl

omit [CompleteSpace U] in
/-- **Fréchet derivative of the semilinear parabolic tracking objective** via the
backward semilinear parabolic adjoint `semilinearParabolicAdjoint`. -/
@[main_result, folklore]
theorem hasFDerivAt_semilinearParabolicObjective
    (hN_fderiv : ∀ x : H, HasFDerivAt N (DN x) x) (u : U) :
    let p := semilinearParabolicAdjoint ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound
      yd yT u
    ∃ pL2 : Lp H 2 (volume.restrict (Icc 0 T)),
      pL2 =ᵐ[volume.restrict (Icc 0 T)] p ∧
      HasFDerivAt (semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN yd yT α)
        ((innerSL ℝ pL2).comp B + α • innerSL ℝ u) u := by
  let y := semilinearMildSolution ι a hι_dense ha hT y₀ (integrableOn_of_lp (B u + f)) hN
  let DNt : ℝ → H →L[ℝ] H := fun s ↦ DN (y s)
  have hDNt_b : ∀ s ∈ Icc 0 T, ‖DNt s‖ ≤ (L : ℝ) := fun s _ ↦ hDN_bound (y s)
  have hy_c : ContinuousOn y (Icc 0 T) :=
    continuousOn_timeDepMildSolution ι a hι_dense ha hT L.2 y₀ _
      (forcingSub_integrable (integrableOn_of_lp (B u + f))) (forcingSub_lip hN)
      (forcingSub_meas (integrableOn_of_lp (B u + f)) hN.continuous)
  have hDNt_c : ContinuousOn DNt (Icc 0 T) := hDN_cont.comp_continuousOn hy_c
  let p := semilinearParabolicAdjoint ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound
    yd yT u
  have hp_c : ContinuousOn p (Icc 0 T) := by
    let DNrev : ℝ → H →L[ℝ] H := fun τ ↦ (DNt (T - τ)).adjoint
    have hDNrev_norm : ∀ τ ∈ Icc 0 T, ‖DNrev τ‖ ≤ (L : ℝ) := fun τ hτ ↦ by
      dsimp only [DNrev]; rw [ContinuousLinearMap.adjoint.norm_map]
      exact hDNt_b (T - τ) ⟨sub_nonneg.mpr hτ.2, sub_le_self T hτ.1⟩
    have hDNrev_cont : ContinuousOn DNrev (Icc 0 T) :=
      ContinuousLinearMap.adjoint.continuous.comp_continuousOn
        (hDNt_c.comp (continuous_const.sub continuous_id).continuousOn
          fun τ hτ ↦ ⟨sub_nonneg.mpr hτ.2, sub_le_self T hτ.1⟩)
    have hr : IntegrableOn (fun s ↦ y s - yd (projIcc 0 T hT s)) (Icc 0 T) :=
      (hy_c.sub (yd.continuous.comp continuous_projIcc).continuousOn).integrableOn_Icc
    have hr_rev : IntegrableOn (fun τ ↦ y (T - τ) - yd (projIcc 0 T hT (T - τ))) (Icc 0 T) := by
      have heqv :=
        (((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hr).comp_sub_left T).symm
      rw [sub_self, sub_zero] at heqv
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mp heqv
    have hqc := continuousOn_timeDepMildSolution ι a.flip hι_dense (isCoercive_flip a ha) hT L.2
      (y T - yT) _ (linForcing_integrable hr_rev DNrev) (linForcing_lip DNrev hDNrev_norm)
      (linForcing_meas hr_rev DNrev hDNrev_cont)
    exact hqc.comp (continuous_const.sub continuous_id).continuousOn
      fun t ht ↦ ⟨sub_nonneg.mpr ht.2, sub_le_self T ht.1⟩
  obtain ⟨Cp, hCp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_c
  have hp_mem : MemLp p 2 (volume.restrict (Icc 0 T)) :=
    MemLp.of_bound (hp_c.aestronglyMeasurable measurableSet_Icc) Cp
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht; exact hCp t ht)
  let pL2 : Lp H 2 (volume.restrict (Icc 0 T)) := hp_mem.toLp p
  refine ⟨pL2, hp_mem.coeFn_toLp, ?_⟩
  have heq_fun : semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN yd yT α =
      fun v ↦ (1 / 2 : ℝ) *
          ‖bcfToL2 hT (semilinearStateBCF ι a hι_dense ha hT y₀ B f hN v - yd)‖ ^ 2 +
        (1 / 2 : ℝ) * ‖semilinearStateBCF ι a hι_dense ha hT y₀ B f hN v
          ⟨T, right_mem_Icc.mpr hT⟩ - yT‖ ^ 2 +
        α / 2 * ‖v‖ ^ 2 :=
    funext (semilinearParabolicObjective_eq ι a hι_dense ha hT y₀ B f hN yd yT α)
  rw [heq_fun]
  have hS := hasFDerivAt_semilinearStateBCF ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound
    hN_fderiv u
  have hL2 := ((bcfToL2 hT).hasFDerivAt.comp u (hS.sub_const yd)).norm_sq.const_mul (1 / 2 : ℝ)
  have hT_pt := (((BoundedContinuousFunction.evalCLM ℝ ⟨T, right_mem_Icc.mpr hT⟩).hasFDerivAt.comp u
    hS).sub_const yT).norm_sq.const_mul (1 / 2 : ℝ)
  have hreg := (hasFDerivAt_id u).norm_sq.const_mul (α / 2)
  refine ((hL2.add hT_pt).add hreg).congr_fderiv ?_
  ext h
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, innerSL_apply_apply, id_eq,
    ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
  let w := linearizedParabolic ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
    (integrableOn_of_lp (B h))
  have hr : IntegrableOn (fun s ↦ y s - yd (projIcc 0 T hT s)) (Icc 0 T) :=
    (hy_c.sub (yd.continuous.comp continuous_projIcc).continuousOn).integrableOn_Icc
  have hdual := semilinear_linearized_adjoint_duality ι a hι_dense ha hT L.2 DNt hDNt_b hDNt_c
    (y T - yT) (integrableOn_of_lp (B h)) hr
  have hterm1 : ⟪bcfToL2 hT (semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u - yd),
      bcfToL2 hT (semilinearStateDeriv ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound u h)⟫_ℝ =
      ∫ t in (0 : ℝ)..T, ⟪y t - yd (projIcc 0 T hT t), w t⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    let z1 := semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u - yd
    let z2 := semilinearStateDeriv ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound u h
    have hm1 : MemLp (fun t ↦ z1 (projIcc 0 T hT t)) 2 (volume.restrict (Icc 0 T)) :=
      MemLp.of_bound ((z1.continuous.comp continuous_projIcc).aestronglyMeasurable) ‖z1‖
        (Eventually.of_forall fun t ↦ z1.norm_coe_le_norm _)
    have hm2 : MemLp (fun t ↦ z2 (projIcc 0 T hT t)) 2 (volume.restrict (Icc 0 T)) :=
      MemLp.of_bound ((z2.continuous.comp continuous_projIcc).aestronglyMeasurable) ‖z2‖
        (Eventually.of_forall fun t ↦ z2.norm_coe_le_norm _)
    refine integral_congr_ae ?_
    filter_upwards [hm1.coeFn_toLp, hm2.coeFn_toLp, ae_restrict_mem measurableSet_Icc]
      with t h1 h2 ht
    change ⟪(hm1.toLp _ : ℝ → H) t, (hm2.toLp _ : ℝ → H) t⟫_ℝ = _
    rw [h1, h2, projIcc_of_mem hT ht]
    rfl
  have hrhs : ⟪pL2, B h⟫_ℝ = ∫ t in (0 : ℝ)..T, ⟪p t, ⇑(B h) t⟫_ℝ := by
    rw [L2.inner_def, intervalIntegral.integral_of_le hT,
      MeasureTheory.setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
    refine integral_congr_ae ?_
    filter_upwards [hp_mem.coeFn_toLp] with t ht
    rw [ht]
  have hterm2 : ⟪semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u
        ⟨T, right_mem_Icc.mpr hT⟩ - yT,
      semilinearStateDeriv ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound u h
        ⟨T, right_mem_Icc.mpr hT⟩⟫_ℝ = ⟪y T - yT, w T⟫_ℝ := rfl
  change (1 / 2 : ℝ) * (2 * ⟪bcfToL2 hT _, bcfToL2 hT _⟫_ℝ) +
      (1 / 2 : ℝ) * (2 * ⟪_, _⟫_ℝ) +
      α / 2 * (2 * ⟪u, h⟫_ℝ) = ⟪pL2, B h⟫_ℝ + α * ⟪u, h⟫_ℝ
  dsimp only [Function.comp]
  rw [hterm1, hrhs]
  have hterm2' : ⟪(BoundedContinuousFunction.evalCLM ℝ ⟨T, right_mem_Icc.mpr hT⟩)
        (semilinearStateBCF ι a hι_dense ha hT y₀ B f hN u) - yT,
      (BoundedContinuousFunction.evalCLM ℝ ⟨T, right_mem_Icc.mpr hT⟩)
        (semilinearStateDeriv ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound u h)⟫_ℝ =
      ⟪y T - yT, w T⟫_ℝ := hterm2
  rw [hterm2']
  dsimp only [w, p, semilinearParabolicAdjoint] at *
  linarith [hdual]

omit [CompleteSpace U] in
/-- **First-order necessary optimality VI for semilinear parabolic PDE control.** -/
@[main_result, folklore]
theorem semilinearParabolic_optimal_control_vi
    (hN_fderiv : ∀ x : H, HasFDerivAt N (DN x) x) {K : Set U} (hK : Convex ℝ K)
    {u : U} (hu : u ∈ K)
    (hmin : IsMinOn (semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN yd yT α) K u) :
    let p := semilinearParabolicAdjoint ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound
      yd yT u
    ∃ pL2 : Lp H 2 (volume.restrict (Icc 0 T)),
      pL2 =ᵐ[volume.restrict (Icc 0 T)] p ∧
      ∀ v ∈ K, 0 ≤ ⟪pL2, B (v - u)⟫_ℝ + α * ⟪u, v - u⟫_ℝ := by
  obtain ⟨pL2, hp_ae, hfderiv⟩ :=
    hasFDerivAt_semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN DN hDN_cont hDN_bound
      yd yT α hN_fderiv u
  refine ⟨pL2, hp_ae, fun v hv ↦ ?_⟩
  let d := v - u
  have hline : HasDerivAt (fun t : ℝ ↦ u + t • d) d 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ t • d) ((1 : ℝ) • d) 0 :=
      (hasDerivAt_id' (0 : ℝ)).smul_const d
    simpa only [one_smul] using h1.const_add u
  have hf_u : HasFDerivAt (semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN yd yT α)
      ((innerSL ℝ pL2).comp B + α • innerSL ℝ u) (u + (0 : ℝ) • d) := by
    simpa using hfderiv
  have hφ_d := HasFDerivAt.comp_hasDerivAt 0 hf_u hline
  have hlim : Tendsto (fun t : ℝ ↦
      (semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN yd yT α (u + t • d) -
        semilinearParabolicObjective ι a hι_dense ha hT y₀ B f hN yd yT α u) / t)
      (𝓝[>] 0) (𝓝 (⟪pL2, B d⟫_ℝ + α * ⟪u, d⟫_ℝ)) := by
    have hs := (hasDerivWithinAt_iff_tendsto_slope.mp
      (hφ_d.hasDerivWithinAt (s := Ioi (0 : ℝ)))).mono_left
      (nhdsWithin_mono (0 : ℝ) fun _ ht ↦ ⟨ht, ne_of_gt ht⟩)
    refine hs.congr (fun t ↦ ?_) |>.trans_eq (by
      simp [innerSL_apply_apply, smul_eq_mul])
    simp [Function.comp, slope_def_field]
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ⟨ht0, ht1⟩
  have hmem : u + t • d ∈ K := by
    have heq : u + t • d = (1 - t) • u + t • v := by
      dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
    rw [heq]
    exact hK hu hv (sub_nonneg.mpr ht1.le) ht0.le (by ring)
  exact div_nonneg (sub_nonneg.mpr (hmin hmem)) ht0.le

end SemilinearParabolicControl

section NonpotentialPDENashGame

variable {I : Type*} [Fintype I] [DecidableEq I]
  {U : I → Type*} [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
  [∀ i, CompleteSpace (U i)]
  {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  {Z : I → Type*} [∀ i, NormedAddCommGroup (Z i)] [∀ i, InnerProductSpace ℝ (Z i)]
  [∀ i, CompleteSpace (Z i)]

/-- Shared linear-affine state `y(u) = y₀ + ∑ j, S j (u j)`. -/
def sharedState (S : (i : I) → U i →L[ℝ] Y) (y₀ : Y) (u : (i : I) → U i) : Y :=
  y₀ + ∑ j, S j (u j)

/-- **Nonpotential separate-observation PDE-constrained Nash game**:
player `i` tracks its own target `z i : Z i` through its own observation operator
`C i : Y →L[ℝ] Z i`, with its own regularization weight `α i`. -/
def nonpotentialGame (K : (i : I) → Set (U i)) (S : (i : I) → U i →L[ℝ] Y)
    (y₀ : Y) (C : (i : I) → Y →L[ℝ] Z i) (z : (i : I) → Z i) (α : I → ℝ) : Game I U where
  strategies := K
  loss i u := (1 / 2 : ℝ) * ‖C i (sharedState S y₀ u) - z i‖ ^ 2 + α i / 2 * ‖u i‖ ^ 2

/-- Pseudo-gradient operator on `PiLp 2 U` for `nonpotentialGame`. -/
def nonpotentialPseudoGrad (S : (i : I) → U i →L[ℝ] Y) (y₀ : Y)
    (C : (i : I) → Y →L[ℝ] Z i) (z : (i : I) → Z i) (α : I → ℝ)
    (u : PiLp 2 U) : StrongDual ℝ (PiLp 2 U) :=
  ∑ i : I, ((innerSL ℝ (C i (sharedState S y₀ u.ofLp) - z i)).comp
      ((C i).comp ((S i).comp (PiLp.proj 2 U i))) +
    α i • (innerSL ℝ (u.ofLp i)).comp (PiLp.proj 2 U i))

omit [∀ i, CompleteSpace (U i)] [CompleteSpace Y] [∀ i, CompleteSpace (Z i)] in
private lemma sharedState_deviate (S : (i : I) → U i →L[ℝ] Y) (y₀ : Y)
    (u : (i : I) → U i) (i : I) (v : U i) :
    sharedState S y₀ (Game.deviate u i v) - sharedState S y₀ u = S i (v - u i) := by
  dsimp only [sharedState]
  rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single i]
  · simp [map_sub]
  · intro j _ hj; simp [Game.deviate_of_ne _ hj]
  · simp

/-- Explicit diagonal-dominance strong-monotonicity modulus for `nonpotentialPseudoGrad`. -/
def couplingModulus (S : (i : I) → U i →L[ℝ] Y) (C : (i : I) → Y →L[ℝ] Z i)
    (α : I → ℝ) (μ : ℝ) : Prop :=
  ∀ i : I, μ ≤ α i - ∑ j ∈ Finset.univ.erase i,
    (‖C i‖ ^ 2 * ‖S i‖ * ‖S j‖ + ‖C j‖ ^ 2 * ‖S j‖ * ‖S i‖) / 2

omit [∀ i, CompleteSpace (U i)] [CompleteSpace Y] [∀ i, CompleteSpace (Z i)] in
/-- **Strong monotonicity of the nonpotential PDE Nash pseudo-gradient** under explicit
off-diagonal coupling dominance. -/
theorem nonpotentialPseudoGrad_isStronglyMonotone (S : (i : I) → U i →L[ℝ] Y) (y₀ : Y)
    (C : (i : I) → Y →L[ℝ] Z i) (z : (i : I) → Z i) (α : I → ℝ) {μ : ℝ}
    (hdom : couplingModulus S C α μ) (s : Set (PiLp 2 U)) :
    IsStronglyMonotoneOn μ (nonpotentialPseudoGrad S y₀ C z α) s := by
  intro u _ v _
  let d : PiLp 2 U := u - v
  have hdiff : (nonpotentialPseudoGrad S y₀ C z α u - nonpotentialPseudoGrad S y₀ C z α v) d =
      ∑ i : I, (⟪C i (∑ j : I, S j (d.ofLp j)), C i (S i (d.ofLp i))⟫_ℝ +
        α i * ‖d.ofLp i‖ ^ 2) := by
    simp only [nonpotentialPseudoGrad, _root_.sub_apply,
      _root_.sum_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, _root_.smul_apply,
      innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hst : sharedState S y₀ u.ofLp - sharedState S y₀ v.ofLp =
        ∑ j : I, S j (d.ofLp j) := by
      dsimp [sharedState, d]
      rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← map_sub]
    have h1 : ⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i (d.ofLp i))⟫_ℝ -
        ⟪C i (sharedState S y₀ v.ofLp) - z i, C i (S i (d.ofLp i))⟫_ℝ =
        ⟪C i (∑ j : I, S j (d.ofLp j)), C i (S i (d.ofLp i))⟫_ℝ := by
      rw [← inner_sub_left, sub_sub_sub_cancel_right, ← map_sub, hst]
    have h2 : α i * ⟪u.ofLp i, d.ofLp i⟫_ℝ - α i * ⟪v.ofLp i, d.ofLp i⟫_ℝ =
        α i * ‖d.ofLp i‖ ^ 2 := by
      rw [← mul_sub, ← inner_sub_left, show u.ofLp i - v.ofLp i = d.ofLp i from rfl,
        real_inner_self_eq_norm_sq]
    linarith
  rw [show u - v = d from rfl, hdiff]
  let M : I → I → ℝ := fun i j ↦ ‖C i‖ ^ 2 * ‖S i‖ * ‖S j‖
  have hdiag : ∀ i : I,
      ⟪C i (∑ j : I, S j (d.ofLp j)), C i (S i (d.ofLp i))⟫_ℝ ≥
        - ∑ j ∈ Finset.univ.erase i, M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖ := fun i ↦ by
    have hsplit : ∑ j : I, S j (d.ofLp j) =
        S i (d.ofLp i) + ∑ j ∈ Finset.univ.erase i, S j (d.ofLp j) :=
      (Finset.add_sum_erase Finset.univ (fun j ↦ S j (d.ofLp j)) (Finset.mem_univ i)).symm
    rw [hsplit, map_add, inner_add_left, real_inner_self_eq_norm_sq, map_sum, sum_inner]
    have hnonneg : 0 ≤ ‖C i (S i (d.ofLp i))‖ ^ 2 := sq_nonneg _
    have hcross : ∑ j ∈ Finset.univ.erase i,
          ⟪C i (S j (d.ofLp j)), C i (S i (d.ofLp i))⟫_ℝ ≥
        - ∑ j ∈ Finset.univ.erase i, M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hcs := neg_le_of_abs_le (abs_real_inner_le_norm (C i (S j (d.ofLp j)))
        (C i (S i (d.ofLp i))))
      have hbj : ‖C i (S j (d.ofLp j))‖ ≤ ‖C i‖ * ‖S j‖ * ‖d.ofLp j‖ :=
        ((C i).le_opNorm _).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((S j).le_opNorm _) (norm_nonneg _))
      have hbi : ‖C i (S i (d.ofLp i))‖ ≤ ‖C i‖ * ‖S i‖ * ‖d.ofLp i‖ :=
        ((C i).le_opNorm _).trans (by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left ((S i).le_opNorm _) (norm_nonneg _))
      have hprod : ‖C i (S j (d.ofLp j))‖ * ‖C i (S i (d.ofLp i))‖ ≤
          M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖ := by
        have h := mul_le_mul hbj hbi (norm_nonneg _) (by positivity)
        simpa [M, mul_assoc, mul_comm, mul_left_comm, sq] using h
      linarith
    linarith
  have hamgm : ∑ i : I, ∑ j ∈ Finset.univ.erase i, M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖ ≤
      ∑ i : I, (∑ j ∈ Finset.univ.erase i, (M i j + M j i) / 2) * ‖d.ofLp i‖ ^ 2 := by
    have hstep1 : ∀ i j : I, M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖ ≤
        (M i j / 2) * ‖d.ofLp j‖ ^ 2 + (M i j / 2) * ‖d.ofLp i‖ ^ 2 := fun i j ↦ by
      have hM : 0 ≤ M i j := by dsimp [M]; positivity
      nlinarith [sq_nonneg (‖d.ofLp j‖ - ‖d.ofLp i‖)]
    have hswap : ∑ i : I, ∑ j ∈ Finset.univ.erase i, (M i j / 2) * ‖d.ofLp j‖ ^ 2 =
        ∑ i : I, ∑ j ∈ Finset.univ.erase i, (M j i / 2) * ‖d.ofLp i‖ ^ 2 := by
      have h1 : ∀ f : I → I → ℝ,
          ∑ i : I, ∑ j ∈ Finset.univ.erase i, f i j =
          ∑ i : I, ∑ j ∈ Finset.univ.erase i, f j i := fun f ↦ by
        simp_rw [Finset.sum_erase_eq_sub (Finset.mem_univ _)]
        simp only [Finset.sum_sub_distrib]
        rw [Finset.sum_comm]
      exact h1 (fun i j ↦ (M i j / 2) * ‖d.ofLp j‖ ^ 2)
    calc ∑ i : I, ∑ j ∈ Finset.univ.erase i, M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖
        ≤ ∑ i : I, ∑ j ∈ Finset.univ.erase i,
            ((M i j / 2) * ‖d.ofLp j‖ ^ 2 + (M i j / 2) * ‖d.ofLp i‖ ^ 2) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hstep1 i j
      _ = (∑ i : I, ∑ j ∈ Finset.univ.erase i, (M i j / 2) * ‖d.ofLp j‖ ^ 2) +
          (∑ i : I, ∑ j ∈ Finset.univ.erase i, (M i j / 2) * ‖d.ofLp i‖ ^ 2) := by
          simp_rw [Finset.sum_add_distrib]
      _ = (∑ i : I, ∑ j ∈ Finset.univ.erase i, (M j i / 2) * ‖d.ofLp i‖ ^ 2) +
          (∑ i : I, ∑ j ∈ Finset.univ.erase i, (M i j / 2) * ‖d.ofLp i‖ ^ 2) := by rw [hswap]
      _ = ∑ i : I, (∑ j ∈ Finset.univ.erase i, (M i j + M j i) / 2) * ‖d.ofLp i‖ ^ 2 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.sum_add_distrib, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hnorm_sq : ‖d‖ ^ 2 = ∑ i : I, ‖d.ofLp i‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
  rw [hnorm_sq, Finset.mul_sum]
  calc ∑ i : I, μ * ‖d.ofLp i‖ ^ 2
      ≤ ∑ i : I, (α i - ∑ j ∈ Finset.univ.erase i, (M i j + M j i) / 2) * ‖d.ofLp i‖ ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hdom i) (sq_nonneg _)
    _ = (∑ i : I, α i * ‖d.ofLp i‖ ^ 2) -
        ∑ i : I, (∑ j ∈ Finset.univ.erase i, (M i j + M j i) / 2) * ‖d.ofLp i‖ ^ 2 := by
        simp_rw [sub_mul, Finset.sum_sub_distrib]
    _ ≤ (∑ i : I, α i * ‖d.ofLp i‖ ^ 2) -
        ∑ i : I, ∑ j ∈ Finset.univ.erase i, M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖ := by linarith [hamgm]
    _ = ∑ i : I, (- ∑ j ∈ Finset.univ.erase i, M i j * ‖d.ofLp j‖ * ‖d.ofLp i‖ +
        α i * ‖d.ofLp i‖ ^ 2) := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]; abel
    _ ≤ ∑ i : I, (⟪C i (∑ j : I, S j (d.ofLp j)), C i (S i (d.ofLp i))⟫_ℝ +
        α i * ‖d.ofLp i‖ ^ 2) :=
        Finset.sum_le_sum fun i _ ↦ add_le_add (hdiag i) le_rfl

omit [DecidableEq I] [∀ i, CompleteSpace (U i)] [CompleteSpace Y] [∀ i, CompleteSpace (Z i)] in
private lemma nonpotentialPseudoGrad_hemicontinuous (S : (i : I) → U i →L[ℝ] Y) (y₀ : Y)
    (C : (i : I) → Y →L[ℝ] Z i) (z : (i : I) → Z i) (α : I → ℝ) (s : Set (PiLp 2 U)) :
    VI.IsHemicontinuousOn (nonpotentialPseudoGrad S y₀ C z α) s := by
  intro u _ v _
  have hcont : Continuous (fun t : ℝ ↦
      nonpotentialPseudoGrad S y₀ C z α (u + t • (v - u)) (v - u)) := by
    simp only [nonpotentialPseudoGrad, _root_.sum_apply,
      _root_.add_apply, ContinuousLinearMap.comp_apply,
      _root_.smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul]
    refine continuous_finsetSum _ fun i _ ↦ ?_
    have hcoord : ∀ j : I, Continuous (fun t : ℝ ↦ u.ofLp j + t • (v.ofLp j - u.ofLp j)) :=
      fun j ↦ continuous_const.add (continuous_id.smul continuous_const)
    have hst : Continuous (fun t : ℝ ↦ sharedState S y₀ (u + t • (v - u)).ofLp) := by
      dsimp [sharedState]
      exact continuous_const.add (continuous_finsetSum _ fun j _ ↦ (S j).continuous.comp (hcoord j))
    exact ((((C i).continuous.comp hst).sub continuous_const).inner continuous_const).add
      (continuous_const.mul ((hcoord i).inner continuous_const))
  exact hcont.continuousAt.continuousWithinAt

omit [CompleteSpace Y] [∀ i, CompleteSpace (Z i)] in
/-- **Existence and uniqueness of Nash equilibrium for nonpotential separate-observation
PDE-constrained games** on arbitrary (possibly unbounded) closed convex Hilbert strategy sets. -/
@[main_result, folklore]
theorem existsUnique_nonpotential_nash (K : (i : I) → Set (U i))
    (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty)
    (S : (i : I) → U i →L[ℝ] Y) (y₀ : Y)
    (C : (i : I) → Y →L[ℝ] Z i) (z : (i : I) → Z i) (α : I → ℝ)
    (hα : ∀ i, 0 ≤ α i) {μ : ℝ} (hμ : 0 < μ) (hdom : couplingModulus S C α μ) :
    ∃! u : (i : I) → U i, (nonpotentialGame K S y₀ C z α).IsNashEquilibrium u := by
  let s : Set (PiLp 2 U) := {u | ∀ i, u.ofLp i ∈ K i}
  have hs_conv : Convex ℝ s := fun u hu v hv a b ha hb hab i ↦
    hconv i (hu i) (hv i) ha hb hab
  have hs_closed : IsClosed s := by
    have heq : s = ⋂ i : I, (fun u : PiLp 2 U ↦ u.ofLp i) ⁻¹' K i := by ext u; simp [s]
    rw [heq]
    exact isClosed_iInter fun i ↦ (hclosed i).preimage (PiLp.continuous_apply 2 U i)
  have hs_ne : s.Nonempty := by
    choose u₀ hu₀ using hne
    exact ⟨toLp 2 u₀, hu₀⟩
  have hSM := nonpotentialPseudoGrad_isStronglyMonotone S y₀ C z α hdom s
  have hHC := nonpotentialPseudoGrad_hemicontinuous S y₀ C z α s
  obtain ⟨uStar, huStar_vi, huStar_uniq⟩ :=
    VI.existsUnique_isVISolution_of_isStronglyMonotoneOn hs_conv hs_closed hs_ne hμ hSM hHC
  have hvi_iff_nash : ∀ u : PiLp 2 U,
      VI.IsVISolution (nonpotentialPseudoGrad S y₀ C z α) s u ↔
      (nonpotentialGame K S y₀ C z α).IsNashEquilibrium u.ofLp := by
    intro u
    constructor
    · intro hvi
      refine ⟨fun i _ ↦ hvi.1 i, fun i v hv ↦ ?_⟩
      change v ∈ K i at hv
      let w : PiLp 2 U := toLp 2 (Game.deviate u.ofLp i v)
      have hw : w ∈ s := fun j ↦ by
        by_cases hj : j = i
        · subst hj; simpa [w] using hv
        · simpa [w, Game.deviate_of_ne _ hj] using hvi.1 j
      have hpair := hvi.2 hw
      have hgrad_i : 0 ≤ ⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i (v - u.ofLp i))⟫_ℝ +
          α i * ⟪u.ofLp i, v - u.ofLp i⟫_ℝ := by
        simp only [nonpotentialPseudoGrad, _root_.sum_apply,
          _root_.add_apply, ContinuousLinearMap.comp_apply,
          _root_.smul_apply, innerSL_apply_apply, PiLp.proj_apply,
          smul_eq_mul] at hpair
        have hsum_eq : ∑ j : I, (⟪C j (sharedState S y₀ u.ofLp) - z j,
              C j (S j ((w - u).ofLp j))⟫_ℝ + α j * ⟪u.ofLp j, (w - u).ofLp j⟫_ℝ) =
            ⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i (v - u.ofLp i))⟫_ℝ +
              α i * ⟪u.ofLp i, v - u.ofLp i⟫_ℝ := by
          rw [Finset.sum_eq_single i]
          · simp [w, Game.deviate_same]
          · intro j _ hj
            have hd0 : (w - u).ofLp j = 0 := by
              change Game.deviate u.ofLp i v j - u.ofLp j = 0
              simp [Game.deviate_of_ne _ hj]
            simp [hd0]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
        rwa [hsum_eq] at hpair
      have hdev := sharedState_deviate S y₀ u.ofLp i v
      have hobs_exp : ‖C i (sharedState S y₀ (Game.deviate u.ofLp i v)) - z i‖ ^ 2 =
          ‖C i (sharedState S y₀ u.ofLp) - z i‖ ^ 2 +
            2 * ⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i (v - u.ofLp i))⟫_ℝ +
            ‖C i (S i (v - u.ofLp i))‖ ^ 2 := by
        have heq : C i (sharedState S y₀ (Game.deviate u.ofLp i v)) - z i =
            (C i (sharedState S y₀ u.ofLp) - z i) + C i (S i (v - u.ofLp i)) := by
          have h1 : sharedState S y₀ (Game.deviate u.ofLp i v) =
              sharedState S y₀ u.ofLp + S i (v - u.ofLp i) := eq_add_of_sub_eq' hdev
          rw [h1, map_add]; abel
        rw [heq, norm_add_sq_real]
      have hreg_exp : ‖v‖ ^ 2 = ‖u.ofLp i‖ ^ 2 + 2 * ⟪u.ofLp i, v - u.ofLp i⟫_ℝ +
          ‖v - u.ofLp i‖ ^ 2 := by
        have h := norm_add_sq_real (u.ofLp i) (v - u.ofLp i)
        rwa [add_sub_cancel] at h
      dsimp only [nonpotentialGame]
      rw [Game.deviate_same, hobs_exp, hreg_exp]
      nlinarith [sq_nonneg ‖C i (S i (v - u.ofLp i))‖, sq_nonneg ‖v - u.ofLp i‖, hα i, hgrad_i]
    · intro hnash
      refine ⟨fun i ↦ hnash.1 i (Set.mem_univ i), fun w hw ↦ ?_⟩
      simp only [nonpotentialPseudoGrad, _root_.sum_apply,
        _root_.add_apply, ContinuousLinearMap.comp_apply,
        _root_.smul_apply, innerSL_apply_apply, PiLp.proj_apply, smul_eq_mul]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      let d := w.ofLp i - u.ofLp i
      have hdev_ge : ∀ t ∈ Ioo (0 : ℝ) 1,
          (nonpotentialGame K S y₀ C z α).loss i u.ofLp ≤
          (nonpotentialGame K S y₀ C z α).loss i (Game.deviate u.ofLp i (u.ofLp i + t • d)) := by
        intro t ht
        refine hnash.2 i _ ?_
        have heq : u.ofLp i + t • d = (1 - t) • u.ofLp i + t • w.ofLp i := by
          dsimp [d]; rw [smul_sub, sub_smul, one_smul]; abel
        rw [heq]
        exact hconv i (hnash.1 i (Set.mem_univ i)) (hw i) (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
      have hquad : ∀ t ∈ Ioo (0 : ℝ) 1,
          0 ≤ ⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i d)⟫_ℝ +
            α i * ⟪u.ofLp i, d⟫_ℝ +
            t * ((1 / 2 : ℝ) * ‖C i (S i d)‖ ^ 2 + α i / 2 * ‖d‖ ^ 2) := by
        intro t ht
        have hge := hdev_ge t ht
        have hdev := sharedState_deviate S y₀ u.ofLp i (u.ofLp i + t • d)
        rw [add_sub_cancel_left, map_smul] at hdev
        have heq_o : C i (sharedState S y₀ (Game.deviate u.ofLp i (u.ofLp i + t • d))) - z i =
            (C i (sharedState S y₀ u.ofLp) - z i) + t • C i (S i d) := by
          rw [show sharedState S y₀ (Game.deviate u.ofLp i (u.ofLp i + t • d)) =
            sharedState S y₀ u.ofLp + t • S i d by rw [← hdev]; abel]
          rw [map_add, map_smul]; abel
        dsimp only [nonpotentialGame] at hge
        rw [Game.deviate_same, heq_o, norm_add_sq_real, norm_add_sq_real] at hge
        simp only [real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht.1.le, mul_pow] at hge
        nlinarith [ht.1]
      have hlim : Tendsto (fun t : ℝ ↦
          ⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i d)⟫_ℝ + α i * ⟪u.ofLp i, d⟫_ℝ +
            t * ((1 / 2 : ℝ) * ‖C i (S i d)‖ ^ 2 + α i / 2 * ‖d‖ ^ 2))
          (𝓝[>] 0) (𝓝 (⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i d)⟫_ℝ +
            α i * ⟪u.ofLp i, d⟫_ℝ)) := by
        have hc : Continuous (fun t : ℝ ↦
            ⟪C i (sharedState S y₀ u.ofLp) - z i, C i (S i d)⟫_ℝ + α i * ⟪u.ofLp i, d⟫_ℝ +
              t * ((1 / 2 : ℝ) * ‖C i (S i d)‖ ^ 2 + α i / 2 * ‖d‖ ^ 2)) := by fun_prop
        have hh := hc.continuousAt (x := (0 : ℝ)) |>.continuousWithinAt (s := Ioi 0)
        simpa using hh.tendsto
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
      exact hquad t ht
  refine ⟨uStar.ofLp, (hvi_iff_nash uStar).mp huStar_vi, fun u hu ↦ ?_⟩
  have h := huStar_uniq (toLp 2 u) ((hvi_iff_nash (toLp 2 u)).mpr hu)
  exact congrArg WithLp.ofLp h

omit [CompleteSpace Y] [∀ i, CompleteSpace (Z i)] in
/-- **Concrete `(n + 1)`-dimensional Dirichlet elliptic nonpotential Nash game** with
separate player observations `C i : L²(Ω) →L[ℝ] Z i`, targets `z i`, and coupled
per-player elliptic PDE adjoints. -/
@[main_result, folklore]
theorem existsUnique_boxDirichlet_nonpotential_nash {n : ℕ}
    (a b : Fin (n + 1) → ℝ) (hab : ∀ j, a j < b j)
    (κ : Fin (n + 1) → BoxSpace n → ℝ) (c₀ : BoxSpace n → ℝ)
    (hκ_meas : ∀ j, AEStronglyMeasurable (κ j) (boxMeasure a b))
    (hc_meas : AEStronglyMeasurable c₀ (boxMeasure a b))
    {κ_min κ_max c_max : ℝ} (hκ_min : 0 < κ_min) (hκ_max : 0 ≤ κ_max) (hc_max : 0 ≤ c_max)
    (hκ_low : ∀ j, ∀ᵐ x ∂boxMeasure a b, κ_min ≤ κ j x)
    (hκ_bnd : ∀ j, ∀ᵐ x ∂boxMeasure a b, |κ j x| ≤ κ_max)
    (hc_low : ∀ᵐ x ∂boxMeasure a b, 0 ≤ c₀ x)
    (hc_bnd : ∀ᵐ x ∂boxMeasure a b, |c₀ x| ≤ c_max)
    (K : (i : I) → Set (U i))
    (hconv : ∀ i, Convex ℝ (K i)) (hclosed : ∀ i, IsClosed (K i))
    (hne : ∀ i, (K i).Nonempty)
    (B : (i : I) → U i →L[ℝ] Lp ℝ 2 (boxMeasure a b))
    (f₀ : Lp ℝ 2 (boxMeasure a b))
    (C : (i : I) → Lp ℝ 2 (boxMeasure a b) →L[ℝ] Z i) (z : (i : I) → Z i) (α : I → ℝ)
    (hα : ∀ i, 0 ≤ α i) {μ : ℝ} (hμ : 0 < μ)
    (hdom : let form := ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd
      let hco := ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
        hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd
      let S : (i : I) → U i →L[ℝ] Lp ℝ 2 (boxMeasure a b) := fun i ↦
        (h1ZeroVal a b).comp ((solutionOperator form hco).comp
          ((h1ZeroL2Dual a b).comp (B i)))
      couplingModulus S C α μ) :
    let form := ellipticDirichletForm a b κ c₀ hκ_meas hc_meas hκ_max hc_max hκ_bnd hc_bnd
    let hco := ellipticDirichletForm_isCoercive a b hab κ c₀ hκ_meas hc_meas
      hκ_min hκ_max hc_max hκ_low hκ_bnd hc_low hc_bnd
    let S : (i : I) → U i →L[ℝ] Lp ℝ 2 (boxMeasure a b) := fun i ↦
      (h1ZeroVal a b).comp ((solutionOperator form hco).comp
        ((h1ZeroL2Dual a b).comp (B i)))
    let y₀ := h1ZeroVal a b (solutionOperator form hco (h1ZeroL2Dual a b f₀))
    ∃! u : (i : I) → U i, (nonpotentialGame K S y₀ C z α).IsNashEquilibrium u :=
  existsUnique_nonpotential_nash K hconv hclosed hne _ _ C z α hα hμ hdom

end NonpotentialPDENashGame

section Semilinear1DNashGame

variable {I : Type*} [Fintype I] [DecidableEq I]
  {U : I → Type*} [∀ i, NormedAddCommGroup (U i)] [∀ i, InnerProductSpace ℝ (U i)]
  [∀ i, CompleteSpace (U i)]
  (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
  (φ : ℝ → ℝ) (hφ : ContDiff ℝ (1 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
  (B : (i : I) → U i →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
  (f₀ : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
  (yd : I → Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : I → ℝ)

/-- Combined distributed load `f₀ + ∑ j, B j (u j)` for a multi-player semilinear PDE. -/
def combinedLoad (u : (i : I) → U i) : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)) :=
  f₀ + ∑ j : I, B j (u j)

/-- **Multi-player semilinear 1D elliptic PDE Nash game** with separate targets `yd i` and
distinct regularization weights `reg i`. -/
def semilinear1DNashGame (K : (i : I) → Set (U i)) : Game I U where
  strategies := K
  loss i u := (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
    (box1DSemilinearSolution α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ (contDiff1_cont hφ)
      (contDiff1_mono hφ hφ'_nn) (combinedLoad α₀ β₀ B f₀ u)) - yd i‖ ^ 2 +
    reg i / 2 * ‖u i‖ ^ 2

omit [∀ i, CompleteSpace (U i)] in
/-- **Coupled nonlinear state and per-player linearized elliptic adjoint optimality system**
for any Nash equilibrium `u*` of `semilinear1DNashGame` on convex strategy sets `K i`. -/
@[main_result, folklore]
theorem semilinear1DNash_adjoint_system (K : (i : I) → Set (U i))
    (hconv : ∀ i, Convex ℝ (K i)) {u : (i : I) → U i}
    (hnash : Game.IsNashEquilibrium
      (semilinear1DNashGame α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg K) u) :
    let y := box1DSemilinearSolution α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ (contDiff1_cont hφ)
      (contDiff1_mono hφ hφ'_nn) (combinedLoad α₀ β₀ B f₀ u)
    ∀ i : I,
      let f_other := f₀ + ∑ j ∈ Finset.univ.erase i, B j (u j)
      let p_i := semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn (B i) f_other (yd i) (u i)
      (∀ v : BoxH1Zero1D α₀ β₀,
        semilinear1DLinearForm α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn (B i) f_other (u i) p_i v =
          ⟪h1ZeroVal1D α₀ β₀ y - yd i, h1ZeroVal1D α₀ β₀ v⟫_ℝ) ∧
      (∀ v ∈ K i, 0 ≤ ⟪B i (v - u i), h1ZeroVal (const1 α₀) (const1 β₀) p_i⟫_ℝ +
        reg i * ⟪u i, v - u i⟫_ℝ) := by
  intro y i f_other p_i
  have hload : ∀ w : U i,
      combinedLoad α₀ β₀ B f₀ (Game.deviate u i w) = f_other + B i w := fun w ↦ by
    dsimp [combinedLoad, f_other]
    have hsp := (Finset.add_sum_erase Finset.univ
      (fun j ↦ B j (Game.deviate u i w j)) (Finset.mem_univ i)).symm
    rw [hsp, Game.deviate_same]
    have hrest : ∑ j ∈ Finset.univ.erase i, B j (Game.deviate u i w j) =
        ∑ j ∈ Finset.univ.erase i, B j (u j) :=
      Finset.sum_congr rfl fun j hj ↦ by
        rw [Game.deviate_of_ne _ (Finset.ne_of_mem_erase hj)]
    rw [hrest]; abel
  have hstate_eq : semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn (B i) f_other (u i) =
      y := by
    dsimp [semilinear1DState, y]
    congr 1
    have h := hload (u i)
    rw [Game.deviate_self] at h
    exact h.symm
  refine ⟨fun v ↦ ?_, ?_⟩
  · simpa [p_i, hstate_eq] using
      semilinear1DAdjoint_spec α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn (B i) f_other (yd i) (u i) v
  · refine semilinear1D_optimal_control_vi α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn
      (B i) f_other (yd i) (reg i) (hconv i) (hnash.1 i (Set.mem_univ i)) fun w hw ↦ ?_
    have hge := hnash.2 i w hw
    dsimp [semilinear1DObjective, semilinear1DState, semilinear1DNashGame] at hge ⊢
    have h1 : f_other + B i (u i) = combinedLoad α₀ β₀ B f₀ u := by
      simpa [Game.deviate_self] using (hload (u i)).symm
    have h2 : f_other + B i w = combinedLoad α₀ β₀ B f₀ (Game.deviate u i w) := (hload w).symm
    rw [h1, h2]
    rwa [Game.deviate_same] at hge

end Semilinear1DNashGame

end OptimizationDynamics.OptimalControl.SemilinearEvolutionNash
