/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.HJB
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Data.Nat.Choose.Multinomial
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Bellman–Pontryagin Equivalence and Viscosity Costate Inclusion

This module formalizes roadmap item **13.22** (plus classical comparison) on arbitrary complete
real Hilbert spaces:

* `bellman_pontryagin_equivalence`: For a `C¹` HJB solution `W` attaining the Bolza cost along
  `(x*, u*)`, the costate `p(t) = -∇_x W(t, x*(t))` achieves a.e. Pontryagin Hamiltonian
  maximization over `U_set`; when `W ∈ C²(ℝ × H)`, the method of characteristics derives the full
  backward Pontryagin adjoint costate equation `IsAdjointCostate A gradL (-gradΦ)`.
* `viscosity_costate_hamiltonian_inclusion`: Without smoothness of the value function `V`, any
  optimal pair `(x*, u*)` with adjoint costate `p` satisfies `-p(t) ∈ D_x^+ V(t, x*(t))` in the
  Crandall–Lions viscosity superdifferential, forcing `p(t) = -∇_x V(t, x*(t))` at points of
  Fréchet differentiability.
* `hjb_classical_comparison`: Comparison `W₁ ≤ W₂` between classical `C¹` HJB subsolutions and
  solutions attained by admissible controls.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics
namespace OptimalControl

/-! ### 13.22 Bellman–Pontryagin Equivalence and Viscosity Costate Inclusion -/

section BellmanPontryagin

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U]

private noncomputable def toDualSymmCLM (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (H →L[ℝ] ℝ) →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := (InnerProductSpace.toDual ℝ H).symm
      map_add' := fun f g ↦ map_add _ f g
      map_smul' := fun c f ↦ by simp }
    1 (fun f ↦ by
      rw [one_mul]
      exact (LinearIsometryEquiv.norm_map (InnerProductSpace.toDual ℝ H).symm f).le)

private noncomputable def clmCompInr (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    (ℝ × H →L[ℝ] ℝ) →L[ℝ] (H →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun L ↦ L.comp (ContinuousLinearMap.inr ℝ ℝ H)
      map_add' := fun L₁ L₂ ↦ by ext x; simp
      map_smul' := fun c L ↦ by ext x; simp }
    1 (fun L ↦ by
      rw [one_mul, ContinuousLinearMap.opNorm_le_iff (norm_nonneg L)]
      intro x
      exact (L.le_opNorm (0, x)).trans (by simp [Prod.norm_def]))

/-- **13.22 Bellman–Pontryagin Equivalence (Smooth Value Function & Method of Characteristics).**
On an arbitrary complete real Hilbert space `H`, let `(x*, u*)` be an admissible trajectory from
`(t₀, x₀)` attaining `W t₀ x₀ = D.bolzaCostFrom ht0 htT x₀ hu_star` for a `C¹` HJB solution `W`
satisfying `W(T, ·) = Φ` and `0 ≤ W_t + H_hjb`.
1. (**Pontryagin Hamiltonian Maximization**) Setting `p(s) := -∇_x W(s, x*(s))`, almost everywhere
   on `[t₀, D.T]`, `u*(s)` simultaneously maximizes `v ↦ H(s, x*(s), v, p(s))` over `U_set`.
2. (**Method of Characteristics / Adjoint Costate ODE**) If `W ∈ C²(ℝ × H)` and `(f(·, ·, u*(·)),
   L(·, ·, u*(·)), Φ)` admit spatial derivatives `(A, gradL, gradΦ)` along `x*`, then `p`
   satisfies the backward adjoint costate equation `IsAdjointCostate A gradL (-gradΦ)`. -/
@[main_result, folklore]
theorem bellman_pontryagin_equivalence (D : BolzaControlData H U) (U_set : Set U)
    (W : ℝ → H → ℝ) (W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (hW_c1 : ContDiff ℝ 1 (Function.uncurry W))
    (hW_deriv : ∀ t ∈ Icc 0 D.T, ∀ x : H, HasJointDeriv W W_t W_x t x)
    (hW_term : ∀ x : H, W D.T x = D.Φ x)
    (hW_sub : ∀ s ∈ Ico 0 D.T, ∀ y : H,
      0 ≤ W_t s y + hjbHamiltonian D.f D.L U_set s y (W_x s y))
    (hH_bdd : ∀ s ∈ Ico 0 D.T, ∀ y : H,
      BddBelow ((fun v ↦ ⟪W_x s y, D.f s y v⟫_ℝ + D.L s y v) '' U_set))
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H)
    {u_star : ℝ → U} (hu_star : IsOpenLoopAdmissible D.admissible t₀ D.T u_star)
    (hu_U : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T), u_star s ∈ U_set)
    (hattain : W t₀ x₀ = D.bolzaCostFrom ht0 htT x₀ hu_star) :
    let x := D.stateFrom ht0 htT le_rfl x₀ hu_star
    let p : ℝ → H := fun s ↦ -(W_x s (x s))
    (∀ᵐ s ∂volume.restrict (Icc t₀ D.T), ∀ v ∈ U_set,
      pontryaginHamiltonian D.f D.L s (x s) v (p s) ≤
        pontryaginHamiltonian D.f D.L s (x s) (u_star s) (p s)) ∧
    (ContDiff ℝ 2 (Function.uncurry W) →
      ∀ {gradΦ : H} {A : ℝ → H →L[ℝ] H} {gradL : ℝ → H},
      HasFDerivAt D.Φ (innerSL ℝ gradΦ) (x D.T) →
      AEStronglyMeasurable A (volume.restrict (Icc t₀ D.T)) →
      IntegrableOn (fun s ↦ ‖A s‖) (Icc t₀ D.T) →
      IntegrableOn gradL (Icc t₀ D.T) →
      (∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
        HasFDerivAt (fun y ↦ D.f s y (u_star s)) (A s) (x s) ∧
        HasFDerivAt (fun y ↦ D.L s y (u_star s)) (innerSL ℝ (gradL s)) (x s)) →
      IsAdjointCostate A gradL (-gradΦ) t₀ D.T p) := by
  intro x p
  obtain ⟨hint_W, hftc⟩ := hjb_trajectory_ftc D W W_t W_x hW_c1 hW_deriv ht0 htT le_rfl x₀ hu_star
  have hint_L : IntervalIntegrable (fun s ↦ D.L s (x s) (u_star s)) volume t₀ D.T :=
    D.hL_int ht0 htT le_rfl hu_star x₀
  have hsum_int : IntervalIntegrable
      (fun s ↦ W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u_star s)⟫_ℝ +
        D.L s (x s) (u_star s)) volume t₀ D.T := hint_W.add hint_L
  have hsum_zero_int : ∫ s in t₀..D.T,
      (W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u_star s)⟫_ℝ +
        D.L s (x s) (u_star s)) = 0 := by
    rw [intervalIntegral.integral_add hint_W hint_L, hftc, hW_term (x D.T)]
    dsimp only [BolzaControlData.bolzaCostFrom, bolzaCost] at hattain
    linarith
  have hne_T : ∀ᵐ s : ℝ ∂volume, s ≠ D.T := by rw [ae_iff]; simp
  have hsum_nn_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
      0 ≤ W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u_star s)⟫_ℝ + D.L s (x s) (u_star s) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_U, hne_T] with s hsU hsne hs_mem
    have hsIco : s ∈ Ico 0 D.T := ⟨ht0.trans hs_mem.1, lt_of_le_of_ne hs_mem.2 hsne⟩
    have h1 := hW_sub s hsIco (x s)
    have h2 := hjbHamiltonian_le D.f D.L U_set s (x s) (W_x s (x s))
      (hH_bdd s hsIco (x s)) (hsU hs_mem)
    linarith
  have hzero_ae : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
      W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u_star s)⟫_ℝ + D.L s (x s) (u_star s) = 0 := by
    rcases eq_or_lt_of_le htT with ht_eq | ht_lt
    · have hzero : volume.restrict (Icc t₀ D.T) = 0 :=
        Measure.restrict_eq_zero.mpr (by rw [ht_eq, Icc_self, Real.volume_singleton])
      simp [hzero]
    have hU_eq : Ioc t₀ D.T ∪ Ioc D.T t₀ = Ioc t₀ D.T := by
      rw [Ioc_eq_empty ht_lt.not_gt, union_empty]
    have hnn_ioc : ∀ᵐ s ∂volume.restrict (Ioc t₀ D.T ∪ Ioc D.T t₀),
        0 ≤ W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u_star s)⟫_ℝ + D.L s (x s) (u_star s) := by
      rw [hU_eq]
      exact ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl) hsum_nn_ae
    have hzero_ioc := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn_ioc hsum_int).mp
      hsum_zero_int
    have heq_m : volume.restrict (Ioc t₀ D.T) = volume.restrict (Icc t₀ D.T) :=
      Measure.restrict_congr_set Ioc_ae_eq_Icc
    rw [hU_eq, heq_m] at hzero_ioc
    exact hzero_ioc
  have hpmp : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T), ∀ v ∈ U_set,
      pontryaginHamiltonian D.f D.L s (x s) v (p s) ≤
        pontryaginHamiltonian D.f D.L s (x s) (u_star s) (p s) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hzero_ae, hne_T]
      with s hzs hsne hs_mem v hvU
    have hsIco : s ∈ Ico 0 D.T := ⟨ht0.trans hs_mem.1, lt_of_le_of_ne hs_mem.2 hsne⟩
    have h1 := hW_sub s hsIco (x s)
    have h2 := hjbHamiltonian_le D.f D.L U_set s (x s) (W_x s (x s))
      (hH_bdd s hsIco (x s)) hvU
    have hze := hzs hs_mem
    dsimp only [pontryaginHamiltonian, p]
    rw [inner_neg_left, inner_neg_left]
    linarith
  refine ⟨hpmp, fun hW_c2 gradΦ A gradL hΦ_deriv hA hAnorm hgradL hfl_deriv ↦ ?_⟩
  let toDual := InnerProductSpace.toDual ℝ H
  let toDualSymm := toDualSymmCLM H
  let compInr := clmCompInr H
  let gradMap : ℝ × H → H := fun q ↦ toDualSymm (compInr (fderiv ℝ (Function.uncurry W) q))
  have hgradMap_eq : ∀ r ∈ Icc 0 D.T, ∀ y : H, gradMap (r, y) = W_x r y := by
    intro r hr y
    have hWxy : fderiv ℝ (Function.uncurry W) (r, y) =
        W_t r y • ContinuousLinearMap.fst ℝ ℝ H +
          (innerSL ℝ (W_x r y)).comp (ContinuousLinearMap.snd ℝ ℝ H) :=
      (hW_deriv r hr y).fderiv
    apply toDual.injective
    ext v
    have hcomp := congrArg (fun L : ℝ × H →L[ℝ] ℝ ↦ L (0, v)) hWxy
    dsimp only [gradMap, toDualSymm, toDualSymmCLM]
    change (toDual (toDual.symm (compInr (fderiv ℝ (Function.uncurry W) (r, y))))) v =
      (toDual (W_x r y)) v
    rw [LinearIsometryEquiv.apply_symm_apply]
    change (fderiv ℝ (Function.uncurry W) (r, y)) (0, v) = (toDual (W_x r y)) v
    rw [hcomp, InnerProductSpace.toDual_apply_apply]
    simp [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
  have hp_eq_gradMap : ∀ s ∈ Icc t₀ D.T, p s = -(gradMap (s, x s)) := fun s hs ↦ by
    dsimp only [p]; rw [hgradMap_eq s ⟨ht0.trans hs.1, hs.2⟩ (x s)]
  have hgradMap_c1 : ContDiff ℝ 1 gradMap := by
    have hfd_c1 : ContDiff ℝ 1 (fderiv ℝ (Function.uncurry W)) := hW_c2.fderiv_right (by norm_num)
    exact toDualSymm.contDiff.comp (compInr.contDiff.comp hfd_c1)
  have hx_cont : ContinuousOn x (Icc t₀ D.T) := D.continuousOn_stateFrom ht0 htT le_rfl x₀ hu_star
  have hx_ac : AbsolutelyContinuousOnInterval x t₀ D.T :=
    ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      htT ((D.hcar ht0 htT le_rfl hu_star).integrableOn_comp hx_cont)).mpr fun t ht ↦ by
        dsimp only [x]
        rw [D.stateFrom_initial ht0 htT le_rfl x₀ hu_star]
        exact D.stateFrom_eq_add_intervalIntegral ht0 htT le_rfl x₀ hu_star t ht).1
  have hx_ae_der : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
      HasDerivAt x (D.f s (x s) (u_star s)) s :=
    (D.hcar ht0 htT le_rfl hu_star).forwardSol_ae_hasDerivAt x₀
  have hp_ac : AbsolutelyContinuousOnInterval p t₀ D.T := by
    have hneg_ac : AbsolutelyContinuousOnInterval (fun s ↦ -(gradMap (s, x s))) t₀ D.T :=
      ((absolutelyContinuousOnInterval_id t₀ D.T).prodMk hx_ac).comp_of_contDiffAt
        (φ := fun q : ℝ × H ↦ -(gradMap q)) fun _ _ ↦ hgradMap_c1.neg.contDiffAt
    refine hneg_ac.congr (fun s hs ↦ (hp_eq_gradMap s (uIcc_of_le htT ▸ hs)).symm)
  have hW_x_eq : ∀ s ∈ Icc 0 D.T, ∀ y : H,
      HasFDerivAt (fun z ↦ W s z) (innerSL ℝ (W_x s y)) y := fun s hs y ↦ by
    have h1 := hW_deriv s hs y
    have h2 : HasFDerivAt (fun z : H ↦ (s, z)) (ContinuousLinearMap.inr ℝ ℝ H) y := by
      have hid := hasFDerivAt_id (𝕜 := ℝ) y
      have h0 : HasFDerivAt (fun _ : H ↦ s) (0 : H →L[ℝ] ℝ) y := hasFDerivAt_const s y
      exact (h0.prodMk hid).congr_fderiv (by ext v <;> rfl)
    refine (h1.comp y h2).congr_fderiv ?_
    ext v
    change (W_t s y • ContinuousLinearMap.fst ℝ ℝ H +
        (innerSL ℝ (W_x s y)).comp (ContinuousLinearMap.snd ℝ ℝ H)) (0, v) = ⟪W_x s y, v⟫_ℝ
    simp [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  have hp_term : p D.T = -gradΦ := by
    dsimp only [p]
    have hWΦ : HasFDerivAt (fun z ↦ W D.T z) (innerSL ℝ gradΦ) (x D.T) :=
      hΦ_deriv.congr_of_eventuallyEq (Eventually.of_forall hW_term)
    have hWx := hW_x_eq D.T ⟨D.hT, le_rfl⟩ (x D.T)
    have heq := hWx.unique hWΦ
    have hvec : W_x D.T (x D.T) = gradΦ := by
      apply toDual.injective
      ext v
      have := congrArg (fun L : H →L[ℝ] ℝ ↦ L v) heq
      rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply]
      simpa [innerSL_apply_apply] using this
    rw [hvec]
  have hp_ae_der : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
      HasDerivAt p (-((A s).adjoint (p s) - gradL s)) s := by
    have hne_t0 : ∀ᵐ s : ℝ ∂volume, s ≠ t₀ := by rw [ae_iff]; simp
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_U,
      (ae_restrict_iff' measurableSet_Icc).mp hzero_ae,
      (ae_restrict_iff' measurableSet_Icc).mp hx_ae_der,
      (ae_restrict_iff' measurableSet_Icc).mp hfl_deriv,
      hne_t0, hne_T] with s hsU hzs hx_der hfl hne0 hsne hs_mem
    have hsIco : s ∈ Ico 0 D.T := ⟨ht0.trans hs_mem.1, lt_of_le_of_ne hs_mem.2 hsne⟩
    have hsIcc : s ∈ Icc 0 D.T := Ico_subset_Icc_self hsIco
    have hW_at : ContDiffAt ℝ 2 (Function.uncurry W) (s, x s) := hW_c2.contDiffAt
    have hsymm : IsSymmSndFDerivAt ℝ (Function.uncurry W) (s, x s) :=
      hW_at.isSymmSndFDerivAt (by norm_num)
    have hfd_s : HasFDerivAt (fderiv ℝ (Function.uncurry W))
        (fderiv ℝ (fderiv ℝ (Function.uncurry W)) (s, x s)) (s, x s) :=
      ((hW_c2.fderiv_right (by norm_num)).differentiable one_ne_zero (s, x s)).hasFDerivAt
    let D2 := fderiv ℝ (fderiv ℝ (Function.uncurry W)) (s, x s)
    have hp_comp_der : HasDerivAt (fun r ↦ -(gradMap (r, x r)))
        (-(toDualSymm (compInr (D2 (1, D.f s (x s) (u_star s)))))) s := by
      have hpair : HasDerivAt (fun r ↦ (r, x r)) ((1 : ℝ), D.f s (x s) (u_star s)) s :=
        (hasDerivAt_id s).prodMk (hx_der hs_mem)
      have hcomp_fd : HasFDerivAt (fun q : ℝ × H ↦ compInr (fderiv ℝ (Function.uncurry W) q))
          (compInr.comp D2) (s, x s) := compInr.hasFDerivAt.comp (s, x s) hfd_s
      have hcomp_gm := (toDualSymm.hasFDerivAt.comp (s, x s) hcomp_fd).neg.comp_hasDerivAt s hpair
      refine (hcomp_gm.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv rfl
    have hmin : IsLocalMin
        (fun y ↦ W_t s y + ⟪W_x s y, D.f s y (u_star s)⟫_ℝ + D.L s y (u_star s)) (x s) := by
      refine Filter.Eventually.of_forall fun y ↦ ?_
      have h0 : W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u_star s)⟫_ℝ +
          D.L s (x s) (u_star s) = 0 := hzs hs_mem
      have h1 := hW_sub s hsIco y
      have h2 := hjbHamiltonian_le D.f D.L U_set s y (W_x s y) (hH_bdd s hsIco y) (hsU hs_mem)
      linarith
    have hsy : HasFDerivAt (fun y : H ↦ (s, y)) (ContinuousLinearMap.inr ℝ ℝ H) (x s) := by
      refine ((hasFDerivAt_const s (x s)).prodMk (hasFDerivAt_id (x s))).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp
    have hWt_der : HasFDerivAt (fun y : H ↦ W_t s y)
        ((ContinuousLinearMap.apply ℝ ℝ (1, (0 : H))).comp
          (D2.comp (ContinuousLinearMap.inr ℝ ℝ H))) (x s) := by
      have hWt_eq : ∀ y : H, W_t s y = fderiv ℝ (Function.uncurry W) (s, y) (1, 0) := by
        intro y
        have heq := congrArg (fun L : ℝ × H →L[ℝ] ℝ ↦ L (1, 0)) (hW_deriv s hsIcc y).fderiv
        change fderiv ℝ (Function.uncurry W) (s, y) (1, 0) =
          (W_t s y • ContinuousLinearMap.fst ℝ ℝ H +
            (innerSL ℝ (W_x s y)).comp (ContinuousLinearMap.snd ℝ ℝ H)) (1, 0) at heq
        simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
          innerSL_apply_apply] at heq
        simpa using heq.symm
      have hev : HasFDerivAt (fun y : H ↦ fderiv ℝ (Function.uncurry W) (s, y) (1, 0))
          ((ContinuousLinearMap.apply ℝ ℝ (1, (0 : H))).comp
            (D2.comp (ContinuousLinearMap.inr ℝ ℝ H))) (x s) := by
        have h1 := (ContinuousLinearMap.apply ℝ ℝ (1, (0 : H))).hasFDerivAt.comp (s, x s) hfd_s
        exact h1.comp (x s) hsy
      exact hev.congr_of_eventuallyEq (Eventually.of_forall hWt_eq)
    have hWx_der : HasFDerivAt (fun y : H ↦ W_x s y)
        ((toDualSymm.comp compInr).comp (D2.comp (ContinuousLinearMap.inr ℝ ℝ H))) (x s) := by
      let compDual : (ℝ × H →L[ℝ] ℝ) →L[ℝ] H := toDualSymm.comp compInr
      have hgm : HasFDerivAt (fun y : H ↦ gradMap (s, y))
          ((compDual.comp D2).comp (ContinuousLinearMap.inr ℝ ℝ H)) (x s) :=
        (compDual.hasFDerivAt.comp (s, x s) hfd_s).comp (x s) hsy
      refine (hgm.congr_of_eventuallyEq (Eventually.of_forall fun y ↦
        (hgradMap_eq s hsIcc y).symm)).congr_fderiv ?_
      refine ContinuousLinearMap.ext fun v ↦ ?_
      simp [compDual, ContinuousLinearMap.comp_apply]
    obtain ⟨hf_der, hL_der⟩ := hfl hs_mem
    have hinner_der := HasFDerivAt.inner ℝ hWx_der hf_der
    have htot_der := (hWt_der.add hinner_der).add hL_der
    have hfermat := hmin.hasFDerivAt_eq_zero htot_der
    have hvec_eq : -(toDualSymm (compInr (D2 (1, D.f s (x s) (u_star s))))) =
        -((A s).adjoint (p s) - gradL s) := by
      apply toDual.injective
      ext h
      have hfh := congrArg (fun L : H →L[ℝ] ℝ ↦ L h) hfermat
      simp only [_root_.add_apply, zero_apply, ContinuousLinearMap.comp_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, innerSL_apply_apply,
        ContinuousLinearMap.inr_apply, ContinuousLinearMap.apply_apply] at hfh
      have hsym1 : D2 (1, 0) (0, h) = D2 (0, h) (1, 0) := hsymm (1, 0) (0, h)
      have hsym2 : D2 (0, h) (0, D.f s (x s) (u_star s)) = D2 (0, D.f s (x s) (u_star s)) (0, h) :=
        hsymm (0, h) (0, D.f s (x s) (u_star s))
      have hlin : D2 (1, D.f s (x s) (u_star s)) (0, h) =
          D2 (1, 0) (0, h) + D2 (0, D.f s (x s) (u_star s)) (0, h) := by
        rw [show ((1 : ℝ), D.f s (x s) (u_star s)) = (1, 0) + (0, D.f s (x s) (u_star s)) by
          ext <;> simp, map_add, _root_.add_apply]
      have hadj : ⟪W_x s (x s), A s h⟫_ℝ = -⟪(A s).adjoint (p s), h⟫_ℝ := by
        dsimp only [p]
        rw [ContinuousLinearMap.adjoint_inner_left, inner_neg_left, neg_neg]
      have hWx_h : ⟪toDualSymm (compInr (D2 (0, h))), D.f s (x s) (u_star s)⟫_ℝ =
          D2 (0, h) (0, D.f s (x s) (u_star s)) := by
        have he := congrArg (fun L : H →L[ℝ] ℝ ↦ L (D.f s (x s) (u_star s)))
          (toDual.apply_symm_apply (compInr (D2 (0, h))))
        change (toDual (toDualSymm (compInr (D2 (0, h))))) (D.f s (x s) (u_star s)) =
          (compInr (D2 (0, h))) (D.f s (x s) (u_star s)) at he
        rw [InnerProductSpace.toDual_apply_apply] at he
        simpa [compInr, clmCompInr, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.inr_apply, LinearMap.mkContinuous_apply] using he
      have hlhs_eval : (toDual (-(toDualSymm (compInr (D2 (1, D.f s (x s) (u_star s))))))) h =
          -(D2 (1, D.f s (x s) (u_star s)) (0, h)) := by
        rw [map_neg]
        change -(toDual (toDual.symm (compInr (D2 (1, D.f s (x s) (u_star s)))))) h = _
        rw [toDual.apply_symm_apply]
        rfl
      have hrhs_eval : (toDual (-((A s).adjoint (p s) - gradL s))) h =
          -(⟪(A s).adjoint (p s), h⟫_ℝ - ⟪gradL s, h⟫_ℝ) := by
        dsimp only [toDual]
        simp only [map_neg, map_sub, neg_apply, sub_apply, InnerProductSpace.toDual_apply_apply]
      rw [hlhs_eval, hrhs_eval, hlin, hsym1, ← hsym2]
      rw [hWx_h, hadj] at hfh
      linarith
    rw [← hvec_eq]
    refine hp_comp_der.congr_of_eventuallyEq ?_
    have hs_int : s ∈ Ioo t₀ D.T :=
      ⟨lt_of_le_of_ne hs_mem.1 hne0.symm, lt_of_le_of_ne hs_mem.2 hsne⟩
    filter_upwards [isOpen_Ioo.mem_nhds hs_int] with r hr
    exact hp_eq_gradMap r (Ioo_subset_Icc_self hr)
  have hp_cont : ContinuousOn p (Icc t₀ D.T) := by
    simpa only [uIcc_of_le htT] using hp_ac.continuousOn
  have hp_int : IntegrableOn (fun s ↦ -((A s).adjoint (p s) - gradL s)) (Icc t₀ D.T) :=
    ((ODE.isCaratheodoryLipschitzOn_neg_adjoint htT hA hAnorm hgradL.neg).integrableOn_comp
      hp_cont).congr_fun (fun s _ ↦ by
        simp [sub_eq_add_neg, add_comm]) measurableSet_Icc
  have hp_sol :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
      htT hp_int).mp ⟨hp_ac, hp_ae_der⟩
  refine ⟨hp_cont, fun t ht ↦ ?_⟩
  have hst := hp_sol t ht
  rw [hp_term] at hst
  have hint_neg : (∫ s in t..D.T, -((A s).adjoint (p s) - gradL s)) =
      -(∫ s in t..D.T, ((A s).adjoint (p s) - gradL s)) := intervalIntegral.integral_neg
  rw [hint_neg, sub_neg_eq_add] at hst
  exact hst

/-- **13.22 Nonsmooth Viscosity–Pontryagin Costate Superdifferential Inclusion.**
On an arbitrary complete real Hilbert space `H`, let `(x*, u*)` minimize Bolza cost from `(t₀, x₀)`
and let `p` satisfy the Pontryagin backward adjoint costate equation `IsAdjointCostate A gradL
(-gradΦ) t₀ D.T p` along `(x*, u*)` (where `f, L, Φ` admit spatial linearizations `(A, gradL,
gradΦ)` along `x*`). For any function `V` bounded above at perturbed states by the frozen-control
Bolza cost and attaining `V(t, x*(t)) = bolzaCostFrom t D.T (x*(t)) u*` along the optimal trajectory
(for example the Bellman value function `V = D.valueFunction`), `-p(t)` lies in the spatial
viscosity superdifferential `D_x^+ V(t, x*(t))`:
`∀ ε > 0, ∃ δ > 0, ∀ ‖h‖ ≤ δ, V t (x*(t) + h) - V t (x*(t)) ≤ ⟪-p(t), h⟫ + ε * ‖h‖`.
Consequently, wherever `V(t, ·)` is Fréchet differentiable at `x*(t)` with gradient `g_x`, we have
`p(t) = -g_x`. -/
@[main_result, folklore]
theorem viscosity_costate_hamiltonian_inclusion (D : BolzaControlData H U)
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H)
    {u_star : ℝ → U} (hu_star : IsOpenLoopAdmissible D.admissible t₀ D.T u_star)
    (gradΦ : H)
    (hΦ_deriv : HasFDerivAt D.Φ (innerSL ℝ gradΦ)
      (D.stateFrom ht0 htT le_rfl x₀ hu_star D.T))
    {A : ℝ → H →L[ℝ] H}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc t₀ D.T)))
    (hAnorm : IntegrableOn (fun s ↦ ‖A s‖) (Icc t₀ D.T))
    (hf_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc t₀ D.T), ∀ y : H,
      ‖y - D.stateFrom ht0 htT le_rfl x₀ hu_star s‖ ≤ δ →
        ‖D.f s y (u_star s) -
          D.f s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s) -
          A s (y - D.stateFrom ht0 htT le_rfl x₀ hu_star s)‖ ≤
          η * ‖y - D.stateFrom ht0 htT le_rfl x₀ hu_star s‖)
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc t₀ D.T))
    (hL_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc t₀ D.T), ∀ y : H,
      ‖y - D.stateFrom ht0 htT le_rfl x₀ hu_star s‖ ≤ δ →
        |D.L s y (u_star s) -
          D.L s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s) -
          ⟪gradL s, y - D.stateFrom ht0 htT le_rfl x₀ hu_star s⟫_ℝ| ≤
          η * ‖y - D.stateFrom ht0 htT le_rfl x₀ hu_star s‖)
    {p : ℝ → H} (hp : IsAdjointCostate A gradL (-gradΦ) t₀ D.T p)
    (V : ℝ → H → ℝ) {t : ℝ} (ht_mem : t ∈ Icc t₀ D.T)
    (hV_ub : ∀ y : H,
      V t y ≤ D.bolzaCostFrom (ht0.trans ht_mem.1) ht_mem.2 y
        (isOpenLoopAdmissible_mono (Icc_subset_Icc_left ht_mem.1) hu_star))
    (hV_eq : V t (D.stateFrom ht0 htT le_rfl x₀ hu_star t) =
      D.bolzaCostFrom (ht0.trans ht_mem.1) ht_mem.2
        (D.stateFrom ht0 htT le_rfl x₀ hu_star t)
        (isOpenLoopAdmissible_mono (Icc_subset_Icc_left ht_mem.1) hu_star)) :
    let x := D.stateFrom ht0 htT le_rfl x₀ hu_star
    (∀ ε > 0, ∃ δ > 0, ∀ h : H, ‖h‖ ≤ δ →
      V t (x t + h) - V t (x t) ≤ ⟪-p t, h⟫_ℝ + ε * ‖h‖) ∧
    (∀ g_x : H, HasFDerivAt (V t) (innerSL ℝ g_x) (x t) → p t = -g_x) := by
  intro x
  have ht_ge0 : 0 ≤ t := ht0.trans ht_mem.1
  have ht_leT : t ≤ D.T := ht_mem.2
  have hsub_Icc : Icc t D.T ⊆ Icc t₀ D.T := Icc_subset_Icc_left ht_mem.1
  have hu_sub : IsOpenLoopAdmissible D.admissible t D.T u_star :=
    isOpenLoopAdmissible_mono hsub_Icc hu_star
  have hcar_full := D.hcar ht0 htT le_rfl hu_star
  have hcar_sub := D.hcar ht_ge0 ht_leT le_rfl hu_sub
  have hx_cont : ContinuousOn x (Icc t D.T) :=
    (D.continuousOn_stateFrom ht0 htT le_rfl x₀ hu_star).mono hsub_Icc
  have hx_sol_sub : ∀ s ∈ Icc t D.T,
      x s = x t + ∫ r in t..s, D.f r (x r) (u_star r) := by
    intro s hs
    have h_s := D.stateFrom_eq_add_intervalIntegral ht0 htT le_rfl x₀ hu_star s (hsub_Icc hs)
    have h_t := D.stateFrom_eq_add_intervalIntegral ht0 htT le_rfl x₀ hu_star t ht_mem
    have hf_ii := hcar_full.integrableOn_comp
      (D.continuousOn_stateFrom ht0 htT le_rfl x₀ hu_star)
    have hf_sub : IntervalIntegrable (fun r ↦ D.f r (x r) (u_star r)) volume t₀ D.T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le htT).mpr hf_ii
    have h1 : IntervalIntegrable (fun r ↦ D.f r (x r) (u_star r)) volume t₀ t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht_mem.1).mpr
        (hf_ii.mono_set (Icc_subset_Icc_right ht_leT))
    have h2 : IntervalIntegrable (fun r ↦ D.f r (x r) (u_star r)) volume t s :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
        (hf_ii.mono_set (Icc_subset_Icc ht_mem.1 hs.2))
    change D.stateFrom ht0 htT le_rfl x₀ hu_star s =
      D.stateFrom ht0 htT le_rfl x₀ hu_star t + ∫ r in t..s, D.f r (x r) (u_star r)
    rw [h_s, h_t, add_assoc, ← intervalIntegral.integral_add_adjacent_intervals h1 h2]
  have hx_uniq_sub : EqOn (D.stateFrom ht_ge0 ht_leT le_rfl (x t) hu_sub) x (Icc t D.T) :=
    (hcar_sub.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont hx_sol_sub).symm
  have hxT_eq : D.stateFrom ht_ge0 ht_leT le_rfl (x t) hu_sub D.T = x D.T :=
    hx_uniq_sub ⟨ht_leT, le_rfl⟩
  have hk_int : IntegrableOn D.k (Icc t D.T) := hcar_sub.integrableOn_bound
  obtain ⟨C_x, hCx_eq⟩ : ∃ C_x : ℝ, C_x = Real.exp (∫ r in t..D.T, D.k r) := ⟨_, rfl⟩
  have hCx_pos : 0 < C_x := by rw [hCx_eq]; exact Real.exp_pos _
  have hpert_bd : ∀ h : H, ∀ s ∈ Icc t D.T,
      ‖D.stateFrom ht_ge0 ht_leT le_rfl (x t + h) hu_sub s - x s‖ ≤ C_x * ‖h‖ := by
    intro h s hs
    have hy_cont := D.continuousOn_stateFrom ht_ge0 ht_leT le_rfl (x t + h) hu_sub
    have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
      (f₂ := fun r z ↦ D.f r z (u_star r)) hcar_sub hy_cont hx_cont
      (hcar_sub.integrableOn_comp hx_cont)
      (fun r hr ↦ by
        rw [D.stateFrom_initial ht_ge0 ht_leT le_rfl (x t + h) hu_sub]
        exact D.stateFrom_eq_add_intervalIntegral ht_ge0 ht_leT le_rfl (x t + h) hu_sub r hr)
      hx_sol_sub s hs
    have hinit : D.stateFrom ht_ge0 ht_leT le_rfl (x t + h) hu_sub t - x t = h := by
      rw [D.stateFrom_initial ht_ge0 ht_leT le_rfl (x t + h) hu_sub]; abel
    simp only [hinit, sub_self, norm_zero, intervalIntegral.integral_zero, add_zero] at hgr
    have hexp_le : Real.exp (∫ r in t..s, D.k r) ≤ C_x := by
      rw [hCx_eq]
      refine Real.exp_le_exp.mpr ?_
      have hk1 : IntervalIntegrable D.k volume t s :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
          (hk_int.mono_set (Icc_subset_Icc_right hs.2))
      have hk2 : IntervalIntegrable D.k volume s D.T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
          (hk_int.mono_set (Icc_subset_Icc_left hs.1))
      rw [← intervalIntegral.integral_add_adjacent_intervals hk1 hk2]
      have hk_nn_s : 0 ≤ ∫ r in s..D.T, D.k r := by
        have h0 : (0 : ℝ) = ∫ _r in s..D.T, (0 : ℝ) := by simp
        rw [h0]
        refine intervalIntegral.integral_mono_ae_restrict hs.2 intervalIntegrable_const hk2 ?_
        exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hs.1) hcar_sub.2.2.1
      linarith
    calc ‖D.stateFrom ht_ge0 ht_leT le_rfl (x t + h) hu_sub s - x s‖
        ≤ ‖h‖ * Real.exp (∫ r in t..s, D.k r) := hgr
      _ ≤ ‖h‖ * C_x := mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)
      _ = C_x * ‖h‖ := mul_comm _ _
  have hsuper : ∀ ε > 0, ∃ δ > 0, ∀ h : H, ‖h‖ ≤ δ →
      V t (x t + h) - V t (x t) ≤ ⟪-p t, h⟫_ℝ + ε * ‖h‖ := by
    intro ε hε
    have hA_sub := hA.mono_set hsub_Icc
    have hAnorm_sub := hAnorm.mono_set hsub_Icc
    have hlin_car : ODE.IsCaratheodoryLipschitzOn (fun r z ↦ A r z + (0 : H)) t D.T
        (fun r ↦ ‖A r‖) :=
      ODE.isCaratheodoryLipschitzOn_linear ht_leT hA_sub hAnorm_sub integrableOn_zero
    obtain ⟨C_lin, hClin_eq⟩ : ∃ C_lin : ℝ, C_lin = Real.exp (∫ r in t..D.T, ‖A r‖) := ⟨_, rfl⟩
    have hClin_pos : 0 < C_lin := by rw [hClin_eq]; exact Real.exp_pos _
    obtain ⟨G_L, hGL_eq⟩ : ∃ G_L : ℝ, G_L = ∫ r in t..D.T, ‖gradL r‖ := ⟨_, rfl⟩
    have hgradL_nn : 0 ≤ G_L := by
      rw [hGL_eq]; exact intervalIntegral.integral_nonneg ht_leT fun _ _ ↦ norm_nonneg _
    obtain ⟨tol_Phi, htolPhi_eq⟩ : ∃ tol_Phi : ℝ, tol_Phi = ε / (4 * (C_x + 1)) := ⟨_, rfl⟩
    have htolPhi_pos : 0 < tol_Phi := by rw [htolPhi_eq]; positivity
    obtain ⟨tol_L, htolL_eq⟩ : ∃ tol_L : ℝ, tol_L = ε / (4 * (C_x * (D.T - t + 1) + 1)) :=
      ⟨_, rfl⟩
    have htolL_pos : 0 < tol_L := by
      rw [htolL_eq]
      exact div_pos hε (by nlinarith [hCx_pos, ht_leT])
    obtain ⟨η_f, hηf_eq⟩ : ∃ η_f : ℝ,
        η_f = ε / (4 * (C_x * C_lin * (D.T - t + 1) * (‖gradΦ‖ + G_L + 1) + 1)) := ⟨_, rfl⟩
    have hηf_pos : 0 < η_f := by
      rw [hηf_eq]
      have hdt : 0 ≤ D.T - t + 1 := by linarith [ht_leT]
      have hfg : 0 ≤ ‖gradΦ‖ + G_L + 1 := by linarith [norm_nonneg gradΦ, hgradL_nn]
      exact div_pos hε (by positivity)
    have hΦ_o := Asymptotics.isLittleO_iff.mp hΦ_deriv.isLittleO htolPhi_pos
    obtain ⟨δ_Phi, hδΦ_pos, hδΦ⟩ := Metric.eventually_nhds_iff.mp
      (by simpa only [innerSL_apply_apply, Real.norm_eq_abs] using hΦ_o)
    obtain ⟨δ_f, hδf_pos, hf_tay⟩ := hf_taylor η_f hηf_pos
    obtain ⟨δ_L, hδL_pos, hL_tay⟩ := hL_taylor tol_L htolL_pos
    obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = (min (δ_Phi / 2) (min δ_f δ_L)) / C_x := ⟨_, rfl⟩
    have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
    refine ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
    let y := D.stateFrom ht_ge0 ht_leT le_rfl (x t + h) hu_sub
    let δx := hlin_car.forwardSol h
    have hy_cont : ContinuousOn y (Icc t D.T) :=
      D.continuousOn_stateFrom ht_ge0 ht_leT le_rfl (x t + h) hu_sub
    have hδx_cont : ContinuousOn δx (Icc t D.T) := hlin_car.continuousOn_forwardSol h
    have hδx_sol : ∀ s ∈ Icc t D.T, δx s = h + ∫ r in t..s, A r (δx r) := fun s hs ↦ by
      dsimp only [δx]
      simpa only [add_zero] using hlin_car.forwardSol_eq_add_intervalIntegral h s hs
    have hδx_bd : ∀ s ∈ Icc t D.T, ‖δx s‖ ≤ C_lin * ‖h‖ := by
      intro s hs
      have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
        (f₂ := fun _ _ ↦ (0 : H)) hlin_car hδx_cont
        (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ (0 : H)) (Icc t D.T))
        integrableOn_zero
        (fun r hr ↦ by
          have h_eq := hδx_sol r hr
          dsimp only [δx] at h_eq ⊢
          rw [hlin_car.forwardSol_initial h]
          simpa only [add_zero] using h_eq)
        (fun _ _ ↦ by simp) s hs
      have hgr_bd : ‖δx s‖ ≤ ‖h‖ * Real.exp (∫ r in t..s, ‖A r‖) := by
        simpa only [show δx t = h by dsimp only [δx]; exact hlin_car.forwardSol_initial h,
          sub_zero, map_zero, norm_zero, intervalIntegral.integral_zero, add_zero] using hgr
      have hexp_le : Real.exp (∫ r in t..s, ‖A r‖) ≤ C_lin := by
        rw [hClin_eq]
        refine Real.exp_le_exp.mpr ?_
        have hA1 : IntervalIntegrable (fun r ↦ ‖A r‖) volume t s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hAnorm_sub.mono_set (Icc_subset_Icc_right hs.2))
        have hA2 : IntervalIntegrable (fun r ↦ ‖A r‖) volume s D.T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
            (hAnorm_sub.mono_set (Icc_subset_Icc_left hs.1))
        rw [← intervalIntegral.integral_add_adjacent_intervals hA1 hA2]
        have h_nn : 0 ≤ ∫ r in s..D.T, ‖A r‖ :=
          intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _
        linarith
      exact (hgr_bd.trans (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))).trans_eq
        (mul_comm _ _)
    have hstay_min : ∀ s ∈ Icc t D.T, ‖y s - x s‖ ≤ min δ_f δ_L := fun s hs ↦ by
      calc ‖y s - x s‖ ≤ C_x * ‖h‖ := hpert_bd h s hs
        _ ≤ C_x * δ := mul_le_mul_of_nonneg_left hh hCx_pos.le
        _ = min (δ_Phi / 2) (min δ_f δ_L) := by rw [hδ_eq]; field_simp
        _ ≤ min δ_f δ_L := min_le_right _ _
    have hlin_err : ∀ s ∈ Icc t D.T, ‖(y s - x s) - δx s‖ ≤
        C_lin * C_x * (D.T - t) * η_f * ‖h‖ := by
      intro s hs
      have hyx_sol : ∀ r ∈ Icc t D.T,
          (y r - x r) = h + ∫ q in t..r, (A q (y q - x q) +
            (D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q))) := by
        intro r hr
        have hy_r := D.stateFrom_eq_add_intervalIntegral ht_ge0 ht_leT le_rfl (x t + h) hu_sub r hr
        have hx_r := hx_sol_sub r hr
        have hfy_ii : IntervalIntegrable (fun q ↦ D.f q (y q) (u_star q)) volume t r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hcar_sub.integrableOn_comp hy_cont).mono_set (Icc_subset_Icc_right hr.2))
        have hfx_ii : IntervalIntegrable (fun q ↦ D.f q (x q) (u_star q)) volume t r :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
            ((hcar_sub.integrableOn_comp hx_cont).mono_set (Icc_subset_Icc_right hr.2))
        have hA_yx_ii : IntervalIntegrable (fun q ↦ A q (y q - x q)) volume t r := by
          have hlin_int : IntegrableOn (fun q ↦ A q (y q - x q)) (Icc t r) :=
            ((hlin_car.integrableOn_comp (hy_cont.sub hx_cont)).mono_set
              (Icc_subset_Icc_right hr.2)).congr_fun
              (fun q _ ↦ by simp [add_zero]) measurableSet_Icc
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr hlin_int
        have hy_eq : y r = x t + h + ∫ q in t..r, D.f q (y q) (u_star q) := by
          dsimp only [y]
          have hinit := D.stateFrom_initial ht_ge0 ht_leT le_rfl (x t + h) hu_sub
          simpa only [hinit] using hy_r
        rw [hy_eq, hx_r]
        rw [show (x t + h + ∫ q in t..r, D.f q (y q) (u_star q)) -
            (x t + ∫ q in t..r, D.f q (x q) (u_star q)) =
            h + ((∫ q in t..r, D.f q (y q) (u_star q)) -
              ∫ q in t..r, D.f q (x q) (u_star q)) by abel]
        congr 1
        rw [← intervalIntegral.integral_sub hfy_ii hfx_ii]
        have h_eq : (∫ q in t..r, (D.f q (y q) (u_star q) - D.f q (x q) (u_star q))) =
            ∫ q in t..r, (A q (y q - x q) +
              (D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q))) :=
          intervalIntegral.integral_congr_ae (Eventually.of_forall fun q _ ↦ by abel)
        rw [h_eq, intervalIntegral.integral_add hA_yx_ii ((hfy_ii.sub hfx_ii).sub hA_yx_ii)]
      have hres_int : IntegrableOn (fun q ↦ D.f q (y q) (u_star q) -
          D.f q (x q) (u_star q) - A q (y q - x q)) (Icc t D.T) :=
        ((hcar_sub.integrableOn_comp hy_cont).sub (hcar_sub.integrableOn_comp hx_cont)).sub
          (((hlin_car.integrableOn_comp (hy_cont.sub hx_cont))).congr_fun
            (fun q _ ↦ by simp [add_zero]) measurableSet_Icc)
      have hA_yx_full : IntegrableOn (fun q ↦ A q (y q - x q)) (Icc t D.T) :=
        (hlin_car.integrableOn_comp (hy_cont.sub hx_cont)).congr_fun
          (fun q _ ↦ by simp [add_zero]) measurableSet_Icc
      have hgr := ODE.norm_sub_le_of_eq_add_intervalIntegral
        (f₂ := fun q z ↦ A q z +
          (D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q)))
        hlin_car hδx_cont (hy_cont.sub hx_cont)
        (hA_yx_full.add hres_int)
        (fun r hr ↦ by
          have h_eq := hδx_sol r hr
          dsimp only [δx] at h_eq ⊢
          rw [hlin_car.forwardSol_initial h]
          simpa only [add_zero] using h_eq)
        (fun r hr ↦ by
          have hinit_yx : y t - x t = h := by
            dsimp only [y]; rw [D.stateFrom_initial]; simp
          simp only [Pi.sub_apply, hinit_yx]
          exact hyx_sol r hr)
        s hs
      have hres_bd : ∫ q in t..s, ‖(A q (y q - x q) + 0) - (A q (y q - x q) +
          (D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q)))‖ ≤
          (s - t) * (η_f * (C_x * ‖h‖)) := by
        have heq_f : ∀ q : ℝ, ‖(A q (y q - x q) + 0) - (A q (y q - x q) +
            (D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q)))‖ =
            ‖D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q)‖ := by
          intro q; rw [add_zero, sub_add_cancel_left, norm_neg]
        simp_rw [heq_f]
        have hres_ii : IntervalIntegrable (fun q ↦ ‖D.f q (y q) (u_star q) -
            D.f q (x q) (u_star q) - A q (y q - x q)‖) volume t s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            ((IntegrableOn.mono_set hres_int (Icc_subset_Icc_right hs.2)).norm)
        have hpt : ∀ᵐ q ∂volume.restrict (Icc t s),
            ‖D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q)‖ ≤
              η_f * (C_x * ‖h‖) := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have hsub_ts := ae_restrict_of_ae_restrict_of_subset hsub_Icc hf_tay
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hsub_ts] with q hq hqm
          have hq_Icc : q ∈ Icc t D.T := ⟨hqm.1, hqm.2.trans hs.2⟩
          have htay := hq hq_Icc (y q) ((hstay_min q hq_Icc).trans (min_le_left _ _))
          exact htay.trans (mul_le_mul_of_nonneg_left (hpert_bd h q hq_Icc) hηf_pos.le)
        calc ∫ q in t..s, ‖D.f q (y q) (u_star q) - D.f q (x q) (u_star q) - A q (y q - x q)‖
            ≤ ∫ _q in t..s, (η_f * (C_x * ‖h‖)) :=
                intervalIntegral.integral_mono_ae_restrict hs.1 hres_ii intervalIntegrable_const hpt
          _ = (s - t) * (η_f * (C_x * ‖h‖)) := by simp [smul_eq_mul]; ring
      have hhexp : Real.exp (∫ r in t..s, ‖A r‖) ≤ C_lin := by
        rw [hClin_eq]
        refine Real.exp_le_exp.mpr ?_
        have hA1 : IntervalIntegrable (fun r ↦ ‖A r‖) volume t s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hAnorm_sub.mono_set (Icc_subset_Icc_right hs.2))
        have hA2 : IntervalIntegrable (fun r ↦ ‖A r‖) volume s D.T :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.2).mpr
            (hAnorm_sub.mono_set (Icc_subset_Icc_left hs.1))
        rw [← intervalIntegral.integral_add_adjacent_intervals hA1 hA2]
        have h_nn : 0 ≤ ∫ r in s..D.T, ‖A r‖ :=
          intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ norm_nonneg _
        linarith
      have hinit_eq : δx t - (y - x) t = 0 := by
        simp only [Pi.sub_apply]
        dsimp only [δx, y]
        rw [hlin_car.forwardSol_initial, D.stateFrom_initial]
        simp
      rw [hinit_eq, norm_zero, zero_add] at hgr
      rw [norm_sub_rev]
      calc ‖δx s - (y s - x s)‖
          ≤ (∫ q in t..s, _) * Real.exp (∫ r in t..s, ‖A r‖) := hgr
        _ ≤ ((s - t) * (η_f * (C_x * ‖h‖))) * C_lin :=
            mul_le_mul hres_bd hhexp (Real.exp_nonneg _)
              (mul_nonneg (sub_nonneg.mpr hs.1) (by positivity))
        _ ≤ ((D.T - t) * (η_f * (C_x * ‖h‖))) * C_lin := by
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [hs.2])
              (mul_nonneg hηf_pos.le (by positivity))) hClin_pos.le
        _ = C_lin * C_x * (D.T - t) * η_f * ‖h‖ := by ring
    have hdual : inner ℝ (p D.T) (δx D.T) - inner ℝ (p t) (δx t) =
        ∫ s in t..D.T, (inner ℝ (p s) (0 : H) - inner ℝ (-gradL s) (δx s)) :=
      ODE.inner_adjoint_sub_eq_integral ht_leT hA_sub hAnorm_sub integrableOn_zero
        (hgradL.mono_set hsub_Icc).neg hδx_cont (hp.1.mono hsub_Icc)
        (fun r hr ↦ by
          have h_eq := hδx_sol r hr
          dsimp only [δx] at h_eq ⊢
          rw [hlin_car.forwardSol_initial h]
          simpa only [add_zero] using h_eq)
        fun s hs ↦ by
          have hpT : p D.T = -gradΦ := by
            simpa only [intervalIntegral.integral_same, add_zero] using hp.2 D.T ⟨htT, le_rfl⟩
          rw [hpT]
          simpa only [sub_eq_add_neg] using hp.2 s (hsub_Icc hs)
    have hpT : p D.T = -gradΦ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hp.2 D.T ⟨htT, le_rfl⟩
    have hδx_t : δx t = h := hlin_car.forwardSol_initial h
    simp only [hpT, hδx_t, inner_neg_left, inner_zero_right, zero_sub, neg_neg] at hdual
    have hfirst_var : ⟪gradΦ, δx D.T⟫_ℝ + ∫ s in t..D.T, ⟪gradL s, δx s⟫_ℝ = ⟪-p t, h⟫_ℝ := by
      rw [inner_neg_left]; linarith
    have hΦ_term : D.Φ (y D.T) - D.Φ (x D.T) ≤
        ⟪gradΦ, δx D.T⟫_ℝ + tol_Phi * C_x * ‖h‖ +
          ‖gradΦ‖ * (C_lin * C_x * (D.T - t) * η_f * ‖h‖) := by
      have hdist_Phi : dist (y D.T) (x D.T) < δ_Phi := by
        rw [dist_eq_norm]
        calc ‖y D.T - x D.T‖ ≤ C_x * ‖h‖ := hpert_bd h D.T ⟨ht_leT, le_rfl⟩
          _ ≤ C_x * δ := mul_le_mul_of_nonneg_left hh hCx_pos.le
          _ = min (δ_Phi / 2) (min δ_f δ_L) := by rw [hδ_eq]; field_simp
          _ ≤ δ_Phi / 2 := min_le_left _ _
          _ < δ_Phi := by linarith
      have hΦ_bd := (le_abs_self _).trans (hδΦ hdist_Phi)
      have h_lin : ⟪gradΦ, y D.T - x D.T⟫_ℝ =
          ⟪gradΦ, δx D.T⟫_ℝ + ⟪gradΦ, (y D.T - x D.T) - δx D.T⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have h_err : ⟪gradΦ, (y D.T - x D.T) - δx D.T⟫_ℝ ≤
          ‖gradΦ‖ * (C_lin * C_x * (D.T - t) * η_f * ‖h‖) :=
        (real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left (hlin_err D.T ⟨ht_leT, le_rfl⟩) (norm_nonneg _))
      have h_tol : tol_Phi * ‖y D.T - x D.T‖ ≤ tol_Phi * C_x * ‖h‖ := by
        calc tol_Phi * ‖y D.T - x D.T‖ ≤ tol_Phi * (C_x * ‖h‖) :=
              mul_le_mul_of_nonneg_left (hpert_bd h D.T ⟨ht_leT, le_rfl⟩) (by positivity)
          _ = tol_Phi * C_x * ‖h‖ := by ring
      linarith
    have hL_term : (∫ s in t..D.T, D.L s (y s) (u_star s)) -
        (∫ s in t..D.T, D.L s (x s) (u_star s)) ≤
        (∫ s in t..D.T, ⟪gradL s, δx s⟫_ℝ) + tol_L * C_x * (D.T - t) * ‖h‖ +
          (∫ s in t..D.T, ‖gradL s‖) * (C_lin * C_x * (D.T - t) * η_f * ‖h‖) := by
      have hLy_ii : IntervalIntegrable (fun s ↦ D.L s (y s) (u_star s)) volume t D.T :=
        D.hL_int ht_ge0 ht_leT le_rfl hu_sub (x t + h)
      have hLx_ii : IntervalIntegrable (fun s ↦ D.L s (x s) (u_star s)) volume t D.T := by
        have h0 : IntervalIntegrable
            (fun s ↦ D.L s (D.stateFrom ht_ge0 ht_leT le_rfl (x t) hu_sub s) (u_star s))
            volume t D.T :=
          D.hL_int ht_ge0 ht_leT le_rfl hu_sub (x t)
        have h0_int : IntegrableOn
            (fun s ↦ D.L s (D.stateFrom ht_ge0 ht_leT le_rfl (x t) hu_sub s) (u_star s))
            (Icc t D.T) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht_leT).mp h0
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht_leT).mpr
          (h0_int.congr_fun (fun s hs ↦ ?_) measurableSet_Icc)
        dsimp only
        rw [hx_uniq_sub hs]
      have hgrad_dx_ii : IntervalIntegrable (fun s ↦ ⟪gradL s, δx s⟫_ℝ) volume t D.T := by
        have h1 : IntegrableOn (fun s ↦ ⟪gradL s, δx s⟫_ℝ) (Icc t D.T) := by
          refine ((hgradL.mono_set hsub_Icc).norm.mul_const (C_lin * ‖h‖)).mono' ?_ ?_
          · exact continuous_inner.comp_aestronglyMeasurable₂
              (hgradL.mono_set hsub_Icc).aestronglyMeasurable
              (hδx_cont.aestronglyMeasurable measurableSet_Icc)
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hδx_bd s hs) (norm_nonneg _))
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht_leT).mpr h1
      have hgrad_err_ii : IntervalIntegrable (fun s ↦ ⟪gradL s, (y s - x s) - δx s⟫_ℝ)
          volume t D.T := by
        have h1 : IntegrableOn (fun s ↦ ⟪gradL s, (y s - x s) - δx s⟫_ℝ) (Icc t D.T) := by
          refine ((hgradL.mono_set hsub_Icc).norm.mul_const
              (C_lin * C_x * (D.T - t) * η_f * ‖h‖)).mono' ?_ ?_
          · exact continuous_inner.comp_aestronglyMeasurable₂
              (hgradL.mono_set hsub_Icc).aestronglyMeasurable
              (((hy_cont.sub hx_cont).sub hδx_cont).aestronglyMeasurable measurableSet_Icc)
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            rw [Real.norm_eq_abs]
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hlin_err s hs) (norm_nonneg _))
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht_leT).mpr h1
      rw [← intervalIntegral.integral_sub hLy_ii hLx_ii]
      have h_res_ii : IntervalIntegrable (fun s ↦ D.L s (y s) (u_star s) -
          D.L s (x s) (u_star s) - ⟪gradL s, y s - x s⟫_ℝ) volume t D.T := by
        have h0 : IntegrableOn (fun s ↦ (D.L s (y s) (u_star s) - D.L s (x s) (u_star s)) -
            (⟪gradL s, δx s⟫_ℝ + ⟪gradL s, (y s - x s) - δx s⟫_ℝ)) (Icc t D.T) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht_leT).mp
            ((hLy_ii.sub hLx_ii).sub (hgrad_dx_ii.add hgrad_err_ii))
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht_leT).mpr
          (h0.congr_fun (fun s _ ↦ ?_) measurableSet_Icc)
        dsimp only
        rw [← inner_add_right, add_sub_cancel]
      have h_split : (∫ s in t..D.T, (D.L s (y s) (u_star s) - D.L s (x s) (u_star s))) =
          (∫ s in t..D.T, ⟪gradL s, δx s⟫_ℝ) +
          (∫ s in t..D.T, ⟪gradL s, (y s - x s) - δx s⟫_ℝ) +
          (∫ s in t..D.T, (D.L s (y s) (u_star s) - D.L s (x s) (u_star s) -
            ⟪gradL s, y s - x s⟫_ℝ)) := by
        rw [← intervalIntegral.integral_add hgrad_dx_ii hgrad_err_ii]
        rw [← intervalIntegral.integral_add (hgrad_dx_ii.add hgrad_err_ii) h_res_ii]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
        rw [← inner_add_right, add_sub_cancel]; ring
      rw [h_split]
      have h_err_int : ∫ s in t..D.T, ⟪gradL s, (y s - x s) - δx s⟫_ℝ ≤
          (∫ s in t..D.T, ‖gradL s‖) * (C_lin * C_x * (D.T - t) * η_f * ‖h‖) := by
        have h_n : ∫ s in t..D.T, ⟪gradL s, (y s - x s) - δx s⟫_ℝ ≤
            ∫ s in t..D.T, ‖gradL s‖ * (C_lin * C_x * (D.T - t) * η_f * ‖h‖) := by
          have hpt : ∀ᵐ s ∂volume.restrict (Icc t D.T),
              ⟪gradL s, (y s - x s) - δx s⟫_ℝ ≤
                ‖gradL s‖ * (C_lin * C_x * (D.T - t) * η_f * ‖h‖) := by
            rw [ae_restrict_iff' measurableSet_Icc]
            exact Eventually.of_forall fun s hs ↦ (real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hlin_err s hs) (norm_nonneg _))
          exact intervalIntegral.integral_mono_ae_restrict ht_leT hgrad_err_ii
            ((intervalIntegrable_iff_integrableOn_Icc_of_le ht_leT).mpr
              ((hgradL.mono_set hsub_Icc).norm.mul_const _))
            hpt
        simpa only [intervalIntegral.integral_mul_const] using h_n
      have h_res_int : ∫ s in t..D.T, (D.L s (y s) (u_star s) - D.L s (x s) (u_star s) -
          ⟪gradL s, y s - x s⟫_ℝ) ≤ tol_L * C_x * (D.T - t) * ‖h‖ := by
        have hpt : ∀ᵐ s ∂volume.restrict (Icc t D.T),
            D.L s (y s) (u_star s) - D.L s (x s) (u_star s) - ⟪gradL s, y s - x s⟫_ℝ ≤
              tol_L * C_x * ‖h‖ := by
          rw [ae_restrict_iff' measurableSet_Icc]
          have hsub_ts := ae_restrict_of_ae_restrict_of_subset hsub_Icc hL_tay
          filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hsub_ts] with s hs_tay hs_mem
          have h1 := (le_abs_self _).trans
            (hs_tay hs_mem (y s) ((hstay_min s hs_mem).trans (min_le_right _ _)))
          exact h1.trans ((mul_le_mul_of_nonneg_left (hpert_bd h s hs_mem)
            (by positivity)).trans_eq (by ring))
        calc ∫ s in t..D.T, (D.L s (y s) (u_star s) - D.L s (x s) (u_star s) -
              ⟪gradL s, y s - x s⟫_ℝ)
            ≤ ∫ _s in t..D.T, (tol_L * C_x * ‖h‖) :=
              intervalIntegral.integral_mono_ae_restrict ht_leT h_res_ii
                intervalIntegrable_const hpt
          _ = tol_L * C_x * (D.T - t) * ‖h‖ := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      linarith
    have hV_diff : V t (x t + h) - V t (x t) ≤
        D.bolzaCostFrom ht_ge0 ht_leT (x t + h) hu_sub -
          D.bolzaCostFrom ht_ge0 ht_leT (x t) hu_sub := by
      linarith [hV_ub (x t + h), hV_eq]
    have hbolza_diff : D.bolzaCostFrom ht_ge0 ht_leT (x t + h) hu_sub -
        D.bolzaCostFrom ht_ge0 ht_leT (x t) hu_sub =
        (D.Φ (y D.T) - D.Φ (x D.T)) +
        ((∫ s in t..D.T, D.L s (y s) (u_star s)) -
          (∫ s in t..D.T, D.L s (x s) (u_star s))) := by
      dsimp only [BolzaControlData.bolzaCostFrom, bolzaCost]
      rw [hxT_eq]
      have hint_eq : ∫ s in t..D.T, D.L s (D.stateFrom ht_ge0 ht_leT le_rfl (x t) hu_sub s)
          (u_star s) = ∫ s in t..D.T, D.L s (x s) (u_star s) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le ht_leT] at hs
        rw [hx_uniq_sub ⟨hs.1.le, hs.2⟩]
      rw [hint_eq]; ring
    have htol_sum : tol_Phi * C_x * ‖h‖ + tol_L * C_x * (D.T - t) * ‖h‖ +
        (‖gradΦ‖ + ∫ s in t..D.T, ‖gradL s‖) *
          (C_lin * C_x * (D.T - t) * η_f * ‖h‖) ≤ ε * ‖h‖ := by
      have ht1 : tol_Phi * C_x ≤ ε / 4 := by
        rw [htolPhi_eq]
        calc (ε / (4 * (C_x + 1))) * C_x = (ε / 4) * (C_x / (C_x + 1)) := by field_simp
          _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
          _ = ε / 4 := mul_one _
      have ht2 : tol_L * C_x * (D.T - t) ≤ ε / 4 := by
        rw [htolL_eq]
        have hdt : 0 ≤ D.T - t := sub_nonneg.mpr ht_leT
        have hpos : 0 ≤ C_x * (D.T - t) := mul_nonneg hCx_pos.le hdt
        have hden2 : 0 < C_x * (D.T - t + 1) + 1 := by positivity
        have hle2 : C_x * (D.T - t) ≤ C_x * (D.T - t + 1) + 1 := by
          have h1 := mul_le_mul_of_nonneg_left (by linarith : D.T - t ≤ D.T - t + 1) hCx_pos.le
          linarith
        calc (ε / (4 * (C_x * (D.T - t + 1) + 1))) * C_x * (D.T - t)
            = (ε / 4) * ((C_x * (D.T - t)) / (C_x * (D.T - t + 1) + 1)) := by field_simp
          _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one hden2).mpr hle2) (by positivity)
          _ = ε / 4 := mul_one _
      have ht3 : (‖gradΦ‖ + G_L) * (C_lin * C_x * (D.T - t) * η_f) ≤ ε / 4 := by
        rw [hηf_eq]
        have hdt : 0 ≤ D.T - t := sub_nonneg.mpr ht_leT
        have hdt1 : 0 ≤ D.T - t + 1 := by linarith
        have hfg : 0 ≤ ‖gradΦ‖ + G_L := add_nonneg (norm_nonneg _) hgradL_nn
        have hfg1 : 0 ≤ ‖gradΦ‖ + G_L + 1 := by linarith
        have hnum : 0 ≤ C_x * C_lin * (D.T - t) * (‖gradΦ‖ + G_L) :=
          mul_nonneg (mul_nonneg (mul_nonneg hCx_pos.le hClin_pos.le) hdt) hfg
        have hden_pos : 0 < C_x * C_lin * (D.T - t + 1) * (‖gradΦ‖ + G_L + 1) + 1 := by
          positivity
        have hden : C_x * C_lin * (D.T - t) * (‖gradΦ‖ + G_L) ≤
            C_x * C_lin * (D.T - t + 1) * (‖gradΦ‖ + G_L + 1) + 1 := by
          have h1 : C_x * C_lin * (D.T - t) ≤ C_x * C_lin * (D.T - t + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hCx_pos.le hClin_pos.le)
          have h2 := mul_le_mul h1 (by linarith : ‖gradΦ‖ + G_L ≤ ‖gradΦ‖ + G_L + 1) hfg
            (mul_nonneg (mul_nonneg hCx_pos.le hClin_pos.le) hdt1)
          linarith
        calc (‖gradΦ‖ + G_L) * (C_lin * C_x * (D.T - t) *
              (ε / (4 * (C_x * C_lin * (D.T - t + 1) * (‖gradΦ‖ + G_L + 1) + 1))))
            = (ε / 4) * ((C_x * C_lin * (D.T - t) * (‖gradΦ‖ + G_L)) /
                (C_x * C_lin * (D.T - t + 1) * (‖gradΦ‖ + G_L + 1) + 1)) := by field_simp
          _ ≤ (ε / 4) * 1 := mul_le_mul_of_nonneg_left
              ((div_le_one hden_pos).mpr hden) (by positivity)
          _ = ε / 4 := mul_one _
      rw [hGL_eq] at ht3
      calc tol_Phi * C_x * ‖h‖ + tol_L * C_x * (D.T - t) * ‖h‖ +
            (‖gradΦ‖ + ∫ s in t..D.T, ‖gradL s‖) * (C_lin * C_x * (D.T - t) * η_f * ‖h‖)
          = (tol_Phi * C_x + tol_L * C_x * (D.T - t) +
              (‖gradΦ‖ + ∫ s in t..D.T, ‖gradL s‖) * (C_lin * C_x * (D.T - t) * η_f)) * ‖h‖ := by
              ring
        _ ≤ (ε / 4 + ε / 4 + ε / 4) * ‖h‖ :=
              mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ ≤ ε * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    linarith
  refine ⟨hsuper, fun g_x hg_der ↦ ?_⟩
  have hle_zero : ∀ w : H, ⟪g_x + p t, w⟫_ℝ ≤ 0 := by
    intro w
    by_cases hw0 : w = 0
    · simp [hw0]
    have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    let ε' := ε / (4 * ‖w‖)
    obtain ⟨δ₁, hδ₁, hsup⟩ := hsuper ε' (by positivity)
    have hVo := Asymptotics.isLittleO_iff.mp hg_der.isLittleO (show 0 < ε' by positivity)
    obtain ⟨δ₂, hδ₂, hVd⟩ := Metric.eventually_nhds_iff.mp
      (by simpa only [innerSL_apply_apply, Real.norm_eq_abs] using hVo)
    let r := (min δ₁ (δ₂ / 2)) / ‖w‖
    have hr_pos : 0 < r := by positivity
    have hrw_n : ‖r • w‖ = min δ₁ (δ₂ / 2) := by
      rw [norm_smul, Real.norm_of_nonneg hr_pos.le]; dsimp [r]; field_simp
    have h1 := hsup (r • w) (by rw [hrw_n]; exact min_le_left _ _)
    have hdist : dist (x t + r • w) (x t) < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, hrw_n]
      exact (min_le_right _ _).trans_lt (by linarith)
    have h2 : ⟪g_x, r • w⟫_ℝ - ε' * ‖r • w‖ ≤ V t (x t + r • w) - V t (x t) := by
      have hab := abs_le.mp (hVd hdist)
      simp only [add_sub_cancel_left] at hab
      linarith [hab.1]
    have h3 : r * ⟪g_x + p t, w⟫_ℝ ≤ 2 * ε' * r * ‖w‖ := by
      have hcomb : ⟪g_x, r • w⟫_ℝ - ⟪-p t, r • w⟫_ℝ ≤ 2 * ε' * ‖r • w‖ := by linarith
      rw [inner_neg_left, sub_neg_eq_add, inner_smul_right, inner_smul_right,
        norm_smul, Real.norm_of_nonneg hr_pos.le, ← mul_add, ← inner_add_left] at hcomb
      linarith
    have h4 : ⟪g_x + p t, w⟫_ℝ ≤ 2 * ε' * ‖w‖ := by
      have h5 : r * ⟪g_x + p t, w⟫_ℝ ≤ r * (2 * ε' * ‖w‖) := by linarith
      exact (mul_le_mul_iff_right₀ hr_pos).mp h5
    have h5 : 2 * ε' * ‖w‖ = ε / 2 := by dsimp [ε']; field_simp; ring
    linarith
  have hzero_vec : g_x + p t = 0 := by
    by_contra hne
    have h1 := hle_zero (g_x + p t)
    have h2 : 0 < ⟪g_x + p t, g_x + p t⟫_ℝ := real_inner_self_pos.mpr hne
    linarith
  exact eq_neg_of_add_eq_zero_right hzero_vec

/-- **13.21 Classical Verification Comparison Principle.**
On an arbitrary complete real Hilbert space `H`, any `C¹` subsolution `W₁` of the HJB equation
satisfying `W₁(D.T, ·) = D.Φ` is bounded above by the Bolza cost `W₂ t₀ x₀` attained along any
admissible control `u₂`. -/
@[main_result, folklore]
theorem hjb_classical_comparison (D : BolzaControlData H U) (U_set : Set U)
    (W₁ W₂ W₁_t : ℝ → H → ℝ) (W₁_x : ℝ → H → H)
    (hW1_c1 : ContDiff ℝ 1 (Function.uncurry W₁))
    (hW1_deriv : ∀ t ∈ Icc 0 D.T, ∀ x : H, HasJointDeriv W₁ W₁_t W₁_x t x)
    (hW1_term : ∀ x : H, W₁ D.T x = D.Φ x)
    (hW1_sub : ∀ s ∈ Ico 0 D.T, ∀ y : H,
      0 ≤ W₁_t s y + hjbHamiltonian D.f D.L U_set s y (W₁_x s y))
    (hH1_bdd : ∀ s ∈ Ico 0 D.T, ∀ y : H,
      BddBelow ((fun v ↦ ⟪W₁_x s y, D.f s y v⟫_ℝ + D.L s y v) '' U_set))
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H)
    {u₂ : ℝ → U} (hu₂ : IsOpenLoopAdmissible D.admissible t₀ D.T u₂)
    (hu2_U : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T), u₂ s ∈ U_set)
    (hW2_attain : W₂ t₀ x₀ = D.bolzaCostFrom ht0 htT x₀ hu₂) :
    W₁ t₀ x₀ ≤ W₂ t₀ x₀ := by
  have h1 := (hjb_verification_classical D U_set W₁ W₁_t W₁_x hW1_c1 hW1_deriv hW1_term hW1_sub
    hH1_bdd ht0 htT x₀).1 u₂ hu₂ hu2_U
  linarith [hW2_attain, h1]

end BellmanPontryagin

end OptimalControl
end OptimizationDynamics
