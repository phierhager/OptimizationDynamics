/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.RiccatiOperators
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Infinite-Horizon LQR and Algebraic Riccati Equations on Hilbert Spaces

This module formalizes infinite-horizon Linear-Quadratic Regulator (LQR) control and the
operator-valued Algebraic Riccati Equation (ARE) (`13.25`) on arbitrary complete real Hilbert
spaces `H`, `U`, and `Y`:

- `existsUnique_algebraicRiccati_stabilizing`: under `(A, B)` stabilizable and `(A, C)`
  detectable with `Q = C† C` and coercive self-adjoint `R`, constructs the unique positive
  semidefinite solution `P_∞ : H →L[ℝ] H` to `A† P + P A + Q - P B R⁻¹ B† P = 0` as the strong
  operator limit of the finite-horizon Differential Riccati solutions `P_T(0)`, and proves
  `IsHurwitz (A - B R⁻¹ B† P_∞)` via the Datko–Pazy theorem.
- `lqr_infiniteHorizon_optimal_control`: constructs the exponentially decaying closed-loop
  trajectory `x*(t) = exp (t • (A - B R⁻¹ B† P_∞)) x₀` and feedback `u*(t) = -R⁻¹ B† P_∞ x*(t)`,
  proving `J_∞(x*, u*) = ⟪x₀, P_∞ x₀⟫_ℝ`, global optimality over all locally `L²` controls
  with finite infinite-horizon cost, and a.e. uniqueness on `[0, ∞)`.
- `existsUnique_algebraicRiccati_of_coercive` & `lqr_infiniteHorizon_of_coercive`: corollaries
  for coercive self-adjoint `Q` (`IsCoerciveOp Q`) without needing an output factorization.
-/

@[expose] public section

namespace OptimizationDynamics
namespace OptimalControl

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace

section InfiniteHorizonSynthesis

variable {H U Y : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- For any positive semidefinite solution `P` of the Algebraic Riccati Equation, the constant
function `s ↦ P` solves the Differential Riccati Equation with terminal value `P` on every
`[0, T]`, yielding the finite-horizon completion-of-squares identity and closed-loop cost bound. -/
lemma are_completion_of_squares (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q : H →L[ℝ] H)
    (R R_inv : U →L[ℝ] U) (hR_sa : IsSelfAdjoint R) (hR_inv : R.comp R_inv = 1)
    {P : H →L[ℝ] H} (hP_psd : IsPSD P)
    (hARE : IsAlgebraicRiccati A (B.comp (R_inv.comp B.adjoint)) Q P)
    {T : ℝ} (hT : 0 ≤ T) (x₀ : H) {u : ℝ → U}
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_sq : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T)) :
    let x := lqrInfiniteState A B x₀ u
    let v : ℝ → U := fun s ↦ u s + R_inv (B.adjoint (P (x s)))
    ⟪x T, P (x T)⟫_ℝ + ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ) =
      ⟪x₀, P x₀⟫_ℝ + ∫ s in (0 : ℝ)..T, ⟪v s, R (v s)⟫_ℝ := by
  intro x v
  let S := B.comp (R_inv.comp B.adjoint)
  have hP_const : ∀ t ∈ Icc 0 T,
      P = P + ∫ s in t..T, (A.adjoint.comp P + P.comp A + Q - P.comp (S.comp P)) := fun t _ ↦ by
    have h0 : A.adjoint.comp P + P.comp A + Q - P.comp (S.comp P) = 0 := hARE
    rw [h0, intervalIntegral.integral_zero, add_zero]
  have hcos := lqr_completion_of_squares_on A B Q P R R_inv hR_sa hR_inv hT
    continuousOn_const (fun _ _ ↦ hP_psd.1) hP_const le_rfl hT x₀ hu_meas hu_sq
  have heq := lqrInfiniteState_eqOn_lqrState A B hT x₀ hu_meas hu_sq
  dsimp only [lqrQuadraticCost] at hcos
  have hT_eq : lqrState A B hT x₀ hu_meas hu_sq T = x T := (heq ⟨hT, le_rfl⟩).symm
  have hint1 : (∫ s in (0 : ℝ)..T,
      (⟪lqrState A B hT x₀ hu_meas hu_sq s,
          Q (lqrState A B hT x₀ hu_meas hu_sq s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)) =
      ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ) := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hT] at hs
    rw [← heq ⟨hs.1.le, hs.2⟩]
  have hint2 : (∫ s in (0 : ℝ)..T,
      ⟪u s + R_inv (B.adjoint (P (lqrState A B hT x₀ hu_meas hu_sq s))),
        R (u s + R_inv (B.adjoint (P (lqrState A B hT x₀ hu_meas hu_sq s))))⟫_ℝ) =
      ∫ s in (0 : ℝ)..T, ⟪v s, R (v s)⟫_ℝ := by
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hT] at hs
    dsimp only [v]
    rw [← heq ⟨hs.1.le, hs.2⟩]
  rw [hT_eq, hint1, hint2] at hcos
  exact hcos

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
/-- Closed-loop exponential trajectory `x*(t) = exp (t • (A - S P)) x₀` and feedback
`u*(t) = -R⁻¹ B† P x*(t)` satisfy `x* = lqrInfiniteState A B x₀ u*` globally on `[0, ∞)` and
attains the finite-horizon energy identity
`⟪x* T, P x* T⟫ + ∫_0^T (⟪x*, Q x*⟫ + ⟪u*, R u*⟫) = ⟪x₀, P x₀⟫`. -/
lemma are_closedLoop_identity (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q : H →L[ℝ] H)
    (R R_inv : U →L[ℝ] U) (hR_sa : IsSelfAdjoint R) (hR_inv : R.comp R_inv = 1)
    {P : H →L[ℝ] H} (hP_psd : IsPSD P)
    (hARE : IsAlgebraicRiccati A (B.comp (R_inv.comp B.adjoint)) Q P) (x₀ : H) :
    let S := B.comp (R_inv.comp B.adjoint)
    let x_star : ℝ → H := fun t ↦ NormedSpace.exp (t • (A - S.comp P)) x₀
    let u_star : ℝ → U := fun t ↦ -R_inv (B.adjoint (P (x_star t)))
    Continuous x_star ∧ Continuous u_star ∧
    (∀ t ≥ 0, x_star t = lqrInfiniteState A B x₀ u_star t) ∧
    (∀ T ≥ 0, ⟪x_star T, P (x_star T)⟫_ℝ +
      ∫ s in (0 : ℝ)..T, (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) =
      ⟪x₀, P x₀⟫_ℝ) := by
  intro S x_star u_star
  have hx_cont : Continuous x_star :=
    (continuous_exp_smul (A - S.comp P)).clm_apply continuous_const
  have hu_cont : Continuous u_star :=
    (R_inv.continuous.comp (B.adjoint.continuous.comp (P.continuous.comp hx_cont))).neg
  refine ⟨hx_cont, hu_cont, ?_, ?_⟩
  · intro t ht
    have hu_m : AEStronglyMeasurable u_star (volume.restrict (Icc 0 t)) :=
      hu_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hu_q : IntegrableOn (fun s ↦ ‖u_star s‖ ^ 2) (Icc 0 t) :=
      (hu_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hx_sol : ∀ r ∈ Icc 0 t,
        x_star r = x₀ + ∫ s in (0 : ℝ)..r, (A (x_star s) + B (u_star s)) := by
      intro r _
      have hderiv : ∀ s : ℝ, HasDerivAt x_star (A (x_star s) + B (u_star s)) s := fun s ↦ by
        have h := hasDerivAt_exp_smul_apply (A - S.comp P) x₀ s
        simpa [x_star, u_star, S, sub_apply, ContinuousLinearMap.comp_apply, sub_eq_add_neg] using h
      have hcont_d : Continuous (fun s ↦ A (x_star s) + B (u_star s)) :=
        (A.continuous.comp hx_cont).add (B.continuous.comp hu_cont)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
        (hcont_d.intervalIntegrable 0 r)
      have hx0 : x_star 0 = x₀ := by simp [x_star, NormedSpace.exp_zero]
      rw [hftc, hx0]; abel
    have hx_eq :=
      (lqrState_caratheodory A B ht hu_m hu_q).eqOn_forwardSol_of_eq_add_intervalIntegral
        hx_cont.continuousOn hx_sol ⟨ht, le_rfl⟩
    have hinf_eq := lqrInfiniteState_eqOn_lqrState A B ht x₀ hu_m hu_q ⟨ht, le_rfl⟩
    exact hx_eq.trans hinf_eq.symm
  · intro T hT
    have hu_m : AEStronglyMeasurable u_star (volume.restrict (Icc 0 T)) :=
      hu_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hu_q : IntegrableOn (fun s ↦ ‖u_star s‖ ^ 2) (Icc 0 T) :=
      (hu_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hx_eq : EqOn x_star (lqrInfiniteState A B x₀ u_star) (Icc 0 T) := fun t ht ↦ by
      have hx_sol : ∀ r ∈ Icc 0 T,
          x_star r = x₀ + ∫ s in (0 : ℝ)..r, (A (x_star s) + B (u_star s)) := by
        intro r _
        have hderiv : ∀ s : ℝ, HasDerivAt x_star (A (x_star s) + B (u_star s)) s := fun s ↦ by
          have h := hasDerivAt_exp_smul_apply (A - S.comp P) x₀ s
          simpa [x_star, u_star, S, sub_apply, ContinuousLinearMap.comp_apply, sub_eq_add_neg]
            using h
        have hcont_d : Continuous (fun s ↦ A (x_star s) + B (u_star s)) :=
          (A.continuous.comp hx_cont).add (B.continuous.comp hu_cont)
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
          (hcont_d.intervalIntegrable 0 r)
        have hx0 : x_star 0 = x₀ := by simp [x_star, NormedSpace.exp_zero]
        rw [hftc, hx0]; abel
      have h1 := (lqrState_caratheodory A B hT hu_m hu_q).eqOn_forwardSol_of_eq_add_intervalIntegral
        hx_cont.continuousOn hx_sol ht
      have h2 := lqrInfiniteState_eqOn_lqrState A B hT x₀ hu_m hu_q ht
      exact h1.trans h2.symm
    have hcos := are_completion_of_squares A B Q R R_inv hR_sa hR_inv hP_psd hARE hT x₀ hu_m hu_q
    have hv_zero : (∫ s in (0 : ℝ)..T,
        ⟪u_star s + R_inv (B.adjoint (P (lqrInfiniteState A B x₀ u_star s))),
          R (u_star s + R_inv (B.adjoint (P (lqrInfiniteState A B x₀ u_star s))))⟫_ℝ) = 0 := by
      refine (intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)).trans
        intervalIntegral.integral_zero
      rw [uIoc_of_le hT] at hs
      have hxs : lqrInfiniteState A B x₀ u_star s = x_star s := (hx_eq ⟨hs.1.le, hs.2⟩).symm
      have hv0 : u_star s + R_inv (B.adjoint (P (lqrInfiniteState A B x₀ u_star s))) = 0 := by
        dsimp only [u_star]; rw [hxs, neg_add_cancel]
      rw [hv0, map_zero, inner_zero_right]
    have hT_eq : lqrInfiniteState A B x₀ u_star T = x_star T := (hx_eq ⟨hT, le_rfl⟩).symm
    have hint_eq : (∫ s in (0 : ℝ)..T,
        (⟪lqrInfiniteState A B x₀ u_star s, Q (lqrInfiniteState A B x₀ u_star s)⟫_ℝ +
          ⟪u_star s, R (u_star s)⟫_ℝ)) =
        ∫ s in (0 : ℝ)..T, (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le hT] at hs
      rw [← hx_eq ⟨hs.1.le, hs.2⟩]
    dsimp only at hcos
    rw [hT_eq, hint_eq, hv_zero, add_zero] at hcos
    exact hcos

omit [CompleteSpace U] in
/-- **Detectability `L²` State Bound.**
If `(A, C)` is detectable (`IsDetectable A C`) and `Q = C† C`, then there exists `K_d > 0`
(depending only on `A, B, C`) such that every `L²([0, T], U)` control `u` and its state `x`
satisfy `∫ t in 0..T, ‖x t‖² ≤ K_d * (‖x₀‖² + ∫ t in 0..T, (⟪x t, Q (x t)⟫ + ‖u t‖²))`. -/
lemma detectable_l2_state_bound (A : H →L[ℝ] H) (B : U →L[ℝ] H) (C : H →L[ℝ] Y)
    (hDet : IsDetectable A C) :
    let Q := C.adjoint.comp C
    ∃ K_d : ℝ, 0 < K_d ∧ ∀ (x₀ : H) (T : ℝ) (hT : 0 ≤ T) (u : ℝ → U),
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) →
      IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T) →
      let x := lqrInfiniteState A B x₀ u
      (∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2) ≤
        K_d * (‖x₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2)) := by
  intro Q
  obtain ⟨K_adj, hHur_adj⟩ := hDet
  let L : Y →L[ℝ] H := K_adj.adjoint
  let A_obs : H →L[ℝ] H := A + L.comp C
  have hAdj_eq : (A.adjoint + C.adjoint.comp K_adj).adjoint = A_obs := by
    rw [map_add, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
      ContinuousLinearMap.adjoint_adjoint]
  have hHur_obs : IsHurwitz A_obs := by
    rw [← hAdj_eq, isHurwitz_adjoint_iff]; exact hHur_adj
  obtain ⟨M_o, α_o, hMo, hαo, hobs_decay⟩ := hHur_obs
  let K_d : ℝ := max (M_o ^ 2 / α_o)
    ((4 * M_o ^ 2 / α_o ^ 2) * max (‖B‖ ^ 2) (‖L‖ ^ 2)) + 1
  have hKd_pos : 0 < K_d := by positivity
  refine ⟨K_d, hKd_pos, fun x₀ T hT u hu_meas hu_sq ↦ ?_⟩
  intro x
  obtain ⟨hx_cont, hx_eq⟩ := lqrInfiniteState_eq_add_intervalIntegral A B hT x₀ hu_meas hu_sq
  let f : ℝ → H := fun s ↦ B (u s) - L (C (x s))
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Icc 0 T)) :=
    (B.continuous.comp_aestronglyMeasurable hu_meas).sub
      ((L.comp C).continuous.comp_continuousOn hx_cont |>.aestronglyMeasurable measurableSet_Icc)
  have hf_int : IntegrableOn f (Icc 0 T) :=
    (B.integrable_comp (integrableOn_of_sq_integrable hu_meas hu_sq)).sub
      (((L.comp C).continuous.comp_continuousOn hx_cont).integrableOn_Icc)
  have hx_obs_eq : ∀ t ∈ Icc 0 T, x t = x₀ + ∫ s in (0 : ℝ)..t, (A_obs (x s) + f s) := by
    intro t ht
    dsimp only [x]
    rw [hx_eq t ht]
    congr 1
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
    dsimp [A_obs, f]
    simp only [add_apply, ContinuousLinearMap.comp_apply]
    abel
  have hvoc := linear_variation_of_constants A_obs hT x₀ hx_cont hf_int hx_obs_eq
  let g : ℝ → ℝ := fun s ↦ ‖B‖ * ‖u s‖ + ‖L‖ * ‖C (x s)‖
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s ↦ by positivity
  have hg_meas : AEStronglyMeasurable g (volume.restrict (Icc 0 T)) :=
    (hu_meas.norm.const_mul ‖B‖).add
      (((C.continuous.comp_continuousOn hx_cont).norm.const_mul ‖L‖).aestronglyMeasurable
        measurableSet_Icc)
  have hxQ_int : IntegrableOn (fun s ↦ ‖C (x s)‖ ^ 2) (Icc 0 T) :=
    (((C.continuous.comp_continuousOn hx_cont).norm).pow 2).integrableOn_Icc
  have hg_sq : IntegrableOn (fun s ↦ g s ^ 2) (Icc 0 T) := by
    refine (((hu_sq.const_mul (2 * ‖B‖ ^ 2)).add
      (hxQ_int.const_mul (2 * ‖L‖ ^ 2)))).mono' (hg_meas.pow 2) ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    change (‖B‖ * ‖u s‖ + ‖L‖ * ‖C (x s)‖) ^ 2 ≤
      2 * ‖B‖ ^ 2 * ‖u s‖ ^ 2 + 2 * ‖L‖ ^ 2 * ‖C (x s)‖ ^ 2
    nlinarith [sq_nonneg (‖B‖ * ‖u s‖ - ‖L‖ * ‖C (x s)‖)]
  let H_conv : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (-α_o * (t - s)) * g s
  have hx_point : ∀ t ∈ Icc 0 T,
      ‖x t‖ ^ 2 ≤ 2 * (M_o * Real.exp (-α_o * t) * ‖x₀‖) ^ 2 + 2 * (M_o * H_conv t) ^ 2 := by
    intro t ht
    dsimp only [x]
    rw [hvoc t ht]
    have h1 : ‖NormedSpace.exp (t • A_obs) x₀‖ ≤ M_o * Real.exp (-α_o * t) * ‖x₀‖ :=
      (NormedSpace.exp (t • A_obs)).le_opNorm x₀ |>.trans
        (mul_le_mul_of_nonneg_right (hobs_decay t ht.1) (norm_nonneg _))
    have h2 : ‖∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A_obs) (f s)‖ ≤ M_o * H_conv t := by
      have hsub_t : Ioc 0 t ⊆ Icc 0 T := Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      have h_norm_int := intervalIntegral.norm_integral_le_integral_norm ht.1 (μ := volume)
        (E := H) (f := fun s ↦ NormedSpace.exp ((t - s) • A_obs) (f s))
      have hint_g : (∫ s in (0 : ℝ)..t, ‖NormedSpace.exp ((t - s) • A_obs) (f s)‖) ≤
          ∫ s in (0 : ℝ)..t, M_o * (Real.exp (-α_o * (t - s)) * g s) := by
        have hker_cont : Continuous (fun s ↦ NormedSpace.exp ((t - s) • A_obs)) :=
          (continuous_exp_smul A_obs).comp (continuous_const.sub continuous_id)
        have hii_f :
            IntervalIntegrable (fun s ↦ ‖NormedSpace.exp ((t - s) • A_obs) (f s)‖)
              volume 0 t := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
          have hint_sub : IntegrableOn f (Icc 0 t) :=
            hf_int.mono_set (Icc_subset_Icc_right ht.2)
          obtain ⟨M_k, hMk⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := t)).bddAbove_image
            hker_cont.norm.continuousOn
          refine ((hint_sub.norm.const_mul (max M_k 0)).mono' ?_ ?_).norm
          · exact (Continuous.comp_aestronglyMeasurable₂ isBoundedBilinearMap_apply.continuous
              (hker_cont.continuousOn.aestronglyMeasurable measurableSet_Icc)
              (hf_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)))
          · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            have hle_k : ‖NormedSpace.exp ((t - s) • A_obs)‖ ≤ max M_k 0 :=
              (hMk ⟨s, hs, rfl⟩).trans (le_max_left _ _)
            calc ‖NormedSpace.exp ((t - s) • A_obs) (f s)‖
                ≤ ‖NormedSpace.exp ((t - s) • A_obs)‖ * ‖f s‖ :=
                  (NormedSpace.exp ((t - s) • A_obs)).le_opNorm _
              _ ≤ max M_k 0 * ‖f s‖ := mul_le_mul_of_nonneg_right hle_k (norm_nonneg _)
        have hii_g : IntervalIntegrable
            (fun s ↦ M_o * (Real.exp (-α_o * (t - s)) * g s)) volume 0 t := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
          have hg1 : IntegrableOn g (Icc 0 t) := by
            have h1c : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 t) :=
              continuousOn_const.integrableOn_Icc
            refine (h1c.add (hg_sq.mono_set (Icc_subset_Icc_right ht.2))).mono'
              (hg_meas.mono_measure (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl)) ?_
            filter_upwards with s
            rw [Real.norm_of_nonneg (hg_nn s)]
            change g s ≤ 1 + g s ^ 2
            nlinarith
          have hcont_w :
              ContinuousOn (fun s ↦ M_o * Real.exp (-α_o * (t - s))) (Icc 0 t) := by fun_prop
          have heq_m : (fun s ↦ M_o * (Real.exp (-α_o * (t - s)) * g s)) =
              fun s ↦ (M_o * Real.exp (-α_o * (t - s))) * g s := funext fun s ↦ by ring
          rw [heq_m]
          exact hg1.continuousOn_mul hcont_w isCompact_Icc
        refine intervalIntegral.integral_mono_on ht.1 hii_f hii_g fun s hs ↦ ?_
        have hker_le := hobs_decay (t - s) (by linarith [hs.2])
        have hf_le : ‖f s‖ ≤ g s := by
          dsimp [f, g]
          calc ‖B (u s) - L (C (x s))‖
              ≤ ‖B (u s)‖ + ‖L (C (x s))‖ := norm_sub_le _ _
            _ ≤ ‖B‖ * ‖u s‖ + ‖L‖ * ‖C (x s)‖ := add_le_add (B.le_opNorm _) (L.le_opNorm _)
        calc ‖NormedSpace.exp ((t - s) • A_obs) (f s)‖
            ≤ ‖NormedSpace.exp ((t - s) • A_obs)‖ * ‖f s‖ :=
              (NormedSpace.exp ((t - s) • A_obs)).le_opNorm _
          _ ≤ (M_o * Real.exp (-α_o * (t - s))) * g s :=
              mul_le_mul hker_le hf_le (norm_nonneg _) (by positivity)
          _ = M_o * (Real.exp (-α_o * (t - s)) * g s) := by ring
      rw [intervalIntegral.integral_const_mul] at hint_g
      exact h_norm_int.trans hint_g
    have htri : ‖NormedSpace.exp (t • A_obs) x₀ +
        ∫ s in (0 : ℝ)..t, NormedSpace.exp ((t - s) • A_obs) (f s)‖ ≤
        M_o * Real.exp (-α_o * t) * ‖x₀‖ + M_o * H_conv t :=
      (norm_add_le _ _).trans (add_le_add h1 h2)
    have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq := sq_nonneg (M_o * Real.exp (-α_o * t) * ‖x₀‖ - M_o * H_conv t)
    linarith [sub_sq (M_o * Real.exp (-α_o * t) * ‖x₀‖) (M_o * H_conv t),
      add_sq (M_o * Real.exp (-α_o * t) * ‖x₀‖) (M_o * H_conv t)]
  have hconv_bd := exponential_l2_convolution_le hαo hT hg_nn hg_meas hg_sq
  have hH_cont : ContinuousOn H_conv (Icc 0 T) := by
    have hg_int : IntegrableOn g (Icc 0 T) := by
      have h1 : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 T) := continuousOn_const.integrableOn_Icc
      refine (h1.add hg_sq).mono' hg_meas ?_
      filter_upwards with s
      simp only [Real.norm_eq_abs, abs_of_nonneg (hg_nn s), Pi.add_apply]
      nlinarith [sq_nonneg (g s - 1), sq_nonneg (g s)]
    have hg_exp_int : IntegrableOn (fun s ↦ Real.exp (α_o * s) * g s) (Icc 0 T) :=
      hg_int.continuousOn_mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn isCompact_Icc
    have hprim : ContinuousOn (fun t ↦ ∫ s in (0 : ℝ)..t, Real.exp (α_o * s) * g s) (Icc 0 T) := by
      rw [← uIcc_of_le hT]
      exact intervalIntegral.continuousOn_primitive_interval'
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg_exp_int) left_mem_uIcc
    refine ContinuousOn.congr
      ((Real.continuous_exp.comp
        ((continuous_const : Continuous fun _ : ℝ ↦ -α_o).mul continuous_id)).continuousOn.mul
        hprim)
      (fun t _ ↦ ?_)
    dsimp [H_conv]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s _ ↦ ?_)
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  have h_ii_x : IntervalIntegrable (fun t ↦ ‖x t‖ ^ 2) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr (hx_cont.norm.pow 2).integrableOn_Icc
  have h_ii_1 : IntervalIntegrable
      (fun t ↦ 2 * (M_o * Real.exp (-α_o * t) * ‖x₀‖) ^ 2) volume 0 T :=
    (by fun_prop :
      ContinuousOn (fun t ↦ 2 * (M_o * Real.exp (-α_o * t) * ‖x₀‖) ^ 2)
        (Icc 0 T)).intervalIntegrable_of_Icc (μ := volume) hT
  have h_ii_2 : IntervalIntegrable (fun t ↦ 2 * (M_o * H_conv t) ^ 2) volume 0 T :=
    (((hH_cont.const_mul M_o).pow 2).const_mul 2).intervalIntegrable_of_Icc (μ := volume) hT
  have h_ii_rhs : IntervalIntegrable
      (fun t ↦ 2 * (M_o * Real.exp (-α_o * t) * ‖x₀‖) ^ 2 + 2 * (M_o * H_conv t) ^ 2)
      volume 0 T := h_ii_1.add h_ii_2
  have hint_mono := intervalIntegral.integral_mono_on hT h_ii_x h_ii_rhs hx_point
  rw [intervalIntegral.integral_add h_ii_1 h_ii_2] at hint_mono
  have hterm1 : (∫ t in (0 : ℝ)..T, 2 * (M_o * Real.exp (-α_o * t) * ‖x₀‖) ^ 2) ≤
      (M_o ^ 2 / α_o) * ‖x₀‖ ^ 2 := by
    have heq : (fun t : ℝ ↦ 2 * (M_o * Real.exp (-α_o * t) * ‖x₀‖) ^ 2) =
        fun t ↦ (2 * M_o ^ 2 * ‖x₀‖ ^ 2) * Real.exp (-2 * α_o * t) := funext fun t ↦ by
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    rw [heq]
    let c₀ := 2 * M_o ^ 2 * ‖x₀‖ ^ 2
    have hderiv : ∀ r : ℝ,
        HasDerivAt (fun r ↦ -(c₀ / (2 * α_o)) * Real.exp (-2 * α_o * r))
          (c₀ * Real.exp (-2 * α_o * r)) r := fun r ↦ by
      have h1 : HasDerivAt (fun r ↦ -2 * α_o * r) (-2 * α_o) r := by
        simpa using (hasDerivAt_id r).const_mul (-2 * α_o)
      convert (h1.exp).const_mul (-(c₀ / (2 * α_o))) using 1
      field_simp [hαo.ne']
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ ↦ hderiv r)
      (Continuous.intervalIntegrable (by fun_prop) 0 T)
    rw [hftc, mul_zero, Real.exp_zero, mul_one]
    have hnp : -(c₀ / (2 * α_o)) * Real.exp (-2 * α_o * T) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (div_nonneg (by positivity) (by positivity)))
        (Real.exp_pos _).le
    have hceq : c₀ / (2 * α_o) = (M_o ^ 2 / α_o) * ‖x₀‖ ^ 2 := by dsimp [c₀]; field_simp [hαo.ne']
    linarith
  have hterm2 : (∫ t in (0 : ℝ)..T, 2 * (M_o * H_conv t) ^ 2) ≤
      (4 * M_o ^ 2 / α_o ^ 2) * max (‖B‖ ^ 2) (‖L‖ ^ 2) *
        ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) := by
    have heq : (fun t ↦ 2 * (M_o * H_conv t) ^ 2) = fun t ↦ (2 * M_o ^ 2) * H_conv t ^ 2 :=
      funext fun t ↦ by ring
    rw [heq, intervalIntegral.integral_const_mul]
    have hstep1 : (2 * M_o ^ 2) * ∫ t in (0 : ℝ)..T, H_conv t ^ 2 ≤
        (2 * M_o ^ 2) * ((1 / α_o ^ 2) * ∫ s in (0 : ℝ)..T, g s ^ 2) :=
      mul_le_mul_of_nonneg_left hconv_bd (by positivity)
    have hg_point : ∀ s ∈ Icc 0 T,
        g s ^ 2 ≤ 2 * max (‖B‖ ^ 2) (‖L‖ ^ 2) * (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) := by
      intro s _
      have hQ_eq : ⟪x s, Q (x s)⟫_ℝ = ‖C (x s)‖ ^ 2 := by
        dsimp [Q]
        change ⟪x s, C.adjoint (C (x s))⟫_ℝ = ‖C (x s)‖ ^ 2
        rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
      have h2sq : g s ^ 2 ≤ 2 * (‖B‖ ^ 2 * ‖u s‖ ^ 2 + ‖L‖ ^ 2 * ‖C (x s)‖ ^ 2) := by
        dsimp [g]
        linarith [sub_sq (‖B‖ * ‖u s‖) (‖L‖ * ‖C (x s)‖), add_sq (‖B‖ * ‖u s‖) (‖L‖ * ‖C (x s)‖),
          sq_nonneg (‖B‖ * ‖u s‖ - ‖L‖ * ‖C (x s)‖)]
      have hmax : ‖B‖ ^ 2 * ‖u s‖ ^ 2 + ‖L‖ ^ 2 * ‖C (x s)‖ ^ 2 ≤
          max (‖B‖ ^ 2) (‖L‖ ^ 2) * (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) := by
        rw [hQ_eq]
        have h1 : ‖B‖ ^ 2 * ‖u s‖ ^ 2 ≤ max (‖B‖ ^ 2) (‖L‖ ^ 2) * ‖u s‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
        have h2 : ‖L‖ ^ 2 * ‖C (x s)‖ ^ 2 ≤ max (‖B‖ ^ 2) (‖L‖ ^ 2) * ‖C (x s)‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
        linarith
      linarith
    have hii_Q : IntervalIntegrable (fun s ↦ ⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
        (((continuous_inner.comp_continuousOn
          (hx_cont.prodMk (Q.continuous.comp_continuousOn hx_cont))).integrableOn_Icc).add hu_sq)
    have hint_g : (∫ s in (0 : ℝ)..T, g s ^ 2) ≤
        ∫ s in (0 : ℝ)..T, 2 * max (‖B‖ ^ 2) (‖L‖ ^ 2) * (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) :=
      intervalIntegral.integral_mono_on hT
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr hg_sq)
        (hii_Q.const_mul _) hg_point
    rw [intervalIntegral.integral_const_mul] at hint_g
    calc (2 * M_o ^ 2) * ∫ t in (0 : ℝ)..T, H_conv t ^ 2
        ≤ (2 * M_o ^ 2) * ((1 / α_o ^ 2) * ∫ s in (0 : ℝ)..T, g s ^ 2) := hstep1
      _ ≤ (2 * M_o ^ 2) * ((1 / α_o ^ 2) * (2 * max (‖B‖ ^ 2) (‖L‖ ^ 2) *
            ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2))) := by
          gcongr
      _ = (4 * M_o ^ 2 / α_o ^ 2) * max (‖B‖ ^ 2) (‖L‖ ^ 2) *
            ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) := by ring
  have hnn_int : 0 ≤ ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) := by
    refine intervalIntegral.integral_nonneg hT fun s _ ↦ add_nonneg ?_ (sq_nonneg _)
    dsimp [Q]
    change 0 ≤ ⟪x s, C.adjoint (C (x s))⟫_ℝ
    rw [ContinuousLinearMap.adjoint_inner_right, real_inner_self_eq_norm_sq]
    exact sq_nonneg _
  have hc1 : M_o ^ 2 / α_o ≤ K_d :=
    (le_max_left _ _).trans (by dsimp [K_d]; linarith)
  have hc2 : (4 * M_o ^ 2 / α_o ^ 2) * max (‖B‖ ^ 2) (‖L‖ ^ 2) ≤ K_d :=
    (le_max_right _ _).trans (by dsimp [K_d]; linarith)
  calc ∫ t in (0 : ℝ)..T, ‖x t‖ ^ 2
      ≤ (∫ t in (0 : ℝ)..T, 2 * (M_o * Real.exp (-α_o * t) * ‖x₀‖) ^ 2) +
          ∫ t in (0 : ℝ)..T, 2 * (M_o * H_conv t) ^ 2 := hint_mono
    _ ≤ (M_o ^ 2 / α_o) * ‖x₀‖ ^ 2 +
          (4 * M_o ^ 2 / α_o ^ 2) * max (‖B‖ ^ 2) (‖L‖ ^ 2) *
            ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) := add_le_add hterm1 hterm2
    _ ≤ K_d * ‖x₀‖ ^ 2 + K_d * ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hc1 (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hc2 hnn_int)
    _ = K_d * (‖x₀‖ ^ 2 + ∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2)) := by ring

omit [CompleteSpace H] [CompleteSpace U] in
/-- **Barbalat-Type Decay for `L²` Linear State Trajectories.**
If `u` is locally `L²` with `‖u‖² ∈ L¹([0, ∞))` and `‖x‖² ∈ L¹([0, ∞))` for
`x = lqrInfiniteState A B x₀ u`, then `x(t) → 0` as `t → ∞`. -/
lemma barbalat_tendsto_zero_of_l2_state [CompleteSpace H]
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (x₀ : H)
    {u : ℝ → U} (hu_loc : ∀ T ≥ 0, AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
      IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T))
    (hu_L2 : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Ici 0))
    (hx_L2 : IntegrableOn (fun s ↦ ‖lqrInfiniteState A B x₀ u s‖ ^ 2) (Ici 0)) :
    Tendsto (lqrInfiniteState A B x₀ u) atTop (𝓝 0) := by
  let x := lqrInfiniteState A B x₀ u
  rw [tendsto_zero_iff_norm_tendsto_zero]
  let tail : ℝ → ℝ := fun t ↦
    2 * (∫ r in Ioi t, ‖x r‖ ^ 2) +
      4 * (‖A‖ ^ 2 * (∫ r in Ioi t, ‖x r‖ ^ 2) + ‖B‖ ^ 2 * (∫ r in Ioi t, ‖u r‖ ^ 2))
  have htail_lim : Tendsto tail atTop (𝓝 0) := by
    have h1 := tendsto_integral_Ioi_zero (μ := volume) (f := fun r ↦ ‖x r‖ ^ 2) (l := atTop)
      tendsto_id
    have h2 := tendsto_integral_Ioi_zero (μ := volume) (f := fun r ↦ ‖u r‖ ^ 2) (l := atTop)
      tendsto_id
    have hcomb := (h1.const_mul 2).add
      (((h1.const_mul (‖A‖ ^ 2)).add (h2.const_mul (‖B‖ ^ 2))).const_mul 4)
    simpa [tail] using hcomb
  have hsq_lim : Tendsto (fun t ↦ ‖x t‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ htail_lim
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have ht1 : 0 ≤ t + 1 := by linarith
    obtain ⟨hu_m, hu_q⟩ := hu_loc (t + 1) ht1
    obtain ⟨hx_cont, hx_eq⟩ := lqrInfiniteState_eq_add_intervalIntegral A B ht1 x₀ hu_m hu_q
    have hint_t1 : IntegrableOn (fun r ↦ A (x r) + B (u r)) (Icc 0 (t + 1)) :=
      ((A.continuous.comp_continuousOn hx_cont).integrableOn_Icc).add
        (B.integrable_comp (integrableOn_of_sq_integrable hu_m hu_q))
    have hii_t1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht1).mpr hint_t1
    have hx_sub : ∀ s ∈ Icc t (t + 1),
        ‖x t‖ ≤ ‖x s‖ + ∫ r in t..(t + 1), (‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖) := by
      intro s hs
      have h0s := hx_eq s ⟨ht.trans hs.1, hs.2⟩
      have h0t := hx_eq t ⟨ht, by linarith⟩
      have hdiff : x t - x s = -∫ r in t..s, (A (x r) + B (u r)) := by
        have ht_mem : t ∈ uIcc 0 (t + 1) := uIcc_of_le ht1 ▸ ⟨ht, by linarith⟩
        have hs_mem : s ∈ uIcc 0 (t + 1) := uIcc_of_le ht1 ▸ ⟨ht.trans hs.1, hs.2⟩
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hii_t1.mono_set (uIcc_subset_uIcc left_mem_uIcc ht_mem))
          (hii_t1.mono_set (uIcc_subset_uIcc ht_mem hs_mem))
        dsimp only [x]
        rw [h0t, h0s]
        have hadd : (x₀ + ∫ r in (0 : ℝ)..t, (A (x r) + B (u r))) -
            (x₀ + ∫ r in (0 : ℝ)..s, (A (x r) + B (u r))) =
            -((∫ r in (0 : ℝ)..s, (A (x r) + B (u r))) -
              ∫ r in (0 : ℝ)..t, (A (x r) + B (u r))) := by
          abel
        rw [hadd, ← hsplit]
        dsimp only [x]
        abel
      have hnorm_diff : ‖x t - x s‖ ≤ ∫ r in t..s, (‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖) := by
        rw [hdiff, norm_neg]
        refine (intervalIntegral.norm_integral_le_integral_norm hs.1).trans ?_
        have hsub_t1 : Icc t s ⊆ Icc 0 (t + 1) := fun r hr ↦ ⟨ht.trans hr.1, hr.2.trans hs.2⟩
        have hii_f : IntervalIntegrable (fun r ↦ ‖A (x r) + B (u r)‖) volume t s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (hint_t1.mono_set hsub_t1).norm
        have hii_g : IntervalIntegrable (fun r ↦ ‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖) volume t s :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
            (((hx_cont.mono hsub_t1).norm.integrableOn_Icc.const_mul ‖A‖).add
              ((integrableOn_of_sq_integrable hu_m hu_q).mono_set hsub_t1 |>.norm.const_mul ‖B‖))
        refine intervalIntegral.integral_mono_on hs.1 hii_f hii_g fun r _ ↦ ?_
        exact (norm_add_le _ _).trans (add_le_add (A.le_opNorm _) (B.le_opNorm _))
      have hint_ext : (∫ r in t..s, (‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖)) ≤
          ∫ r in t..(t + 1), (‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖) := by
        have hsub_all : Icc t (t + 1) ⊆ Icc 0 (t + 1) := Icc_subset_Icc_left ht
        have hii_all : IntervalIntegrable (fun r ↦ ‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖) volume t (t + 1) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
            (((hx_cont.mono hsub_all).norm.integrableOn_Icc.const_mul ‖A‖).add
              ((integrableOn_of_sq_integrable hu_m hu_q).mono_set hsub_all |>.norm.const_mul ‖B‖))
        have hs_mem_t : s ∈ uIcc t (t + 1) :=
          uIcc_of_le (by linarith : t ≤ t + 1) ▸ ⟨hs.1, hs.2⟩
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hii_all.mono_set (uIcc_subset_uIcc left_mem_uIcc hs_mem_t))
          (hii_all.mono_set (uIcc_subset_uIcc hs_mem_t right_mem_uIcc))
        have hnn_tail : 0 ≤ ∫ r in s..(t + 1), (‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖) :=
          intervalIntegral.integral_nonneg hs.2 fun _ _ ↦ by positivity
        linarith
      calc ‖x t‖
          = ‖x s + (x t - x s)‖ := by congr 1; abel
        _ ≤ ‖x s‖ + ‖x t - x s‖ := norm_add_le _ _
        _ ≤ ‖x s‖ + ∫ r in t..(t + 1), (‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖) :=
            add_le_add le_rfl (hnorm_diff.trans hint_ext)
    let I_rhs : ℝ := ∫ r in t..(t + 1), (‖A‖ * ‖x r‖ + ‖B‖ * ‖u r‖)
    have hsq_s : ∀ s ∈ Icc t (t + 1), ‖x t‖ ^ 2 ≤ 2 * ‖x s‖ ^ 2 + 2 * I_rhs ^ 2 := fun s hs ↦ by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) (hx_sub s hs) 2
      have h2 := sq_nonneg (‖x s‖ - I_rhs)
      linarith [sub_sq ‖x s‖ I_rhs, add_sq ‖x s‖ I_rhs]
    have hint_s : ‖x t‖ ^ 2 ≤ 2 * (∫ s in t..(t + 1), ‖x s‖ ^ 2) + 2 * I_rhs ^ 2 := by
      have h1 : (∫ _ in t..(t + 1), ‖x t‖ ^ 2) ≤
          ∫ s in t..(t + 1), (2 * ‖x s‖ ^ 2 + 2 * I_rhs ^ 2) := by
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const ?_ hsq_s
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
          ((((hx_cont.mono (Icc_subset_Icc_left ht)).norm.pow 2).integrableOn_Icc.const_mul 2).add
            continuousOn_const.integrableOn_Icc)
      have hlhs : ∫ _ in t..(t + 1), ‖x t‖ ^ 2 = ‖x t‖ ^ 2 := by simp
      have hrhs : ∫ s in t..(t + 1), (2 * ‖x s‖ ^ 2 + 2 * I_rhs ^ 2) =
          2 * (∫ s in t..(t + 1), ‖x s‖ ^ 2) + 2 * I_rhs ^ 2 := by
        have hii_2x : IntervalIntegrable (fun s ↦ 2 * ‖x s‖ ^ 2) volume t (t + 1) := by
          dsimp only [x]
          exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr
            (((hx_cont.mono (Icc_subset_Icc_left ht)).norm.pow 2).integrableOn_Icc.const_mul 2)
        rw [intervalIntegral.integral_add hii_2x intervalIntegrable_const,
          intervalIntegral.integral_const_mul]
        simp
      linarith
    have hI_sq : I_rhs ^ 2 ≤
        2 * (‖A‖ ^ 2 * (∫ r in t..(t + 1), ‖x r‖ ^ 2) +
          ‖B‖ ^ 2 * (∫ r in t..(t + 1), ‖u r‖ ^ 2)) := by
      let μt : Measure ℝ := volume.restrict (Ioc t (t + 1))
      have hsub_t1 : Ioc t (t + 1) ⊆ Icc 0 (t + 1) :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_left ht)
      have hx_int : Integrable (fun r ↦ ‖x r‖) μt := by
        dsimp only [x]
        exact (hx_cont.mono (Icc_subset_Icc_left ht)).norm.integrableOn_Icc.mono_set
          Ioc_subset_Icc_self
      have hx2_int : Integrable (fun r ↦ ‖x r‖ ^ 2) μt :=
        hx_L2.mono_set
          (Ioc_subset_Icc_self.trans (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr ht)))
      have hu_int : Integrable (fun r ↦ ‖u r‖) μt :=
        (integrableOn_of_sq_integrable hu_m hu_q).mono_set hsub_t1 |>.norm
      have hu2_int : Integrable (fun r ↦ ‖u r‖ ^ 2) μt := hu_q.mono_set hsub_t1
      have h1_int : Integrable (fun _ : ℝ ↦ (1 : ℝ) ^ 2) μt :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hcs_x := integral_mul_sq_le h1_int hx2_int (by simpa using hx_int)
      have hcs_u := integral_mul_sq_le h1_int hu2_int (by simpa using hu_int)
      have h1_val : ∫ _ : ℝ, (1 : ℝ) ^ 2 ∂μt = 1 := by
        simp [μt, Measure.real, Real.volume_Ioc]
      rw [h1_val, one_mul] at hcs_x hcs_u
      have hsplit_I : I_rhs = ‖A‖ * (∫ r, 1 * ‖x r‖ ∂μt) + ‖B‖ * (∫ r, 1 * ‖u r‖ ∂μt) := by
        dsimp [I_rhs]
        rw [intervalIntegral.integral_of_le (by linarith),
          integral_add (hx_int.const_mul _) (hu_int.const_mul _),
          integral_const_mul, integral_const_mul]
        simp [μt]
      have hpow_I : I_rhs ^ 2 ≤
          2 * ((‖A‖ * ∫ r, 1 * ‖x r‖ ∂μt) ^ 2 + (‖B‖ * ∫ r, 1 * ‖u r‖ ∂μt) ^ 2) := by
        rw [hsplit_I]
        linarith [sq_nonneg ((‖A‖ * ∫ r, 1 * ‖x r‖ ∂μt) - (‖B‖ * ∫ r, 1 * ‖u r‖ ∂μt)),
          sub_sq (‖A‖ * ∫ r, 1 * ‖x r‖ ∂μt) (‖B‖ * ∫ r, 1 * ‖u r‖ ∂μt),
          add_sq (‖A‖ * ∫ r, 1 * ‖x r‖ ∂μt) (‖B‖ * ∫ r, 1 * ‖u r‖ ∂μt)]
      rw [mul_pow, mul_pow] at hpow_I
      have hfx : (∫ r, ‖x r‖ ^ 2 ∂μt) = ∫ r in t..(t + 1), ‖x r‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      have hfu : (∫ r, ‖u r‖ ^ 2 ∂μt) = ∫ r in t..(t + 1), ‖u r‖ ^ 2 := by
        rw [intervalIntegral.integral_of_le (by linarith)]
      rw [hfx] at hcs_x; rw [hfu] at hcs_u
      exact hpow_I.trans (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hcs_x (sq_nonneg _))
          (mul_le_mul_of_nonneg_left hcs_u (sq_nonneg _))) zero_le_two)
    have hx_sub_ioi : (∫ r in t..(t + 1), ‖x r‖ ^ 2) ≤ ∫ r in Ioi t, ‖x r‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hx_L2.mono_set (Ioi_subset_Ici ht))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) Ioc_subset_Ioi_self.eventuallyLE
    have hu_sub_ioi : (∫ r in t..(t + 1), ‖u r‖ ^ 2) ≤ ∫ r in Ioi t, ‖u r‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le (by linarith)]
      exact setIntegral_mono_set (hu_L2.mono_set (Ioi_subset_Ici ht))
        (Eventually.of_forall fun _ ↦ sq_nonneg _) Ioc_subset_Ioi_self.eventuallyLE
    calc ‖x t‖ ^ 2
        ≤ 2 * (∫ s in t..(t + 1), ‖x s‖ ^ 2) + 2 * I_rhs ^ 2 := hint_s
      _ ≤ 2 * (∫ s in t..(t + 1), ‖x s‖ ^ 2) +
            4 * (‖A‖ ^ 2 * (∫ r in t..(t + 1), ‖x r‖ ^ 2) +
              ‖B‖ ^ 2 * (∫ r in t..(t + 1), ‖u r‖ ^ 2)) := by
          linarith
      _ ≤ tail t := by
          dsimp [tail]
          gcongr
  have hnorm_lim : Tendsto (fun t ↦ ‖x t‖) atTop (𝓝 0) := by
    have hsqrt := hsq_lim.sqrt
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsqrt
  exact hnorm_lim

omit [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] in
private lemma are_unique_of_hurwitz_limit (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q : H →L[ℝ] H)
    (R R_inv : U →L[ℝ] U) (hQ : IsPSD Q) (hR_sa : IsSelfAdjoint R)
    (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1)
    {P P' : H →L[ℝ] H} (hP_psd : IsPSD P)
    (hP_are : IsAlgebraicRiccati A (B.comp (R_inv.comp B.adjoint)) Q P)
    (hHur : IsHurwitz (A - (B.comp (R_inv.comp B.adjoint)).comp P))
    (hP_lim : ∀ x : H, Tendsto (fun T : ℝ ↦
      if hT : 0 ≤ T then
        (Classical.choose (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero
          hR_sa hR_coer hR_inv)) 0 x
      else 0) atTop (𝓝 (P x)))
    (hP'_psd : IsPSD P')
    (hP'_are : IsAlgebraicRiccati A (B.comp (R_inv.comp B.adjoint)) Q P') :
    P' = P := by
  let S := B.comp (R_inv.comp B.adjoint)
  obtain ⟨μ, hμ, hRc⟩ := id hR_coer
  have hquad_eq : ∀ x₀ : H, ⟪x₀, (P' - P) x₀⟫_ℝ = 0 := fun x₀ ↦ by
    have hle1 : ⟪x₀, P x₀⟫_ℝ ≤ ⟪x₀, P' x₀⟫_ℝ := by
      have hlim_q : Tendsto (fun T : ℝ ↦ ⟪x₀,
          (if hT : 0 ≤ T then
            (Classical.choose (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero
              hR_sa hR_coer hR_inv)) 0 x₀ else 0)⟫_ℝ) atTop (𝓝 ⟪x₀, P x₀⟫_ℝ) :=
        tendsto_const_nhds.inner (hP_lim x₀)
      refine le_of_tendsto hlim_q ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hif : (if h : 0 ≤ T then
          (Classical.choose (existsUnique_differentialRiccati A B Q 0 R R_inv h hQ isPSD_zero
            hR_sa hR_coer hR_inv)) 0 x₀ else 0) =
          (Classical.choose (existsUnique_differentialRiccati A B Q 0 R R_inv hT hQ isPSD_zero
            hR_sa hR_coer hR_inv)) 0 x₀ := by
        split_ifs with h_nn
        · rfl
        · exact absurd hT h_nn
      rw [hif]
      obtain ⟨_, hu'_c, hx'_inf, hcl'_id⟩ :=
        are_closedLoop_identity A B Q R R_inv hR_sa hR_inv hP'_psd hP'_are x₀
      have hPT_spec := Classical.choose_spec (existsUnique_differentialRiccati A B Q 0 R R_inv
        hT hQ isPSD_zero hR_sa hR_coer hR_inv)
      have hopt := lqr_finiteHorizon_optimal_control A B Q 0 R R_inv le_rfl hT x₀ hQ isPSD_zero
        hR_sa hR_coer hR_inv hPT_spec.1
      let x' : ℝ → H := fun t ↦ NormedSpace.exp (t • (A - S.comp P')) x₀
      let u' : ℝ → U := fun t ↦ -R_inv (B.adjoint (P' (x' t)))
      have hu'_m : AEStronglyMeasurable u' (volume.restrict (Icc 0 T)) :=
        hu'_c.continuousOn.aestronglyMeasurable measurableSet_Icc
      have hu'_q : IntegrableOn (fun s ↦ ‖u' s‖ ^ 2) (Icc 0 T) :=
        (hu'_c.norm.pow 2).continuousOn.integrableOn_Icc
      have hx'_eq : EqOn x' (lqrState A B hT x₀ hu'_m hu'_q) (Icc 0 T) := fun t ht ↦
        (hx'_inf t ht.1).trans (lqrInfiniteState_eqOn_lqrState A B hT x₀ hu'_m hu'_q ht)
      have hlow := (hopt.2.2.2.2 u' hu'_m hu'_q).1
      have hcost_eq : lqrQuadraticCost 0 Q R T 0 (lqrState A B hT x₀ hu'_m hu'_q) u' =
          ∫ s in (0 : ℝ)..T, (⟪x' s, Q (x' s)⟫_ℝ + ⟪u' s, R (u' s)⟫_ℝ) := by
        dsimp only [lqrQuadraticCost]
        simp only [zero_apply, inner_zero_right, zero_add]
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hT] at hs; rw [← hx'_eq ⟨hs.1.le, hs.2⟩]
      linarith [hcl'_id T hT, hP'_psd.2 (x' T)]
    have hle2 : ⟪x₀, P' x₀⟫_ℝ ≤ ⟪x₀, P x₀⟫_ℝ := by
      obtain ⟨_, hu_c, hx_inf, hcl_id⟩ :=
        are_closedLoop_identity A B Q R R_inv hR_sa hR_inv hP_psd hP_are x₀
      let x_star : ℝ → H := fun t ↦ NormedSpace.exp (t • (A - S.comp P)) x₀
      let u_star : ℝ → U := fun t ↦ -R_inv (B.adjoint (P (x_star t)))
      obtain ⟨M_h, α_h, _, hαh, hhur_bd⟩ := hHur
      have hx_tend : Tendsto x_star atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (g := fun T ↦ M_h * Real.exp (-α_h * T) * ‖x₀‖)
          (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
        · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
          exact (NormedSpace.exp (T • (A - S.comp P))).le_opNorm x₀ |>.trans
            (mul_le_mul_of_nonneg_right (hhur_bd T hT) (norm_nonneg _))
        · simpa using ((Real.tendsto_exp_atBot.comp
            (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hαh))).const_mul M_h).mul_const
            ‖x₀‖
      have hquad_tend : Tendsto (fun T ↦ ⟪x_star T, P' (x_star T)⟫_ℝ + ⟪x₀, P x₀⟫_ℝ)
          atTop (𝓝 ⟪x₀, P x₀⟫_ℝ) := by
        have h1 : Tendsto (fun T ↦ ⟪x_star T, P' (x_star T)⟫_ℝ) atTop (𝓝 0) := by
          simpa [inner_zero_left] using
            Tendsto.inner (𝕜 := ℝ) hx_tend ((P'.continuous.tendsto 0).comp hx_tend)
        simpa using h1.add tendsto_const_nhds
      refine ge_of_tendsto hquad_tend ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      have hu_m : AEStronglyMeasurable u_star (volume.restrict (Icc 0 T)) :=
        hu_c.continuousOn.aestronglyMeasurable measurableSet_Icc
      have hu_q : IntegrableOn (fun s ↦ ‖u_star s‖ ^ 2) (Icc 0 T) :=
        (hu_c.norm.pow 2).continuousOn.integrableOn_Icc
      have hcos' := are_completion_of_squares A B Q R R_inv hR_sa hR_inv hP'_psd hP'_are hT x₀
        hu_m hu_q
      have hx_eq : EqOn x_star (lqrInfiniteState A B x₀ u_star) (Icc 0 T) :=
        fun t ht ↦ hx_inf t ht.1
      have hJ_le : ∫ s in (0 : ℝ)..T, (⟪lqrInfiniteState A B x₀ u_star s,
            Q (lqrInfiniteState A B x₀ u_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) ≤
          ⟪x₀, P x₀⟫_ℝ := by
        have heq : (∫ s in (0 : ℝ)..T, (⟪lqrInfiniteState A B x₀ u_star s,
              Q (lqrInfiniteState A B x₀ u_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ)) =
            ∫ s in (0 : ℝ)..T, (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) := by
          refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
          rw [uIoc_of_le hT] at hs; rw [← hx_eq ⟨hs.1.le, hs.2⟩]
        rw [heq]; linarith [hcl_id T hT, hP_psd.2 (x_star T)]
      have hv_nn : 0 ≤ ∫ s in (0 : ℝ)..T,
          ⟪u_star s + R_inv (B.adjoint (P' (lqrInfiniteState A B x₀ u_star s))),
            R (u_star s + R_inv (B.adjoint (P' (lqrInfiniteState A B x₀ u_star s))))⟫_ℝ :=
        intervalIntegral.integral_nonneg hT fun _ _ ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)
      dsimp only at hcos'
      rw [← hx_eq ⟨hT, le_rfl⟩] at hcos'
      linarith
    simp only [sub_apply, inner_sub_right]; linarith
  have hdiff_psd : IsPSD (P' - P) := ⟨hP'_psd.1.sub hP_psd.1, fun x ↦ by rw [hquad_eq x]⟩
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm
    (opNorm_le_of_isPSD_quad_le hdiff_psd le_rfl fun x ↦ by rw [hquad_eq x, zero_mul])
    (norm_nonneg _)))

/-- **13.25 Existence & Uniqueness of the Stabilizing Riccati Solution on Hilbert Spaces.**
On arbitrary complete real Hilbert spaces `H, U, Y`, if `(A, B)` is stabilizable, `(A, C)` is
detectable, `Q = C† C`, and `R : U →L[ℝ] U` is coercive self-adjoint with inverse `R_inv`, then
there exists a unique positive semidefinite self-adjoint operator `P : H →L[ℝ] H` solving the
Algebraic Riccati Equation `A† P + P A + Q - P B R⁻¹ B† P = 0`. Moreover, the closed-loop
operator `A - B R⁻¹ B† P` is exponentially stable (`IsHurwitz`), and `P` is the strong operator
limit of the finite-horizon Differential Riccati solutions `P_T(0)` as `T → ∞`. -/
@[main_result, folklore]
theorem existsUnique_algebraicRiccati_stabilizing
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (C : H →L[ℝ] Y)
    (R R_inv : U →L[ℝ] U)
    (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1)
    (hStab : IsStabilizable A B) (hDet : IsDetectable A C) :
    let Q := C.adjoint.comp C
    let S := B.comp (R_inv.comp B.adjoint)
    ∃ P : H →L[ℝ] H,
      IsPSD P ∧
      IsAlgebraicRiccati A S Q P ∧
      IsHurwitz (A - S.comp P) ∧
      (∀ P' : H →L[ℝ] H, IsPSD P' → IsAlgebraicRiccati A S Q P' → P' = P) := by
  intro Q S
  have hQ : IsPSD Q := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      dsimp only [Q]
      change ⟪C.adjoint (C x), y⟫_ℝ = ⟪x, C.adjoint (C y)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · dsimp only [Q]
      change 0 ≤ ⟪x, C.adjoint (C x)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact real_inner_self_nonneg
  obtain ⟨P, hP_psd, hP_are, hP_ge_fin, hP_lim⟩ :=
    exists_algebraicRiccati_of_stabilizable A B Q R R_inv hQ hR_sa hR_coer hR_inv hStab
  obtain ⟨K_d, hKd_pos, hdet_bd⟩ := detectable_l2_state_bound A B C hDet
  obtain ⟨μ, hμ, hRc⟩ := id hR_coer
  have hHur : IsHurwitz (A - S.comp P) := by
    let C_cl : ℝ := K_d * (1 + (1 + 1 / μ) * ‖P‖)
    have hCcl_pos : 0 < C_cl := by positivity
    refine datko_pazy_hurwitz (A - S.comp P) hCcl_pos fun x₀ T hT ↦ ?_
    let x_star : ℝ → H := fun t ↦ NormedSpace.exp (t • (A - S.comp P)) x₀
    let u_star : ℝ → U := fun t ↦ -R_inv (B.adjoint (P (x_star t)))
    obtain ⟨hx_cont, hu_cont, hx_inf, hcl_id⟩ :=
      are_closedLoop_identity A B Q R R_inv hR_sa hR_inv hP_psd hP_are x₀
    have hu_m : AEStronglyMeasurable u_star (volume.restrict (Icc 0 T)) :=
      hu_cont.continuousOn.aestronglyMeasurable measurableSet_Icc
    have hu_q : IntegrableOn (fun s ↦ ‖u_star s‖ ^ 2) (Icc 0 T) :=
      (hu_cont.norm.pow 2).continuousOn.integrableOn_Icc
    have hx_eq_T : EqOn x_star (lqrInfiniteState A B x₀ u_star) (Icc 0 T) :=
      fun t ht ↦ hx_inf t ht.1
    have hJ_le : ∫ s in (0 : ℝ)..T, (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) ≤
        ⟪x₀, P x₀⟫_ℝ := by
      have hid := hcl_id T hT
      have hnn := hP_psd.2 (x_star T)
      linarith
    have hu_int_le : ∫ s in (0 : ℝ)..T, ‖u_star s‖ ^ 2 ≤ (1 / μ) * ⟪x₀, P x₀⟫_ℝ := by
      have hpoint_u : ∀ s ∈ Icc 0 T, ‖u_star s‖ ^ 2 ≤
          (1 / μ) * (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) := fun s _ ↦ by
        have hRc_s := hRc (u_star s)
        have hQ_s := hQ.2 (x_star s)
        have hmul : ‖u_star s‖ ^ 2 ≤ (1 / μ) * ⟪u_star s, R (u_star s)⟫_ℝ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ]; linarith
        have hle2 : (1 / μ) * ⟪u_star s, R (u_star s)⟫_ℝ ≤
            (1 / μ) * (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hQ_s) (by positivity)
        exact hmul.trans hle2
      have hii_cost : IntervalIntegrable
          (fun s ↦ ⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) volume 0 T :=
        ((hx_cont.inner (Q.continuous.comp hx_cont)).add
          (hu_cont.inner (R.continuous.comp hu_cont))).intervalIntegrable 0 T
      have hmono_u := intervalIntegral.integral_mono_on hT
        ((hu_cont.norm.pow 2).intervalIntegrable 0 T) (hii_cost.const_mul _) hpoint_u
      rw [intervalIntegral.integral_const_mul] at hmono_u
      exact hmono_u.trans (mul_le_mul_of_nonneg_left hJ_le (by positivity))
    have hQ_int_le : ∫ s in (0 : ℝ)..T, ⟪x_star s, Q (x_star s)⟫_ℝ ≤ ⟪x₀, P x₀⟫_ℝ := by
      have hii_Q : IntervalIntegrable (fun s ↦ ⟪x_star s, Q (x_star s)⟫_ℝ) volume 0 T :=
        (hx_cont.inner (Q.continuous.comp hx_cont)).intervalIntegrable 0 T
      have hii_cost : IntervalIntegrable
          (fun s ↦ ⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) volume 0 T :=
        ((hx_cont.inner (Q.continuous.comp hx_cont)).add
          (hu_cont.inner (R.continuous.comp hu_cont))).intervalIntegrable 0 T
      have hmono_Q := intervalIntegral.integral_mono_on hT hii_Q hii_cost fun s _ ↦
        le_add_of_nonneg_right ((mul_nonneg hμ.le (sq_nonneg _)).trans (hRc (u_star s)))
      exact hmono_Q.trans hJ_le
    have hdet_x := hdet_bd x₀ T hT u_star hu_m hu_q
    have hint_x_eq : ∫ t in (0 : ℝ)..T, ‖lqrInfiniteState A B x₀ u_star t‖ ^ 2 =
        ∫ t in (0 : ℝ)..T, ‖x_star t‖ ^ 2 := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun t ht ↦ ?_)
      rw [uIoc_of_le hT] at ht; rw [hx_eq_T ⟨ht.1.le, ht.2⟩]
    have hint_Qu_eq : ∫ s in (0 : ℝ)..T, (⟪lqrInfiniteState A B x₀ u_star s,
          Q (lqrInfiniteState A B x₀ u_star s)⟫_ℝ + ‖u_star s‖ ^ 2) =
        (∫ s in (0 : ℝ)..T, ⟪x_star s, Q (x_star s)⟫_ℝ) + ∫ s in (0 : ℝ)..T, ‖u_star s‖ ^ 2 := by
      have heq1 : (∫ s in (0 : ℝ)..T, (⟪lqrInfiniteState A B x₀ u_star s,
            Q (lqrInfiniteState A B x₀ u_star s)⟫_ℝ + ‖u_star s‖ ^ 2)) =
          ∫ s in (0 : ℝ)..T, (⟪x_star s, Q (x_star s)⟫_ℝ + ‖u_star s‖ ^ 2) := by
        refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
        rw [uIoc_of_le hT] at hs; rw [hx_eq_T ⟨hs.1.le, hs.2⟩]
      have hii1 : IntervalIntegrable (fun s ↦ ⟪x_star s, Q (x_star s)⟫_ℝ) volume 0 T :=
        (hx_cont.inner (Q.continuous.comp hx_cont)).intervalIntegrable 0 T
      have hii2 : IntervalIntegrable (fun s ↦ ‖u_star s‖ ^ 2) volume 0 T :=
        (hu_cont.norm.pow 2).intervalIntegrable 0 T
      rw [heq1, intervalIntegral.integral_add hii1 hii2]
    change ∫ t in (0 : ℝ)..T, ‖lqrInfiniteState A B x₀ u_star t‖ ^ 2 ≤
      K_d * (‖x₀‖ ^ 2 + ∫ s in (0 : ℝ)..T,
        ⟪lqrInfiniteState A B x₀ u_star s, Q (lqrInfiniteState A B x₀ u_star s)⟫_ℝ +
          ‖u_star s‖ ^ 2) at hdet_x
    rw [hint_x_eq, hint_Qu_eq] at hdet_x
    have hP_x0 : ⟪x₀, P x₀⟫_ℝ ≤ ‖P‖ * ‖x₀‖ ^ 2 := by
      calc ⟪x₀, P x₀⟫_ℝ
          ≤ ‖x₀‖ * ‖P x₀‖ := real_inner_le_norm _ _
        _ ≤ ‖x₀‖ * (‖P‖ * ‖x₀‖) := mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)
        _ = ‖P‖ * ‖x₀‖ ^ 2 := by ring
    have hsum_le : (∫ s in (0 : ℝ)..T, ⟪x_star s, Q (x_star s)⟫_ℝ) +
          ∫ s in (0 : ℝ)..T, ‖u_star s‖ ^ 2 ≤ ⟪x₀, P x₀⟫_ℝ + (1 / μ) * ⟪x₀, P x₀⟫_ℝ :=
      add_le_add hQ_int_le hu_int_le
    have hmul_le : ⟪x₀, P x₀⟫_ℝ + (1 / μ) * ⟪x₀, P x₀⟫_ℝ ≤ (1 + 1 / μ) * (‖P‖ * ‖x₀‖ ^ 2) := by
      nlinarith [hP_x0, div_nonneg zero_le_one hμ.le]
    calc ∫ t in (0 : ℝ)..T, ‖x_star t‖ ^ 2
        ≤ K_d * (‖x₀‖ ^ 2 + (⟪x₀, P x₀⟫_ℝ + (1 / μ) * ⟪x₀, P x₀⟫_ℝ)) :=
          hdet_x.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hsum_le) hKd_pos.le)
      _ ≤ K_d * (‖x₀‖ ^ 2 + (1 + 1 / μ) * (‖P‖ * ‖x₀‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hmul_le) hKd_pos.le
      _ = C_cl * ‖x₀‖ ^ 2 := by dsimp [C_cl]; ring
  exact ⟨P, hP_psd, hP_are, hHur, fun P' hP'_psd hP'_are ↦
    are_unique_of_hurwitz_limit A B Q R R_inv hQ hR_sa hR_coer hR_inv hP_psd hP_are hHur
      hP_lim hP'_psd hP'_are⟩

/-- **13.25 Infinite-Horizon LQR Optimal Feedback Synthesis on Hilbert Spaces.**
On arbitrary complete real Hilbert spaces `H, U, Y`, given `(A, B)` stabilizable, `(A, C)`
detectable with `Q = C† C`, coercive self-adjoint `R`, and any PSD solution `P` of the
Algebraic Riccati Equation `A† P + P A + Q - P B R⁻¹ B† P = 0`:
1. The closed-loop trajectory `x*(t) = exp (t • (A - B R⁻¹ B† P)) x₀` and feedback
   `u*(t) = -R⁻¹ B† P x*(t)` are continuous, `L²([0, ∞))`, and `x*(t) → 0` as `t → ∞`;
2. `lqrInfiniteCost Q R x* u* = ⟪x₀, P x₀⟫_ℝ`;
3. For every locally `L²` control `u` whose driven state `x = lqrInfiniteState A B x₀ u` has
   finite infinite-horizon cost (`IntegrableOn (fun s ↦ ⟪x s, Q (x s)⟫ + ⟪u s, R (u s)⟫) (Ici 0)`),
   `⟪x₀, P x₀⟫_ℝ ≤ lqrInfiniteCost Q R x u`, with equality if and only if
   `u =ᵐ[volume.restrict (Ici 0)] u*`. -/
@[main_result, folklore]
theorem lqr_infiniteHorizon_optimal_control
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (C : H →L[ℝ] Y)
    (R R_inv : U →L[ℝ] U)
    (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1)
    (hStab : IsStabilizable A B) (hDet : IsDetectable A C)
    {P : H →L[ℝ] H} (hP_psd : IsPSD P)
    (hARE : IsAlgebraicRiccati A (B.comp (R_inv.comp B.adjoint)) (C.adjoint.comp C) P)
    (x₀ : H) :
    let Q := C.adjoint.comp C
    let S := B.comp (R_inv.comp B.adjoint)
    let x_star : ℝ → H := fun t ↦ NormedSpace.exp (t • (A - S.comp P)) x₀
    let u_star : ℝ → U := fun t ↦ -R_inv (B.adjoint (P (x_star t)))
    Continuous x_star ∧
    Continuous u_star ∧
    IntegrableOn (fun s ↦ ‖x_star s‖ ^ 2) (Ici 0) ∧
    IntegrableOn (fun s ↦ ‖u_star s‖ ^ 2) (Ici 0) ∧
    Tendsto x_star atTop (𝓝 0) ∧
    (∀ t ≥ 0, x_star t = lqrInfiniteState A B x₀ u_star t) ∧
    lqrInfiniteCost Q R x_star u_star = ⟪x₀, P x₀⟫_ℝ ∧
    (∀ (u : ℝ → U),
      (∀ T ≥ 0, AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧
        IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Icc 0 T)) →
      let x := lqrInfiniteState A B x₀ u
      IntegrableOn (fun s ↦ ⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ) (Ici 0) →
      ⟪x₀, P x₀⟫_ℝ ≤ lqrInfiniteCost Q R x u ∧
        (lqrInfiniteCost Q R x u = ⟪x₀, P x₀⟫_ℝ ↔
          u =ᵐ[volume.restrict (Ici 0)] u_star)) := by
  intro Q S x_star u_star
  obtain ⟨P_ex, hPex_psd, hPex_are, hHur_ex, hPex_uniq⟩ :=
    existsUnique_algebraicRiccati_stabilizing A B C R R_inv hR_sa hR_coer hR_inv hStab hDet
  have hP_eq : P = P_ex := hPex_uniq P hP_psd hARE
  have hHur : IsHurwitz (A - S.comp P) := by rw [hP_eq]; exact hHur_ex
  have hQ : IsPSD Q := by
    refine ⟨?_, fun x ↦ ?_⟩
    · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y
      dsimp only [Q]
      change ⟪C.adjoint (C x), y⟫_ℝ = ⟪x, C.adjoint (C y)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    · dsimp only [Q]
      change 0 ≤ ⟪x, C.adjoint (C x)⟫_ℝ
      rw [ContinuousLinearMap.adjoint_inner_right]
      exact real_inner_self_nonneg
  obtain ⟨hx_cont, hu_cont, hx_inf, hcl_id⟩ :=
    are_closedLoop_identity A B Q R R_inv hR_sa hR_inv hP_psd hARE x₀
  obtain ⟨M_h, α_h, hMh, hαh, hhur_bd⟩ := hHur
  have hx_tend : Tendsto x_star atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (g := fun T ↦ M_h * Real.exp (-α_h * T) * ‖x₀‖)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      exact (NormedSpace.exp (T • (A - S.comp P))).le_opNorm x₀ |>.trans
        (mul_le_mul_of_nonneg_right (hhur_bd T hT) (norm_nonneg _))
    · have hexp_neg : Tendsto (fun T : ℝ ↦ Real.exp (-α_h * T)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hαh))
      simpa using (hexp_neg.const_mul M_h).mul_const ‖x₀‖
  have hx_L2 : IntegrableOn (fun s ↦ ‖x_star s‖ ^ 2) (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hbd : ∀ s ∈ Ioi (0 : ℝ),
        ‖‖x_star s‖ ^ 2‖ ≤ M_h ^ 2 * ‖x₀‖ ^ 2 * Real.exp (-2 * α_h * s) := by
      intro s hs
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖x_star s‖ ≤ M_h * Real.exp (-α_h * s) * ‖x₀‖ :=
        (NormedSpace.exp (s • (A - S.comp P))).le_opNorm x₀ |>.trans
          (mul_le_mul_of_nonneg_right (hhur_bd s hs.le) (norm_nonneg _))
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      calc ‖x_star s‖ ^ 2
          ≤ (M_h * Real.exp (-α_h * s) * ‖x₀‖) ^ 2 := h2
        _ = M_h ^ 2 * ‖x₀‖ ^ 2 * Real.exp (-2 * α_h * s) := by
            rw [mul_pow, mul_pow, ← Real.exp_nat_mul]; ring_nf
    have hexp_int : IntegrableOn
        (fun s : ℝ ↦ M_h ^ 2 * ‖x₀‖ ^ 2 * Real.exp (-2 * α_h * s)) (Ioi 0) := by
      have h := integrableOn_exp_mul_Ioi (by linarith : -2 * α_h < 0) 0
      exact h.const_mul _
    exact (hexp_int.mono' (hx_cont.norm.pow 2).aestronglyMeasurable
      ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall hbd)))
  have hu_L2 : IntegrableOn (fun s ↦ ‖u_star s‖ ^ 2) (Ici 0) := by
    let K_u : ℝ := ‖R_inv‖ ^ 2 * ‖B.adjoint‖ ^ 2 * ‖P‖ ^ 2
    refine (hx_L2.const_mul K_u).mono' (hu_cont.norm.pow 2).aestronglyMeasurable ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : ‖u_star s‖ ≤ ‖R_inv‖ * ‖B.adjoint‖ * ‖P‖ * ‖x_star s‖ := by
      dsimp [u_star]
      rw [norm_neg]
      calc ‖R_inv (B.adjoint (P (x_star s)))‖
          ≤ ‖R_inv‖ * ‖B.adjoint (P (x_star s))‖ := R_inv.le_opNorm _
        _ ≤ ‖R_inv‖ * (‖B.adjoint‖ * ‖P (x_star s)‖) :=
            mul_le_mul_of_nonneg_left (B.adjoint.le_opNorm _) (norm_nonneg _)
        _ ≤ ‖R_inv‖ * (‖B.adjoint‖ * (‖P‖ * ‖x_star s‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _))
              (norm_nonneg _)
        _ = ‖R_inv‖ * ‖B.adjoint‖ * ‖P‖ * ‖x_star s‖ := by ring
    have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    calc ‖u_star s‖ ^ 2
        ≤ (‖R_inv‖ * ‖B.adjoint‖ * ‖P‖ * ‖x_star s‖) ^ 2 := h2
      _ = K_u * ‖x_star s‖ ^ 2 := by dsimp [K_u]; ring
  have hstar_cost_int :
      IntegrableOn (fun s ↦ ⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ)
        (Ici 0) := by
    have hmeas : AEStronglyMeasurable
        (fun s ↦ ⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ)
        (volume.restrict (Ici 0)) :=
      ((hx_cont.inner (Q.continuous.comp hx_cont)).add
        (hu_cont.inner (R.continuous.comp hu_cont))).aestronglyMeasurable
    refine ((hx_L2.const_mul ‖Q‖).add (hu_L2.const_mul ‖R‖)).mono' hmeas ?_
    filter_upwards with s
    have hnn : 0 ≤ ⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ := by
      obtain ⟨μ, hμ, hRc⟩ := id hR_coer
      exact add_nonneg (hQ.2 _) ((mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _))
    rw [Real.norm_of_nonneg hnn]
    have hQ_bd : ⟪x_star s, Q (x_star s)⟫_ℝ ≤ ‖Q‖ * ‖x_star s‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (Q.le_opNorm _) (norm_nonneg _) |>.trans_eq (by ring))
    have hR_bd : ⟪u_star s, R (u_star s)⟫_ℝ ≤ ‖R‖ * ‖u_star s‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _) |>.trans_eq (by ring))
    exact add_le_add hQ_bd hR_bd
  have hstar_cost : lqrInfiniteCost Q R x_star u_star = ⟪x₀, P x₀⟫_ℝ := by
    dsimp [lqrInfiniteCost]
    rw [Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    have hlim_int := intervalIntegral_tendsto_integral_Ioi (0 : ℝ)
      (hstar_cost_int.mono_set Ioi_subset_Ici_self) (tendsto_id : Tendsto id atTop atTop)
    have hlim_id : Tendsto (fun T : ℝ ↦ ∫ s in (0 : ℝ)..T,
        (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ)) atTop (𝓝 ⟪x₀, P x₀⟫_ℝ) := by
      have hquad0 : Tendsto (fun T ↦ ⟪x₀, P x₀⟫_ℝ - ⟪x_star T, P (x_star T)⟫_ℝ)
          atTop (𝓝 ⟪x₀, P x₀⟫_ℝ) := by
        have h1 : Tendsto (fun T ↦ ⟪x_star T, P (x_star T)⟫_ℝ) atTop (𝓝 0) := by
          simpa [inner_zero_left] using
            Tendsto.inner (𝕜 := ℝ) hx_tend ((P.continuous.tendsto 0).comp hx_tend)
        simpa using tendsto_const_nhds.sub h1
      refine hquad0.congr' ?_
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
      linarith [hcl_id T hT]
    exact tendsto_nhds_unique hlim_int hlim_id
  refine ⟨hx_cont, hu_cont, hx_L2, hu_L2, hx_tend, hx_inf, hstar_cost, ?_⟩
  intro u hu_loc x hx_cost_int
  obtain ⟨K_d, hKd_pos, hdet_bd⟩ := detectable_l2_state_bound A B C hDet
  obtain ⟨μ, hμ, hRc⟩ := hR_coer
  have hu_meas_Ici : AEStronglyMeasurable u (volume.restrict (Ici 0)) := by
    have hIci_eq : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, hn⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    rw [hIci_eq, aestronglyMeasurable_iUnion_iff]
    exact fun n ↦ (hu_loc n n.cast_nonneg).1
  have hu_L2 : IntegrableOn (fun s ↦ ‖u s‖ ^ 2) (Ici 0) := by
    refine (hx_cost_int.const_mul (1 / μ)).mono' (hu_meas_Ici.norm.pow 2) ?_
    filter_upwards with s
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hQ_nn : 0 ≤ ⟪x s, Q (x s)⟫_ℝ := hQ.2 _
    have hR_le : ‖u s‖ ^ 2 ≤ (1 / μ) * ⟪u s, R (u s)⟫_ℝ := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ]; linarith [hRc (u s)]
    exact hR_le.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hQ_nn)
      (by linarith [div_nonneg zero_le_one hμ.le]))
  have hx_L2 : IntegrableOn (fun s ↦ ‖x s‖ ^ 2) (Ici 0) := by
    rw [IntegrableOn, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]
    let J_u := lqrInfiniteCost Q R x u
    let I_bd : ℝ := K_d * (‖x₀‖ ^ 2 + (1 + 1 / μ) * J_u)
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded I_bd 0
      (fun n : ℕ ↦ ?_) tendsto_natCast_atTop_atTop ?_
    · obtain ⟨hu_m, hu_q⟩ := hu_loc n n.cast_nonneg
      obtain ⟨hx_c, _⟩ := lqrInfiniteState_eq_add_intervalIntegral A B n.cast_nonneg x₀ hu_m hu_q
      exact (hx_c.norm.pow 2).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [eventually_ge_atTop (0 : ℕ)] with n _
      have hn : (0 : ℝ) ≤ (n : ℝ) := n.cast_nonneg
      obtain ⟨hu_m, hu_q⟩ := hu_loc n hn
      have hdet_n := hdet_bd x₀ n hn u hu_m hu_q
      have h_int_eq :
          (∫ t in (0 : ℝ)..(n : ℝ), ‖‖x t‖ ^ 2‖) = ∫ t in (0 : ℝ)..(n : ℝ), ‖x t‖ ^ 2 :=
        intervalIntegral.integral_congr_ae
          (Eventually.of_forall fun t _ ↦ Real.norm_of_nonneg (sq_nonneg _))
      have h_Qu_le :
          ∫ s in (0 : ℝ)..(n : ℝ), (⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) ≤ (1 + 1 / μ) * J_u := by
        obtain ⟨hx_c, _⟩ := lqrInfiniteState_eq_add_intervalIntegral A B hn x₀ hu_m hu_q
        have hii_lhs : IntervalIntegrable (fun s ↦ ⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) volume 0 n :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hn).mpr
            (((continuous_inner.comp_continuousOn
              (hx_c.prodMk (Q.continuous.comp_continuousOn hx_c))).integrableOn_Icc).add hu_q)
        have hii_rhs : IntervalIntegrable
            (fun s ↦ (1 + 1 / μ) * (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)) volume 0 n :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le hn).mpr
            ((hx_cost_int.mono_set Icc_subset_Ici_self).const_mul _)
        have hmono_int := intervalIntegral.integral_mono_on hn hii_lhs hii_rhs fun s _ ↦ by
          have hQ_nn : 0 ≤ ⟪x s, Q (x s)⟫_ℝ := hQ.2 _
          have hR_le : ‖u s‖ ^ 2 ≤ (1 / μ) * ⟪u s, R (u s)⟫_ℝ := by
            rw [one_div, inv_mul_eq_div, le_div_iff₀ hμ]; linarith [hRc (u s)]
          have h1 : ⟪x s, Q (x s)⟫_ℝ ≤ (1 + 1 / μ) * ⟪x s, Q (x s)⟫_ℝ :=
            le_mul_of_one_le_left hQ_nn (by linarith [div_nonneg zero_le_one hμ.le])
          have hRu_nn : 0 ≤ ⟪u s, R (u s)⟫_ℝ :=
            (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc (u s))
          have h2 : (1 / μ) * ⟪u s, R (u s)⟫_ℝ ≤ (1 + 1 / μ) * ⟪u s, R (u s)⟫_ℝ :=
            mul_le_mul_of_nonneg_right (by linarith) hRu_nn
          have hexp : (1 + 1 / μ) * (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ) =
              (1 + 1 / μ) * ⟪x s, Q (x s)⟫_ℝ + (1 + 1 / μ) * ⟪u s, R (u s)⟫_ℝ := by ring
          linarith
        rw [intervalIntegral.integral_const_mul] at hmono_int
        have hsub_J :
            (∫ s in (0 : ℝ)..(n : ℝ), (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)) ≤ J_u := by
          rw [intervalIntegral.integral_of_le hn]
          exact setIntegral_mono_set hx_cost_int
            (Eventually.of_forall fun s ↦
              add_nonneg (hQ.2 _) ((mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)))
            (Eventually.of_forall fun _ h ↦ Icc_subset_Ici_self (Ioc_subset_Icc_self h))
        exact hmono_int.trans (mul_le_mul_of_nonneg_left hsub_J (by positivity))
      rw [h_int_eq]
      change ∫ t in (0 : ℝ)..(n : ℝ), ‖x t‖ ^ 2 ≤
        K_d * (‖x₀‖ ^ 2 + ∫ s in (0 : ℝ)..(n : ℝ), ⟪x s, Q (x s)⟫_ℝ + ‖u s‖ ^ 2) at hdet_n
      exact hdet_n.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl h_Qu_le) hKd_pos.le)
  have hx_tend_u : Tendsto x atTop (𝓝 0) :=
    barbalat_tendsto_zero_of_l2_state A B x₀ hu_loc hu_L2 hx_L2
  have hge : ⟪x₀, P x₀⟫_ℝ ≤ lqrInfiniteCost Q R x u := by
    have hlim_rhs : Tendsto (fun T : ℝ ↦ ⟪x T, P (x T)⟫_ℝ + lqrInfiniteCost Q R x u)
        atTop (𝓝 (lqrInfiniteCost Q R x u)) := by
      have h1 : Tendsto (fun T ↦ ⟪x T, P (x T)⟫_ℝ) atTop (𝓝 0) := by
        simpa [inner_zero_left] using
          Tendsto.inner (𝕜 := ℝ) hx_tend_u ((P.continuous.tendsto 0).comp hx_tend_u)
      simpa using h1.add tendsto_const_nhds
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with T hT
    obtain ⟨hu_m, hu_q⟩ := hu_loc T hT
    have hcos := are_completion_of_squares A B Q R R_inv hR_sa hR_inv hP_psd hARE hT x₀ hu_m hu_q
    have hv_nn : 0 ≤ ∫ s in (0 : ℝ)..T,
        ⟪u s + R_inv (B.adjoint (P (x s))), R (u s + R_inv (B.adjoint (P (x s))))⟫_ℝ :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)
    have hsub_J : (∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)) ≤
        lqrInfiniteCost Q R x u := by
      dsimp [lqrInfiniteCost]
      rw [intervalIntegral.integral_of_le hT]
      exact setIntegral_mono_set hx_cost_int
        (Eventually.of_forall fun s ↦
          add_nonneg (hQ.2 _) ((mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)))
        (Eventually.of_forall fun _ h ↦ Icc_subset_Ici_self (Ioc_subset_Icc_self h))
    dsimp only at hcos
    linarith
  refine ⟨hge, ?_⟩
  constructor
  · intro heq
    let v : ℝ → U := fun s ↦ u s + R_inv (B.adjoint (P (x s)))
    have h_zero_on : ∀ T₀ ≥ 0, (∫ s in (0 : ℝ)..T₀, ⟪v s, R (v s)⟫_ℝ) = 0 := by
      intro T₀ hT₀
      have h_bd : ∀ T ≥ T₀, ∫ s in (0 : ℝ)..T₀, ⟪v s, R (v s)⟫_ℝ ≤ ⟪x T, P (x T)⟫_ℝ := by
        intro T hT0T
        have hT : 0 ≤ T := hT₀.trans hT0T
        obtain ⟨hu_m, hu_q⟩ := hu_loc T hT
        have hcos := are_completion_of_squares A B Q R R_inv hR_sa hR_inv hP_psd hARE hT x₀
          hu_m hu_q
        obtain ⟨hx_c, _⟩ := lqrInfiniteState_eq_add_intervalIntegral A B hT x₀ hu_m hu_q
        have hv_c_cont : ContinuousOn (fun s ↦ R_inv (B.adjoint (P (x s)))) (Icc 0 T) :=
          R_inv.continuous.comp_continuousOn (B.adjoint.continuous.comp_continuousOn
            (P.continuous.comp_continuousOn hx_c))
        have hv_m : AEStronglyMeasurable v (volume.restrict (Icc 0 T)) :=
          hu_m.add (hv_c_cont.aestronglyMeasurable measurableSet_Icc)
        have hv_q : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Icc 0 T) := by
          have hw_q : IntegrableOn (fun s ↦ ‖R_inv (B.adjoint (P (x s)))‖ ^ 2) (Icc 0 T) :=
            (hv_c_cont.norm.pow 2).integrableOn_Icc
          refine ((hu_q.add hw_q).const_mul 2).mono' (hv_m.norm.pow 2) ?_
          filter_upwards with s
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have htri : ‖v s‖ ≤ ‖u s‖ + ‖R_inv (B.adjoint (P (x s)))‖ := norm_add_le _ _
          have hpow := pow_le_pow_left₀ (norm_nonneg _) htri 2
          change ‖v s‖ ^ 2 ≤ 2 * (‖u s‖ ^ 2 + ‖R_inv (B.adjoint (P (x s)))‖ ^ 2)
          linarith [sub_sq ‖u s‖ ‖R_inv (B.adjoint (P (x s)))‖,
            add_sq ‖u s‖ ‖R_inv (B.adjoint (P (x s)))‖,
            sq_nonneg (‖u s‖ - ‖R_inv (B.adjoint (P (x s)))‖)]
        have hvR_ii : IntervalIntegrable (fun s ↦ ⟪v s, R (v s)⟫_ℝ) volume 0 T := by
          refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
            ((hv_q.const_mul ‖R‖).mono' (continuous_inner.comp_aestronglyMeasurable₂ hv_m
              (R.continuous.comp_aestronglyMeasurable hv_m)) ?_)
          filter_upwards with s
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
        have hT0_mem : T₀ ∈ uIcc 0 T := uIcc_of_le hT ▸ ⟨hT₀, hT0T⟩
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          (hvR_ii.mono_set (uIcc_subset_uIcc left_mem_uIcc hT0_mem))
          (hvR_ii.mono_set (uIcc_subset_uIcc hT0_mem right_mem_uIcc))
        have hv_tail_nn : 0 ≤ ∫ s in T₀..T, ⟪v s, R (v s)⟫_ℝ :=
          intervalIntegral.integral_nonneg hT0T
            fun _ _ ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)
        have hsub_J : (∫ s in (0 : ℝ)..T, (⟪x s, Q (x s)⟫_ℝ + ⟪u s, R (u s)⟫_ℝ)) ≤
            lqrInfiniteCost Q R x u := by
          dsimp [lqrInfiniteCost]
          rw [intervalIntegral.integral_of_le hT]
          exact setIntegral_mono_set hx_cost_int
            (Eventually.of_forall fun s ↦
              add_nonneg (hQ.2 _) ((mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)))
            (Eventually.of_forall fun _ h ↦ Icc_subset_Ici_self (Ioc_subset_Icc_self h))
        dsimp only at hcos
        dsimp only [v] at ⊢
        linarith
      have hquad0 : Tendsto (fun T ↦ ⟪x T, P (x T)⟫_ℝ) atTop (𝓝 0) := by
        simpa [inner_zero_left] using
          Tendsto.inner (𝕜 := ℝ) hx_tend_u ((P.continuous.tendsto 0).comp hx_tend_u)
      have hle0 := ge_of_tendsto hquad0 (eventually_ge_atTop T₀ |>.mono h_bd)
      have hge0 : 0 ≤ ∫ s in (0 : ℝ)..T₀, ⟪v s, R (v s)⟫_ℝ :=
        intervalIntegral.integral_nonneg hT₀
          fun _ _ ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)
      linarith
    have hae_T : ∀ T ≥ 0, u =ᵐ[volume.restrict (Icc 0 T)] u_star := by
      intro T hT
      obtain ⟨hu_m, hu_q⟩ := hu_loc T hT
      obtain ⟨hx_c, hx_eq⟩ := lqrInfiniteState_eq_add_intervalIntegral A B hT x₀ hu_m hu_q
      have hv_c_cont : ContinuousOn (fun s ↦ R_inv (B.adjoint (P (x s)))) (Icc 0 T) :=
        R_inv.continuous.comp_continuousOn (B.adjoint.continuous.comp_continuousOn
          (P.continuous.comp_continuousOn hx_c))
      have hv_m : AEStronglyMeasurable v (volume.restrict (Icc 0 T)) :=
        hu_m.add (hv_c_cont.aestronglyMeasurable measurableSet_Icc)
      have hv_q : IntegrableOn (fun s ↦ ‖v s‖ ^ 2) (Icc 0 T) := by
        have hw_q : IntegrableOn (fun s ↦ ‖R_inv (B.adjoint (P (x s)))‖ ^ 2) (Icc 0 T) :=
          (hv_c_cont.norm.pow 2).integrableOn_Icc
        refine ((hu_q.add hw_q).const_mul 2).mono' (hv_m.norm.pow 2) ?_
        filter_upwards with s
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hpow := pow_le_pow_left₀ (norm_nonneg _)
          (norm_add_le (u s) (R_inv (B.adjoint (P (x s))))) 2
        change ‖v s‖ ^ 2 ≤ 2 * (‖u s‖ ^ 2 + ‖R_inv (B.adjoint (P (x s)))‖ ^ 2)
        linarith [sub_sq ‖u s‖ ‖R_inv (B.adjoint (P (x s)))‖,
          add_sq ‖u s‖ ‖R_inv (B.adjoint (P (x s)))‖,
          sq_nonneg (‖u s‖ - ‖R_inv (B.adjoint (P (x s)))‖)]
      have hvR_ii : IntervalIntegrable (fun s ↦ ⟪v s, R (v s)⟫_ℝ) volume 0 T := by
        refine (intervalIntegrable_iff_integrableOn_Icc_of_le hT).mpr
          ((hv_q.const_mul ‖R‖).mono' (continuous_inner.comp_aestronglyMeasurable₂ hv_m
            (R.continuous.comp_aestronglyMeasurable hv_m)) ?_)
        filter_upwards with s
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (R.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
      have hv_zero_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T), u s = -R_inv (B.adjoint (P (x s))) := by
        rcases eq_or_lt_of_le hT with hT0 | hT_pos
        · have hzero : volume.restrict (Icc 0 T) = 0 :=
            Measure.restrict_eq_zero.mpr (by rw [← hT0, Icc_self, Real.volume_singleton])
          simp [hzero]
        have hU_eq : Ioc 0 T ∪ Ioc T 0 = Ioc 0 T := by
          rw [Ioc_eq_empty hT_pos.not_gt, union_empty]
        have hnn_ioc : ∀ᵐ s ∂volume.restrict (Ioc 0 T ∪ Ioc T 0), 0 ≤ ⟪v s, R (v s)⟫_ℝ := by
          rw [hU_eq]
          exact Eventually.of_forall fun _ ↦ (mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _)
        have hzero_ioc := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae hnn_ioc hvR_ii).mp
          (h_zero_on T hT)
        rw [hU_eq, Measure.restrict_congr_set Ioc_ae_eq_Icc] at hzero_ioc
        filter_upwards [hzero_ioc] with s hs_zero
        have hnorm0 : ‖v s‖ = 0 := by
          by_contra hne
          have hpos : 0 < μ * ‖v s‖ ^ 2 :=
            mul_pos hμ (pow_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)) 2)
          have hle := hRc (v s)
          rw [Pi.zero_apply] at hs_zero
          linarith
        exact eq_neg_of_add_eq_zero_left (norm_eq_zero.mp hnorm0)
      have hx_eq_xstar : EqOn x x_star (Icc 0 T) := by
        have hx_st : EqOn x (lqrState A B hT x₀ hu_m hu_q) (Icc 0 T) :=
          lqrInfiniteState_eqOn_lqrState A B hT x₀ hu_m hu_q
        have hx_cl : ∀ t ∈ Icc 0 T,
            x t = x₀ + ∫ s in (0 : ℝ)..t, (A - S.comp P) (x s) := fun t ht ↦ by
          dsimp only [x]
          rw [hx_eq t ht]
          congr 1
          refine intervalIntegral.integral_congr_ae ?_
          rw [uIoc_of_le ht.1]
          have h_ae_full : ∀ᵐ s ∂volume, s ∈ Icc 0 T → u s = -R_inv (B.adjoint (P (x s))) :=
            (ae_restrict_iff' measurableSet_Icc).mp hv_zero_ae
          filter_upwards [h_ae_full] with s hs hs_ioc
          dsimp only [x] at hs
          rw [hs ⟨hs_ioc.1.le, hs_ioc.2.trans ht.2⟩]
          dsimp [S]
          simp [sub_eq_add_neg]
        have hxstar_cl : ∀ t ∈ Icc 0 T,
            x_star t = x₀ + ∫ s in (0 : ℝ)..t, (A - S.comp P) (x_star s) := fun t _ ↦ by
          have hderiv : ∀ s : ℝ, HasDerivAt x_star ((A - S.comp P) (x_star s)) s := fun s ↦
            hasDerivAt_exp_smul_apply (A - S.comp P) x₀ s
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s)
            (((A - S.comp P).continuous.comp hx_cont).intervalIntegrable 0 t)
          have hx0 : x_star 0 = x₀ := by simp [x_star, NormedSpace.exp_zero]
          rw [hftc, hx0]; abel
        have hcar_cl := lqrState_caratheodory (A - S.comp P) (0 : U →L[ℝ] H) hT
          (aestronglyMeasurable_const : AEStronglyMeasurable (fun _ : ℝ ↦ (0 : U)) _) (by simp)
        have h1 := hcar_cl.eqOn_forwardSol_of_eq_add_intervalIntegral hx_c
          (fun t ht ↦ by simpa using hx_cl t ht)
        have h2 := hcar_cl.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont.continuousOn
          (fun t ht ↦ by simpa using hxstar_cl t ht)
        intro t ht; exact (h1 ht).trans (h2 ht).symm
      filter_upwards [hv_zero_ae, ae_restrict_mem measurableSet_Icc] with s hs hs_mem
      dsimp only [u_star]
      rw [hs, hx_eq_xstar hs_mem]
    have hIci_eq : Ici (0 : ℝ) = ⋃ n : ℕ, Icc (0 : ℝ) (n : ℝ) := by
      ext t; simp only [mem_Ici, mem_iUnion, mem_Icc]
      exact ⟨fun ht ↦ let ⟨n, hn⟩ := exists_nat_ge t; ⟨n, ht, hn⟩, fun ⟨_, ht, _⟩ ↦ ht⟩
    have hnull_n : ∀ n : ℕ, volume (Icc (0 : ℝ) (n : ℝ) ∩ {s | u s ≠ u_star s}) = 0 := by
      intro n
      have h := ae_iff.mp (hae_T n n.cast_nonneg)
      rwa [Measure.restrict_apply' measurableSet_Icc, Set.inter_comm] at h
    have hnull : volume (Ici (0 : ℝ) ∩ {s | u s ≠ u_star s}) = 0 := by
      rw [hIci_eq, Set.iUnion_inter]
      exact measure_iUnion_null hnull_n
    rw [Filter.EventuallyEq, ae_iff, Measure.restrict_apply' measurableSet_Ici, Set.inter_comm]
    exact hnull
  · intro hu_ae
    have hx_eq_all : ∀ t ≥ 0, x t = x_star t := by
      intro t ht
      obtain ⟨hu_m, hu_q⟩ := hu_loc t ht
      have h_inf_eq : lqrInfiniteState A B x₀ u t = lqrInfiniteState A B x₀ u_star t := by
        dsimp [lqrInfiniteState]
        congr 1
        refine intervalIntegral.integral_congr_ae ?_
        rw [uIoc_of_le ht]
        have h_ae_full : ∀ᵐ s ∂volume, s ∈ Icc 0 t → u s = u_star s :=
          ((ae_restrict_iff' measurableSet_Ici).mp hu_ae).mono
            fun s hs ht_s ↦ hs (Icc_subset_Ici_self ht_s)
        filter_upwards [h_ae_full] with s hs hs_ioc
        rw [hs ⟨hs_ioc.1.le, hs_ioc.2⟩]
      exact h_inf_eq.trans (hx_inf t ht).symm
    have hcost_eq : lqrInfiniteCost Q R x u = lqrInfiniteCost Q R x_star u_star := by
      dsimp [lqrInfiniteCost]
      refine setIntegral_congr_ae measurableSet_Ici ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ici).mp hu_ae] with s hs_u hs_mem
      rw [hx_eq_all s hs_mem, hs_u hs_mem]
    rw [hcost_eq, hstar_cost]

/-- **13.25 Coercive-`Q` Algebraic Riccati Solution Corollary.**
When the state penalty `Q : H →L[ℝ] H` is self-adjoint and coercive (`IsCoerciveOp Q`) and
`(A, B)` is stabilizable, there exists a unique PSD solution `P` to the Algebraic Riccati Equation,
and `A - B R⁻¹ B† P` is Hurwitz (without needing an explicit output factorization `Q = C† C`). -/
theorem existsUnique_algebraicRiccati_of_coercive
    (A : H →L[ℝ] H) (B : U →L[ℝ] H) (Q : H →L[ℝ] H) (R R_inv : U →L[ℝ] U)
    (hQ_sa : IsSelfAdjoint Q) (hQ_coer : IsCoerciveOp Q)
    (hR_sa : IsSelfAdjoint R) (hR_coer : IsCoerciveOp R) (hR_inv : R.comp R_inv = 1)
    (hStab : IsStabilizable A B) :
    let S := B.comp (R_inv.comp B.adjoint)
    ∃ P : H →L[ℝ] H,
      IsPSD P ∧
      IsAlgebraicRiccati A S Q P ∧
      IsHurwitz (A - S.comp P) ∧
      (∀ P' : H →L[ℝ] H, IsPSD P' → IsAlgebraicRiccati A S Q P' → P' = P) := by
  intro S
  obtain ⟨q₀, hq₀, hQc⟩ := hQ_coer
  have hQ : IsPSD Q := ⟨hQ_sa, fun x ↦ (mul_nonneg hq₀.le (sq_nonneg _)).trans (hQc x)⟩
  obtain ⟨P, hP_psd, hP_are, hP_ge, hP_lim⟩ :=
    exists_algebraicRiccati_of_stabilizable A B Q R R_inv hQ hR_sa hR_coer hR_inv hStab
  obtain ⟨μ, hμ, hRc⟩ := id hR_coer
  have hHur : IsHurwitz (A - S.comp P) := by
    let C_cl : ℝ := (‖P‖ + 1) / q₀
    have hCcl_pos : 0 < C_cl := by positivity
    refine datko_pazy_hurwitz (A - S.comp P) hCcl_pos fun x₀ T hT ↦ ?_
    obtain ⟨hx_cont, hu_cont, _, hcl_id⟩ :=
      are_closedLoop_identity A B Q R R_inv hR_sa hR_inv hP_psd hP_are x₀
    let x_star : ℝ → H := fun t ↦ NormedSpace.exp (t • (A - S.comp P)) x₀
    let u_star : ℝ → U := fun t ↦ -R_inv (B.adjoint (P (x_star t)))
    have hJ_le : ∫ s in (0 : ℝ)..T, (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) ≤
        ⟪x₀, P x₀⟫_ℝ := by linarith [hcl_id T hT, hP_psd.2 (x_star T)]
    have hpoint : ∀ s ∈ Icc 0 T,
        ‖x_star s‖ ^ 2 ≤ (1 / q₀) * (⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) :=
      fun s _ ↦ by
        have h1 : ‖x_star s‖ ^ 2 ≤ (1 / q₀) * ⟪x_star s, Q (x_star s)⟫_ℝ := by
          rw [one_div, inv_mul_eq_div, le_div_iff₀ hq₀]; linarith [hQc (x_star s)]
        exact h1.trans (mul_le_mul_of_nonneg_left
          (le_add_of_nonneg_right ((mul_nonneg hμ.le (sq_nonneg _)).trans (hRc _))) (by positivity))
    have hii_cost : IntervalIntegrable
        (fun s ↦ ⟪x_star s, Q (x_star s)⟫_ℝ + ⟪u_star s, R (u_star s)⟫_ℝ) volume 0 T :=
      ((hx_cont.inner (Q.continuous.comp hx_cont)).add
        (hu_cont.inner (R.continuous.comp hu_cont))).intervalIntegrable 0 T
    have hmono := intervalIntegral.integral_mono_on hT
      ((hx_cont.norm.pow 2).intervalIntegrable 0 T) (hii_cost.const_mul _) hpoint
    rw [intervalIntegral.integral_const_mul] at hmono
    have hPx : ⟪x₀, P x₀⟫_ℝ ≤ ‖P‖ * ‖x₀‖ ^ 2 :=
      (real_inner_le_norm _ _).trans
        ((mul_le_mul_of_nonneg_left (P.le_opNorm _) (norm_nonneg _)).trans_eq (by ring))
    calc ∫ t in (0 : ℝ)..T, ‖x_star t‖ ^ 2
        ≤ (1 / q₀) * ⟪x₀, P x₀⟫_ℝ := hmono.trans (mul_le_mul_of_nonneg_left hJ_le (by positivity))
      _ ≤ (1 / q₀) * (‖P‖ * ‖x₀‖ ^ 2) := mul_le_mul_of_nonneg_left hPx (by positivity)
      _ ≤ C_cl * ‖x₀‖ ^ 2 := by
          have : (1 / q₀) * ‖P‖ ≤ C_cl := by
            dsimp [C_cl]; rw [one_div, inv_mul_eq_div, div_le_div_iff_of_pos_right hq₀]; linarith
          nlinarith [sq_nonneg ‖x₀‖]
  exact ⟨P, hP_psd, hP_are, hHur, fun P' hP'_psd hP'_are ↦
    are_unique_of_hurwitz_limit A B Q R R_inv hQ hR_sa hR_coer hR_inv hP_psd hP_are hHur
      hP_lim hP'_psd hP'_are⟩

end InfiniteHorizonSynthesis

end OptimizationDynamics.OptimalControl


