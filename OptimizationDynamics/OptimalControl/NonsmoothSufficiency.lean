/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
public import OptimizationDynamics.OptimalControl.MeasureAdjoint
public import OptimizationDynamics.OptimalControl.Pontryagin
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance

/-!
# Nonsmooth Clarke–Hamiltonian Sufficient Optimality Conditions (`13.17`)

This module extends the smooth fixed-endpoint sufficiency results of
`OptimizationDynamics.OptimalControl.Pontryagin` along four axes simultaneously:

1. **Clarke generalized subgradients** (`OptimizationDynamics.VariationalAnalysis.clarkeSubdiff`)
   for locally Lipschitz convex terminal costs `Φ`, terminal inequality constraints `g_j`, and
   nonsmooth Hamiltonians / maximized Hamiltonians (`[clarke1990]`, `[vinter2000]`).
2. **State-path and terminal constraints** with finite regular Borel (Radon) measure multipliers
   `μ` and right-continuous bounded-variation (`BV`) measure adjoints `IsMeasureAdjointCostate`.
3. **Free terminal time** (`clarke_free_terminal_time_sufficient`) with Clarke terminal-time
   transversality `H(T*, x*(T*), u*(T*), p(T*)) = h_T` (`[vinter2000]`).
4. **Arbitrary real Banach state spaces** (`banach_clarke_arrow_sufficient_optimality`), with
   costates valued in the continuous dual `StrongDual ℝ E`, requiring no inner-product or
   finite-dimensionality structure.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace
open OptimizationDynamics.VariationalAnalysis
open OptimizationDynamics.OptimalControl.MeasureAdjoint

namespace OptimizationDynamics.OptimalControl.NonsmoothSufficiency

section ClarkeConvexSubgradient

private lemma aesm_clm
    {α E F : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {L : α → E →L[ℝ] F} {q : α → E}
    (hL : AEStronglyMeasurable L μ) (hq : AEStronglyMeasurable q μ) :
    AEStronglyMeasurable (fun s ↦ L s (q s)) μ :=
  isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable (hL.prodMk hq)

private lemma aesm_inner
    {α H : Type*} [MeasurableSpace α] {μ : Measure α}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {u v : α → H}
    (hu : AEStronglyMeasurable u μ) (hv : AEStronglyMeasurable v μ) :
    AEStronglyMeasurable (fun s ↦ ⟪u s, v s⟫_ℝ) μ :=
  continuous_inner.comp_aestronglyMeasurable (hu.prodMk hv)

/-- Helper: exact `clarkeDirDeriv` upper bound for a convex locally Lipschitz function. -/
private theorem clarkeDirDeriv_le_sub_of_convexOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {f : E → ℝ} {x y : E}
    (hf_conv : ConvexOn ℝ X f) (hf_lip : IsLocallyLipschitzAt f x)
    (hx_int : x ∈ interior X) (hy : y ∈ X) :
    clarkeDirDeriv f x (y - x) ≤ (f y - f x : EReal) := by
  obtain ⟨K, hK_nn, U_lip, hU_lip, hlip⟩ := hf_lip
  have hX_nhds : X ∈ 𝓝 x := mem_interior_iff_mem_nhds.mp hx_int
  have hcont_x : ContinuousAt f x :=
    IsLocallyLipschitzWithAt.continuousAt ⟨hK_nn, U_lip, hU_lip, hlip⟩
  have hle_eps : ∀ ε > 0, clarkeDirDeriv f x (y - x) ≤ ((f y - f x + ε : ℝ) : EReal) := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_lip hX_nhds)
    have hrad : 0 < min (δ / 3) (ε / (2 * (K + 1))) :=
      lt_min (by linarith) (by positivity)
    have hz_ev : ∀ᶠ z in 𝓝 x,
        z ∈ Metric.ball x (min (δ / 3) (ε / (2 * (K + 1)))) ∧ |f z - f x| < ε / 2 :=
      Filter.Eventually.and (Metric.ball_mem_nhds x hrad)
        ((hcont_x.tendsto.eventually (Metric.ball_mem_nhds (f x) (half_pos hε))).mono
          fun z hz ↦ by simpa [Metric.mem_ball, Real.dist_eq] using hz)
    have ht_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 1 ∧ t * (‖y - x‖ + 1) < δ / 3 := by
      refine Filter.Eventually.and (Ioo_mem_nhdsGT zero_lt_one) ?_
      have hc : ContinuousAt (fun t : ℝ ↦ t * (‖y - x‖ + 1)) 0 :=
        continuousAt_id.mul continuousAt_const
      exact (hc.tendsto.mono_left nhdsWithin_le_nhds).eventually
        (gt_mem_nhds (by simpa only [zero_mul] using (by linarith : (0 : ℝ) < δ / 3)))
    have hbound : ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
        (((f (p.1 + p.2 • (y - x)) - f p.1) / p.2 : ℝ) : EReal) ≤
          ((f y - f x + ε : ℝ) : EReal) := by
      filter_upwards [Filter.prod_mem_prod hz_ev ht_ev] with ⟨z, t⟩ ⟨⟨hz_b, hz_f⟩, ⟨ht0, ht1⟩, htd⟩
      have hz_d : ‖z - x‖ < min (δ / 3) (ε / (2 * (K + 1))) := by
        simpa [Metric.mem_ball, dist_eq_norm] using hz_b
      have hz_d1 : ‖z - x‖ < δ / 3 := hz_d.trans_le (min_le_left _ _)
      have hz_d2 : ‖z - x‖ < ε / (2 * (K + 1)) := hz_d.trans_le (min_le_right _ _)
      have hz_X : z ∈ X := (hball (Metric.mem_ball.mpr (by rw [dist_eq_norm]; linarith))).2
      have h1_U : z + t • (y - x) ∈ U_lip := (hball (Metric.mem_ball.mpr (by
        rw [dist_eq_norm, show z + t • (y - x) - x = (z - x) + t • (y - x) by abel]
        calc ‖(z - x) + t • (y - x)‖
            ≤ ‖z - x‖ + t * ‖y - x‖ := (norm_add_le _ _).trans (by
              rw [norm_smul, Real.norm_of_nonneg ht0.le])
          _ < δ / 3 + δ / 3 := by nlinarith [hz_d1, htd, ht0]
          _ < δ := by linarith))).1
      have h2_U : z + t • (y - z) ∈ U_lip := (hball (Metric.mem_ball.mpr (by
        rw [dist_eq_norm, show z + t • (y - z) - x = (1 - t) • (z - x) + t • (y - x) by
          module]
        calc ‖(1 - t) • (z - x) + t • (y - x)‖
            ≤ (1 - t) * ‖z - x‖ + t * ‖y - x‖ := (norm_add_le _ _).trans (by
              rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht1.le),
                Real.norm_of_nonneg ht0.le])
          _ ≤ ‖z - x‖ + t * ‖y - x‖ := by nlinarith [norm_nonneg (z - x), ht0]
          _ < δ / 3 + δ / 3 := by nlinarith [hz_d1, htd, ht0]
          _ < δ := by linarith))).1
      have hlip_step : f (z + t • (y - x)) - f (z + t • (y - z)) ≤ K * (t * ‖z - x‖) := by
        have hdiff : (z + t • (y - x)) - (z + t • (y - z)) = t • (z - x) := by module
        calc f (z + t • (y - x)) - f (z + t • (y - z))
            ≤ |f (z + t • (y - x)) - f (z + t • (y - z))| := le_abs_self _
          _ ≤ K * ‖(z + t • (y - x)) - (z + t • (y - z))‖ := hlip _ h1_U _ h2_U
          _ = K * (t * ‖z - x‖) := by rw [hdiff, norm_smul, Real.norm_of_nonneg ht0.le]
      have hconv_seg : f (z + t • (y - z)) - f z ≤ t * (f y - f z) := by
        have heq : z + t • (y - z) = (1 - t) • z + t • y := by
          rw [smul_sub, sub_smul, one_smul]; abel
        have hc := hf_conv.2 hz_X hy (sub_nonneg.mpr ht1.le) ht0.le (by ring)
        rw [← heq, smul_eq_mul, smul_eq_mul] at hc
        linarith
      have hKz : K * ‖z - x‖ < ε / 2 := by
        calc K * ‖z - x‖ ≤ (K + 1) * ‖z - x‖ := by nlinarith [norm_nonneg (z - x)]
          _ < (K + 1) * (ε / (2 * (K + 1))) :=
              mul_lt_mul_of_pos_left hz_d2 (by positivity)
          _ = ε / 2 := by field_simp
      have hquot : (f (z + t • (y - x)) - f z) / t ≤ f y - f x + ε := by
        rw [div_le_iff₀ ht0]
        have hfz : f x - f z < ε / 2 := by linarith [(abs_lt.mp hz_f).1]
        nlinarith [hlip_step, hconv_seg, hKz, hfz, ht0]
      exact EReal.coe_le_coe_iff.mpr hquot
    rw [clarkeDirDeriv_def]
    exact Filter.limsup_le_of_le (⟨⊥, fun _ _ ↦ bot_le⟩) hbound
  have hne_top : clarkeDirDeriv f x (y - x) ≠ ⊤ :=
    IsLocallyLipschitzWithAt.clarkeDirDeriv_ne_top ⟨hK_nn, U_lip, hU_lip, hlip⟩ (y - x)
  have hne_bot : clarkeDirDeriv f x (y - x) ≠ ⊥ :=
    IsLocallyLipschitzWithAt.clarkeDirDeriv_ne_bot ⟨hK_nn, U_lip, hU_lip, hlip⟩ (y - x)
  rw [← EReal.coe_toReal hne_top hne_bot]
  refine EReal.coe_le_coe_iff.mpr (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  have h := EReal.toReal_le_toReal (hle_eps ε hε) hne_bot (EReal.coe_ne_top (f y - f x + ε))
  rw [EReal.toReal_coe] at h
  linarith

/-- On any real normed space `E`, every Clarke subgradient `ξ ∈ clarkeSubdiff f x` of a convex
function `f` locally Lipschitz at `x ∈ interior X` is a global convex subgradient on all of `X`
(including boundary points of `X`). -/
theorem convexOn_mem_clarkeSubdiff_le_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Set E} {f : E → ℝ} {x y : E} {ξ : E →L[ℝ] ℝ}
    (hf_conv : ConvexOn ℝ X f) (hf_lip : IsLocallyLipschitzAt f x)
    (hx_int : x ∈ interior X) (hy : y ∈ X) (hξ : ξ ∈ clarkeSubdiff f x) :
    ξ (y - x) ≤ f y - f x := by
  have hdir_le := clarkeDirDeriv_le_sub_of_convexOn hf_conv hf_lip hx_int hy
  have h1 : (ξ (y - x) : EReal) ≤ clarkeDirDeriv f x (y - x) := hξ (y - x)
  exact EReal.coe_le_coe_iff.mp (h1.trans hdir_le)

end ClarkeConvexSubgradient

section HilbertNonsmoothSufficiency

/-- Helper: Bolza cost comparison under a `BV` measure-valued adjoint costate `p` with terminal
costate `p_b`, terminal inequality multipliers `ν`, and state-path measure multiplier `μ`. -/
private theorem bolzaCost_le_of_measure_adjoint
    {H U : Type*} {r : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ)
    (g_term : Fin r → H → ℝ) (ν : Fin r → ℝ) (hν_nn : ∀ j, 0 ≤ ν j)
    (h_path : ℝ → H → ℝ) (μ : Measure ℝ) [IsFiniteMeasure (μ.restrict (Ioc S.a S.b))]
    (η : ℝ → H)
    {u w : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hw : IsOpenLoopAdmissible S.admissible S.a S.b w)
    (hgt_u_comp : ∀ j, ν j * g_term j (S.state x₀ hu S.b) = 0)
    (hgt_w_feas : ∀ j, g_term j (S.state x₀ hw S.b) ≤ 0)
    (hhp_u_comp : ∫ s in Ioc S.a S.b, h_path s (S.state x₀ hu s) ∂μ = 0)
    (hhp_w_feas : ∀ s ∈ Ioc S.a S.b, h_path s (S.state x₀ hw s) ≤ 0)
    (hhp_u_int : IntegrableOn (fun s ↦ h_path s (S.state x₀ hu s)) (Ioc S.a S.b) μ)
    (hhp_w_int : IntegrableOn (fun s ↦ h_path s (S.state x₀ hw s)) (Ioc S.a S.b) μ)
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc S.a S.b)))
    {Mη : ℝ} (hη_b : ∀ᵐ s ∂μ.restrict (Ioc S.a S.b), ‖η s‖ ≤ Mη)
    (hη_sub : ∀ᵐ s ∂μ.restrict (Ioc S.a S.b),
      ⟪η s, S.state x₀ hw s - S.state x₀ hu s⟫_ℝ ≤
        h_path s (S.state x₀ hw s) - h_path s (S.state x₀ hu s))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    {p_b : H} {p : ℝ → H}
    (hp : IsMeasureAdjointCostate A gradL p_b μ η S.a S.b p)
    (hterm_le : -⟪p_b, S.state x₀ hw S.b - S.state x₀ hu S.b⟫_ℝ ≤
      (Φ (S.state x₀ hw S.b) - Φ (S.state x₀ hu S.b)) +
        ∑ j, ν j * (g_term j (S.state x₀ hw S.b) - g_term j (S.state x₀ hu S.b)))
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    (hLw_int : IntegrableOn (fun s ↦ L s (S.state x₀ hw s) (w s)) (Icc S.a S.b))
    (hH_le : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      pontryaginHamiltonian S.f L t (S.state x₀ hw t) (w t) (p t) -
          pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t) ≤
        ⟪(A t).adjoint (p t) - gradL t, S.state x₀ hw t - S.state x₀ hu t⟫_ℝ) :
    bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤ bolzaCost L Φ S.a S.b (S.state x₀ hw) w := by
  let xu := S.state x₀ hu
  let xw := S.state x₀ hw
  let z : ℝ → H := fun t ↦ xw t - xu t
  let df : ℝ → H := fun t ↦ S.f t (xw t) (w t) - S.f t (xu t) (u t)
  let ww : ℝ → H := fun t ↦ df t - A t (z t)
  have hxu_cont := S.continuousOn_state x₀ hu
  have hxw_cont := S.continuousOn_state x₀ hw
  have hz_cont : ContinuousOn z (Icc S.a S.b) := hxw_cont.sub hxu_cont
  have hfu_int := (S.isCaratheodoryLipschitzOn hu).integrableOn_comp hxu_cont
  have hfw_int := (S.isCaratheodoryLipschitzOn hw).integrableOn_comp hxw_cont
  have hdf_int : IntegrableOn df (Icc S.a S.b) := hfw_int.sub hfu_int
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hAz_int : IntegrableOn (fun t ↦ A t (z t)) (Icc S.a S.b) := by
    refine (hAnorm.mul_const (max Mz 0)).mono'
      (aesm_clm hA (hz_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hMz t ht).trans (le_max_left _ _)) (norm_nonneg _))
  have hww_int : IntegrableOn ww (Icc S.a S.b) := hdf_int.sub hAz_int
  have hza : z S.a = 0 := by
    simp [z, xu, xw, S.state_initial]
  have hz_eq : ∀ t ∈ Icc S.a S.b, z t = z S.a + ∫ s in S.a..t, (A s (z s) + ww s) := by
    intro t ht
    have heq_f : ∀ s, A s (z s) + ww s = df s := fun s ↦ by dsimp only [ww]; abel
    simp only [heq_f, hza, zero_add]
    have hwu_i : IntervalIntegrable (fun s ↦ S.f s (xu s) (u s)) volume S.a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfu_int.mono_set (Icc_subset_Icc_right ht.2))
    have hww_i : IntervalIntegrable (fun s ↦ S.f s (xw s) (w s)) volume S.a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfw_int.mono_set (Icc_subset_Icc_right ht.2))
    dsimp only [z, df]
    rw [intervalIntegral.integral_sub hww_i hwu_i]
    have hxut : xu t = x₀ + ∫ s in S.a..t, S.f s (xu s) (u s) :=
      S.state_eq_add_intervalIntegral x₀ hu ht
    have hxwt : xw t = x₀ + ∫ s in S.a..t, S.f s (xw s) (w s) :=
      S.state_eq_add_intervalIntegral x₀ hw ht
    rw [hxut, hxwt]; abel
  have hdual := measure_adjoint_duality S.hab hA hAnorm hgradL hww_int hη_m hη_b hp hz_cont hz_eq
  rw [hza, inner_zero_right, sub_zero] at hdual
  -- Show `∫_{Ioc a b} ⟪η, z⟫ dμ ≤ 0` from complementary slackness and feasibility.
  have hη_int : IntegrableOn η (Ioc S.a S.b) μ := Integrable.of_bound hη_m Mη hη_b
  have hηz_int : IntegrableOn (fun s ↦ ⟪η s, z s⟫_ℝ) (Ioc S.a S.b) μ :=
    (hη_int.norm.mul_const (max Mz 0)).mono'
      (aesm_inner hη_m
        ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((hMz s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have hηz_le : ∫ s in Ioc S.a S.b, ⟪η s, z s⟫_ℝ ∂μ ≤ 0 := by
    have h1 : ∫ s in Ioc S.a S.b, ⟪η s, z s⟫_ℝ ∂μ ≤
        ∫ s in Ioc S.a S.b, (h_path s (xw s) - h_path s (xu s)) ∂μ :=
      integral_mono_ae hηz_int (hhp_w_int.sub hhp_u_int) hη_sub
    have h2 : ∫ s in Ioc S.a S.b, (h_path s (xw s) - h_path s (xu s)) ∂μ =
        ∫ s in Ioc S.a S.b, h_path s (xw s) ∂μ := by
      rw [integral_sub hhp_w_int hhp_u_int, hhp_u_comp, sub_zero]
    have h3 : ∫ s in Ioc S.a S.b, h_path s (xw s) ∂μ ≤ 0 :=
      setIntegral_nonpos measurableSet_Ioc hhp_w_feas
    linarith
  have hgt_le : ∑ j, ν j * (g_term j (xw S.b) - g_term j (xu S.b)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ by
      rw [mul_sub, hgt_u_comp j, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hν_nn j) (hgt_w_feas j)
  -- Integrate `hH_le` on `[a, b]`.
  obtain ⟨Mp, hMp⟩ := hp.2.2.1
  have hp_df_int : IntegrableOn (fun t ↦ ⟪p t, df t⟫_ℝ) (Icc S.a S.b) :=
    (hdf_int.norm.const_mul (max Mp 0)).mono' (aesm_inner hp.1 hdf_int.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t ht).trans (le_max_left _ _)) (norm_nonneg _)))
  have hp_ww_int : IntegrableOn (fun t ↦ ⟪p t, ww t⟫_ℝ) (Icc S.a S.b) :=
    (hww_int.norm.const_mul (max Mp 0)).mono' (aesm_inner hp.1 hww_int.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t ht).trans (le_max_left _ _)) (norm_nonneg _)))
  have hp_Az_int : IntegrableOn (fun t ↦ ⟪(A t).adjoint (p t), z t⟫_ℝ) (Icc S.a S.b) :=
    ((hAnorm.mul_const (max Mp 0 * max Mz 0))).mono'
      (aesm_inner (aesm_clm (ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hA)
        hp.1) (hz_cont.aestronglyMeasurable measurableSet_Icc))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          calc |⟪(A t).adjoint (p t), z t⟫_ℝ| ≤ ‖(A t).adjoint (p t)‖ * ‖z t‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ (‖(A t).adjoint‖ * ‖p t‖) * ‖z t‖ :=
                mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
            _ = ‖A t‖ * ‖p t‖ * ‖z t‖ := by rw [ContinuousLinearMap.adjoint.norm_map]
            _ ≤ ‖A t‖ * max Mp 0 * max Mz 0 := by
                have hpm : ‖p t‖ * ‖z t‖ ≤ max Mp 0 * max Mz 0 :=
                  mul_le_mul ((hMp t ht).trans (le_max_left _ _))
                    ((hMz t ht).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
                calc ‖A t‖ * ‖p t‖ * ‖z t‖ = ‖A t‖ * (‖p t‖ * ‖z t‖) := by ring
                  _ ≤ ‖A t‖ * (max Mp 0 * max Mz 0) :=
                      mul_le_mul_of_nonneg_left hpm (norm_nonneg _)
                  _ = ‖A t‖ * max Mp 0 * max Mz 0 := by ring
            _ = ‖A t‖ * (max Mp 0 * max Mz 0) := by ring)
  have hg_z_int : IntegrableOn (fun t ↦ ⟪gradL t, z t⟫_ℝ) (Icc S.a S.b) :=
    (hgradL.norm.mul_const (max Mz 0)).mono'
      (aesm_inner hgradL.aestronglyMeasurable (hz_cont.aestronglyMeasurable measurableSet_Icc))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((hMz t ht).trans (le_max_left _ _)) (norm_nonneg _)))
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ⟪p t, ww t⟫_ℝ + ⟪gradL t, z t⟫_ℝ ≤ L t (xw t) (w t) - L t (xu t) (u t) := by
    filter_upwards [hH_le] with t ht
    dsimp only [pontryaginHamiltonian, ww, df, z, xu, xw] at ht ⊢
    simp only [inner_sub_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_left,
      map_sub] at ht ⊢
    linarith [ht]
  have hint_le : ∫ t in S.a..S.b, (⟪p t, ww t⟫_ℝ + ⟪gradL t, z t⟫_ℝ) ≤
      ∫ t in S.a..S.b, (L t (xw t) (w t) - L t (xu t) (u t)) := by
    rw [intervalIntegral.integral_of_le S.hab, intervalIntegral.integral_of_le S.hab]
    have hpt_ioc : ∀ᵐ t ∂volume.restrict (Ioc S.a S.b),
        ⟪p t, ww t⟫_ℝ + ⟪gradL t, z t⟫_ℝ ≤ L t (xw t) (w t) - L t (xu t) (u t) :=
      ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hpoint
    exact integral_mono_ae
      ((hp_ww_int.add hg_z_int).mono_set Ioc_subset_Icc_self)
      ((hLw_int.sub hLu_int).mono_set Ioc_subset_Icc_self) hpt_ioc
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hp_ww_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hg_z_int),
    intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLw_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLu_int)] at hint_le
  dsimp only [bolzaCost]
  linarith [hterm_le, hgt_le, hdual, hηz_le, hint_le]

/-- **13.17 Nonsmooth Clarke–Mangasarian sufficient optimality theorem** (`[clarke1990]`,
`[vinter2000]`).
Generalizes `mangasarian_sufficient_optimality` to:
* locally Lipschitz convex terminal cost `Φ` with `ξ_Φ ∈ clarkeSubdiff Φ (x*(b))`,
* finitely many locally Lipschitz convex terminal inequalities `g_j(x(b)) ≤ 0` with KKT multipliers
  `ν_j ≥ 0` and Clarke subgradients `ξ_j ∈ clarkeSubdiff (g_j) (x*(b))`,
* a state-path inequality constraint `h(t, x(t)) ≤ 0` with finite Borel measure `μ` and `BV`
  measure adjoint `IsMeasureAdjointCostate`,
* a possibly nonsmooth jointly concave Hamiltonian `H(t, ·, ·, p(t))` with Clarke supergradient
  whose state component matches `⟪(A t)* p(t) - gradL t, ·⟫`. -/
@[main_result, folklore]
theorem clarke_mangasarian_sufficient_optimality
    {H U : Type*} {r : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ) (X_set : Set H) (U_set : Set U)
    (hU_conv : Convex ℝ U_set)
    (g_term : Fin r → H → ℝ) (ν : Fin r → ℝ) (hν_nn : ∀ j, 0 ≤ ν j)
    (h_path : ℝ → H → ℝ) (μ : Measure ℝ) [IsFiniteMeasure (μ.restrict (Ioc S.a S.b))]
    (η : ℝ → H)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hxb_int : S.state x₀ hu S.b ∈ interior X_set)
    (hΦ_conv : ConvexOn ℝ X_set Φ) (hΦ_lip : IsLocallyLipschitzAt Φ (S.state x₀ hu S.b))
    (ξ_Φ : H →L[ℝ] ℝ) (hξ_Φ : ξ_Φ ∈ clarkeSubdiff Φ (S.state x₀ hu S.b))
    (hg_conv : ∀ j, ConvexOn ℝ X_set (g_term j))
    (hg_lip : ∀ j, IsLocallyLipschitzAt (g_term j) (S.state x₀ hu S.b))
    (ξ_g : Fin r → H →L[ℝ] ℝ) (hξ_g : ∀ j, ξ_g j ∈ clarkeSubdiff (g_term j) (S.state x₀ hu S.b))
    (hgt_u_comp : ∀ j, ν j * g_term j (S.state x₀ hu S.b) = 0)
    (hhp_u_comp : ∫ s in Ioc S.a S.b, h_path s (S.state x₀ hu s) ∂μ = 0)
    (hhp_u_int : IntegrableOn (fun s ↦ h_path s (S.state x₀ hu s)) (Ioc S.a S.b) μ)
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc S.a S.b)))
    {Mη : ℝ} (hη_b : ∀ᵐ s ∂μ.restrict (Ioc S.a S.b), ‖η s‖ ≤ Mη)
    (hη_sub : ∀ᵐ s ∂μ.restrict (Ioc S.a S.b), ∀ y ∈ X_set,
      ⟪η s, y - S.state x₀ hu s⟫_ℝ ≤ h_path s y - h_path s (S.state x₀ hu s))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    {p : ℝ → H}
    (hp : IsMeasureAdjointCostate A gradL
      (-(InnerProductSpace.toDual ℝ H).symm (ξ_Φ + ∑ j, ν j • ξ_g j)) μ η S.a S.b p)
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    (hH_conc : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ConcaveOn ℝ (X_set ×ˢ U_set) (fun q : H × U ↦ pontryaginHamiltonian S.f L t q.1 q.2 (p t)))
    (hH_lip : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      IsLocallyLipschitzAt (fun q : H × U ↦ -pontryaginHamiltonian S.f L t q.1 q.2 (p t))
        (S.state x₀ hu t, u t))
    (hH_super : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∃ D : (H × U) →L[ℝ] ℝ,
      (-D) ∈ clarkeSubdiff (fun q : H × U ↦ -pontryaginHamiltonian S.f L t q.1 q.2 (p t))
        (S.state x₀ hu t, u t) ∧
      D.comp (ContinuousLinearMap.inl ℝ H U) = innerSL ℝ ((A t).adjoint (p t) - gradL t) ∧
      ∀ v ∈ U_set, D (0, v - u t) ≤ 0)
    (hprod_int : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      (S.state x₀ hu t, u t) ∈ interior (X_set ×ˢ U_set)) :
    ∀ {w : ℝ → U} (hw : IsOpenLoopAdmissible S.admissible S.a S.b w),
      (∀ t ∈ Icc S.a S.b, S.state x₀ hw t ∈ X_set) →
      (∀ᵐ t ∂volume.restrict (Icc S.a S.b), w t ∈ U_set) →
      (∀ j, g_term j (S.state x₀ hw S.b) ≤ 0) →
      (∀ s ∈ Ioc S.a S.b, h_path s (S.state x₀ hw s) ≤ 0) →
      IntegrableOn (fun s ↦ h_path s (S.state x₀ hw s)) (Ioc S.a S.b) μ →
      IntegrableOn (fun s ↦ L s (S.state x₀ hw s) (w s)) (Icc S.a S.b) →
      bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤ bolzaCost L Φ S.a S.b (S.state x₀ hw) w := by
  intro w hw hy_in hw_in hgt_w_feas hhp_w_feas hhp_w_int hLw_int
  have hΦ_le := convexOn_mem_clarkeSubdiff_le_sub hΦ_conv hΦ_lip hxb_int
    (hy_in S.b ⟨S.hab, le_rfl⟩) hξ_Φ
  have hg_le : ∀ j, ξ_g j (S.state x₀ hw S.b - S.state x₀ hu S.b) ≤
      g_term j (S.state x₀ hw S.b) - g_term j (S.state x₀ hu S.b) := fun j ↦
    convexOn_mem_clarkeSubdiff_le_sub (hg_conv j) (hg_lip j) hxb_int
      (hy_in S.b ⟨S.hab, le_rfl⟩) (hξ_g j)
  have hterm_le :
      -⟪-((InnerProductSpace.toDual ℝ H).symm (ξ_Φ + ∑ j, ν j • ξ_g j)),
        S.state x₀ hw S.b - S.state x₀ hu S.b⟫_ℝ ≤
      (Φ (S.state x₀ hw S.b) - Φ (S.state x₀ hu S.b)) +
        ∑ j, ν j * (g_term j (S.state x₀ hw S.b) - g_term j (S.state x₀ hu S.b)) := by
    rw [inner_neg_left, neg_neg, InnerProductSpace.toDual_symm_apply,
      add_apply, _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have hsum : ∑ j, ν j * ξ_g j (S.state x₀ hw S.b - S.state x₀ hu S.b) ≤
        ∑ j, ν j * (g_term j (S.state x₀ hw S.b) - g_term j (S.state x₀ hu S.b)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hg_le j) (hν_nn j)
    linarith
  refine bolzaCost_le_of_measure_adjoint S x₀ L Φ g_term ν hν_nn h_path μ η hu hw
    hgt_u_comp hgt_w_feas hhp_u_comp hhp_w_feas hhp_u_int hhp_w_int hη_m hη_b
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc, hη_sub] with s hs hsub
        exact hsub _ (hy_in s (Ioc_subset_Icc_self hs)))
    hA hAnorm hgradL hp hterm_le hLu_int hLw_int ?_
  have _ := hU_conv
  filter_upwards [ae_restrict_mem measurableSet_Icc, hw_in, hH_conc, hH_lip, hH_super, hprod_int]
    with t ht_mem htw ht_conc ht_lip ⟨D, hD_mem, hDx, hDu⟩ ht_int
  have hsub_neg := convexOn_mem_clarkeSubdiff_le_sub (y := (S.state x₀ hw t, w t))
    (ht_conc.neg) ht_lip ht_int ⟨hy_in t ht_mem, htw⟩ hD_mem
  simp only [Prod.mk_sub_mk, neg_apply, Pi.neg_apply] at hsub_neg
  have hD_split : D (S.state x₀ hw t - S.state x₀ hu t, w t - u t) =
      ⟪(A t).adjoint (p t) - gradL t, S.state x₀ hw t - S.state x₀ hu t⟫_ℝ +
        D (0, w t - u t) := by
    have hp1 : (S.state x₀ hw t - S.state x₀ hu t, w t - u t) =
        ContinuousLinearMap.inl ℝ H U (S.state x₀ hw t - S.state x₀ hu t) + (0, w t - u t) := by
      ext <;> simp
    rw [hp1, D.map_add, ← ContinuousLinearMap.comp_apply D, hDx, innerSL_apply_apply]
  linarith [hsub_neg, hD_split, hDu (w t) htw]

/-- **13.17 Nonsmooth Clarke–Arrow sufficient optimality theorem** (`[clarke1990]`, `[vinter2000]`).
Without any convexity of `U_set`, if `Φ` and `g_j` are convex and locally Lipschitz with Clarke
terminal transversality, `h_path` has a `μ`-a.e. convex subgradient driving the `BV` measure
adjoint `IsMeasureAdjointCostate`, `u*(t) ∈ U_set` maximizes `H(t, x*(t), ·, p(t))`, and the
maximized Hamiltonian `H⁰(t, ·, p(t))` is concave with Clarke supergradient
`⟪(A t)* p(t) - gradL t, ·⟫` a.e., then `(x*, u*)` is globally optimal. -/
@[main_result, folklore]
theorem clarke_arrow_sufficient_optimality
    {H U : Type*} {r : ℕ} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ) (X_set : Set H) (U_set : Set U)
    (g_term : Fin r → H → ℝ) (ν : Fin r → ℝ) (hν_nn : ∀ j, 0 ≤ ν j)
    (h_path : ℝ → H → ℝ) (μ : Measure ℝ) [IsFiniteMeasure (μ.restrict (Ioc S.a S.b))]
    (η : ℝ → H)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hx_int : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), S.state x₀ hu t ∈ interior X_set)
    (hxb_int : S.state x₀ hu S.b ∈ interior X_set)
    (hu_in : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), u t ∈ U_set)
    (hΦ_conv : ConvexOn ℝ X_set Φ) (hΦ_lip : IsLocallyLipschitzAt Φ (S.state x₀ hu S.b))
    (ξ_Φ : H →L[ℝ] ℝ) (hξ_Φ : ξ_Φ ∈ clarkeSubdiff Φ (S.state x₀ hu S.b))
    (hg_conv : ∀ j, ConvexOn ℝ X_set (g_term j))
    (hg_lip : ∀ j, IsLocallyLipschitzAt (g_term j) (S.state x₀ hu S.b))
    (ξ_g : Fin r → H →L[ℝ] ℝ) (hξ_g : ∀ j, ξ_g j ∈ clarkeSubdiff (g_term j) (S.state x₀ hu S.b))
    (hgt_u_comp : ∀ j, ν j * g_term j (S.state x₀ hu S.b) = 0)
    (hhp_u_comp : ∫ s in Ioc S.a S.b, h_path s (S.state x₀ hu s) ∂μ = 0)
    (hhp_u_int : IntegrableOn (fun s ↦ h_path s (S.state x₀ hu s)) (Ioc S.a S.b) μ)
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc S.a S.b)))
    {Mη : ℝ} (hη_b : ∀ᵐ s ∂μ.restrict (Ioc S.a S.b), ‖η s‖ ≤ Mη)
    (hη_sub : ∀ᵐ s ∂μ.restrict (Ioc S.a S.b), ∀ y ∈ X_set,
      ⟪η s, y - S.state x₀ hu s⟫_ℝ ≤ h_path s y - h_path s (S.state x₀ hu s))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    {p : ℝ → H}
    (hp : IsMeasureAdjointCostate A gradL
      (-(InnerProductSpace.toDual ℝ H).symm (ξ_Φ + ∑ j, ν j • ξ_g j)) μ η S.a S.b p)
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ x ∈ X_set,
      BddAbove ((fun v ↦ pontryaginHamiltonian S.f L t x v (p t)) '' U_set))
    (hH0_conc : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ConcaveOn ℝ X_set (fun x ↦ maximizedHamiltonian S.f L U_set t x (p t)))
    (hH0_lip : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      IsLocallyLipschitzAt (fun x ↦ -maximizedHamiltonian S.f L U_set t x (p t))
        (S.state x₀ hu t))
    (hH0_super : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      -(innerSL ℝ ((A t).adjoint (p t) - gradL t)) ∈
        clarkeSubdiff (fun x ↦ -maximizedHamiltonian S.f L U_set t x (p t))
          (S.state x₀ hu t))
    (hH_max : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ v ∈ U_set,
      pontryaginHamiltonian S.f L t (S.state x₀ hu t) v (p t) ≤
        pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t)) :
    ∀ {w : ℝ → U} (hw : IsOpenLoopAdmissible S.admissible S.a S.b w),
      (∀ t ∈ Icc S.a S.b, S.state x₀ hw t ∈ X_set) →
      (∀ᵐ t ∂volume.restrict (Icc S.a S.b), w t ∈ U_set) →
      (∀ j, g_term j (S.state x₀ hw S.b) ≤ 0) →
      (∀ s ∈ Ioc S.a S.b, h_path s (S.state x₀ hw s) ≤ 0) →
      IntegrableOn (fun s ↦ h_path s (S.state x₀ hw s)) (Ioc S.a S.b) μ →
      IntegrableOn (fun s ↦ L s (S.state x₀ hw s) (w s)) (Icc S.a S.b) →
      bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤ bolzaCost L Φ S.a S.b (S.state x₀ hw) w := by
  intro w hw hy_in hw_in hgt_w_feas hhp_w_feas hhp_w_int hLw_int
  have hΦ_le := convexOn_mem_clarkeSubdiff_le_sub hΦ_conv hΦ_lip hxb_int
    (hy_in S.b ⟨S.hab, le_rfl⟩) hξ_Φ
  have hg_le : ∀ j, ξ_g j (S.state x₀ hw S.b - S.state x₀ hu S.b) ≤
      g_term j (S.state x₀ hw S.b) - g_term j (S.state x₀ hu S.b) := fun j ↦
    convexOn_mem_clarkeSubdiff_le_sub (hg_conv j) (hg_lip j) hxb_int
      (hy_in S.b ⟨S.hab, le_rfl⟩) (hξ_g j)
  have hterm_le :
      -⟪-((InnerProductSpace.toDual ℝ H).symm (ξ_Φ + ∑ j, ν j • ξ_g j)),
        S.state x₀ hw S.b - S.state x₀ hu S.b⟫_ℝ ≤
      (Φ (S.state x₀ hw S.b) - Φ (S.state x₀ hu S.b)) +
        ∑ j, ν j * (g_term j (S.state x₀ hw S.b) - g_term j (S.state x₀ hu S.b)) := by
    rw [inner_neg_left, neg_neg, InnerProductSpace.toDual_symm_apply,
      add_apply, _root_.sum_apply]
    simp only [smul_apply, smul_eq_mul]
    have hsum : ∑ j, ν j * ξ_g j (S.state x₀ hw S.b - S.state x₀ hu S.b) ≤
        ∑ j, ν j * (g_term j (S.state x₀ hw S.b) - g_term j (S.state x₀ hu S.b)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hg_le j) (hν_nn j)
    linarith
  refine bolzaCost_le_of_measure_adjoint S x₀ L Φ g_term ν hν_nn h_path μ η hu hw
    hgt_u_comp hgt_w_feas hhp_u_comp hhp_w_feas hhp_u_int hhp_w_int hη_m hη_b
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc, hη_sub] with s hs hsub
        exact hsub _ (hy_in s (Ioc_subset_Icc_self hs)))
    hA hAnorm hgradL hp hterm_le hLu_int hLw_int ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hx_int, hu_in, hw_in,
    hH_bdd, hH0_conc, hH0_lip, hH0_super, hH_max]
    with t ht_mem htx_int htu htw ht_bdd ht_conc ht_lip ht_sup ht_max
  have heq : pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t) =
      maximizedHamiltonian S.f L U_set t (S.state x₀ hu t) (p t) := by
    refine le_antisymm ?_ ?_
    · exact le_csSup (ht_bdd _ (interior_subset htx_int)) ⟨u t, htu, rfl⟩
    · refine csSup_le ⟨_, ⟨u t, htu, rfl⟩⟩ ?_
      rintro _ ⟨v, hvU, rfl⟩
      exact ht_max v hvU
  have hsup := convexOn_mem_clarkeSubdiff_le_sub (ht_conc.neg) ht_lip htx_int
    (hy_in t ht_mem) ht_sup
  simp only [neg_apply, Pi.neg_apply, innerSL_apply_apply, neg_sub_neg] at hsup
  have hy_le : pontryaginHamiltonian S.f L t (S.state x₀ hw t) (w t) (p t) ≤
      maximizedHamiltonian S.f L U_set t (S.state x₀ hw t) (p t) :=
    le_csSup (ht_bdd _ (hy_in t ht_mem)) ⟨w t, htw, rfl⟩
  linarith

/-- **13.17 Free-terminal-time nonsmooth Clarke–Arrow sufficient optimality theorem**
(`[vinter2000]`).
For a free terminal time `T ∈ [a, T_max]` minimizing `Φ(T, x(T)) + ∫_a^T L(t, x(t), u(t)) dt`,
if `(h_T, ξ_Φ) ∈ clarkeSubdiff Φ (T*, x*(T*))` with `p(T*) = -ξ_Φ`, `H⁰` is concave in `x` with
Clarke supergradient on `[a, T*]`, `H(t, x, v, p(T*)) ≤ h_T` on `[T*, T_max]`, and
`h_T ≤ H⁰(t, x, p(t))` on `[a, T*]`, then `(T*, x*, u*)` is globally optimal across all admissible
pairs `(T, w)` with `T ∈ [a, T_max]`. -/
@[main_result, folklore]
theorem clarke_free_terminal_time_sufficient
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a T_max : ℝ} (haT : a ≤ T_max)
    (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Φ : ℝ × H → ℝ)
    (X_set : Set H) (U_set : Set U) (x₀ : H)
    {T_star : ℝ} (hT_star : T_star ∈ Icc a T_max)
    {x_star : ℝ → H} {u_star : ℝ → U}
    (hx_init : x_star a = x₀)
    (hx_int_eq : ∀ t ∈ Icc a T_star, x_star t = x₀ + ∫ s in a..t, f s (x_star s) (u_star s))
    (hfu_int : IntegrableOn (fun s ↦ f s (x_star s) (u_star s)) (Icc a T_star))
    (hLu_int : IntegrableOn (fun s ↦ L s (x_star s) (u_star s)) (Icc a T_star))
    (hxu_cont : ContinuousOn x_star (Icc a T_star))
    (hxu_int : ∀ᵐ t ∂volume.restrict (Icc a T_star), x_star t ∈ interior X_set)
    (hxb_int : x_star T_star ∈ interior X_set)
    (hu_in : ∀ᵐ t ∂volume.restrict (Icc a T_star), u_star t ∈ U_set)
    (hΦ_conv : ConvexOn ℝ (Icc a T_max ×ˢ X_set) Φ)
    (hΦ_lip : IsLocallyLipschitzAt Φ (T_star, x_star T_star))
    (h_T : ℝ) (ξ_Φ : H →L[ℝ] ℝ)
    (hξ_Φ : ((ContinuousLinearMap.id ℝ ℝ).smulRight h_T).coprod ξ_Φ ∈
      clarkeSubdiff Φ (T_star, x_star T_star))
    (hT_int : T_star ∈ interior (Icc a T_max))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc a T_star)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a T_star))
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc a T_star))
    {p : ℝ → H}
    (hp : IsAdjointCostate A gradL (-(InnerProductSpace.toDual ℝ H).symm ξ_Φ) a T_star p)
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Icc a T_star), ∀ x ∈ X_set,
      BddAbove ((fun v ↦ pontryaginHamiltonian f L t x v (p t)) '' U_set))
    (hH0_conc : ∀ᵐ t ∂volume.restrict (Icc a T_star),
      ConcaveOn ℝ X_set (fun x ↦ maximizedHamiltonian f L U_set t x (p t)))
    (hH0_lip : ∀ᵐ t ∂volume.restrict (Icc a T_star),
      IsLocallyLipschitzAt (fun x ↦ -maximizedHamiltonian f L U_set t x (p t)) (x_star t))
    (hH0_super : ∀ᵐ t ∂volume.restrict (Icc a T_star),
      -(innerSL ℝ ((A t).adjoint (p t) - gradL t)) ∈
        clarkeSubdiff (fun x ↦ -maximizedHamiltonian f L U_set t x (p t)) (x_star t))
    (hH_max : ∀ᵐ t ∂volume.restrict (Icc a T_star), ∀ v ∈ U_set,
      pontryaginHamiltonian f L t (x_star t) v (p t) ≤
        pontryaginHamiltonian f L t (x_star t) (u_star t) (p t))
    (hH_after : ∀ t ∈ Icc T_star T_max, ∀ x ∈ X_set, ∀ v ∈ U_set,
      pontryaginHamiltonian f L t x v (p T_star) ≤ h_T)
    (hH_before : ∀ᵐ t ∂volume.restrict (Icc a T_star), ∀ x ∈ X_set,
      h_T ≤ maximizedHamiltonian f L U_set t x (p t)) :
    ∀ {T : ℝ} (hT : T ∈ Icc a T_max) {x : ℝ → H} {w : ℝ → U},
      x a = x₀ →
      (∀ t ∈ Icc a T, x t = x₀ + ∫ s in a..t, f s (x s) (w s)) →
      IntegrableOn (fun s ↦ f s (x s) (w s)) (Icc a T) →
      IntegrableOn (fun s ↦ L s (x s) (w s)) (Icc a T) →
      ContinuousOn x (Icc a T) →
      (∀ t ∈ Icc a T, x t ∈ X_set) →
      (∀ᵐ t ∂volume.restrict (Icc a T), w t ∈ U_set) →
      Φ (T_star, x_star T_star) + ∫ s in a..T_star, L s (x_star s) (u_star s) ≤
        Φ (T, x T) + ∫ s in a..T, L s (x s) (w s) := by
  intro T hT x w hxw_init hxw_int_eq hfw_int hLw_int hxw_cont hxw_in hw_in
  have _ := haT
  have _ := hx_init
  have hprod_int : (T_star, x_star T_star) ∈ interior (Icc a T_max ×ˢ X_set) := by
    rw [interior_prod_eq]; exact ⟨hT_int, hxb_int⟩
  have hΦ_le := convexOn_mem_clarkeSubdiff_le_sub (y := (T, x T)) hΦ_conv hΦ_lip hprod_int
    ⟨hT, hxw_in T ⟨hT.1, le_rfl⟩⟩ hξ_Φ
  have hΦ_val : h_T * (T - T_star) + ξ_Φ (x T - x_star T_star) ≤
      Φ (T, x T) - Φ (T_star, x_star T_star) := by
    simpa only [Prod.mk_sub_mk, ContinuousLinearMap.coprod_apply,
      ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
      mul_comm (T - T_star)] using hΦ_le
  have hp_Tstar : p T_star = -(InnerProductSpace.toDual ℝ H).symm ξ_Φ := by
    simpa using hp.2 T_star ⟨hT_star.1, le_rfl⟩
  have hξ_inner : ξ_Φ (x T - x_star T_star) = -⟪p T_star, x T - x_star T_star⟫_ℝ := by
    rw [hp_Tstar, inner_neg_left, neg_neg, InnerProductSpace.toDual_symm_apply]
  rw [hξ_inner] at hΦ_val
  have hp_meas : IsMeasureAdjointCostate A gradL (-(InnerProductSpace.toDual ℝ H).symm ξ_Φ)
      (0 : Measure ℝ) (fun _ ↦ 0) a T_star p :=
    (isMeasureAdjointCostate_zero_iff (A := A) (g := gradL)
      (p_b := -(InnerProductSpace.toDual ℝ H).symm ξ_Φ) (a := a) (b := T_star) (p := p)
      hp.1).mpr hp
  have hH_ae : ∀ᵐ t ∂volume.restrict (Icc a T_star),
      maximizedHamiltonian f L U_set t (x_star t) (p t) =
        pontryaginHamiltonian f L t (x_star t) (u_star t) (p t) := by
    filter_upwards [hH_bdd, hxu_int, hu_in, hH_max] with t hb hi hu ht_max
    refine le_antisymm ?_ (le_csSup (hb _ (interior_subset hi)) ⟨u_star t, hu, rfl⟩)
    exact csSup_le ⟨_, ⟨u_star t, hu, rfl⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact ht_max v hv)
  -- Define unified extended trajectory `xe` on `[a, T_star]` (constant after `T` if `T < T_star`).
  let xe : ℝ → H := fun t ↦ if t ≤ T then x t else x T
  let fe : ℝ → H := fun t ↦ if t ≤ T then f t (x t) (w t) else 0
  let Le : ℝ → ℝ := fun t ↦ if t ≤ T then L t (x t) (w t) else -h_T
  have hxe_cont : ContinuousOn xe (Icc a T_star) := by
    by_cases hle : T_star ≤ T
    · exact (hxw_cont.mono (Icc_subset_Icc_right hle)).congr fun t ht ↦ by simp [xe, ht.2.trans hle]
    · push Not at hle
      exact (hxw_cont.comp (continuous_id.min continuous_const).continuousOn fun t ht ↦
        ⟨le_min ht.1 hT.1, min_le_right _ _⟩).congr fun t ht ↦ by
          by_cases htT : t ≤ T
          · simp [xe, htT]
          · simp [xe, htT, min_eq_right (le_of_not_ge htT)]
  have hxe_in : ∀ t ∈ Icc a T_star, xe t ∈ X_set := fun t ht ↦ by
    by_cases htT : t ≤ T
    · simpa [xe, htT] using hxw_in t ⟨ht.1, htT⟩
    · simpa [xe, htT] using hxw_in T ⟨hT.1, le_rfl⟩
  have hfe_int : IntegrableOn fe (Icc a T_star) := by
    have hsub : Icc a T_star ∩ Iic T = Icc a (min T_star T) := by
      ext t; simp [and_assoc]
    have h1 : IntegrableOn ((Iic T).indicator (fun t ↦ f t (x t) (w t))) (Icc a T_star) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, hsub]
      exact hfw_int.mono_set (Icc_subset_Icc_right (min_le_right _ _))
    exact h1.congr_fun (fun t _ ↦ by
      by_cases htT : t ≤ T
      · simp [fe, htT]
      · simp [fe, htT]) measurableSet_Icc
  have hLe_int : IntegrableOn Le (Icc a T_star) := by
    have hsub : Icc a T_star ∩ Iic T = Icc a (min T_star T) := by ext t; simp [and_assoc]
    have h1 : IntegrableOn ((Iic T).indicator (fun t ↦ L t (x t) (w t))) (Icc a T_star) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Iic, IntegrableOn,
        Measure.restrict_restrict measurableSet_Iic, inter_comm, hsub]
      exact hLw_int.mono_set (Icc_subset_Icc_right (min_le_right _ _))
    have h2 : IntegrableOn ((Ioi T).indicator (fun _ : ℝ ↦ -h_T)) (Icc a T_star) :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).indicator measurableSet_Ioi
    exact (h1.add h2).congr_fun (fun t _ ↦ by
      by_cases htT : t ≤ T
      · simp [Le, htT]
      · simp [Le, htT, lt_of_not_ge htT]) measurableSet_Icc
  let z : ℝ → H := fun t ↦ xe t - x_star t
  let df : ℝ → H := fun t ↦ fe t - f t (x_star t) (u_star t)
  let ww : ℝ → H := fun t ↦ df t - A t (z t)
  have hz_cont : ContinuousOn z (Icc a T_star) := hxe_cont.sub hxu_cont
  have hza : z a = 0 := by simp [z, xe, hT.1, hxw_init, hx_init]
  have hz_eq : ∀ t ∈ Icc a T_star, z t = z a + ∫ s in a..t, (A s (z s) + ww s) := by
    intro t ht
    have heq_f : ∀ s, A s (z s) + ww s = df s := fun s ↦ by dsimp only [ww]; abel
    simp only [heq_f, hza, zero_add]
    have hfe_i : IntervalIntegrable fe volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfe_int.mono_set (Icc_subset_Icc_right ht.2))
    have hfu_i : IntervalIntegrable (fun s ↦ f s (x_star s) (u_star s)) volume a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfu_int.mono_set (Icc_subset_Icc_right ht.2))
    rw [intervalIntegral.integral_sub hfe_i hfu_i]
    have hxe_int_t : xe t = x₀ + ∫ s in a..t, fe s := by
      by_cases htT : t ≤ T
      · simp only [xe, htT, ↓reduceIte, hxw_int_eq t ⟨ht.1, htT⟩]
        congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht.1] at hs; simp [fe, hs.2.trans htT]
      · push Not at htT
        simp only [xe, not_le.mpr htT, ↓reduceIte, hxw_int_eq T ⟨hT.1, le_rfl⟩]
        congr 1
        have h1 : IntervalIntegrable fe volume a T := hfe_i.mono_set (by
          rw [uIcc_of_le hT.1, uIcc_of_le ht.1]; exact Icc_subset_Icc_right htT.le)
        have h2 : IntervalIntegrable fe volume T t := hfe_i.mono_set (by
          rw [uIcc_of_le htT.le, uIcc_of_le ht.1]; exact Icc_subset_Icc_left hT.1)
        rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2]
        have hi1 : ∫ s in a..T, fe s = ∫ s in a..T, f s (x s) (w s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hT.1] at hs; simp [fe, hs.2]
        have hi2 : ∫ s in T..t, fe s = 0 := by
          rw [intervalIntegral.integral_of_le htT.le]
          refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ by
            simp [fe, not_le.mpr hs.1]
        rw [hi1, hi2, add_zero]
    dsimp only [z]
    rw [hxe_int_t, hx_int_eq t ht]; abel
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  have hAz_int : IntegrableOn (fun t ↦ A t (z t)) (Icc a T_star) := by
    refine (hAnorm.mul_const (max Mz 0)).mono'
      (aesm_clm hA (hz_cont.aestronglyMeasurable measurableSet_Icc)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left ((hMz t ht).trans (le_max_left _ _)) (norm_nonneg _))
  have hww_int : IntegrableOn ww (Icc a T_star) := (hfe_int.sub hfu_int).sub hAz_int
  have hdual := measure_adjoint_duality hT_star.1 hA hAnorm hgradL hww_int
    aestronglyMeasurable_const (Mη := 0) (Eventually.of_forall fun _ ↦ by simp)
    hp_meas hz_cont hz_eq
  rw [hza, inner_zero_right, sub_zero] at hdual
  simp only [inner_zero_left, integral_zero, sub_zero] at hdual
  -- Compare `⟪p t, ww t⟫ + ⟪gradL t, z t⟫ ≤ Le t - L t (x_star t) (u_star t)` a.e. on `[a, T*]`.
  have hw_in_sub : ∀ᵐ t ∂volume.restrict (Icc a T_star), t ≤ T → w t ∈ U_set := by
    have hsub : Icc a T_star ∩ Iic T = Icc a (min T_star T) := by ext t; simp [and_assoc]
    change ∀ᵐ t ∂volume.restrict (Icc a T_star), t ∈ Iic T → w t ∈ U_set
    rw [← ae_restrict_iff' measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
      inter_comm, hsub]
    exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right (min_le_right _ _)) hw_in
  have hpoint : ∀ᵐ t ∂volume.restrict (Icc a T_star),
      ⟪p t, ww t⟫_ℝ + ⟪gradL t, z t⟫_ℝ ≤ Le t - L t (x_star t) (u_star t) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hxu_int, hH_bdd, hH0_conc, hH0_lip,
      hH0_super, hH_ae, hH_before, hw_in_sub]
      with t ht hi hb hc hl hs hHeq hbef hwt
    have hsup := convexOn_mem_clarkeSubdiff_le_sub (hc.neg) hl hi (hxe_in t ht) hs
    simp only [neg_apply, Pi.neg_apply, innerSL_apply_apply, neg_sub_neg] at hsup
    have hbound_e : ⟪p t, fe t⟫_ℝ - Le t ≤
        maximizedHamiltonian f L U_set t (xe t) (p t) := by
      by_cases htT : t ≤ T
      · simp only [fe, Le, xe, htT, ↓reduceIte]
        exact le_csSup (hb _ (by simpa [xe, htT] using hxe_in t ht)) ⟨w t, hwt htT, rfl⟩
      · simp only [fe, Le, htT, ↓reduceIte, inner_zero_right, zero_sub, neg_neg]
        exact hbef (xe t) (hxe_in t ht)
    dsimp only [pontryaginHamiltonian, ww, df, z] at hsup hHeq hbound_e ⊢
    simp only [inner_sub_right, inner_sub_left, ContinuousLinearMap.adjoint_inner_left, map_sub]
      at hsup hHeq hbound_e ⊢
    linarith [hbound_e, hsup, hHeq]
  obtain ⟨Mp, hMp⟩ := hp_meas.2.2.1
  have hp_ww_int : IntegrableOn (fun t ↦ ⟪p t, ww t⟫_ℝ) (Icc a T_star) :=
    (hww_int.norm.const_mul (max Mp 0)).mono' (aesm_inner hp_meas.1 hww_int.aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t ht).trans (le_max_left _ _)) (norm_nonneg _)))
  have hg_z_int : IntegrableOn (fun t ↦ ⟪gradL t, z t⟫_ℝ) (Icc a T_star) :=
    (hgradL.norm.mul_const (max Mz 0)).mono'
      (aesm_inner hgradL.aestronglyMeasurable (hz_cont.aestronglyMeasurable measurableSet_Icc))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_left ((hMz t ht).trans (le_max_left _ _)) (norm_nonneg _)))
  have hmain_int : ∫ t in a..T_star, (⟪p t, ww t⟫_ℝ + ⟪gradL t, z t⟫_ℝ) ≤
      ∫ t in a..T_star, (Le t - L t (x_star t) (u_star t)) := by
    rw [intervalIntegral.integral_of_le hT_star.1, intervalIntegral.integral_of_le hT_star.1]
    exact integral_mono_ae
      ((hp_ww_int.add hg_z_int).mono_set Ioc_subset_Icc_self)
      ((hLe_int.sub hLu_int).mono_set Ioc_subset_Icc_self)
      (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self hpoint)
  rw [intervalIntegral.integral_add
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT_star.1).mpr hp_ww_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT_star.1).mpr hg_z_int),
    intervalIntegral.integral_sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT_star.1).mpr hLe_int)
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hT_star.1).mpr hLu_int)] at hmain_int
  have htail : h_T * (T - T_star) + (∫ t in a..T, L t (x t) (w t)) -
      ∫ t in a..T_star, Le t ≥ ⟪p T_star, x T - xe T_star⟫_ℝ := by
    by_cases hle : T_star ≤ T
    · have hLe_eq : ∫ t in a..T_star, Le t = ∫ t in a..T_star, L t (x t) (w t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hT_star.1] at ht; simp [Le, ht.2.trans hle]
      have hxe_eq : xe T_star = x T_star := by simp [xe, hle]
      have hLw_i : IntervalIntegrable (fun t ↦ L t (x t) (w t)) volume a T :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT.1).mpr hLw_int
      have h1 := hLw_i.mono_set (by
        rw [uIcc_of_le hT_star.1, uIcc_of_le hT.1]; exact Icc_subset_Icc_right hle)
      have h2 := hLw_i.mono_set (by
        rw [uIcc_of_le hle, uIcc_of_le hT.1]; exact Icc_subset_Icc_left hT_star.1)
      have hfw_i : IntervalIntegrable (fun t ↦ f t (x t) (w t)) volume T_star T :=
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.1).mpr hfw_int).mono_set (by
          rw [uIcc_of_le hle, uIcc_of_le hT.1]; exact Icc_subset_Icc_left hT_star.1)
      have hdiff_x : x T - x T_star = ∫ t in T_star..T, f t (x t) (w t) := by
        have h1f := ((intervalIntegrable_iff_integrableOn_Icc_of_le hT.1).mpr hfw_int).mono_set (by
          rw [uIcc_of_le hT_star.1, uIcc_of_le hT.1]; exact Icc_subset_Icc_right hle)
        rw [hxw_int_eq T ⟨hT.1, le_rfl⟩, hxw_int_eq T_star ⟨hT_star.1, hle⟩,
          ← intervalIntegral.integral_add_adjacent_intervals h1f hfw_i]; abel
      have hcomm := (innerSL ℝ (p T_star)).integral_comp_comm
        (hfw_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hT_star.1 le_rfl)))
      simp only [innerSL_apply_apply] at hcomm
      rw [hLe_eq, hxe_eq, ← intervalIntegral.integral_add_adjacent_intervals h1 h2, hdiff_x,
        intervalIntegral.integral_of_le hle, intervalIntegral.integral_of_le hle, ← hcomm]
      have hpf_int : IntegrableOn (fun t ↦ ⟪p T_star, f t (x t) (w t)⟫_ℝ) (Ioc T_star T) :=
        ((hfw_int.mono_set (Ioc_subset_Icc_self.trans
          (Icc_subset_Icc hT_star.1 le_rfl))).norm.const_mul ‖p T_star‖).mono'
          (continuous_inner.comp_aestronglyMeasurable
            (aestronglyMeasurable_const.prodMk
              (hfw_int.mono_set (Ioc_subset_Icc_self.trans
                (Icc_subset_Icc hT_star.1 le_rfl))).aestronglyMeasurable))
          (Eventually.of_forall fun _ ↦ abs_real_inner_le_norm _ _)
      have hLw_tail : IntegrableOn (fun t ↦ L t (x t) (w t)) (Ioc T_star T) :=
        hLw_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc hT_star.1 le_rfl))
      have hconst_t : h_T * (T - T_star) = ∫ _ in Ioc T_star T, h_T := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hle), mul_comm]
      have hw_tail : ∀ᵐ t ∂volume.restrict (Ioc T_star T), w t ∈ U_set :=
        ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hT_star.1 le_rfl)) hw_in
      have hsub_t : 0 ≤ ∫ t in Ioc T_star T,
          (h_T - pontryaginHamiltonian f L t (x t) (w t) (p T_star)) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioc, hw_tail] with t ht hwt
        exact sub_nonneg.mpr (hH_after t ⟨ht.1.le, ht.2.trans hT.2⟩ (x t)
          (hxw_in t ⟨hT_star.1.trans ht.1.le, ht.2⟩) (w t) hwt)
      have heq_t : ∫ t in Ioc T_star T,
          (h_T - pontryaginHamiltonian f L t (x t) (w t) (p T_star)) =
          (∫ _ in Ioc T_star T, h_T) + (∫ t in Ioc T_star T, L t (x t) (w t)) -
            ∫ t in Ioc T_star T, ⟪p T_star, f t (x t) (w t)⟫_ℝ := by
        have hc_i : IntegrableOn (fun _ : ℝ ↦ h_T) (Ioc T_star T) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have hadd_i : IntegrableOn (fun t ↦ h_T + L t (x t) (w t)) (Ioc T_star T) :=
          hc_i.add hLw_tail
        rw [show (fun t ↦ h_T - pontryaginHamiltonian f L t (x t) (w t) (p T_star)) =
          fun t ↦ (h_T + L t (x t) (w t)) - ⟪p T_star, f t (x t) (w t)⟫_ℝ from
            funext fun t ↦ by simp only [pontryaginHamiltonian]; ring,
          integral_sub hadd_i hpf_int, integral_add hc_i hLw_tail]
      linarith [hsub_t, heq_t, hconst_t]
    · push Not at hle
      have hxe_eq : xe T_star = x T := by simp [xe, not_le.mpr hle]
      have hLe_i : IntervalIntegrable Le volume a T_star :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le hT_star.1).mpr hLe_int
      have h1 := hLe_i.mono_set (by
        rw [uIcc_of_le hT.1, uIcc_of_le hT_star.1]; exact Icc_subset_Icc_right hle.le)
      have h2 := hLe_i.mono_set (by
        rw [uIcc_of_le hle.le, uIcc_of_le hT_star.1]; exact Icc_subset_Icc_left hT.1)
      have hi1 : ∫ t in a..T, Le t = ∫ t in a..T, L t (x t) (w t) :=
        intervalIntegral.integral_congr fun t ht ↦ by
          rw [uIcc_of_le hT.1] at ht; simp [Le, ht.2]
      have hi2 : ∫ t in T..T_star, Le t = (-h_T) * (T_star - T) := by
        rw [intervalIntegral.integral_of_le hle.le]
        have : ∫ t in Ioc T T_star, Le t = ∫ _ in Ioc T T_star, (-h_T) :=
          setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by simp [Le, not_le.mpr ht.1]
        rw [this, setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hle.le), mul_comm]
      rw [hxe_eq, sub_self, inner_zero_right,
        ← intervalIntegral.integral_add_adjacent_intervals h1 h2,
        hi1, hi2]
      linarith
  have hsplit_p : ⟪p T_star, x T - x_star T_star⟫_ℝ =
      ⟪p T_star, x T - xe T_star⟫_ℝ + ⟪p T_star, z T_star⟫_ℝ := by
    rw [← inner_add_right]; congr 1; dsimp only [z]; abel
  rw [← hp_Tstar] at hdual
  linarith [hΦ_val, hsplit_p, htail, hdual, hmain_int]

end HilbertNonsmoothSufficiency

section BanachClarkeSufficiency

/-- **Banach-space Pontryagin Hamiltonian** for state space `E` and dual costate
`p : StrongDual ℝ E`: `H(t, x, u, p) = p (f t x u) - L t x u`. -/
def banachHamiltonian {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (t : ℝ) (x : E) (u : U)
    (p : StrongDual ℝ E) : ℝ :=
  p (f t x u) - L t x u

/-- **Banach-space maximized Hamiltonian** `H⁰(t, x, p) := sup_{v ∈ U_set} H(t, x, v, p)`. -/
def banachMaximizedHamiltonian {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (U_set : Set U) (t : ℝ) (x : E)
    (p : StrongDual ℝ E) : ℝ :=
  sSup ((fun v ↦ banachHamiltonian f L t x v p) '' U_set)

/-- **Banach-space backward `BV` measure-valued adjoint costate predicate** for a costate
`p : ℝ → StrongDual ℝ E`:
`p t = p_b + ∫ s in t..b, (p s ∘L A s - g s) - ∫ s in Ioc t b, η s ∂μ`. -/
def IsBanachMeasureAdjointCostate
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : ℝ → E →L[ℝ] E) (g : ℝ → StrongDual ℝ E) (p_b : StrongDual ℝ E)
    (μ : Measure ℝ) (η : ℝ → StrongDual ℝ E) (a b : ℝ)
    (p : ℝ → StrongDual ℝ E) : Prop :=
  AEStronglyMeasurable p (volume.restrict (Icc a b)) ∧
  AEStronglyMeasurable p (μ.restrict (Ioc a b)) ∧
  (∃ M : ℝ, ∀ t ∈ Icc a b, ‖p t‖ ≤ M) ∧
  ∀ t ∈ Icc a b,
    p t = p_b + (∫ s in t..b, ((p s).comp (A s) - g s)) - ∫ s in Ioc t b, η s ∂μ

/-- **13.17 Arbitrary real Banach-space Clarke–Arrow sufficient optimality theorem**
(`[clarke1990]`, `[vinter2000]`).
Requires **no inner-product structure** and **no finite-dimensionality** on the state space `E`,
and **no convexity** on the control set `U_set`. Pairs the state trajectory `x : ℝ → E` with a
bounded-variation dual-valued measure adjoint `p : ℝ → StrongDual ℝ E`. -/
@[main_result, folklore]
theorem banach_clarke_arrow_sufficient_optimality
    {E U : Type*} {r : ℕ} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b : ℝ} (hab : a ≤ b)
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (Φ : E → ℝ)
    (X_set : Set E) (U_set : Set U) (x₀ : E)
    (g_term : Fin r → E → ℝ) (ν : Fin r → ℝ) (hν_nn : ∀ j, 0 ≤ ν j)
    (h_path : ℝ → E → ℝ) (μ : Measure ℝ) [IsFiniteMeasure (μ.restrict (Ioc a b))]
    (η : ℝ → StrongDual ℝ E)
    {x_star : ℝ → E} {u_star : ℝ → U}
    (hx_init : x_star a = x₀)
    (hx_eq : ∀ t ∈ Icc a b, x_star t = x₀ + ∫ s in a..t, f s (x_star s) (u_star s))
    (hfu_int : IntegrableOn (fun s ↦ f s (x_star s) (u_star s)) (Icc a b))
    (hLu_int : IntegrableOn (fun s ↦ L s (x_star s) (u_star s)) (Icc a b))
    (hxu_cont : ContinuousOn x_star (Icc a b))
    (hxu_int : ∀ᵐ t ∂volume.restrict (Icc a b), x_star t ∈ interior X_set)
    (hxb_int : x_star b ∈ interior X_set)
    (hu_in : ∀ᵐ t ∂volume.restrict (Icc a b), u_star t ∈ U_set)
    (hΦ_conv : ConvexOn ℝ X_set Φ) (hΦ_lip : IsLocallyLipschitzAt Φ (x_star b))
    (ξ_Φ : StrongDual ℝ E) (hξ_Φ : ξ_Φ ∈ clarkeSubdiff Φ (x_star b))
    (hg_conv : ∀ j, ConvexOn ℝ X_set (g_term j))
    (hg_lip : ∀ j, IsLocallyLipschitzAt (g_term j) (x_star b))
    (ξ_g : Fin r → StrongDual ℝ E) (hξ_g : ∀ j, ξ_g j ∈ clarkeSubdiff (g_term j) (x_star b))
    (hgt_u_comp : ∀ j, ν j * g_term j (x_star b) = 0)
    (hhp_u_comp : ∫ s in Ioc a b, h_path s (x_star s) ∂μ = 0)
    (hhp_u_int : IntegrableOn (fun s ↦ h_path s (x_star s)) (Ioc a b) μ)
    (hη_m : AEStronglyMeasurable η (μ.restrict (Ioc a b)))
    {Mη : ℝ} (hη_b : ∀ᵐ s ∂μ.restrict (Ioc a b), ‖η s‖ ≤ Mη)
    (hη_sub : ∀ᵐ s ∂μ.restrict (Ioc a b), ∀ y ∈ X_set,
      η s (y - x_star s) ≤ h_path s y - h_path s (x_star s))
    {A : ℝ → E →L[ℝ] E} (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc a b))
    {g : ℝ → StrongDual ℝ E} (hg_int : IntegrableOn g (Icc a b))
    {p : ℝ → StrongDual ℝ E}
    (hp : IsBanachMeasureAdjointCostate A g (-(ξ_Φ + ∑ j, ν j • ξ_g j)) μ η a b p)
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ x ∈ X_set,
      BddAbove ((fun v ↦ banachHamiltonian f L t x v (p t)) '' U_set))
    (hH0_conc : ∀ᵐ t ∂volume.restrict (Icc a b),
      ConcaveOn ℝ X_set (fun x ↦ banachMaximizedHamiltonian f L U_set t x (p t)))
    (hH0_lip : ∀ᵐ t ∂volume.restrict (Icc a b),
      IsLocallyLipschitzAt (fun x ↦ -banachMaximizedHamiltonian f L U_set t x (p t)) (x_star t))
    (hH0_super : ∀ᵐ t ∂volume.restrict (Icc a b),
      -((p t).comp (A t) - g t) ∈
        clarkeSubdiff (fun x ↦ -banachMaximizedHamiltonian f L U_set t x (p t)) (x_star t))
    (hH_max : ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v ∈ U_set,
      banachHamiltonian f L t (x_star t) v (p t) ≤
        banachHamiltonian f L t (x_star t) (u_star t) (p t)) :
    ∀ {x : ℝ → E} {w : ℝ → U},
      x a = x₀ →
      (∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) (w s)) →
      IntegrableOn (fun s ↦ f s (x s) (w s)) (Icc a b) →
      IntegrableOn (fun s ↦ L s (x s) (w s)) (Icc a b) →
      ContinuousOn x (Icc a b) →
      (∀ t ∈ Icc a b, x t ∈ X_set) →
      (∀ᵐ t ∂volume.restrict (Icc a b), w t ∈ U_set) →
      (∀ j, g_term j (x b) ≤ 0) →
      (∀ s ∈ Ioc a b, h_path s (x s) ≤ 0) →
      IntegrableOn (fun s ↦ h_path s (x s)) (Ioc a b) μ →
      Φ (x_star b) + ∫ s in a..b, L s (x_star s) (u_star s) ≤
        Φ (x b) + ∫ s in a..b, L s (x s) (w s) := by
  intro x w hxw_init hxw_eq hfw_int hLw_int hxw_cont hy_in hw_in hgt_w hhp_w hhp_w_int
  let z : ℝ → E := fun t ↦ x t - x_star t
  let df : ℝ → E := fun t ↦ f t (x t) (w t) - f t (x_star t) (u_star t)
  let ww : ℝ → E := fun t ↦ df t - A t (z t)
  let dz : ℝ → E := fun t ↦ A t (z t) + ww t
  have hz_cont : ContinuousOn z (Icc a b) := hxw_cont.sub hxu_cont
  obtain ⟨Mz, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont
  obtain ⟨Mp, hMp⟩ := hp.2.2.1
  have hdz_eq : ∀ s, dz s = df s := fun s ↦ by dsimp only [dz, ww]; abel
  have hdz_int : IntegrableOn dz (Icc a b) := (hfw_int.sub hfu_int).congr_fun
    (fun s _ ↦ (hdz_eq s).symm) measurableSet_Icc
  have hza : z a = 0 := by simp [z, hxw_init, hx_init]
  have hz_int_eq : ∀ t ∈ Icc a b, z t = ∫ s in a..t, dz s := fun t ht ↦ by
    have h1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hfw_int.mono_set (Icc_subset_Icc_right ht.2))
    have h2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
      (hfu_int.mono_set (Icc_subset_Icc_right ht.2))
    simp only [hdz_eq, df]
    rw [intervalIntegral.integral_sub h1 h2]
    dsimp only [z]
    rw [hxw_eq t ht, hx_eq t ht]; abel
  have hAz_int : IntegrableOn (fun t ↦ A t (z t)) (Icc a b) :=
    (hAnorm.mul_const (max Mz 0)).mono'
      (aesm_clm hA (hz_cont.aestronglyMeasurable measurableSet_Icc))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ((hMz t ht).trans (le_max_left _ _)) (norm_nonneg _)))
  have hww_int : IntegrableOn ww (Icc a b) := (hfw_int.sub hfu_int).sub hAz_int
  let h_pg : ℝ → StrongDual ℝ E := fun s ↦ (p s).comp (A s) - g s
  have hcomp_m : AEStronglyMeasurable (fun s ↦ (p s).comp (A s)) (volume.restrict (Icc a b)) :=
    ((ContinuousLinearMap.compL ℝ E E ℝ).continuous₂.comp_aestronglyMeasurable
      (hp.1.prodMk hA))
  have hpg_int : IntegrableOn h_pg (Icc a b) :=
    ((hAnorm.mul_const (max Mp 0)).mono' hcomp_m
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          calc ‖(p s).comp (A s)‖ ≤ ‖p s‖ * ‖A s‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ max Mp 0 * ‖A s‖ := mul_le_mul_of_nonneg_right
                ((hMp s hs).trans (le_max_left _ _)) (norm_nonneg _)
            _ = ‖A s‖ * max Mp 0 := mul_comm _ _)).sub hg_int
  have hη_int : IntegrableOn η (Ioc a b) μ := Integrable.of_bound hη_m Mη hη_b
  -- Exact Banach duality via Fubini + evaluation CLM `ContinuousLinearMap.apply ℝ ℝ c`.
  let p_b : StrongDual ℝ E := -(ξ_Φ + ∑ j, ν j • ξ_g j)
  have hfub1 : ∫ t in Ioc a b, (∫ s in t..b, h_pg s) (dz t) =
      ∫ s in Ioc a b, h_pg s (z s) := by
    let F1 : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then h_pg q.2 (dz q.1) else 0
    have hF1_int : Integrable F1
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) := by
      have hprod_int : Integrable (fun q : ℝ × ℝ ↦ ‖h_pg q.2‖ * ‖dz q.1‖)
          ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
        (hdz_int.mono_set Ioc_subset_Icc_self).norm.mul_prod
          (hpg_int.mono_set Ioc_subset_Icc_self).norm
          |>.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
      refine hprod_int.mono' ?_ (Eventually.of_forall fun q ↦ ?_)
      · exact (aesm_clm
          (hpg_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_snd
          (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_fst).indicator
          (measurableSet_lt measurable_fst measurable_snd) |>.congr
          (Eventually.of_forall fun q ↦ by simp [F1, Set.indicator])
      · by_cases hlt : q.1 < q.2
        · simpa [F1, hlt] using ContinuousLinearMap.le_opNorm (h_pg q.2) (dz q.1)
        · simp [F1, hlt, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    have hL : ∫ t in Ioc a b, (∫ s in t..b, h_pg s) (dz t) =
        ∫ t in Ioc a b, ∫ s in Ioc a b, F1 (t, s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      rw [intervalIntegral.integral_of_le ht.2]
      have hcomm := (ContinuousLinearMap.apply ℝ ℝ (dz t)).integral_comp_comm
        (hpg_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl)))
      simp only [ContinuousLinearMap.apply_apply] at hcomm
      rw [← hcomm]
      have hind : (fun s ↦ F1 (t, s)) =ᵐ[volume.restrict (Ioc a b)]
          (Ioc t b).indicator (fun s ↦ h_pg s (dz t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hst : t < s
        · simp [F1, hst, indicator_of_mem (show s ∈ Ioc t b from ⟨hst, hs.2⟩)]
        · simp [F1, hst]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc,
        max_eq_left ht.1.le, min_self]
    have hR : ∫ s in Ioc a b, ∫ t in Ioc a b, F1 (t, s) =
        ∫ s in Ioc a b, h_pg s (z s) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hind : (fun t ↦ F1 (t, s)) =ᵐ[volume.restrict (Ioc a b)]
          (Ioo a s).indicator (fun t ↦ h_pg s (dz t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hts : t < s
        · simp [F1, hts, indicator_of_mem (show t ∈ Ioo a s from ⟨ht.1, hts⟩)]
        · simp [F1, hts]
      have hioo : Ioo a s ∩ Ioc a b = Ioo a s := by
        ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, h.2.le.trans hs.2⟩⟩
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, hioo,
        Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hcomm := (h_pg s).integral_comp_comm
        (hdz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
      rw [hcomm, ← intervalIntegral.integral_of_le hs.1.le,
        ← hz_int_eq s (Ioc_subset_Icc_self hs)]
    rw [hL, MeasureTheory.integral_integral_swap hF1_int, hR]
  have hfub2 : ∫ t in Ioc a b, (∫ s in Ioc t b, η s ∂μ) (dz t) =
      ∫ s in Ioc a b, η s (z s) ∂μ := by
    let F2 : ℝ × ℝ → ℝ := fun q ↦ if q.1 < q.2 then η q.2 (dz q.1) else 0
    have hF2_int : Integrable F2 ((volume.restrict (Ioc a b)).prod (μ.restrict (Ioc a b))) := by
      have hprod_int : Integrable (fun q : ℝ × ℝ ↦ ‖η q.2‖ * ‖dz q.1‖)
          ((volume.restrict (Ioc a b)).prod (μ.restrict (Ioc a b))) :=
        (hdz_int.mono_set Ioc_subset_Icc_self).norm.mul_prod hη_int.norm
          |>.congr (Eventually.of_forall fun _ ↦ mul_comm _ _)
      refine hprod_int.mono' ?_ (Eventually.of_forall fun q ↦ ?_)
      · exact (aesm_clm hη_m.comp_snd
          (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable.comp_fst).indicator
          (measurableSet_lt measurable_fst measurable_snd) |>.congr
          (Eventually.of_forall fun q ↦ by simp [F2, Set.indicator])
      · by_cases hlt : q.1 < q.2
        · simpa [F2, hlt] using ContinuousLinearMap.le_opNorm (η q.2) (dz q.1)
        · simp [F2, hlt, mul_nonneg (norm_nonneg _) (norm_nonneg _)]
    have hL : ∫ t in Ioc a b, (∫ s in Ioc t b, η s ∂μ) (dz t) =
        ∫ t in Ioc a b, ∫ s in Ioc a b, F2 (t, s) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      have hcomm := (ContinuousLinearMap.apply ℝ ℝ (dz t)).integral_comp_comm
        (hη_int.mono_set (Ioc_subset_Ioc_left ht.1.le))
      simp only [ContinuousLinearMap.apply_apply] at hcomm
      rw [← hcomm]
      have hind : (fun s ↦ F2 (t, s)) =ᵐ[μ.restrict (Ioc a b)]
          (Ioc t b).indicator (fun s ↦ η s (dz t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        by_cases hst : t < s
        · simp [F2, hst, indicator_of_mem (show s ∈ Ioc t b from ⟨hst, hs.2⟩)]
        · simp [F2, hst]
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioc,
        Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioc,
        max_eq_left ht.1.le, min_self]
    have hR : ∫ s in Ioc a b, (∫ t in Ioc a b, F2 (t, s)) ∂μ =
        ∫ s in Ioc a b, η s (z s) ∂μ := by
      refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
      have hind : (fun t ↦ F2 (t, s)) =ᵐ[volume.restrict (Ioc a b)]
          (Ioo a s).indicator (fun t ↦ η s (dz t)) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        by_cases hts : t < s
        · simp [F2, hts, indicator_of_mem (show t ∈ Ioo a s from ⟨ht.1, hts⟩)]
        · simp [F2, hts]
      have hioo : Ioo a s ∩ Ioc a b = Ioo a s := by
        ext t; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.1, h.2.le.trans hs.2⟩⟩
      rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo,
        Measure.restrict_restrict measurableSet_Ioo, hioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      have hcomm := (η s).integral_comp_comm
        (hdz_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right hs.2)))
      rw [hcomm, ← intervalIntegral.integral_of_le hs.1.le,
        ← hz_int_eq s (Ioc_subset_Icc_self hs)]
    rw [hL, MeasureTheory.integral_integral_swap hF2_int, hR]
  -- Assemble the Banach duality identity.
  have hp_dz_int : IntegrableOn (fun t ↦ p t (dz t)) (Ioc a b) :=
    ((hdz_int.mono_set Ioc_subset_Icc_self).norm.const_mul (max Mp 0)).mono'
      (aesm_clm (hp.1.mono_set Ioc_subset_Icc_self)
        (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have hp_Az_int : IntegrableOn (fun t ↦ p t (A t (z t))) (Ioc a b) :=
    ((hAz_int.mono_set Ioc_subset_Icc_self).norm.const_mul (max Mp 0)).mono'
      (aesm_clm (hp.1.mono_set Ioc_subset_Icc_self)
        (hAz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have hp_ww_int : IntegrableOn (fun t ↦ p t (ww t)) (Ioc a b) :=
    ((hww_int.mono_set Ioc_subset_Icc_self).norm.const_mul (max Mp 0)).mono'
      (aesm_clm (hp.1.mono_set Ioc_subset_Icc_self)
        (hww_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ((hMp t (Ioc_subset_Icc_self ht)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have hg_z_int : IntegrableOn (fun s ↦ g s (z s)) (Ioc a b) :=
    ((hg_int.mono_set Ioc_subset_Icc_self).norm.mul_const (max Mz 0)).mono'
      (aesm_clm (hg_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable
        ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ((hMz s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have h0i : IntegrableOn (fun t ↦ p_b (dz t)) (Ioc a b) :=
    ((hdz_int.mono_set Ioc_subset_Icc_self).norm.const_mul ‖p_b‖).mono'
      (aesm_clm aestronglyMeasurable_const
        (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (Eventually.of_forall fun t ↦ ContinuousLinearMap.le_opNorm _ _)
  have h1i : IntegrableOn (fun t ↦ (∫ s in t..b, h_pg s) (dz t)) (Ioc a b) :=
    ((hdz_int.mono_set Ioc_subset_Icc_self).norm.const_mul (∫ s in Icc a b, ‖h_pg s‖)).mono'
      (by
        have hi_u : IntegrableOn h_pg (uIcc a b) := by rwa [uIcc_of_le hab]
        have hi := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hpg_int
        have h2 : ContinuousOn (fun t ↦ ∫ s in a..t, h_pg s) (Icc a b) :=
          uIcc_of_le hab ▸ intervalIntegral.continuousOn_primitive_interval hi_u
        have hc : ContinuousOn (fun t ↦ ∫ s in t..b, h_pg s) (Icc a b) :=
          (continuousOn_const.sub h2).congr fun t ht ↦ by
            have hi1 := hi.mono_set (by
              rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc_right ht.2)
            have hi2 := hi.mono_set (by
              rw [uIcc_of_le ht.2, uIcc_of_le hab]; exact Icc_subset_Icc_left ht.1)
            exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals hi1 hi2)
        exact aesm_clm ((hc.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self)
          (hdz_int.mono_set Ioc_subset_Icc_self).aestronglyMeasurable)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          refine (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
          rw [intervalIntegral.integral_of_le ht.2]
          exact (norm_integral_le_integral_norm _).trans
            (setIntegral_mono_set hpg_int.norm (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (Eventually.of_forall (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht.1.le le_rfl)))))
  have h2i : IntegrableOn (fun t ↦ (∫ s in Ioc t b, η s ∂μ) (dz t)) (Ioc a b) := by
    refine ((h0i.add h1i).sub hp_dz_int).congr_fun (fun t ht ↦ ?_) measurableSet_Ioc
    simp only [Pi.sub_apply, Pi.add_apply]
    have hpt := hp.2.2.2 t (Ioc_subset_Icc_self ht)
    rw [hpt, sub_apply, add_apply]
    ring
  have hterm0 : ∫ t in Ioc a b, p_b (dz t) = p_b (z b) := by
    rw [p_b.integral_comp_comm (hdz_int.mono_set Ioc_subset_Icc_self),
      ← intervalIntegral.integral_of_le hab, ← hz_int_eq b ⟨hab, le_rfl⟩]
  have hdual : ∫ t in Ioc a b, p t (ww t) =
      p_b (z b) - (∫ s in Ioc a b, g s (z s)) - ∫ s in Ioc a b, η s (z s) ∂μ := by
    have hsplit_lhs : ∫ t in Ioc a b, p t (dz t) =
        (∫ t in Ioc a b, p t (A t (z t))) + ∫ t in Ioc a b, p t (ww t) := by
      rw [← integral_add hp_Az_int hp_ww_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ map_add (p t) _ _
    have hcongr_p : ∫ t in Ioc a b, p t (dz t) =
        ∫ t in Ioc a b, (p_b (dz t) + (∫ s in t..b, h_pg s) (dz t) -
          (∫ s in Ioc t b, η s ∂μ) (dz t)) :=
      setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ by
        rw [hp.2.2.2 t (Ioc_subset_Icc_self ht), sub_apply, add_apply]
    have hpg_split : ∫ s in Ioc a b, h_pg s (z s) =
        (∫ s in Ioc a b, p s (A s (z s))) - ∫ s in Ioc a b, g s (z s) := by
      rw [← integral_sub hp_Az_int hg_z_int]
      exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ rfl
    have h01i : IntegrableOn (fun t ↦ p_b (dz t) + (∫ s in t..b, h_pg s) (dz t)) (Ioc a b) :=
      h0i.add h1i
    rw [hcongr_p, integral_sub h01i h2i, integral_add h0i h1i, hterm0, hfub1, hfub2,
      hpg_split] at hsplit_lhs
    linarith
  -- Terminal & path inequalities via Clarke convex subgradients.
  have hΦ_le := convexOn_mem_clarkeSubdiff_le_sub hΦ_conv hΦ_lip hxb_int
    (hy_in b ⟨hab, le_rfl⟩) hξ_Φ
  have hg_le : ∀ j, ξ_g j (z b) ≤ g_term j (x b) - g_term j (x_star b) := fun j ↦
    convexOn_mem_clarkeSubdiff_le_sub (hg_conv j) (hg_lip j) hxb_int
      (hy_in b ⟨hab, le_rfl⟩) (hξ_g j)
  have hpb_le : -p_b (z b) ≤ (Φ (x b) - Φ (x_star b)) +
      ∑ j, ν j * (g_term j (x b) - g_term j (x_star b)) := by
    simp only [p_b, neg_apply, neg_neg, add_apply, _root_.sum_apply, smul_apply, smul_eq_mul]
    have hsum : ∑ j, ν j * ξ_g j (z b) ≤ ∑ j, ν j * (g_term j (x b) - g_term j (x_star b)) :=
      Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hg_le j) (hν_nn j)
    linarith
  have hgt_le : ∑ j, ν j * (g_term j (x b) - g_term j (x_star b)) ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦ by
      rw [mul_sub, hgt_u_comp j, sub_zero]
      exact mul_nonpos_of_nonneg_of_nonpos (hν_nn j) (hgt_w j)
  have hηz_int : IntegrableOn (fun s ↦ η s (z s)) (Ioc a b) μ :=
    (hη_int.norm.mul_const (max Mz 0)).mono'
      (aesm_clm hη_m
        ((hz_cont.aestronglyMeasurable measurableSet_Icc).mono_set Ioc_subset_Icc_self))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_left ((hMz s (Ioc_subset_Icc_self hs)).trans (le_max_left _ _))
              (norm_nonneg _)))
  have hηz_le : ∫ s in Ioc a b, η s (z s) ∂μ ≤ 0 := by
    have h1 : ∫ s in Ioc a b, η s (z s) ∂μ ≤
        ∫ s in Ioc a b, (h_path s (x s) - h_path s (x_star s)) ∂μ :=
      integral_mono_ae hηz_int (hhp_w_int.sub hhp_u_int)
        (by filter_upwards [ae_restrict_mem measurableSet_Ioc, hη_sub] with s hs hsub
            exact hsub _ (hy_in s (Ioc_subset_Icc_self hs)))
    have h2 : ∫ s in Ioc a b, (h_path s (x s) - h_path s (x_star s)) ∂μ =
        ∫ s in Ioc a b, h_path s (x s) ∂μ := by
      rw [integral_sub hhp_w_int hhp_u_int, hhp_u_comp, sub_zero]
    exact h1.trans (h2.le.trans (setIntegral_nonpos measurableSet_Ioc hhp_w))
  -- Integrate the Clarke–Arrow Hamiltonian inequality on `(a, b]`.
  have hpoint : ∀ᵐ t ∂volume.restrict (Ioc a b),
      p t (ww t) + g t (z t) ≤ L t (x t) (w t) - L t (x_star t) (u_star t) := by
    have hsub : Ioc a b ⊆ Icc a b := Ioc_subset_Icc_self
    filter_upwards [ae_restrict_mem measurableSet_Ioc,
      ae_restrict_of_ae_restrict_of_subset hsub hxu_int,
      ae_restrict_of_ae_restrict_of_subset hsub hu_in,
      ae_restrict_of_ae_restrict_of_subset hsub hw_in,
      ae_restrict_of_ae_restrict_of_subset hsub hH_bdd,
      ae_restrict_of_ae_restrict_of_subset hsub hH0_conc,
      ae_restrict_of_ae_restrict_of_subset hsub hH0_lip,
      ae_restrict_of_ae_restrict_of_subset hsub hH0_super,
      ae_restrict_of_ae_restrict_of_subset hsub hH_max]
      with t ht hi htu htw hb hc hl hs hmax
    have heq : banachHamiltonian f L t (x_star t) (u_star t) (p t) =
        banachMaximizedHamiltonian f L U_set t (x_star t) (p t) := by
      refine le_antisymm (le_csSup (hb _ (interior_subset hi)) ⟨u_star t, htu, rfl⟩) ?_
      exact csSup_le ⟨_, ⟨u_star t, htu, rfl⟩⟩ (by rintro _ ⟨v, hv, rfl⟩; exact hmax v hv)
    have hsup := convexOn_mem_clarkeSubdiff_le_sub (hc.neg) hl hi (hy_in t (hsub ht)) hs
    simp only [neg_apply, sub_apply, ContinuousLinearMap.comp_apply, Pi.neg_apply] at hsup
    have hy_le : banachHamiltonian f L t (x t) (w t) (p t) ≤
        banachMaximizedHamiltonian f L U_set t (x t) (p t) :=
      le_csSup (hb _ (hy_in t (hsub ht))) ⟨w t, htw, rfl⟩
    simp only [banachHamiltonian, ww, df, map_sub] at heq hy_le ⊢
    linarith
  have hint_le : (∫ t in Ioc a b, p t (ww t)) + (∫ t in Ioc a b, g t (z t)) ≤
      (∫ t in Ioc a b, L t (x t) (w t)) - ∫ t in Ioc a b, L t (x_star t) (u_star t) := by
    rw [← integral_add hp_ww_int hg_z_int,
      ← integral_sub (hLw_int.mono_set Ioc_subset_Icc_self) (hLu_int.mono_set Ioc_subset_Icc_self)]
    exact integral_mono_ae (hp_ww_int.add hg_z_int)
      ((hLw_int.mono_set Ioc_subset_Icc_self).sub (hLu_int.mono_set Ioc_subset_Icc_self)) hpoint
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
  linarith [hpb_le, hgt_le, hdual, hηz_le, hint_le]

end BanachClarkeSufficiency

end OptimizationDynamics.OptimalControl.NonsmoothSufficiency
