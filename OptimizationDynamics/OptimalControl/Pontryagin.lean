/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Variations
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Pontryagin Maximum Principle and Sufficient Optimality Conditions

This module formalizes roadmap items **13.16–13.17** for deterministic Bolza optimal control:

* **13.16** Pontryagin Maximum Principle: `pontryagin_maximum_principle_at` at every Lebesgue
  point `t₀ ∈ (a, b]` and `pontryagin_maximum_principle_ae` simultaneously a.e. on `[a, b]` for
  separable metrizable control spaces.
* **13.17** Sufficient optimality conditions: `mangasarian_sufficient_optimality` under joint
  concavity of the Pontryagin Hamiltonian on convex state-control constraints, and
  `arrow_sufficient_optimality` under concavity of the maximized Hamiltonian `maximizedHamiltonian`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology Metric
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section PontryaginMaximumPrinciple

/-- **13.16 Pontryagin Maximum Principle (pointwise at a Lebesgue point).**
For an optimal open-loop pair `(x*, u*)` minimizing the Bolza cost `Φ(x b) + ∫ a..b L t (x t) (u t)`
over admissible controls of `S`, if `p` satisfies the backward adjoint costate equation
`IsAdjointCostate A gradL (-gradΦ) S.a S.b p`, then at every Lebesgue time `t₀ ∈ (S.a, S.b]` and
target value `v : U` admissible on `(t₀ - r, t₀]`, `u*(t₀)` maximizes the Pontryagin Hamiltonian:
`H(t₀, x*(t₀), v, p(t₀)) ≤ H(t₀, x*(t₀), u*(t₀), p(t₀))`. -/
@[main_result, folklore]
theorem pontryagin_maximum_principle_at
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hopt : ∀ {w : ℝ → U} (hw : IsOpenLoopAdmissible S.admissible S.a S.b w),
      bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤
        bolzaCost L Φ S.a S.b (S.state x₀ hw) w)
    (gradΦ : H) (hΦ_deriv : HasFDerivAt Φ (innerSL ℝ gradΦ) (S.state x₀ hu S.b))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    (hf_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc S.a S.b), ∀ y,
      ‖y - S.state x₀ hu s‖ ≤ δ →
        ‖S.f s y (u s) - S.f s (S.state x₀ hu s) (u s) - A s (y - S.state x₀ hu s)‖ ≤
          η * ‖y - S.state x₀ hu s‖)
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    (hL_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc S.a S.b), ∀ y,
      ‖y - S.state x₀ hu s‖ ≤ δ →
        |L s y (u s) - L s (S.state x₀ hu s) (u s) - ⟪gradL s, y - S.state x₀ hu s⟫_ℝ| ≤
          η * ‖y - S.state x₀ hu s‖)
    (hL_meas : ∀ {y : ℝ → H} {w : ℝ → U}, ContinuousOn y (Icc S.a S.b) →
      IsOpenLoopAdmissible S.admissible S.a S.b w →
      AEStronglyMeasurable (fun s ↦ L s (y s) (w s)) (volume.restrict (Icc S.a S.b)))
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    {p : ℝ → H} (hp : IsAdjointCostate A gradL (-gradΦ) S.a S.b p)
    {t₀ r : ℝ} (ht₀ : t₀ ∈ Ioc S.a S.b) (hr : 0 < r) (har : S.a ≤ t₀ - r)
    {v : U} (hv_ad : ∀ t ∈ Ioc (t₀ - r) t₀, v ∈ S.admissible t)
    (hLv_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) v) (Icc (t₀ - r) t₀))
    {k_L : ℝ → ℝ} (hkL_int : IntegrableOn k_L (Icc (t₀ - r) t₀))
    (hkL_nn : ∀ᵐ s ∂volume.restrict (Icc (t₀ - r) t₀), 0 ≤ k_L s)
    (hL_lip : ∀ᵐ s ∂volume.restrict (Icc (t₀ - r) t₀), ∀ y,
      |L s y v - L s (S.state x₀ hu s) v| ≤ k_L s * ‖y - S.state x₀ hu s‖)
    (hf_leb : HasDerivAt
      (fun t ↦ ∫ s in (t₀ - r)..t, (S.f s (S.state x₀ hu s) v - S.f s (S.state x₀ hu s) (u s)))
      (S.f t₀ (S.state x₀ hu t₀) v - S.f t₀ (S.state x₀ hu t₀) (u t₀)) t₀)
    (hf_norm_leb : HasDerivAt
      (fun t ↦ ∫ s in (t₀ - r)..t, ‖S.f s (S.state x₀ hu s) v - S.f s (S.state x₀ hu s) (u s)‖)
      ‖S.f t₀ (S.state x₀ hu t₀) v - S.f t₀ (S.state x₀ hu t₀) (u t₀)‖ t₀)
    (hL_leb : HasDerivAt
      (fun t ↦ ∫ s in (t₀ - r)..t, (L s (S.state x₀ hu s) v - L s (S.state x₀ hu s) (u s)))
      (L t₀ (S.state x₀ hu t₀) v - L t₀ (S.state x₀ hu t₀) (u t₀)) t₀) :
    pontryaginHamiltonian S.f L t₀ (S.state x₀ hu t₀) v (p t₀) ≤
      pontryaginHamiltonian S.f L t₀ (S.state x₀ hu t₀) (u t₀) (p t₀) := by
  classical
  let x : ℝ → H := S.state x₀ hu
  have hx_cont : ContinuousOn x (Icc S.a S.b) := S.continuousOn_state x₀ hu
  let hne_r : IsOpenLoopAdmissible S.admissible S.a S.b (needleControl u t₀ r v) :=
    (openLoop_needle_admissible hu t₀ r fun t ht ↦ hv_ad t ht.2).1
  have hfv_int_r : IntegrableOn (fun s ↦ S.f s (x s) v) (Icc (t₀ - r) t₀) := by
    have hr_int := ((S.isCaratheodoryLipschitzOn hne_r).integrableOn_comp hx_cont).mono_set
      (Icc_subset_Icc har ht₀.2)
    have hr_ioc : IntegrableOn (fun s ↦ S.f s (x s) v) (Ioc (t₀ - r) t₀) := by
      refine (hr_int.mono_set Ioc_subset_Icc_self).congr_fun ?_ measurableSet_Ioc
      intro s hs; simp [needleControl, hs]
    exact hr_ioc.congr_set_ae Ioc_ae_eq_Icc.symm
  have hfu_int_r : IntegrableOn (fun s ↦ S.f s (x s) (u s)) (Icc (t₀ - r) t₀) :=
    ((S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont).mono_set
      (Icc_subset_Icc har ht₀.2)
  have hjump_df : IntervalIntegrable
      (fun s ↦ S.f s (x s) v - S.f s (x s) (u s)) volume (t₀ - r) t₀ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - r ≤ t₀)).mpr
      (hfv_int_r.sub hfu_int_r)
  have hjump_lim : Tendsto (fun ε ↦ ε⁻¹ • ∫ s in (t₀ - ε)..t₀,
      (S.f s (x s) v - S.f s (x s) (u s))) (𝓝[>] 0)
      (𝓝 (S.f t₀ (x t₀) v - S.f t₀ (x t₀) (u t₀))) :=
    tendsto_inv_smul_intervalIntegral_of_hasDerivAt hr le_rfl hjump_df hf_leb
  have hjump_norm_lim : Tendsto (fun ε ↦ ε⁻¹ * ∫ s in (t₀ - ε)..t₀,
      ‖S.f s (x s) v - S.f s (x s) (u s)‖) (𝓝[>] 0)
      (𝓝 ‖S.f t₀ (x t₀) v - S.f t₀ (x t₀) (u t₀)‖) := by
    simpa only [smul_eq_mul] using
      tendsto_inv_smul_intervalIntegral_of_hasDerivAt hr le_rfl hjump_df.norm hf_norm_leb
  have hjump_norm : ∃ C : ℝ, ∀ᶠ ε in 𝓝[>] 0,
      ∫ s in (t₀ - ε)..t₀, ‖S.f s (x s) v - S.f s (x s) (u s)‖ ≤ C * ε := by
    refine ⟨‖S.f t₀ (x t₀) v - S.f t₀ (x t₀) (u t₀)‖ + 1, ?_⟩
    have hball := hjump_norm_lim.eventually
      (gt_mem_nhds (by linarith : ‖S.f t₀ (x t₀) v - S.f t₀ (x t₀) (u t₀)‖ <
        ‖S.f t₀ (x t₀) v - S.f t₀ (x t₀) (u t₀)‖ + 1))
    filter_upwards [hball, self_mem_nhdsWithin] with ε hlt (hε_pos : 0 < ε)
    exact ((inv_mul_lt_iff₀ hε_pos).mp hlt).le.trans_eq (mul_comm _ _)
  let δx₀ : H := S.f t₀ (x t₀) v - S.f t₀ (x t₀) (u t₀)
  have hlin_car : ODE.IsCaratheodoryLipschitzOn (fun s y ↦ A s y + (0 : H)) t₀ S.b
      (fun s ↦ ‖A s‖) :=
    ODE.isCaratheodoryLipschitzOn_linear ht₀.2 (hA.mono_set (Icc_subset_Icc_left ht₀.1.le))
      (hAnorm.mono_set (Icc_subset_Icc_left ht₀.1.le)) integrableOn_zero
  let δx : ℝ → H := hlin_car.forwardSol δx₀
  have hδx_cont : ContinuousOn δx (Icc t₀ S.b) := hlin_car.continuousOn_forwardSol δx₀
  have hδx_sol : ∀ t ∈ Icc t₀ S.b, δx t = δx₀ + ∫ s in t₀..t, A s (δx s) := by
    intro t ht
    dsimp only [δx]
    simpa only [add_zero] using hlin_car.forwardSol_eq_add_intervalIntegral δx₀ t ht
  have hf_tay_post : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc t₀ S.b), ∀ y,
      ‖y - x s‖ ≤ δ → ‖S.f s y (u s) - S.f s (x s) (u s) - A s (y - x s)‖ ≤ η * ‖y - x s‖ := by
    intro η hη
    obtain ⟨δ, hδ_pos, hδ⟩ := hf_taylor η hη
    exact ⟨δ, hδ_pos, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀.1.le) hδ⟩
  obtain ⟨⟨M_all, hM_all_pos, hbound⟩, hunif⟩ :=
    needle_variation_estimates S x₀ hu ht₀ hr har hv_ad hA hAnorm hf_tay_post
      hjump_lim hjump_norm hδx_cont hδx_sol
  have hL_jump_lim : Tendsto (fun ε ↦ ε⁻¹ * ∫ s in (t₀ - ε)..t₀,
      (L s (x s) v - L s (x s) (u s))) (𝓝[>] 0)
      (𝓝 (L t₀ (x t₀) v - L t₀ (x t₀) (u t₀))) := by
    have hL_ii : IntervalIntegrable (fun s ↦ L s (x s) v - L s (x s) (u s)) volume (t₀ - r) t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - r ≤ t₀)).mpr
        (hLv_int.sub (hLu_int.mono_set (Icc_subset_Icc har ht₀.2)))
    simpa only [smul_eq_mul] using
      tendsto_inv_smul_intervalIntegral_of_hasDerivAt hr le_rfl hL_ii hL_leb
  have hΦ_lim : Tendsto (fun ε ↦ if hε : 0 < ε ∧ ε < r then
      ε⁻¹ * (Φ (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) S.b) - Φ (x S.b))
      else 0) (𝓝[>] 0) (𝓝 ⟪gradΦ, δx S.b⟫_ℝ) := by
    rw [Metric.tendsto_nhds]
    intro tol htol
    have hδ₁ := Asymptotics.isLittleO_iff.mp hΦ_deriv.isLittleO
      (show 0 < tol / (2 * M_all) by positivity)
    have hΦ_ball : ∀ᶠ y in 𝓝 (x S.b),
        |Φ y - Φ (x S.b) - ⟪gradΦ, y - x S.b⟫_ℝ| ≤ (tol / (2 * M_all)) * ‖y - x S.b‖ := by
      simpa only [innerSL_apply_apply, Real.norm_eq_abs] using hδ₁
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hΦ_ball
    let tol_g : ℝ := tol / (2 * (‖gradΦ‖ + 1))
    have htol_g : 0 < tol_g := by positivity
    have hunif_b := (Metric.tendstoUniformlyOn_iff.mp hunif) tol_g htol_g
    filter_upwards [hbound, Ioo_mem_nhdsGT (div_pos hδ₂_pos hM_all_pos), hunif_b]
      with ε ⟨hε_pos, hε_lt, hε_bd⟩ ⟨_, hε_δ⟩ h_unif
    have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
    let hne_ε := needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad
    let x_ε := S.state x₀ hne_ε
    have hb_mem : S.b ∈ Icc (t₀ - ε) S.b := ⟨by linarith [ht₀.2], le_rfl⟩
    have h_bd_b : ‖x_ε S.b - x S.b‖ ≤ M_all * ε := by
      have := hε_bd S.b hb_mem; simpa [hε, x_ε] using this
    have h_dist_b : dist (x_ε S.b) (x S.b) < δ₂ := by
      rw [dist_eq_norm]
      exact h_bd_b.trans_lt (by rw [mul_comm, ← lt_div_iff₀ hM_all_pos]; exact hε_δ)
    have h_tay_b := hδ₂ h_dist_b
    have h_dx_b : ‖ε⁻¹ • (x_ε S.b - x S.b) - δx S.b‖ < tol_g := by
      have htmp := h_unif S.b ⟨ht₀.2, le_rfl⟩
      rw [dite_eq_left_of_eq_true (eq_true hε)] at htmp
      simpa only [dist_eq_norm, norm_sub_rev, x_ε] using htmp
    rw [dite_eq_left_of_eq_true (eq_true hε), Real.dist_eq]
    have h_split : ε⁻¹ * (Φ (x_ε S.b) - Φ (x S.b)) - ⟪gradΦ, δx S.b⟫_ℝ =
        ε⁻¹ * (Φ (x_ε S.b) - Φ (x S.b) - ⟪gradΦ, x_ε S.b - x S.b⟫_ℝ) +
          ⟪gradΦ, ε⁻¹ • (x_ε S.b - x S.b) - δx S.b⟫_ℝ := by
      simp only [inner_sub_right, inner_smul_right]; ring
    rw [h_split]
    have ht1 : |ε⁻¹ * (Φ (x_ε S.b) - Φ (x S.b) - ⟪gradΦ, x_ε S.b - x S.b⟫_ℝ)| ≤ tol / 2 := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hε_pos.le)]
      calc ε⁻¹ * |Φ (x_ε S.b) - Φ (x S.b) - ⟪gradΦ, x_ε S.b - x S.b⟫_ℝ|
        _ ≤ ε⁻¹ * ((tol / (2 * M_all)) * ‖x_ε S.b - x S.b‖) :=
            mul_le_mul_of_nonneg_left h_tay_b (inv_nonneg.mpr hε_pos.le)
        _ ≤ ε⁻¹ * ((tol / (2 * M_all)) * (M_all * ε)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_bd_b (by positivity))
              (inv_nonneg.mpr hε_pos.le)
        _ = tol / 2 := by field_simp [hε_pos.ne', hM_all_pos.ne']
    have ht2 : |⟪gradΦ, ε⁻¹ • (x_ε S.b - x S.b) - δx S.b⟫_ℝ| < tol / 2 := by
      have h_in : |⟪gradΦ, ε⁻¹ • (x_ε S.b - x S.b) - δx S.b⟫_ℝ| ≤
          ‖gradΦ‖ * ‖ε⁻¹ • (x_ε S.b - x S.b) - δx S.b‖ :=
        abs_real_inner_le_norm gradΦ (ε⁻¹ • (x_ε S.b - x S.b) - δx S.b)
      calc |⟪gradΦ, ε⁻¹ • (x_ε S.b - x S.b) - δx S.b⟫_ℝ|
        _ ≤ ‖gradΦ‖ * ‖ε⁻¹ • (x_ε S.b - x S.b) - δx S.b‖ := h_in
        _ ≤ ‖gradΦ‖ * tol_g := mul_le_mul_of_nonneg_left h_dx_b.le (norm_nonneg _)
        _ < (‖gradΦ‖ + 1) * tol_g := by
            have : ‖gradΦ‖ < ‖gradΦ‖ + 1 := lt_add_one _
            exact mul_lt_mul_of_pos_right this htol_g
        _ = tol / 2 := by dsimp [tol_g]; field_simp
    exact (abs_add_le _ _).trans_lt (add_lt_add_of_le_of_lt ht1 ht2 |>.trans_eq (add_halves tol))
  have hL_post_lim : Tendsto (fun ε ↦ if hε : 0 < ε ∧ ε < r then
      ε⁻¹ * ∫ s in t₀..S.b,
        (L s (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) s) (u s) -
          L s (x s) (u s))
      else 0) (𝓝[>] 0) (𝓝 (∫ s in t₀..S.b, ⟪gradL s, δx s⟫_ℝ)) := by
    rw [Metric.tendsto_nhds]
    intro tol htol
    have hgradL_post : IntegrableOn gradL (Icc t₀ S.b) :=
      hgradL.mono_set (Icc_subset_Icc_left ht₀.1.le)
    let K_L : ℝ := ∫ s in t₀..S.b, ‖gradL s‖
    have hK_L_nn : 0 ≤ K_L := intervalIntegral.integral_nonneg ht₀.2 fun _ _ ↦ norm_nonneg _
    let η : ℝ := tol / (4 * (M_all + 1) * (S.b - t₀ + 1))
    have hbt1 : 0 < S.b - t₀ + 1 := by linarith [ht₀.2]
    have hη_pos : 0 < η := by positivity
    obtain ⟨δ, hδ_pos, hδ_tay⟩ := hL_taylor η hη_pos
    let tol_g : ℝ := tol / (2 * (K_L + 1))
    have htol_g : 0 < tol_g := by positivity
    have hunif_b := (Metric.tendstoUniformlyOn_iff.mp hunif) tol_g htol_g
    filter_upwards [hbound, Ioo_mem_nhdsGT (div_pos hδ_pos hM_all_pos), hunif_b]
      with ε ⟨hε_pos, hε_lt, hε_bd⟩ ⟨_, hε_δ⟩ h_unif
    have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
    let hne_ε := needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad
    let x_ε := S.state x₀ hne_ε
    have hMε_le : M_all * ε ≤ δ := by
      have := (lt_div_iff₀ hM_all_pos).mp hε_δ; linarith [mul_comm ε M_all]
    have hLu_post : IntegrableOn (fun s ↦ L s (x s) (u s)) (Icc t₀ S.b) :=
      hLu_int.mono_set (Icc_subset_Icc_left ht₀.1.le)
    have hLε_post_meas : AEStronglyMeasurable (fun s ↦ L s (x_ε s) (u s))
        (volume.restrict (Icc t₀ S.b)) :=
      (hL_meas (S.continuousOn_state x₀ hne_ε) hu).mono_set (Icc_subset_Icc_left ht₀.1.le)
    have hLdiff_ii : IntervalIntegrable (fun s ↦ L s (x_ε s) (u s) - L s (x s) (u s))
        volume t₀ S.b := by
      have h_bd_int : IntegrableOn (fun s ↦ ‖gradL s‖ * (M_all * ε) + η * (M_all * ε))
          (Icc t₀ S.b) :=
        (hgradL_post.norm.mul_const _).add (integrableOn_const (hs := measure_Icc_lt_top.ne))
      have hi_sub : IntegrableOn (fun s ↦ L s (x_ε s) (u s) - L s (x s) (u s)) (Icc t₀ S.b) := by
        refine h_bd_int.mono' (hLε_post_meas.sub hLu_post.aestronglyMeasurable) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀.1.le) hδ_tay,
          ae_restrict_mem measurableSet_Icc] with s hs_tay hs_mem
        have hsI : s ∈ Icc (t₀ - ε) S.b := ⟨by linarith [hs_mem.1], hs_mem.2⟩
        have h_x_bd : ‖x_ε s - x s‖ ≤ M_all * ε := by
          have := hε_bd s hsI; simpa [hε, x_ε] using this
        have htay := hs_tay (x_ε s) (h_x_bd.trans hMε_le)
        rw [Real.norm_eq_abs]
        calc |L s (x_ε s) (u s) - L s (x s) (u s)|
          _ ≤ |L s (x_ε s) (u s) - L s (x s) (u s) - ⟪gradL s, x_ε s - x s⟫_ℝ| +
                |⟪gradL s, x_ε s - x s⟫_ℝ| := by
              have htri := abs_add_le
                (L s (x_ε s) (u s) - L s (x s) (u s) - ⟪gradL s, x_ε s - x s⟫_ℝ)
                ⟪gradL s, x_ε s - x s⟫_ℝ
              rw [sub_add_cancel] at htri
              exact htri
          _ ≤ η * ‖x_ε s - x s‖ + ‖gradL s‖ * ‖x_ε s - x s‖ :=
              add_le_add htay (abs_real_inner_le_norm (gradL s) (x_ε s - x s))
          _ ≤ η * (M_all * ε) + ‖gradL s‖ * (M_all * ε) :=
              add_le_add (mul_le_mul_of_nonneg_left h_x_bd hη_pos.le)
                (mul_le_mul_of_nonneg_left h_x_bd (norm_nonneg _))
          _ = ‖gradL s‖ * (M_all * ε) + η * (M_all * ε) := by ring
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr hi_sub
    have hgradL_ii : IntervalIntegrable (fun s ↦ ⟪gradL s, δx s⟫_ℝ) volume t₀ S.b := by
      obtain ⟨Kδ, hKδ⟩ := isCompact_Icc.exists_bound_of_continuousOn hδx_cont.norm
      have hi : IntegrableOn (fun s ↦ ⟪gradL s, δx s⟫_ℝ) (Icc t₀ S.b) := by
        refine (hgradL_post.norm.mul_const Kδ).mono'
          (continuous_inner.comp_aestronglyMeasurable
            (hgradL_post.aestronglyMeasurable.prodMk
              (hδx_cont.aestronglyMeasurable measurableSet_Icc))) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
        exact (norm_inner_le_norm (gradL s) (δx s)).trans
          (mul_le_mul_of_nonneg_left (by simpa using hKδ s hs) (norm_nonneg _))
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr hi
    rw [dite_eq_left_of_eq_true (eq_true hε), Real.dist_eq]
    have hsm :
        ε⁻¹ * ∫ s in t₀..S.b, (L s (x_ε s) (u s) - L s (x s) (u s)) =
          ∫ s in t₀..S.b, ε⁻¹ • (L s (x_ε s) (u s) - L s (x s) (u s)) := by
      rw [← smul_eq_mul, ← intervalIntegral.integral_smul]
    change |(ε⁻¹ * ∫ s in t₀..S.b, (L s (x_ε s) (u s) - L s (x s) (u s))) -
        ∫ s in t₀..S.b, ⟪gradL s, δx s⟫_ℝ| < tol
    have hsm_ii : IntervalIntegrable
        (fun s ↦ ε⁻¹ • (L s (x_ε s) (u s) - L s (x s) (u s))) volume t₀ S.b :=
      hLdiff_ii.smul ε⁻¹
    rw [hsm, ← intervalIntegral.integral_sub hsm_ii hgradL_ii]
    have hgradL_norm_ii : IntervalIntegrable (fun s ↦ ‖gradL s‖ * tol_g) volume t₀ S.b :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr hgradL_post.norm).mul_const
        tol_g
    have hconst_ii : IntervalIntegrable (fun _ : ℝ ↦ η * M_all) volume t₀ S.b :=
      intervalIntegrable_const
    have hbd_ii : IntervalIntegrable (fun s ↦ η * M_all + ‖gradL s‖ * tol_g) volume t₀ S.b :=
      hconst_ii.add hgradL_norm_ii
    have hmono :
        ‖∫ s in t₀..S.b,
            (ε⁻¹ • (L s (x_ε s) (u s) - L s (x s) (u s)) - ⟪gradL s, δx s⟫_ℝ)‖ ≤
          ∫ s in t₀..S.b, (η * M_all + ‖gradL s‖ * tol_g) := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht₀.2 ?_ hbd_ii
      have h_ae_icc : ∀ᵐ s ∂volume, s ∈ Icc S.a S.b →
          ∀ y, ‖y - x s‖ ≤ δ →
            |L s y (u s) - L s (x s) (u s) - ⟪gradL s, y - x s⟫_ℝ| ≤ η * ‖y - x s‖ :=
        (ae_restrict_iff' measurableSet_Icc).mp hδ_tay
      filter_upwards [h_ae_icc] with s hs_tay hs_ioc
      have hs_icc : s ∈ Icc S.a S.b := ⟨le_trans ht₀.1.le hs_ioc.1.le, hs_ioc.2⟩
      have hsI : s ∈ Icc (t₀ - ε) S.b := ⟨by linarith [hs_ioc.1], hs_ioc.2⟩
      have h_x_bd : ‖x_ε s - x s‖ ≤ M_all * ε := by
        have := hε_bd s hsI; simpa [hε, x_ε] using this
      have htay := hs_tay hs_icc (x_ε s) (h_x_bd.trans hMε_le)
      have h_dx : ‖ε⁻¹ • (x_ε s - x s) - δx s‖ < tol_g := by
        have htmp := h_unif s ⟨hs_ioc.1.le, hs_ioc.2⟩
        rw [dite_eq_left_of_eq_true (eq_true hε)] at htmp
        simpa only [dist_eq_norm, norm_sub_rev, x_ε] using htmp
      have hsplit_s :
          ε⁻¹ • (L s (x_ε s) (u s) - L s (x s) (u s)) - ⟪gradL s, δx s⟫_ℝ =
            ε⁻¹ * (L s (x_ε s) (u s) - L s (x s) (u s) - ⟪gradL s, x_ε s - x s⟫_ℝ) +
              ⟪gradL s, ε⁻¹ • (x_ε s - x s) - δx s⟫_ℝ := by
        simp only [smul_eq_mul, inner_sub_right, inner_smul_right]; ring
      rw [Real.norm_eq_abs, hsplit_s]
      have ha :
          |ε⁻¹ * (L s (x_ε s) (u s) - L s (x s) (u s) - ⟪gradL s, x_ε s - x s⟫_ℝ)| ≤
            η * M_all := by
        rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hε_pos.le)]
        calc ε⁻¹ * |L s (x_ε s) (u s) - L s (x s) (u s) - ⟪gradL s, x_ε s - x s⟫_ℝ|
          _ ≤ ε⁻¹ * (η * ‖x_ε s - x s‖) :=
              mul_le_mul_of_nonneg_left htay (inv_nonneg.mpr hε_pos.le)
          _ ≤ ε⁻¹ * (η * (M_all * ε)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h_x_bd hη_pos.le)
                (inv_nonneg.mpr hε_pos.le)
          _ = η * M_all := by field_simp [hε_pos.ne']
      have hb : |⟪gradL s, ε⁻¹ • (x_ε s - x s) - δx s⟫_ℝ| ≤ ‖gradL s‖ * tol_g :=
        (abs_real_inner_le_norm (gradL s) (ε⁻¹ • (x_ε s - x s) - δx s)).trans
          (mul_le_mul_of_nonneg_left h_dx.le (norm_nonneg _))
      exact (abs_add_le _ _).trans (add_le_add ha hb)
    rw [intervalIntegral.integral_add hconst_ii hgradL_norm_ii,
      intervalIntegral.integral_const, intervalIntegral.integral_mul_const, smul_eq_mul] at hmono
    rw [Real.norm_eq_abs] at hmono
    have h1 : (S.b - t₀) * (η * M_all) < tol / 2 := by
      have hbt : 0 ≤ S.b - t₀ := sub_nonneg.mpr ht₀.2
      calc (S.b - t₀) * (η * M_all)
        _ ≤ (S.b - t₀ + 1) * (η * (M_all + 1)) := by
            gcongr <;> linarith [hM_all_pos, hη_pos]
        _ = tol / 4 := by
            dsimp [η]
            have h1' : M_all + 1 ≠ 0 := by linarith [hM_all_pos]
            have h2' : S.b - t₀ + 1 ≠ 0 := by linarith [ht₀.2]
            field_simp [h1', h2']
        _ < tol / 2 := by linarith
    have h2 : K_L * tol_g < tol / 2 := by
      calc K_L * tol_g
        _ < (K_L + 1) * tol_g := mul_lt_mul_of_pos_right (lt_add_one K_L) htol_g
        _ = tol / 2 := by dsimp [tol_g]; field_simp
    exact hmono.trans_lt (by linarith)
  have hL_mid_err : Tendsto (fun ε ↦ if hε : 0 < ε ∧ ε < r then
      ε⁻¹ * ∫ s in (t₀ - ε)..t₀,
        (L s (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) s) v -
          L s (x s) v)
      else 0) (𝓝[>] 0) (𝓝 0) := by
    have hk_tend : Tendsto (fun ε ↦ M_all * ∫ s in (t₀ - ε)..t₀, k_L s) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using
        tendsto_const_nhds.mul (tendsto_intervalIntegral_sub_left_zero hr le_rfl hkL_int)
    refine squeeze_zero_norm' ?_ hk_tend
    filter_upwards [hbound, Ioo_mem_nhdsGT hr] with ε ⟨hε_pos, hε_lt, hε_bd⟩ ⟨_, _⟩
    have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
    let hne_ε := needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad
    let x_ε := S.state x₀ hne_ε
    have hsub_icc : Icc (t₀ - ε) t₀ ⊆ Icc (t₀ - r) t₀ := Icc_subset_Icc_left (by linarith)
    have hLv_post_meas :
        AEStronglyMeasurable (fun s ↦ L s (x_ε s) v) (volume.restrict (Icc (t₀ - ε) t₀)) := by
      have ha_le : S.a ≤ t₀ - ε := by linarith
      have hm := (hL_meas (S.continuousOn_state x₀ hne_ε) hne_ε).mono_set
        (Icc_subset_Icc ha_le ht₀.2)
      have hm_ioc : AEStronglyMeasurable (fun s ↦ L s (x_ε s) v)
          (volume.restrict (Ioc (t₀ - ε) t₀)) := by
        refine (hm.mono_set Ioc_subset_Icc_self).congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs ↦ by dsimp only [x_ε]; simp [needleControl, hs]
      rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
      exact hm_ioc
    have hk_sub : IntegrableOn k_L (Icc (t₀ - ε) t₀) := hkL_int.mono_set hsub_icc
    have hbd_int : IntegrableOn (fun s ↦ k_L s * (M_all * ε)) (Icc (t₀ - ε) t₀) :=
      hk_sub.mul_const _
    have hdiff_int :
        IntegrableOn (fun s ↦ L s (x_ε s) v - L s (x s) v) (Icc (t₀ - ε) t₀) := by
      refine hbd_int.mono' (hLv_post_meas.sub (hLv_int.mono_set hsub_icc).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hL_lip,
        ae_restrict_of_ae_restrict_of_subset hsub_icc hkL_nn,
        ae_restrict_mem measurableSet_Icc] with s hs_lip hs_nn hs_mem
      have hsI : s ∈ Icc (t₀ - ε) S.b := ⟨hs_mem.1, hs_mem.2.trans ht₀.2⟩
      have h_x_bd : ‖x_ε s - x s‖ ≤ M_all * ε := by
        have := hε_bd s hsI; simpa [hε, x_ε] using this
      rw [Real.norm_eq_abs]
      exact (hs_lip (x_ε s)).trans (mul_le_mul_of_nonneg_left h_x_bd hs_nn)
    have hmono :
        ‖∫ s in (t₀ - ε)..t₀, (L s (x_ε s) v - L s (x s) v)‖ ≤
          ∫ s in (t₀ - ε)..t₀, k_L s * (M_all * ε) := by
      refine intervalIntegral.norm_integral_le_of_norm_le (by linarith) ?_
        ((intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hbd_int)
      have h_ae1 := (ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset hsub_icc hL_lip)
      have h_ae2 := (ae_restrict_iff' measurableSet_Icc).mp
        (ae_restrict_of_ae_restrict_of_subset hsub_icc hkL_nn)
      filter_upwards [h_ae1, h_ae2] with s hs_lip hs_nn hs_ioc
      have hs_icc : s ∈ Icc (t₀ - ε) t₀ := Ioc_subset_Icc_self hs_ioc
      have hsI : s ∈ Icc (t₀ - ε) S.b := ⟨hs_icc.1, hs_icc.2.trans ht₀.2⟩
      have h_x_bd : ‖x_ε s - x s‖ ≤ M_all * ε := by
        have := hε_bd s hsI; simpa [hε, x_ε] using this
      rw [Real.norm_eq_abs]
      exact (hs_lip hs_icc (x_ε s)).trans (mul_le_mul_of_nonneg_left h_x_bd (hs_nn hs_icc))
    rw [intervalIntegral.integral_mul_const] at hmono
    rw [Real.norm_eq_abs, dite_eq_left_of_eq_true (eq_true hε), abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hε_pos.le)]
    dsimp only [x_ε] at hmono
    calc ε⁻¹ * |∫ s in (t₀ - ε)..t₀, (L s (S.state x₀ hne_ε s) v - L s (x s) v)|
      _ ≤ ε⁻¹ * ((∫ s in (t₀ - ε)..t₀, k_L s) * (M_all * ε)) :=
          mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using hmono)
            (inv_nonneg.mpr hε_pos.le)
      _ = M_all * ∫ s in (t₀ - ε)..t₀, k_L s := by field_simp [hε_pos.ne']
  have hL_diff_lim : Tendsto (fun ε ↦ if hε : 0 < ε ∧ ε < r then
      ε⁻¹ * ((∫ s in S.a..S.b,
          L s (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) s)
            (needleControl u t₀ ε v s)) - ∫ s in S.a..S.b, L s (x s) (u s))
      else 0) (𝓝[>] 0)
      (𝓝 ((L t₀ (x t₀) v - L t₀ (x t₀) (u t₀)) + ∫ s in t₀..S.b, ⟪gradL s, δx s⟫_ℝ)) := by
    have hsum_lim : Tendsto (fun ε ↦
        (if hε : 0 < ε ∧ ε < r then
          ε⁻¹ * ∫ s in (t₀ - ε)..t₀,
            (L s (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) s) v -
              L s (x s) v)
          else 0) +
        (ε⁻¹ * ∫ s in (t₀ - ε)..t₀, (L s (x s) v - L s (x s) (u s))) +
        (if hε : 0 < ε ∧ ε < r then
          ε⁻¹ * ∫ s in t₀..S.b,
            (L s (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) s) (u s) -
              L s (x s) (u s))
          else 0)) (𝓝[>] 0)
        (𝓝 (0 + (L t₀ (x t₀) v - L t₀ (x t₀) (u t₀)) + ∫ s in t₀..S.b, ⟪gradL s, δx s⟫_ℝ)) :=
      (hL_mid_err.add hL_jump_lim).add hL_post_lim
    rw [zero_add] at hsum_lim
    refine hsum_lim.congr' ?_
    obtain ⟨δ₁, hδ₁_pos, hδ₁_tay⟩ := hL_taylor 1 zero_lt_one
    filter_upwards [hbound, Ioo_mem_nhdsGT (div_pos hδ₁_pos hM_all_pos)]
      with ε ⟨hε_pos, hε_lt, hε_bd⟩ ⟨_, hε_δ⟩
    have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
    let hne_ε := needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad
    let x_ε := S.state x₀ hne_ε
    let u_ε := needleControl u t₀ ε v
    have hMε_le : M_all * ε ≤ δ₁ := by
      have := (lt_div_iff₀ hM_all_pos).mp hε_δ; linarith [mul_comm ε M_all]
    have hpre_eq : EqOn x_ε x (Icc S.a (t₀ - ε)) := by
      have hmin : min S.b (t₀ - ε) = t₀ - ε := min_eq_right (by linarith [ht₀.2])
      simpa only [hmin] using S.controlToState_needle_eqOn_before x₀ hu t₀ ε
        (fun t ht ↦ hv_ad t ⟨by linarith [ht.2.1], ht.2.2⟩) hne_ε
    have hLpre_ii : IntervalIntegrable (fun s ↦ L s (x_ε s) (u_ε s)) volume S.a (t₀ - ε) := by
      have hi : IntegrableOn (fun s ↦ L s (x_ε s) (u_ε s)) (Icc S.a (t₀ - ε)) := by
        refine (hLu_int.mono_set (Icc_subset_Icc_right (by linarith [ht₀.2]))).congr_fun ?_
          measurableSet_Icc
        intro s hs
        have hnot : s ∉ Ioc (t₀ - ε) t₀ := fun h ↦ by linarith [h.1, hs.2]
        dsimp only [u_ε]
        rw [hpre_eq hs, (openLoop_needle_admissible hu t₀ ε
          (fun t ht ↦ hv_ad t ⟨by linarith [ht.2.1], ht.2.2⟩)).2 s hnot]
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith)).mpr hi
    have hLmid_v_ii : IntervalIntegrable (fun s ↦ L s (x_ε s) v) volume (t₀ - ε) t₀ := by
      have hsub_icc : Icc (t₀ - ε) t₀ ⊆ Icc (t₀ - r) t₀ := Icc_subset_Icc_left (by linarith)
      have ha_le : S.a ≤ t₀ - ε := by linarith
      have hm := (hL_meas (S.continuousOn_state x₀ hne_ε) hne_ε).mono_set
        (Icc_subset_Icc ha_le ht₀.2)
      have hm_ioc : AEStronglyMeasurable (fun s ↦ L s (x_ε s) v)
          (volume.restrict (Ioc (t₀ - ε) t₀)) := by
        refine (hm.mono_set Ioc_subset_Icc_self).congr ?_
        rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Ioc]
        exact Eventually.of_forall fun s hs ↦ by dsimp only [x_ε]; simp [needleControl, hs]
      have hbd : IntegrableOn (fun s ↦ |L s (x s) v| + k_L s * (M_all * ε)) (Icc (t₀ - ε) t₀) :=
        (hLv_int.mono_set hsub_icc).norm.add ((hkL_int.mono_set hsub_icc).mul_const _)
      have hi : IntegrableOn (fun s ↦ L s (x_ε s) v) (Icc (t₀ - ε) t₀) := by
        refine hbd.mono' (by rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact hm_ioc) ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub_icc hL_lip,
          ae_restrict_of_ae_restrict_of_subset hsub_icc hkL_nn,
          ae_restrict_mem measurableSet_Icc] with s hs_lip hs_nn hs_mem
        have hsI : s ∈ Icc (t₀ - ε) S.b := ⟨hs_mem.1, hs_mem.2.trans ht₀.2⟩
        have h_x_bd : ‖x_ε s - x s‖ ≤ M_all * ε := by
          have := hε_bd s hsI; simpa [hε, x_ε] using this
        rw [Real.norm_eq_abs]
        calc |L s (x_ε s) v|
          _ ≤ |L s (x_ε s) v - L s (x s) v| + |L s (x s) v| := by
              simpa [sub_add_cancel] using abs_add_le (L s (x_ε s) v - L s (x s) v) (L s (x s) v)
          _ ≤ k_L s * (M_all * ε) + |L s (x s) v| :=
              add_le_add ((hs_lip (x_ε s)).trans (mul_le_mul_of_nonneg_left h_x_bd hs_nn)) le_rfl
          _ = |L s (x s) v| + k_L s * (M_all * ε) := by ring
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr hi
    have hLmid_ii : IntervalIntegrable (fun s ↦ L s (x_ε s) (u_ε s)) volume (t₀ - ε) t₀ := by
      refine hLmid_v_ii.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc,
        uIoc_of_le (by linarith : t₀ - ε ≤ t₀)]
      exact Eventually.of_forall fun s hs ↦ by simp [u_ε, needleControl, hs]
    have hLpost_u_ii : IntervalIntegrable (fun s ↦ L s (x_ε s) (u s)) volume t₀ S.b := by
      have hgradL_post : IntegrableOn gradL (Icc t₀ S.b) :=
        hgradL.mono_set (Icc_subset_Icc_left ht₀.1.le)
      have hLu_post : IntegrableOn (fun s ↦ L s (x s) (u s)) (Icc t₀ S.b) :=
        hLu_int.mono_set (Icc_subset_Icc_left ht₀.1.le)
      have hm := (hL_meas (S.continuousOn_state x₀ hne_ε) hu).mono_set
        (Icc_subset_Icc_left ht₀.1.le)
      have hbd : IntegrableOn (fun s ↦ |L s (x s) (u s)| + (‖gradL s‖ + 1) * (M_all * ε))
          (Icc t₀ S.b) :=
        hLu_post.norm.add ((hgradL_post.norm.add (integrableOn_const
          (hs := measure_Icc_lt_top.ne))).mul_const _)
      have hi : IntegrableOn (fun s ↦ L s (x_ε s) (u s)) (Icc t₀ S.b) := by
        refine hbd.mono' hm ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left ht₀.1.le) hδ₁_tay,
          ae_restrict_mem measurableSet_Icc] with s hs_tay hs_mem
        have hsI : s ∈ Icc (t₀ - ε) S.b := ⟨by linarith [hs_mem.1], hs_mem.2⟩
        have h_x_bd : ‖x_ε s - x s‖ ≤ M_all * ε := by
          have := hε_bd s hsI; simpa [hε, x_ε] using this
        have htay := hs_tay (x_ε s) (h_x_bd.trans hMε_le)
        rw [Real.norm_eq_abs]
        calc |L s (x_ε s) (u s)|
          _ ≤ |L s (x_ε s) (u s) - L s (x s) (u s)| + |L s (x s) (u s)| := by
              simpa [sub_add_cancel] using
                abs_add_le (L s (x_ε s) (u s) - L s (x s) (u s)) (L s (x s) (u s))
          _ ≤ |L s (x_ε s) (u s) - L s (x s) (u s) - ⟪gradL s, x_ε s - x s⟫_ℝ| +
                |⟪gradL s, x_ε s - x s⟫_ℝ| + |L s (x s) (u s)| := by
              have htri := abs_add_le
                (L s (x_ε s) (u s) - L s (x s) (u s) - ⟪gradL s, x_ε s - x s⟫_ℝ)
                ⟪gradL s, x_ε s - x s⟫_ℝ
              rw [sub_add_cancel] at htri
              linarith
          _ ≤ 1 * ‖x_ε s - x s‖ + ‖gradL s‖ * ‖x_ε s - x s‖ + |L s (x s) (u s)| :=
              add_le_add (add_le_add htay (abs_real_inner_le_norm (gradL s) (x_ε s - x s))) le_rfl
          _ ≤ 1 * (M_all * ε) + ‖gradL s‖ * (M_all * ε) + |L s (x s) (u s)| :=
              add_le_add (add_le_add (mul_le_mul_of_nonneg_left h_x_bd zero_le_one)
                (mul_le_mul_of_nonneg_left h_x_bd (norm_nonneg _))) le_rfl
          _ = |L s (x s) (u s)| + (‖gradL s‖ + 1) * (M_all * ε) := by ring
      exact (intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.2).mpr hi
    have hLpost_ii : IntervalIntegrable (fun s ↦ L s (x_ε s) (u_ε s)) volume t₀ S.b := by
      refine hLpost_u_ii.congr_ae ?_
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_uIoc, uIoc_of_le ht₀.2]
      exact Eventually.of_forall fun s hs ↦ by
        have hnot : s ∉ Ioc (t₀ - ε) t₀ := fun h ↦ by linarith [h.2, hs.1]
        simp [u_ε, needleControl, hnot]
    have hu_all : IntervalIntegrable (fun s ↦ L s (x s) (u s)) volume S.a S.b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLu_int
    have ha_le_ε : S.a ≤ t₀ - ε := by linarith
    have hu_pre : IntervalIntegrable (fun s ↦ L s (x s) (u s)) volume S.a (t₀ - ε) :=
      hu_all.mono_set (uIcc_subset_uIcc_left
        (by rw [uIcc_of_le S.hab]; exact ⟨ha_le_ε, by linarith [ht₀.2]⟩))
    have hu_mid : IntervalIntegrable (fun s ↦ L s (x s) (u s)) volume (t₀ - ε) t₀ :=
      hu_all.mono_set (uIcc_subset_uIcc
        (by rw [uIcc_of_le S.hab]; exact ⟨ha_le_ε, by linarith [ht₀.2]⟩)
        (by rw [uIcc_of_le S.hab]; exact ⟨ht₀.1.le, ht₀.2⟩))
    have hu_post : IntervalIntegrable (fun s ↦ L s (x s) (u s)) volume t₀ S.b :=
      hu_all.mono_set (uIcc_subset_uIcc_right
        (by rw [uIcc_of_le S.hab]; exact ⟨ht₀.1.le, ht₀.2⟩))
    have hv_mid : IntervalIntegrable (fun s ↦ L s (x s) v) volume (t₀ - ε) t₀ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith : t₀ - ε ≤ t₀)).mpr
        (hLv_int.mono_set (Icc_subset_Icc_left (by linarith)))
    have hε_split1 := intervalIntegral.integral_add_adjacent_intervals hLpre_ii hLmid_ii
    have hε_split2 := intervalIntegral.integral_add_adjacent_intervals
      (hLpre_ii.trans hLmid_ii) hLpost_ii
    have hu_split1 := intervalIntegral.integral_add_adjacent_intervals hu_pre hu_mid
    have hu_split2 := intervalIntegral.integral_add_adjacent_intervals (hu_pre.trans hu_mid) hu_post
    have heq_pre : (∫ s in S.a..(t₀ - ε), L s (x_ε s) (u_ε s)) =
        ∫ s in S.a..(t₀ - ε), L s (x s) (u s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le (by linarith)] at hs
      have hnot : s ∉ Ioc (t₀ - ε) t₀ := fun h ↦ by linarith [h.1, hs.2]
      dsimp only [u_ε]
      rw [hpre_eq hs, (openLoop_needle_admissible hu t₀ ε
        (fun t ht ↦ hv_ad t ⟨by linarith [ht.2.1], ht.2.2⟩)).2 s hnot]
    have heq_mid : (∫ s in (t₀ - ε)..t₀, L s (x_ε s) (u_ε s)) =
        ∫ s in (t₀ - ε)..t₀, L s (x_ε s) v := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le (by linarith : t₀ - ε ≤ t₀)] at hs
      dsimp only [x_ε, u_ε]
      simp [needleControl, hs]
    have heq_post : (∫ s in t₀..S.b, L s (x_ε s) (u_ε s)) =
        ∫ s in t₀..S.b, L s (x_ε s) (u s) := by
      refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
      rw [uIoc_of_le ht₀.2] at hs
      have hnot : s ∉ Ioc (t₀ - ε) t₀ := fun h ↦ by linarith [h.2, hs.1]
      dsimp only [x_ε, u_ε]
      simp [needleControl, hnot]
    simp only [dite_eq_left_of_eq_true (eq_true hε)]
    have hsub_mid1 := intervalIntegral.integral_sub hLmid_v_ii hv_mid
    have hsub_mid2 := intervalIntegral.integral_sub hv_mid hu_mid
    have hsub_post := intervalIntegral.integral_sub hLpost_u_ii hu_post
    change (ε⁻¹ * ∫ s in (t₀ - ε)..t₀, (L s (x_ε s) v - L s (x s) v)) +
        (ε⁻¹ * ∫ s in (t₀ - ε)..t₀, (L s (x s) v - L s (x s) (u s))) +
        (ε⁻¹ * ∫ s in t₀..S.b, (L s (x_ε s) (u s) - L s (x s) (u s))) =
      ε⁻¹ * ((∫ s in S.a..S.b, L s (x_ε s) (u_ε s)) - ∫ s in S.a..S.b, L s (x s) (u s))
    rw [← hε_split2, ← hε_split1, ← hu_split2, ← hu_split1, heq_pre, heq_mid, heq_post,
      hsub_mid1, hsub_mid2, hsub_post]
    ring
  have hbolza_lim : Tendsto (fun ε ↦ if hε : 0 < ε ∧ ε < r then
      ε⁻¹ * (bolzaCost L Φ S.a S.b
          (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad))
          (needleControl u t₀ ε v) -
        bolzaCost L Φ S.a S.b x u)
      else 0) (𝓝[>] 0)
      (𝓝 (⟪gradΦ, δx S.b⟫_ℝ +
        ((L t₀ (x t₀) v - L t₀ (x t₀) (u t₀)) + ∫ s in t₀..S.b, ⟪gradL s, δx s⟫_ℝ))) := by
    refine (hΦ_lim.add hL_diff_lim).congr fun ε ↦ ?_
    by_cases hε : 0 < ε ∧ ε < r
    · simp only [dite_eq_left_of_eq_true (eq_true hε), bolzaCost]; ring
    · simp only [dite_eq_right_of_eq_false (eq_false hε), add_zero]
  have h_nn : ∀ᶠ ε in 𝓝[>] 0, 0 ≤ if hε : 0 < ε ∧ ε < r then
      ε⁻¹ * (bolzaCost L Φ S.a S.b
          (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad))
          (needleControl u t₀ ε v) -
        bolzaCost L Φ S.a S.b x u)
      else 0 := by
    filter_upwards [Ioo_mem_nhdsGT hr] with ε ⟨hε_pos, hε_lt⟩
    have hε : 0 < ε ∧ ε < r := ⟨hε_pos, hε_lt⟩
    rw [dite_eq_left_of_eq_true (eq_true hε)]
    have hopt_ε := hopt (needle_admissible_of_lt S hu har ht₀.2 hε_lt hv_ad)
    exact mul_nonneg (inv_nonneg.mpr hε_pos.le) (sub_nonneg.mpr hopt_ε)
  have h_lim_nn : 0 ≤ ⟪gradΦ, δx S.b⟫_ℝ +
      ((L t₀ (x t₀) v - L t₀ (x t₀) (u t₀)) + ∫ s in t₀..S.b, ⟪gradL s, δx s⟫_ℝ) :=
    ge_of_tendsto hbolza_lim h_nn
  have hdual : inner ℝ (p S.b) (δx S.b) - inner ℝ (p t₀) (δx t₀) =
      ∫ s in t₀..S.b, (inner ℝ (p s) (0 : H) - inner ℝ (-gradL s) (δx s)) := by
    have hsub : Icc t₀ S.b ⊆ Icc S.a S.b := Icc_subset_Icc_left ht₀.1.le
    refine ODE.inner_adjoint_sub_eq_integral ht₀.2
      (hA.mono_set hsub) (hAnorm.mono_set hsub) integrableOn_zero
      (hgradL.mono_set hsub).neg hδx_cont (hp.1.mono hsub)
      (fun t ht ↦ by simpa only [hδx_sol t₀ ⟨le_rfl, ht₀.2⟩,
        intervalIntegral.integral_same, add_zero] using hδx_sol t ht)
      fun t ht ↦ ?_
    have hpb : p S.b = -gradΦ := by
      simpa only [intervalIntegral.integral_same, add_zero] using hp.2 S.b ⟨S.hab, le_rfl⟩
    rw [hpb]
    simpa only [sub_eq_add_neg] using hp.2 t (hsub ht)
  have hpb : p S.b = -gradΦ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hp.2 S.b ⟨S.hab, le_rfl⟩
  have hδx_init : δx t₀ = δx₀ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hδx_sol t₀ ⟨le_rfl, ht₀.2⟩
  simp only [hpb, hδx_init, inner_neg_left, inner_zero_right, zero_sub, neg_neg] at hdual
  have hH_ge : 0 ≤ -⟪p t₀, δx₀⟫_ℝ + (L t₀ (x t₀) v - L t₀ (x t₀) (u t₀)) := by linarith
  simp only [pontryaginHamiltonian, δx₀, inner_sub_right] at hH_ge ⊢
  linarith

/-- **13.16 Pontryagin Maximum Principle (simultaneous almost-everywhere form).**
For an optimal open-loop pair `(x*, u*)` on `[S.a, S.b]` with control values in a constant
separable topological control set `U_set`, if `S.f` and `L` are continuous on `U_set` at a.e.
time, then at almost every `t ∈ [S.a, S.b]`, `u*(t)` simultaneously maximizes
`v ↦ H(t, x*(t), v, p(t))` over all `v ∈ U_set`. -/
@[main_result, folklore]
theorem pontryagin_maximum_principle_ae
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [TopologicalSpace U] [SecondCountableTopology U] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ) (U_set : Set U)
    (hU_adm : ∀ v ∈ U_set, ∀ t ∈ Icc S.a S.b, v ∈ S.admissible t)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hopt : ∀ {w : ℝ → U} (hw : IsOpenLoopAdmissible S.admissible S.a S.b w),
      bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤
        bolzaCost L Φ S.a S.b (S.state x₀ hw) w)
    (gradΦ : H) (hΦ_deriv : HasFDerivAt Φ (innerSL ℝ gradΦ) (S.state x₀ hu S.b))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    (hf_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc S.a S.b), ∀ y,
      ‖y - S.state x₀ hu s‖ ≤ δ →
        ‖S.f s y (u s) - S.f s (S.state x₀ hu s) (u s) - A s (y - S.state x₀ hu s)‖ ≤
          η * ‖y - S.state x₀ hu s‖)
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    (hL_taylor : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc S.a S.b), ∀ y,
      ‖y - S.state x₀ hu s‖ ≤ δ →
        |L s y (u s) - L s (S.state x₀ hu s) (u s) - ⟪gradL s, y - S.state x₀ hu s⟫_ℝ| ≤
          η * ‖y - S.state x₀ hu s‖)
    (hL_meas : ∀ {y : ℝ → H} {w : ℝ → U}, ContinuousOn y (Icc S.a S.b) →
      IsOpenLoopAdmissible S.admissible S.a S.b w →
      AEStronglyMeasurable (fun s ↦ L s (y s) (w s)) (volume.restrict (Icc S.a S.b)))
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    (hLv_int : ∀ v ∈ U_set, IntegrableOn (fun s ↦ L s (S.state x₀ hu s) v) (Icc S.a S.b))
    (hL_lip : ∀ v ∈ U_set, ∃ k_L : ℝ → ℝ, IntegrableOn k_L (Icc S.a S.b) ∧
      (∀ᵐ s ∂volume.restrict (Icc S.a S.b), 0 ≤ k_L s) ∧
      (∀ᵐ s ∂volume.restrict (Icc S.a S.b), ∀ y,
        |L s y v - L s (S.state x₀ hu s) v| ≤ k_L s * ‖y - S.state x₀ hu s‖))
    (hf_cont : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ContinuousOn (fun v ↦ S.f t (S.state x₀ hu t) v) U_set)
    (hL_cont : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ContinuousOn (fun v ↦ L t (S.state x₀ hu t) v) U_set)
    {p : ℝ → H} (hp : IsAdjointCostate A gradL (-gradΦ) S.a S.b p) :
    ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ v ∈ U_set,
      pontryaginHamiltonian S.f L t (S.state x₀ hu t) v (p t) ≤
        pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t) := by
  classical
  rcases eq_or_lt_of_le S.hab with hab_eq | hab_lt
  · have hzero : volume.restrict (Icc S.a S.b) = 0 :=
      Measure.restrict_eq_zero.mpr (by rw [hab_eq, Icc_self, Real.volume_singleton])
    simp [hzero]
  obtain ⟨D, hD_count, hDU, hU_clos⟩ := TopologicalSpace.exists_countable_dense_subset U_set
  let x : ℝ → H := S.state x₀ hu
  have hx_cont : ContinuousOn x (Icc S.a S.b) := S.continuousOn_state x₀ hu
  have hD_ae : ∀ v ∈ D, ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      pontryaginHamiltonian S.f L t (x t) v (p t) ≤
        pontryaginHamiltonian S.f L t (x t) (u t) (p t) := by
    intro v hvD
    have hvU : v ∈ U_set := hDU hvD
    obtain ⟨k_L, hkL_int, hkL_nn, hkL_lip⟩ := hL_lip v hvU
    have hw_adm : IsOpenLoopAdmissible S.admissible S.a S.b (fun _ ↦ v) :=
      ⟨measurable_const, ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hU_adm v hvU t ht⟩
    have hfv_int : IntegrableOn (fun s ↦ S.f s (x s) v) (Icc S.a S.b) :=
      (S.isCaratheodoryLipschitzOn hw_adm).integrableOn_comp hx_cont
    have hfu_int : IntegrableOn (fun s ↦ S.f s (x s) (u s)) (Icc S.a S.b) :=
      (S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont
    have hdf_ii : IntervalIntegrable (fun s ↦ S.f s (x s) v - S.f s (x s) (u s))
        volume S.a S.b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab_lt.le).mpr (hfv_int.sub hfu_int)
    have hdL_ii : IntervalIntegrable (fun s ↦ L s (x s) v - L s (x s) (u s))
        volume S.a S.b :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab_lt.le).mpr
        ((hLv_int v hvU).sub hLu_int)
    have hne_a : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), t ≠ S.a := by
      rw [ae_iff]; simp [measure_singleton]
    have h_ld1 := Filter.Eventually.filter_mono (ae_restrict_le (s := Icc S.a S.b))
      hdf_ii.ae_hasDerivAt_integral
    have h_ld2 := Filter.Eventually.filter_mono (ae_restrict_le (s := Icc S.a S.b))
      hdf_ii.norm.ae_hasDerivAt_integral
    have h_ld3 := Filter.Eventually.filter_mono (ae_restrict_le (s := Icc S.a S.b))
      hdL_ii.ae_hasDerivAt_integral
    filter_upwards [ae_restrict_mem measurableSet_Icc, hne_a, h_ld1, h_ld2, h_ld3]
      with t ht_icc ht_ne h1 h2 h3
    have ht_ioc : t ∈ Ioc S.a S.b := ⟨lt_of_le_of_ne ht_icc.1 ht_ne.symm, ht_icc.2⟩
    have hr : 0 < t - S.a := sub_pos.mpr ht_ioc.1
    have har : S.a ≤ t - (t - S.a) := by linarith
    have htr : t - (t - S.a) = S.a := by ring
    have ha_uicc : S.a ∈ uIcc S.a S.b := by rw [uIcc_of_le hab_lt.le]; exact ⟨le_rfl, hab_lt.le⟩
    have ht_uicc : t ∈ uIcc S.a S.b := by rw [uIcc_of_le hab_lt.le]; exact ht_icc
    have h1' : HasDerivAt (fun τ ↦ ∫ s in (t - (t - S.a))..τ, (S.f s (x s) v - S.f s (x s) (u s)))
        (S.f t (x t) v - S.f t (x t) (u t)) t := by
      simpa only [htr] using h1 ht_uicc S.a ha_uicc
    have h2' : HasDerivAt (fun τ ↦ ∫ s in (t - (t - S.a))..τ,
        ‖S.f s (x s) v - S.f s (x s) (u s)‖)
        ‖S.f t (x t) v - S.f t (x t) (u t)‖ t := by
      simpa only [htr] using h2 ht_uicc S.a ha_uicc
    have h3' : HasDerivAt (fun τ ↦ ∫ s in (t - (t - S.a))..τ, (L s (x s) v - L s (x s) (u s)))
        (L t (x t) v - L t (x t) (u t)) t := by
      simpa only [htr] using h3 ht_uicc S.a ha_uicc
    have hsub_icc : Icc (t - (t - S.a)) t ⊆ Icc S.a S.b := Icc_subset_Icc har ht_icc.2
    exact pontryagin_maximum_principle_at S x₀ L Φ hu hopt gradΦ hΦ_deriv hA hAnorm hf_taylor
      hgradL hL_taylor hL_meas hLu_int hp ht_ioc hr har
      (fun s hs ↦ hU_adm v hvU s (hsub_icc (Ioc_subset_Icc_self hs)))
      ((hLv_int v hvU).mono_set hsub_icc) (hkL_int.mono_set hsub_icc)
      (ae_restrict_of_ae_restrict_of_subset hsub_icc hkL_nn)
      (ae_restrict_of_ae_restrict_of_subset hsub_icc hkL_lip) h1' h2' h3'
  have hD_all : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ v ∈ D,
      pontryaginHamiltonian S.f L t (x t) v (p t) ≤
        pontryaginHamiltonian S.f L t (x t) (u t) (p t) :=
    (ae_ball_iff hD_count).mpr hD_ae
  filter_upwards [hD_all, hf_cont, hL_cont] with t htD hft hLt v hvU
  have hH_cont : ContinuousOn (fun w ↦ pontryaginHamiltonian S.f L t (x t) w (p t)) U_set := by
    change ContinuousOn (fun w ↦ ⟪p t, S.f t (x t) w⟫_ℝ - L t (x t) w) U_set
    exact (continuousOn_const.inner hft).sub hLt
  have hv_clos : v ∈ closure D := hU_clos hvU
  have hlim_seq : ∃ w : ℕ → U, (∀ n, w n ∈ D) ∧ Tendsto w atTop (𝓝 v) :=
    mem_closure_iff_seq_limit.mp hv_clos
  obtain ⟨w, hwD, hw_lim⟩ := hlim_seq
  have hw_within : Tendsto w atTop (𝓝[U_set] v) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within w hw_lim
      (Eventually.of_forall fun n ↦ hDU (hwD n))
  exact le_of_tendsto ((hH_cont v hvU).tendsto.comp hw_within)
    (Eventually.of_forall fun n ↦ htD (w n) (hwD n))

end PontryaginMaximumPrinciple

section SufficientOptimality

/-- First-order tangent inequality for a convex function with a Fréchet derivative:
`D f x (y - x) ≤ f y - f x`. -/
private theorem convexOn_hasFDerivAt_le_sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x y : E} {D : E →L[ℝ] ℝ}
    (hconv : ConvexOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hf : HasFDerivAt f D x) :
    D (y - x) ≤ f y - f x := by
  have hderiv : HasDerivAt (fun τ : ℝ ↦ f (x + τ • (y - x))) (D (y - x)) 0 := by
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • (y - x)) (y - x) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (y - x)).const_add x
    have hf0 : HasFDerivAt f D (x + (0 : ℝ) • (y - x)) := by
      simpa only [zero_smul, add_zero] using hf
    exact hf0.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (f (x + τ • (y - x)) - f x)) (𝓝[>] 0)
      (𝓝 (D (y - x))) := by
    simpa only [slope_def_field, zero_add, sub_zero, zero_smul, add_zero, smul_eq_mul,
      div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
  refine le_of_tendsto htend ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ ⟨hτ0, hτ1⟩
  have hcomb : x + τ • (y - x) = (1 - τ) • x + τ • y := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hle := hconv.2 hx hy (sub_nonneg.mpr hτ1.le) hτ0.le (by ring)
  rw [← hcomb, smul_eq_mul, smul_eq_mul] at hle
  have hdiff : f (x + τ • (y - x)) - f x ≤ τ * (f y - f x) := by linarith
  calc τ⁻¹ * (f (x + τ • (y - x)) - f x)
    _ ≤ τ⁻¹ * (τ * (f y - f x)) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hτ0.le)
    _ = f y - f x := by field_simp [hτ0.ne']

/-- First-order tangent inequality for a concave function with a Fréchet derivative:
`f y - f x ≤ D f x (y - x)`. -/
private theorem concaveOn_sub_le_hasFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {f : E → ℝ} {x y : E} {D : E →L[ℝ] ℝ}
    (hconc : ConcaveOn ℝ S f) (hx : x ∈ S) (hy : y ∈ S) (hf : HasFDerivAt f D x) :
    f y - f x ≤ D (y - x) := by
  have hle := convexOn_hasFDerivAt_le_sub hconc.neg hx hy hf.neg
  simp only [Pi.neg_apply, neg_apply] at hle
  linarith

/-- Shared sufficiency reduction: if an admissible trajectory `x` with costate `p` satisfies the
Hamiltonian bound `H(t, y, w, p) - H(t, x, u, p) ≤ ⟪(A t).adjoint (p t) - gradL t, y - x⟫` a.e.
against `(y, w)` and `⟪gradΦ, y b - x b⟫ ≤ Φ (y b) - Φ (x b)`, then `x` has Bolza cost at most
that of `(y, w)`. -/
private theorem bolzaCost_le_of_hamiltonian_bound
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ)
    {u w : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hw : IsOpenLoopAdmissible S.admissible S.a S.b w)
    (gradΦ : H) {A : ℝ → H →L[ℝ] H}
    (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    {p : ℝ → H} (hp : IsAdjointCostate A gradL (-gradΦ) S.a S.b p)
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    (hLw_int : IntegrableOn (fun s ↦ L s (S.state x₀ hw s) (w s)) (Icc S.a S.b))
    (hΦ_le : ⟪gradΦ, S.state x₀ hw S.b - S.state x₀ hu S.b⟫_ℝ ≤
      Φ (S.state x₀ hw S.b) - Φ (S.state x₀ hu S.b))
    (hH_le : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      pontryaginHamiltonian S.f L t (S.state x₀ hw t) (w t) (p t) -
          pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t) ≤
        ⟪(A t).adjoint (p t) - gradL t, S.state x₀ hw t - S.state x₀ hu t⟫_ℝ) :
    bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤ bolzaCost L Φ S.a S.b (S.state x₀ hw) w := by
  let x : ℝ → H := S.state x₀ hu
  let y : ℝ → H := S.state x₀ hw
  let z : ℝ → H := fun t ↦ y t - x t
  have hx_cont : ContinuousOn x (Icc S.a S.b) := S.continuousOn_state x₀ hu
  have hy_cont : ContinuousOn y (Icc S.a S.b) := S.continuousOn_state x₀ hw
  have hz_cont : ContinuousOn z (Icc S.a S.b) := hy_cont.sub hx_cont
  have hfu_int : IntegrableOn (fun s ↦ S.f s (x s) (u s)) (Icc S.a S.b) :=
    (S.isCaratheodoryLipschitzOn hu).integrableOn_comp hx_cont
  have hfw_int : IntegrableOn (fun s ↦ S.f s (y s) (w s)) (Icc S.a S.b) :=
    (S.isCaratheodoryLipschitzOn hw).integrableOn_comp hy_cont
  have hz_sol : ∀ t ∈ Icc S.a S.b,
      z t = z S.a + ∫ s in S.a..t,
        ((0 : H →L[ℝ] H) (z s) + (S.f s (y s) (w s) - S.f s (x s) (u s))) := by
    intro t ht
    have hza : z S.a = 0 := by simp [z, x, y, S.state_initial]
    have h1 := S.state_eq_add_intervalIntegral x₀ hw ht
    have h2 := S.state_eq_add_intervalIntegral x₀ hu ht
    have hfw_i : IntervalIntegrable (fun s ↦ S.f s (y s) (w s)) volume S.a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfw_int.mono_set (Icc_subset_Icc_right ht.2))
    have hfu_i : IntervalIntegrable (fun s ↦ S.f s (x s) (u s)) volume S.a t :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hfu_int.mono_set (Icc_subset_Icc_right ht.2))
    have hz_t : z t = ∫ s in S.a..t, (S.f s (y s) (w s) - S.f s (x s) (u s)) := by
      dsimp [z, x, y]
      rw [h1, h2, add_sub_add_left_eq_sub, intervalIntegral.integral_sub hfw_i hfu_i]
    rw [hza, zero_add]
    simpa only [zero_apply, zero_add] using hz_t
  have hp_int : IntegrableOn (fun s ↦ (A s).adjoint (p s) - gradL s) (Icc S.a S.b) := by
    have h_neg := (ODE.isCaratheodoryLipschitzOn_neg_adjoint S.hab hA hAnorm hgradL.neg)
      |>.integrableOn_comp hp.1
    refine h_neg.neg.congr_fun (fun s _ ↦ ?_) measurableSet_Icc
    simp only [Pi.neg_apply]; abel
  have hdual : inner ℝ (p S.b) (z S.b) - inner ℝ (p S.a) (z S.a) =
      ∫ s in S.a..S.b,
        (inner ℝ (p s) (S.f s (y s) (w s) - S.f s (x s) (u s)) -
          inner ℝ ((A s).adjoint (p s) - gradL s) (z s)) :=
    ODE.inner_adjoint_sub_eq_integral S.hab aestronglyMeasurable_const
      (by simpa only [norm_zero] using integrableOn_zero)
      (hfw_int.sub hfu_int) hp_int hz_cont hp.1 hz_sol
      (fun t ht ↦ by
        have hpb : p S.b = -gradΦ := by
          simpa only [intervalIntegral.integral_same, add_zero] using hp.2 S.b ⟨S.hab, le_rfl⟩
        rw [hpb]
        simpa only [map_zero, zero_apply, zero_add, sub_eq_add_neg] using hp.2 t ht)
  have hpb : p S.b = -gradΦ := by
    simpa only [intervalIntegral.integral_same, add_zero] using hp.2 S.b ⟨S.hab, le_rfl⟩
  have hza : z S.a = 0 := by simp [z, x, y, S.state_initial]
  rw [hpb, hza, inner_neg_left, inner_zero_right, sub_zero] at hdual
  have hL_diff_ii : IntervalIntegrable (fun s ↦ L s (y s) (w s) - L s (x s) (u s))
      volume S.a S.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr (hLw_int.sub hLu_int)
  have hlhs_ii : IntervalIntegrable (fun s ↦
      inner ℝ (p s) (S.f s (y s) (w s) - S.f s (x s) (u s)) -
        inner ℝ ((A s).adjoint (p s) - gradL s) (z s)) volume S.a S.b := by
    obtain ⟨M_p, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp.1.norm
    obtain ⟨M_z, hMz⟩ := isCompact_Icc.exists_bound_of_continuousOn hz_cont.norm
    have hi1 : IntegrableOn (fun s ↦ inner ℝ (p s) (S.f s (y s) (w s) - S.f s (x s) (u s)))
        (Icc S.a S.b) := by
      refine ((hfw_int.sub hfu_int).norm.const_mul M_p).mono'
        (continuous_inner.comp_aestronglyMeasurable
          ((hp.1.aestronglyMeasurable measurableSet_Icc).prodMk
            (hfw_int.sub hfu_int).aestronglyMeasurable)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_right (by simpa using hMp s hs) (norm_nonneg _))
    have hi2 : IntegrableOn (fun s ↦ inner ℝ ((A s).adjoint (p s) - gradL s) (z s))
        (Icc S.a S.b) := by
      refine (hp_int.norm.mul_const M_z).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (hp_int.aestronglyMeasurable.prodMk
            (hz_cont.aestronglyMeasurable measurableSet_Icc))) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by simpa using hMz s hs) (norm_nonneg _))
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr (hi1.sub hi2)
  have hint_le :
      (∫ s in S.a..S.b,
        (inner ℝ (p s) (S.f s (y s) (w s) - S.f s (x s) (u s)) -
          inner ℝ ((A s).adjoint (p s) - gradL s) (z s))) ≤
      ∫ s in S.a..S.b, (L s (y s) (w s) - L s (x s) (u s)) := by
    refine intervalIntegral.integral_mono_ae_restrict S.hab hlhs_ii hL_diff_ii ?_
    filter_upwards [hH_le] with t ht
    dsimp only [z, x, y]
    simp only [pontryaginHamiltonian, inner_sub_right] at ht ⊢
    linarith
  have hL_split := intervalIntegral.integral_sub
    ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLw_int)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr hLu_int)
  rw [← hdual, hL_split] at hint_le
  dsimp only [bolzaCost, z, x, y] at hΦ_le hint_le ⊢
  linarith

/-- **13.17 Mangasarian Sufficient Optimality Theorem.**
If an admissible pair `(x*, u*)` satisfies the adjoint equation
`IsAdjointCostate A gradL (-gradΦ) S.a S.b p`, `Φ` is convex on `X_set`, and at a.e. time
`t ∈ [S.a, S.b]` the Pontryagin Hamiltonian `(x, u) ↦ H(t, x, u, p(t))` is jointly concave on
`X_set ×ˢ U_set` with derivative at `(x*(t), u*(t))` whose state component equals
`⟪(A t).adjoint (p t) - gradL t, ·⟫` and control component satisfies the maximization condition over
`U_set`, then `(x*, u*)` globally minimizes the Bolza cost among all admissible pairs staying in
`X_set ×ˢ U_set`. -/
@[main_result, folklore]
theorem mangasarian_sufficient_optimality
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ) (X_set : Set H) (U_set : Set U)
    (hU_conv : Convex ℝ U_set)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hx_in : ∀ t ∈ Icc S.a S.b, S.state x₀ hu t ∈ X_set)
    (hu_in : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), u t ∈ U_set)
    (gradΦ : H) (hΦ_conv : ConvexOn ℝ X_set Φ)
    (hΦ_deriv : HasFDerivAt Φ (innerSL ℝ gradΦ) (S.state x₀ hu S.b))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    {p : ℝ → H} (hp : IsAdjointCostate A gradL (-gradΦ) S.a S.b p)
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    (hH_conc : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ConcaveOn ℝ (X_set ×ˢ U_set) (fun q : H × U ↦ pontryaginHamiltonian S.f L t q.1 q.2 (p t)))
    (hH_deriv : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∃ D : (H × U) →L[ℝ] ℝ,
      HasFDerivAt (fun q : H × U ↦ pontryaginHamiltonian S.f L t q.1 q.2 (p t)) D
        (S.state x₀ hu t, u t) ∧
      D.comp (ContinuousLinearMap.inl ℝ H U) = innerSL ℝ ((A t).adjoint (p t) - gradL t))
    (hH_max : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ v ∈ U_set,
      pontryaginHamiltonian S.f L t (S.state x₀ hu t) v (p t) ≤
        pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t)) :
    ∀ {w : ℝ → U} (hw : IsOpenLoopAdmissible S.admissible S.a S.b w),
      (∀ t ∈ Icc S.a S.b, S.state x₀ hw t ∈ X_set) →
      (∀ᵐ t ∂volume.restrict (Icc S.a S.b), w t ∈ U_set) →
      IntegrableOn (fun s ↦ L s (S.state x₀ hw s) (w s)) (Icc S.a S.b) →
      bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤ bolzaCost L Φ S.a S.b (S.state x₀ hw) w := by
  intro w hw hy_in hw_in hLw_int
  have hΦ_le : ⟪gradΦ, S.state x₀ hw S.b - S.state x₀ hu S.b⟫_ℝ ≤
      Φ (S.state x₀ hw S.b) - Φ (S.state x₀ hu S.b) := by
    simpa only [innerSL_apply_apply] using convexOn_hasFDerivAt_le_sub hΦ_conv
      (hx_in S.b ⟨S.hab, le_rfl⟩) (hy_in S.b ⟨S.hab, le_rfl⟩) hΦ_deriv
  refine bolzaCost_le_of_hamiltonian_bound S x₀ L Φ hu hw gradΦ hA hAnorm hgradL hp
    hLu_int hLw_int hΦ_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hu_in, hw_in, hH_conc, hH_deriv, hH_max]
    with t ht_mem htu htw ht_conc ⟨D, hD_fderiv, hDx⟩ ht_max
  have h_joint :
      pontryaginHamiltonian S.f L t (S.state x₀ hw t) (w t) (p t) -
          pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t) ≤
        D (S.state x₀ hw t - S.state x₀ hu t, w t - u t) := by
    simpa only [Prod.mk_sub_mk] using
      concaveOn_sub_le_hasFDerivAt ht_conc (x := (S.state x₀ hu t, u t))
        (y := (S.state x₀ hw t, w t)) ⟨hx_in t ht_mem, htu⟩ ⟨hy_in t ht_mem, htw⟩ hD_fderiv
  have hD_split :
      D (S.state x₀ hw t - S.state x₀ hu t, w t - u t) =
        ⟪(A t).adjoint (p t) - gradL t, S.state x₀ hw t - S.state x₀ hu t⟫_ℝ +
          D (0, w t - u t) := by
    have hp1 : (S.state x₀ hw t - S.state x₀ hu t, w t - u t) =
        ContinuousLinearMap.inl ℝ H U (S.state x₀ hw t - S.state x₀ hu t) + (0, w t - u t) := by
      ext <;> simp
    rw [hp1, D.map_add, ← ContinuousLinearMap.comp_apply D, hDx, innerSL_apply_apply]
  have hDu_le : D (0, w t - u t) ≤ 0 := by
    have hD_inr : HasDerivAt (fun τ : ℝ ↦
        pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t + τ • (w t - u t)) (p t))
        (D (0, w t - u t)) 0 := by
      have hline : HasDerivAt (fun τ : ℝ ↦ (S.state x₀ hu t, u t + τ • (w t - u t)))
          (0, w t - u t) 0 := by
        have hy_d : HasDerivAt (fun τ : ℝ ↦ u t + τ • (w t - u t)) (w t - u t) 0 := by
          simpa only [one_smul] using
            ((hasDerivAt_id' (0 : ℝ)).smul_const (w t - u t)).const_add (u t)
        exact (hasDerivAt_const (0 : ℝ) (S.state x₀ hu t)).prodMk hy_d
      have hDf0 : HasFDerivAt (fun q : H × U ↦ pontryaginHamiltonian S.f L t q.1 q.2 (p t)) D
          (S.state x₀ hu t, u t + (0 : ℝ) • (w t - u t)) := by
        simpa only [zero_smul, add_zero] using hD_fderiv
      exact hDf0.comp_hasDerivAt 0 hline
    have htend : Tendsto (fun τ : ℝ ↦ τ⁻¹ *
        (pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t + τ • (w t - u t)) (p t) -
          pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t))) (𝓝[>] 0)
        (𝓝 (D (0, w t - u t))) := by
      simpa only [slope_def_field, zero_add, sub_zero, zero_smul, add_zero, smul_eq_mul,
        div_eq_inv_mul] using hD_inr.tendsto_slope_zero_right
    refine le_of_tendsto htend ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with τ ⟨hτ0, hτ1⟩
    have huτ : u t + τ • (w t - u t) ∈ U_set := by
      have hcomb : u t + τ • (w t - u t) = (1 - τ) • u t + τ • w t := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [hcomb]
      exact hU_conv htu htw (sub_nonneg.mpr hτ1.le) hτ0.le (by ring)
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hτ0.le) (sub_nonpos.mpr (ht_max _ huτ))
  linarith

/-- Maximized Pontryagin Hamiltonian `H⁰(t, x, p) := sup_{v ∈ U_set} H(t, x, v, p)`. -/
def maximizedHamiltonian {E U : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ) (U_set : Set U) (t : ℝ) (x p : E) : ℝ :=
  sSup ((fun v ↦ pontryaginHamiltonian f L t x v p) '' U_set)

/-- Helper for Arrow's theorem: if a concave function `H⁰` on `X_set` dominates a differentiable
function `h` near `x* ∈ interior X_set` and matches `h(x*) = H⁰(x*)`, then `D h(x*)` is a
supergradient of `H⁰` on all of `X_set`. -/
private theorem arrow_supergradient_of_concaveOn
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {X_set : Set H} {H₀ h : H → ℝ} {x_star : H} {D : H →L[ℝ] ℝ}
    (hconc : ConcaveOn ℝ X_set H₀) (hx_int : x_star ∈ interior X_set)
    (hdom : ∀ x ∈ X_set, h x ≤ H₀ x) (heq : h x_star = H₀ x_star) (hh : HasFDerivAt h D x_star) :
    ∀ y ∈ X_set, H₀ y - H₀ x_star ≤ D (y - x_star) := by
  intro y hy
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx_int)
  have hderiv : HasDerivAt (fun τ : ℝ ↦ h (x_star + τ • (x_star - y))) (D (x_star - y)) 0 := by
    have hline : HasDerivAt (fun τ : ℝ ↦ x_star + τ • (x_star - y)) (x_star - y) 0 := by
      simpa only [one_smul] using
        ((hasDerivAt_id' (0 : ℝ)).smul_const (x_star - y)).const_add x_star
    have hh0 : HasFDerivAt h D (x_star + (0 : ℝ) • (x_star - y)) := by
      simpa only [zero_smul, add_zero] using hh
    exact hh0.comp_hasDerivAt 0 hline
  have htend : Tendsto (fun τ : ℝ ↦ -(τ⁻¹ * (h (x_star + τ • (x_star - y)) - h x_star)))
      (𝓝[>] 0) (𝓝 (D (y - x_star))) := by
    have ht0 : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (h (x_star + τ • (x_star - y)) - h x_star))
        (𝓝[>] 0) (𝓝 (D (x_star - y))) := by
      simpa only [slope_def_field, zero_add, sub_zero, zero_smul, add_zero, smul_eq_mul,
        div_eq_inv_mul] using hderiv.tendsto_slope_zero_right
    have hneg : -D (x_star - y) = D (y - x_star) := by
      rw [← ContinuousLinearMap.map_neg, neg_sub]
    simpa only [hneg] using ht0.neg
  refine ge_of_tendsto htend ?_
  have hsmall : ∀ᶠ τ in 𝓝[>] (0 : ℝ), τ * ‖x_star - y‖ < δ := by
    have hmul : ContinuousAt (fun τ : ℝ ↦ τ * ‖x_star - y‖) 0 :=
      continuousAt_id.mul continuousAt_const
    have := hmul.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    exact this.eventually (gt_mem_nhds (by simpa only [zero_mul] using hδ_pos))
  filter_upwards [self_mem_nhdsWithin, hsmall] with τ (hτ_pos : 0 < τ) hτ_ball
  let x_τ : H := x_star + τ • (x_star - y)
  have hxτ_ball : x_τ ∈ ball x_star δ := by
    rw [mem_ball, dist_eq_norm, show x_τ - x_star = τ • (x_star - y) by simp [x_τ]]
    rw [norm_smul, Real.norm_of_nonneg hτ_pos.le]
    exact hτ_ball
  have hxτ_X : x_τ ∈ X_set := hball hxτ_ball
  have h1pτ : 0 < 1 + τ := by linarith
  have hx_comb : x_star = (1 / (1 + τ)) • x_τ + (τ / (1 + τ)) • y := by
    simp only [x_τ, smul_add, smul_sub, smul_smul]
    have h1 : 1 / (1 + τ) + 1 / (1 + τ) * τ = 1 := by
      field_simp [h1pτ.ne']
    have h2 : -(1 / (1 + τ) * τ) + τ / (1 + τ) = 0 := by
      field_simp [h1pτ.ne']; ring
    calc x_star
      _ = (1 : ℝ) • x_star + (0 : ℝ) • y := by simp
      _ = (1 / (1 + τ) + 1 / (1 + τ) * τ) • x_star +
            (-(1 / (1 + τ) * τ) + τ / (1 + τ)) • y := by rw [h1, h2]
      _ = _ := by module
  have hconc_ineq := hconc.2 hxτ_X hy (div_nonneg zero_le_one h1pτ.le)
    (div_nonneg hτ_pos.le h1pτ.le) (by field_simp [h1pτ.ne'])
  rw [← hx_comb, smul_eq_mul, smul_eq_mul] at hconc_ineq
  have h_mul : (1 / (1 + τ)) * H₀ x_τ + (τ / (1 + τ)) * H₀ y ≤ H₀ x_star := hconc_ineq
  have h_cleared : H₀ x_τ + τ * H₀ y ≤ (1 + τ) * H₀ x_star := by
    have := mul_le_mul_of_nonneg_left h_mul h1pτ.le
    calc H₀ x_τ + τ * H₀ y
      _ = (1 + τ) * ((1 / (1 + τ)) * H₀ x_τ + (τ / (1 + τ)) * H₀ y) := by
          field_simp [h1pτ.ne']
      _ ≤ (1 + τ) * H₀ x_star := this
  have hdiff : τ * (H₀ y - H₀ x_star) ≤ -(h x_τ - h x_star) := by
    linarith [hdom x_τ hxτ_X]
  calc H₀ y - H₀ x_star
    _ = τ⁻¹ * (τ * (H₀ y - H₀ x_star)) := by field_simp [hτ_pos.ne']
    _ ≤ τ⁻¹ * (-(h x_τ - h x_star)) := mul_le_mul_of_nonneg_left hdiff (inv_nonneg.mpr hτ_pos.le)
    _ = -(τ⁻¹ * (h (x_star + τ • (x_star - y)) - h x_star)) := by
        dsimp only [x_τ]; ring

/-- **13.17 Arrow Sufficient Optimality Theorem.**
Even without convexity of `U_set` or joint concavity in `(x, u)`, if `Φ` is convex on `X_set`,
the state trajectory `x*` stays in `interior X_set` a.e.,
`x ↦ maximizedHamiltonian S.f L U_set t x (p t)` is concave on `X_set` a.e.,
`u*(t) ∈ U_set` maximizes `H(t, x*(t), ·, p(t))`, and
`x ↦ H(t, x, u*(t), p(t))` has state Fréchet derivative `⟪(A t).adjoint (p t) - gradL t, ·⟫` at
`x*(t)`, then `(x*, u*)` globally minimizes the Bolza cost among all admissible pairs in
`X_set ×ˢ U_set`. -/
@[main_result, folklore]
theorem arrow_sufficient_optimality
    {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace U]
    (S : ControlledCaratheodorySystem H U) (x₀ : H)
    (L : ℝ → H → U → ℝ) (Φ : H → ℝ) (X_set : Set H) (U_set : Set U)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hx_b : S.state x₀ hu S.b ∈ X_set)
    (hx_int : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), S.state x₀ hu t ∈ interior X_set)
    (hu_in : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), u t ∈ U_set)
    (gradΦ : H) (hΦ_conv : ConvexOn ℝ X_set Φ)
    (hΦ_deriv : HasFDerivAt Φ (innerSL ℝ gradΦ) (S.state x₀ hu S.b))
    {A : ℝ → H →L[ℝ] H} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    {gradL : ℝ → H} (hgradL : IntegrableOn gradL (Icc S.a S.b))
    {p : ℝ → H} (hp : IsAdjointCostate A gradL (-gradΦ) S.a S.b p)
    (hLu_int : IntegrableOn (fun s ↦ L s (S.state x₀ hu s) (u s)) (Icc S.a S.b))
    (hH_bdd : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ x ∈ X_set,
      BddAbove ((fun v ↦ pontryaginHamiltonian S.f L t x v (p t)) '' U_set))
    (hH0_conc : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ConcaveOn ℝ X_set (fun x ↦ maximizedHamiltonian S.f L U_set t x (p t)))
    (hHx_deriv : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      HasFDerivAt (fun x ↦ pontryaginHamiltonian S.f L t x (u t) (p t))
        (innerSL ℝ ((A t).adjoint (p t) - gradL t)) (S.state x₀ hu t))
    (hH_max : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ v ∈ U_set,
      pontryaginHamiltonian S.f L t (S.state x₀ hu t) v (p t) ≤
        pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t)) :
    ∀ {w : ℝ → U} (hw : IsOpenLoopAdmissible S.admissible S.a S.b w),
      (∀ t ∈ Icc S.a S.b, S.state x₀ hw t ∈ X_set) →
      (∀ᵐ t ∂volume.restrict (Icc S.a S.b), w t ∈ U_set) →
      IntegrableOn (fun s ↦ L s (S.state x₀ hw s) (w s)) (Icc S.a S.b) →
      bolzaCost L Φ S.a S.b (S.state x₀ hu) u ≤ bolzaCost L Φ S.a S.b (S.state x₀ hw) w := by
  intro w hw hy_in hw_in hLw_int
  have hΦ_le : ⟪gradΦ, S.state x₀ hw S.b - S.state x₀ hu S.b⟫_ℝ ≤
      Φ (S.state x₀ hw S.b) - Φ (S.state x₀ hu S.b) := by
    simpa only [innerSL_apply_apply] using
      convexOn_hasFDerivAt_le_sub hΦ_conv hx_b (hy_in S.b ⟨S.hab, le_rfl⟩) hΦ_deriv
  refine bolzaCost_le_of_hamiltonian_bound S x₀ L Φ hu hw gradΦ hA hAnorm hgradL hp
    hLu_int hLw_int hΦ_le ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, hx_int, hu_in, hw_in,
    hH_bdd, hH0_conc, hHx_deriv, hH_max]
    with t ht_mem htx_int htu htw ht_bdd ht_conc ht_fderiv ht_max
  have heq : pontryaginHamiltonian S.f L t (S.state x₀ hu t) (u t) (p t) =
      maximizedHamiltonian S.f L U_set t (S.state x₀ hu t) (p t) := by
    refine le_antisymm ?_ ?_
    · exact le_csSup (ht_bdd _ (interior_subset htx_int)) ⟨u t, htu, rfl⟩
    · refine csSup_le ⟨_, ⟨u t, htu, rfl⟩⟩ ?_
      rintro _ ⟨v, hvU, rfl⟩
      exact ht_max v hvU
  have hdom : ∀ x ∈ X_set,
      pontryaginHamiltonian S.f L t x (u t) (p t) ≤
        maximizedHamiltonian S.f L U_set t x (p t) := fun x hx ↦
    le_csSup (ht_bdd x hx) ⟨u t, htu, rfl⟩
  have hsup :
      maximizedHamiltonian S.f L U_set t (S.state x₀ hw t) (p t) -
          maximizedHamiltonian S.f L U_set t (S.state x₀ hu t) (p t) ≤
        ⟪(A t).adjoint (p t) - gradL t, S.state x₀ hw t - S.state x₀ hu t⟫_ℝ := by
    simpa only [innerSL_apply_apply] using
      arrow_supergradient_of_concaveOn ht_conc htx_int hdom heq ht_fderiv
        (S.state x₀ hw t) (hy_in t ht_mem)
  have hy_le :
      pontryaginHamiltonian S.f L t (S.state x₀ hw t) (w t) (p t) ≤
        maximizedHamiltonian S.f L U_set t (S.state x₀ hw t) (p t) :=
    le_csSup (ht_bdd _ (hy_in t ht_mem)) ⟨w t, htw, rfl⟩
  linarith

end SufficientOptimality

end OptimizationDynamics.OptimalControl
