/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Variations
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance

/-! # Second-order needle variations, second Fréchet derivatives, and switching-time
differentiability (`13.14`)

Extends `OptimizationDynamics.OptimalControl.Variations` in three directions ([vinter2000]):
1. **Second-order needle variation asymptotics** (`second_order_needle_variation`): uniform
   `o(ε²)` Taylor expansion `x_ε t = x t + ε • δ₁x t + ε² • δ₂x t + o(ε²)` on `[t₀, S.b]` for
   Carathéodory systems in arbitrary real Banach spaces `E`.
2. **Second-order Taylor / Fréchet expansion of the control-to-state operator**
   (`hasFDerivAt_controlToState_second`): forced second variational ODE on `[a, b]` with `o(‖h‖²)`
   remainder in `C(Icc a b, E)`.
3. **Hybrid switching-time differentiability** (`hasDerivAt_switching_time_state` and
   `hasDerivAt_switching_time_bolza`): exact jump-sensitivity ODE in Banach spaces and adjoint
   switching-time gradient in real Hilbert spaces.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl

section SecondOrderNeedle

/-- **Second-order needle variation asymptotics** ([vinter2000]).
In any real Banach space `E`, if the Carathéodory drift admits a uniform second-order Taylor
expansion with linear operator `A` and bilinear operator `B` along the reference trajectory `x`,
and the needle jump satisfies the second-order expansion
`∫_{t₀-ε}^{t₀} (f(s, x s, v) - f(s, x s, u s)) ds = ε • δx₀ + ε² • δx₁ + o(ε²)`, then the
needle trajectory `x_ε` satisfies `ε⁻² • (x_ε t - x t - ε • δ₁x t) → δ₂x t` uniformly on
`[t₀, S.b]`, where `δ₁x` solves `δ₁x' = A δ₁x`, `δ₁x(t₀) = δx₀` and `δ₂x` solves
`δ₂x' = A δ₂x + (1/2) • B (δ₁x, δ₁x)`, `δ₂x(t₀) = δx₁`. -/
@[main_result, cite vinter2000
  "Chapter 6, Section 6.2, Second-order needle variation expansion"]
theorem second_order_needle_variation
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace U]
    (S : ControlledCaratheodorySystem E U) (x₀ : E) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    {t₀ r : ℝ} (ht₀ : t₀ ∈ Ioc S.a S.b) (hr : 0 < r) (har : S.a ≤ t₀ - r)
    {v : U} (hv_ad : ∀ t ∈ Ioc (t₀ - r) t₀, v ∈ S.admissible t)
    {A : ℝ → E →L[ℝ] E} (hA : AEStronglyMeasurable A (volume.restrict (Icc S.a S.b)))
    (hAnorm : IntegrableOn (fun t ↦ ‖A t‖) (Icc S.a S.b))
    {B : ℝ → E →L[ℝ] E →L[ℝ] E} (hB : AEStronglyMeasurable B (volume.restrict (Icc S.a S.b)))
    (hBnorm : IntegrableOn (fun t ↦ ‖B t‖) (Icc S.a S.b))
    (hf_taylor2 : ∀ η > 0, ∃ δ > 0, ∀ᵐ s ∂volume.restrict (Icc t₀ S.b), ∀ y,
      ‖y - S.state x₀ hu s‖ ≤ δ →
        ‖S.f s y (u s) - S.f s (S.state x₀ hu s) (u s) - A s (y - S.state x₀ hu s) -
          (1 / 2 : ℝ) • B s (y - S.state x₀ hu s) (y - S.state x₀ hu s)‖ ≤
          η * ‖y - S.state x₀ hu s‖ ^ 2)
    {δx₀ δx₁ : E}
    (hjump2 : ∀ η > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ hε : 0 < ε ∧ ε < r,
      ‖(S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) t₀ -
          S.state x₀ hu t₀) - (ε • δx₀ + (ε ^ 2) • δx₁)‖ ≤ η * ε ^ 2)
    (hstate_Oε : ∃ C₁ > 0, ∀ᶠ ε in 𝓝[>] 0, ∀ hε : 0 < ε ∧ ε < r, ∀ t ∈ Icc t₀ S.b,
      ‖S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) t -
        S.state x₀ hu t‖ ≤ C₁ * ε)
    {δ₁x δ₂x : ℝ → E}
    (hδ₁_cont : ContinuousOn δ₁x (Icc t₀ S.b))
    (hδ₁_sol : ∀ t ∈ Icc t₀ S.b, δ₁x t = δx₀ + ∫ s in t₀..t, A s (δ₁x s))
    (hδ₂_cont : ContinuousOn δ₂x (Icc t₀ S.b))
    (hδ₂_sol : ∀ t ∈ Icc t₀ S.b,
      δ₂x t = δx₁ + ∫ s in t₀..t,
        (A s (δ₂x s) + (1 / 2 : ℝ) • B s (δ₁x s) (δ₁x s))) :
    TendstoUniformlyOn
      (fun ε t ↦ if hε : 0 < ε ∧ ε < r then
        (ε ^ 2)⁻¹ • (S.state x₀ (needle_admissible_of_lt S hu har ht₀.2 hε.2 hv_ad) t -
          S.state x₀ hu t - ε • δ₁x t)
        else 0)
      δ₂x (𝓝[>] 0) (Icc t₀ S.b) := by
  let x : ℝ → E := S.state x₀ hu
  have hI_nonempty : (Icc t₀ S.b).Nonempty := ⟨t₀, left_mem_Icc.mpr ht₀.2⟩
  obtain ⟨M₁, hM₁⟩ := (isCompact_Icc.image_of_continuousOn hδ₁_cont.norm).bddAbove
  let K₁ : ℝ := max M₁ 1
  have hK₁_pos : 0 < K₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ₁_bd : ∀ s ∈ Icc t₀ S.b, ‖δ₁x s‖ ≤ K₁ := fun s hs ↦
    (hM₁ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn hδ₂_cont.norm).bddAbove
  let K₂ : ℝ := max M₂ 1
  have hK₂_pos : 0 < K₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ₂_bd : ∀ s ∈ Icc t₀ S.b, ‖δ₂x s‖ ≤ K₂ := fun s hs ↦
    (hM₂ ⟨s, hs, rfl⟩).trans (le_max_left _ _)
  obtain ⟨C₁, hC₁_pos, hOε⟩ := hstate_Oε
  have hI_A : IntegrableOn (fun s ↦ ‖A s‖) (Icc t₀ S.b) :=
    hAnorm.mono_set (Icc_subset_Icc_left ht₀.1.le)
  have hI_B : IntegrableOn (fun s ↦ ‖B s‖) (Icc t₀ S.b) :=
    hBnorm.mono_set (Icc_subset_Icc_left ht₀.1.le)
  let I_A_tot : ℝ := ∫ s in Icc t₀ S.b, ‖A s‖
  let I_B_tot : ℝ := ∫ s in Icc t₀ S.b, ‖B s‖
  have hIA_nn : 0 ≤ I_A_tot := integral_nonneg fun _ ↦ norm_nonneg _
  have hIB_nn : 0 ≤ I_B_tot := integral_nonneg fun _ ↦ norm_nonneg _
  let E_G : ℝ := Real.exp I_A_tot
  have hEG_pos : 0 < E_G := Real.exp_pos _
  have h_sub_int : ∀ (u' : ℝ → U) (hu' : IsOpenLoopAdmissible S.admissible S.a S.b u')
      {t : ℝ} (ht : t ∈ Icc t₀ S.b),
      S.state x₀ hu' t - S.state x₀ hu' t₀ =
        ∫ s in t₀..t, S.f s (S.state x₀ hu' s) (u' s) := by
    intro u' hu' t ht
    have hint := (S.isCaratheodoryLipschitzOn hu').integrableOn_comp (S.continuousOn_state x₀ hu')
    have h1 := S.state_eq_add_intervalIntegral x₀ hu' ⟨ht₀.1.le, ht₀.2⟩
    have h2 := S.state_eq_add_intervalIntegral x₀ hu' ⟨ht₀.1.le.trans ht.1, ht.2⟩
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht₀.1.le).mpr
        (hint.mono_set (Icc_subset_Icc_right ht₀.2)))
      ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (hint.mono_set (Icc_subset_Icc ht₀.1.le ht.2)))
    rw [h2, h1, ← hadj]; abel
  rw [Metric.tendstoUniformlyOn_iff]
  intro γ hγ
  have hbt₀ : 0 ≤ S.b - t₀ := sub_nonneg.mpr ht₀.2
  -- Choose Taylor tolerance `η` small enough that Grönwall closes under `γ`
  let η : ℝ := γ / (8 * E_G * (C₁ ^ 2 * (S.b - t₀) + 1))
  have hη_pos : 0 < η := by positivity
  obtain ⟨δ, hδ_pos, hδ_tay⟩ := hf_taylor2 η hη_pos
  let η_j : ℝ := γ / (8 * E_G)
  have hηj_pos : 0 < η_j := by positivity
  let ε_cut : ℝ := min (min r (δ / C₁))
    (min (γ / (8 * E_G * ((C₁ + K₁) * K₂ * I_B_tot + 1)))
      (Real.log 2 / ((C₁ + K₁) * I_B_tot + 1)))
  have h_cut_pos : 0 < ε_cut :=
    lt_min (lt_min hr (by positivity))
      (lt_min (by positivity) (div_pos (Real.log_pos (by norm_num)) (by positivity)))
  filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT h_cut_pos, hjump2 η_j hηj_pos, hOε]
    with ε hε_pos hε_lt hjump_ε hOε_ε
  have hε_pos' : 0 < ε := hε_pos
  have hε_r : ε < r := lt_of_lt_of_le hε_lt.2 ((min_le_left _ _).trans (min_le_left _ _))
  have hε_pair : 0 < ε ∧ ε < r := ⟨hε_pos', hε_r⟩
  have hε_sq_pos : 0 < ε ^ 2 := by positivity
  have h_jump_ok := hjump_ε hε_pair
  have h_Oε_ok := hOε_ε hε_pair
  let huε := needle_admissible_of_lt S hu har ht₀.2 hε_r hv_ad
  let xε : ℝ → E := S.state x₀ huε
  have hxε_cont : ContinuousOn xε (Icc t₀ S.b) :=
    (S.continuousOn_state x₀ huε).mono (Icc_subset_Icc_left ht₀.1.le)
  have hx_cont : ContinuousOn x (Icc t₀ S.b) :=
    (S.continuousOn_state x₀ hu).mono (Icc_subset_Icc_left ht₀.1.le)
  let rem : ℝ → E := fun t ↦ (ε ^ 2)⁻¹ • (xε t - x t - ε • δ₁x t) - δ₂x t
  have hrem_cont : ContinuousOn rem (Icc t₀ S.b) :=
    (((hxε_cont.sub hx_cont).sub (continuousOn_const.smul hδ₁_cont)).const_smul (ε ^ 2)⁻¹).sub
      hδ₂_cont
  -- Integrability helpers on `[t₀, t]`
  have h_fε_int : IntegrableOn (fun s ↦ S.f s (xε s) (u s)) (Icc t₀ S.b) := by
    have hi := (S.isCaratheodoryLipschitzOn huε).integrableOn_comp (S.continuousOn_state x₀ huε)
    refine (hi.mono_set (Icc_subset_Icc_left ht₀.1.le)).congr ?_
    filter_upwards [ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ t₀ by
      simp [ae_iff, measure_singleton]),
      ae_restrict_mem measurableSet_Icc] with s hne hs
    have hnot : s ∉ Ioc (t₀ - ε) t₀ := fun hm ↦
      not_lt_of_ge hm.2 (lt_of_le_of_ne hs.1 (Ne.symm hne))
    change S.f s (xε s) (needleControl u t₀ ε v s) = S.f s (xε s) (u s)
    simp [needleControl, hnot]
  have h_f_int : IntegrableOn (fun s ↦ S.f s (x s) (u s)) (Icc t₀ S.b) :=
    ((S.isCaratheodoryLipschitzOn hu).integrableOn_comp (S.continuousOn_state x₀ hu)).mono_set
      (Icc_subset_Icc_left ht₀.1.le)
  have h_A_bd : ∀ (w : ℝ → E), ContinuousOn w (Icc t₀ S.b) →
      IntegrableOn (fun s ↦ A s (w s)) (Icc t₀ S.b) := fun w hw ↦ by
    obtain ⟨Mw, hMw⟩ := (isCompact_Icc.image_of_continuousOn hw.norm).bddAbove
    have hA_m : AEStronglyMeasurable A (volume.restrict (Icc t₀ S.b)) :=
      hA.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1.le) le_rfl)
    refine (hI_A.mul_const (max Mw 0)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hA_m.prodMk (hw.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    exact (A s).le_opNorm (w s) |>.trans
      (mul_le_mul_of_nonneg_left ((hMw ⟨s, hs, rfl⟩).trans (le_max_left _ _)) (norm_nonneg _))
  have h_B_bd : ∀ (w₁ w₂ : ℝ → E), ContinuousOn w₁ (Icc t₀ S.b) → ContinuousOn w₂ (Icc t₀ S.b) →
      IntegrableOn (fun s ↦ B s (w₁ s) (w₂ s)) (Icc t₀ S.b) := fun w₁ w₂ hw₁ hw₂ ↦ by
    obtain ⟨M₁', hM₁'⟩ := (isCompact_Icc.image_of_continuousOn hw₁.norm).bddAbove
    obtain ⟨M₂', hM₂'⟩ := (isCompact_Icc.image_of_continuousOn hw₂.norm).bddAbove
    have hB_m : AEStronglyMeasurable B (volume.restrict (Icc t₀ S.b)) :=
      hB.mono_measure (Measure.restrict_mono (Icc_subset_Icc_left ht₀.1.le) le_rfl)
    have hB1_m : AEStronglyMeasurable (fun s ↦ B s (w₁ s)) (volume.restrict (Icc t₀ S.b)) :=
      isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hB_m.prodMk (hw₁.aestronglyMeasurable measurableSet_Icc))
    refine ((hI_B.mul_const (max M₁' 0)).mul_const (max M₂' 0)).mono'
      (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
        (hB1_m.prodMk (hw₂.aestronglyMeasurable measurableSet_Icc))) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    calc ‖B s (w₁ s) (w₂ s)‖
        ≤ ‖B s (w₁ s)‖ * ‖w₂ s‖ := (B s (w₁ s)).le_opNorm _
      _ ≤ (‖B s‖ * ‖w₁ s‖) * ‖w₂ s‖ :=
          mul_le_mul_of_nonneg_right ((B s).le_opNorm _) (norm_nonneg _)
      _ ≤ (‖B s‖ * max M₁' 0) * max M₂' 0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left ((hM₁' ⟨s, hs, rfl⟩).trans (le_max_left _ _))
            (norm_nonneg _)) ((hM₂' ⟨s, hs, rfl⟩).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity)
  -- Grönwall integral inequality for `‖rem t‖`
  let c₀ : ℝ := η_j + η * C₁ ^ 2 * (S.b - t₀) + ε * (C₁ + K₁) * K₂ * I_B_tot
  let k_gr : ℝ → ℝ := fun s ↦ ‖A s‖ + ε * (C₁ + K₁) * ‖B s‖
  have hk_int : IntegrableOn k_gr (Icc t₀ S.b) :=
    hI_A.add (hI_B.const_mul (ε * (C₁ + K₁)))
  have hrem_gr : ∀ t ∈ Icc t₀ S.b, ‖rem t‖ ≤ c₀ + ∫ s in t₀..t, k_gr s * ‖rem s‖ := by
    intro t ht
    have h_diff_t : xε t - x t = (xε t₀ - x t₀) +
        ∫ s in t₀..t, (S.f s (xε s) (u s) - S.f s (x s) (u s)) := by
      have h1 := h_sub_int (needleControl u t₀ ε v) huε ht
      have h2 := h_sub_int u hu ht
      have h1' : ∫ s in t₀..t, S.f s (xε s) (needleControl u t₀ ε v s) =
          ∫ s in t₀..t, S.f s (xε s) (u s) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards [show ∀ᵐ s : ℝ, s ≠ t₀ by simp [ae_iff, measure_singleton]] with s hne hs
        rw [uIoc_of_le ht.1] at hs
        have : s ∉ Ioc (t₀ - ε) t₀ := fun hm ↦ not_lt_of_ge hm.2 hs.1
        simp [needleControl, this]
      have hsub := intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (h_fε_int.mono_set (Icc_subset_Icc_right ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (h_f_int.mono_set (Icc_subset_Icc_right ht.2)))
      rw [h1'] at h1
      have : (xε t - xε t₀) - (x t - x t₀) =
          ∫ s in t₀..t, (S.f s (xε s) (u s) - S.f s (x s) (u s)) := by
        rw [h1, h2, ← hsub]
      rw [show xε t - x t = (xε t₀ - x t₀) + ((xε t - xε t₀) - (x t - x t₀)) by abel, this]
    have h_eq_rem : rem t =
        (ε ^ 2)⁻¹ • ((xε t₀ - x t₀) - (ε • δx₀ + ε ^ 2 • δx₁)) +
        ∫ s in t₀..t, ((ε ^ 2)⁻¹ •
          (S.f s (xε s) (u s) - S.f s (x s) (u s) - A s (xε s - x s) -
            (1 / 2 : ℝ) • B s (xε s - x s) (xε s - x s)) +
          A s (rem s) +
          (1 / 2 : ℝ) • (ε ^ 2)⁻¹ •
            (B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s))) := by
      have hi_fε := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (h_fε_int.mono_set (Icc_subset_Icc_right ht.2))
      have hi_f := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (h_f_int.mono_set (Icc_subset_Icc_right ht.2))
      have hi_Aδ1 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((h_A_bd δ₁x hδ₁_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hi_Aδ2 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((h_A_bd δ₂x hδ₂_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hi_B11 := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((h_B_bd δ₁x δ₁x hδ₁_cont hδ₁_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hi_Arem := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((h_A_bd rem hrem_cont).mono_set (Icc_subset_Icc_right ht.2))
      have hi_Ad := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((h_A_bd (fun s ↦ xε s - x s) (hxε_cont.sub hx_cont)).mono_set
          (Icc_subset_Icc_right ht.2))
      have hi_Bdd := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        ((h_B_bd (fun s ↦ xε s - x s) (fun s ↦ xε s - x s)
          (hxε_cont.sub hx_cont) (hxε_cont.sub hx_cont)).mono_set (Icc_subset_Icc_right ht.2))
      have h_alg : ∀ s,
          (ε ^ 2)⁻¹ • (S.f s (xε s) (u s) - S.f s (x s) (u s) - A s (xε s - x s) -
              (1 / 2 : ℝ) • B s (xε s - x s) (xε s - x s)) +
            A s (rem s) +
            (1 / 2 : ℝ) • (ε ^ 2)⁻¹ •
              (B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s)) =
          (ε ^ 2)⁻¹ • ((S.f s (xε s) (u s) - S.f s (x s) (u s)) - ε • A s (δ₁x s)) -
            (A s (δ₂x s) + (1 / 2 : ℝ) • B s (δ₁x s) (δ₁x s)) := fun s ↦ by
        have hAr : A s (rem s) =
            (ε ^ 2)⁻¹ • (A s (xε s - x s) - ε • A s (δ₁x s)) - A s (δ₂x s) := by
          simp only [rem, map_sub, map_smul]
        have hBe : B s (ε • δ₁x s) (ε • δ₁x s) = (ε ^ 2) • B s (δ₁x s) (δ₁x s) := by
          simp only [map_smul, smul_apply, smul_smul, sq]
        rw [hAr, hBe]
        simp only [smul_sub, smul_smul, mul_comm (ε ^ 2)⁻¹ (1 / 2 : ℝ)]
        have hinv : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := inv_mul_cancel₀ hε_sq_pos.ne'
        rw [show (1 / 2 : ℝ) * ((ε ^ 2)⁻¹ * ε ^ 2) = 1 / 2 by rw [hinv, mul_one]]
        abel
      rw [show ∫ s in t₀..t, _ =
        ∫ s in t₀..t, ((ε ^ 2)⁻¹ • ((S.f s (xε s) (u s) - S.f s (x s) (u s)) - ε • A s (δ₁x s)) -
          (A s (δ₂x s) + (1 / 2 : ℝ) • B s (δ₁x s) (δ₁x s))) from
          intervalIntegral.integral_congr fun s _ ↦ h_alg s]
      have hsm_Aδ1 : IntervalIntegrable (fun s ↦ ε • A s (δ₁x s)) volume t₀ t :=
        ⟨hi_Aδ1.1.smul ε, hi_Aδ1.2.smul ε⟩
      have hsm_num : IntervalIntegrable
          (fun s ↦ (ε ^ 2)⁻¹ • ((S.f s (xε s) (u s) - S.f s (x s) (u s)) - ε • A s (δ₁x s)))
          volume t₀ t :=
        ⟨((hi_fε.sub hi_f).sub hsm_Aδ1).1.smul (ε ^ 2)⁻¹,
         ((hi_fε.sub hi_f).sub hsm_Aδ1).2.smul (ε ^ 2)⁻¹⟩
      have hsm_B11 : IntervalIntegrable (fun s ↦ (1 / 2 : ℝ) • B s (δ₁x s) (δ₁x s)) volume t₀ t :=
        ⟨hi_B11.1.smul (1 / 2 : ℝ), hi_B11.2.smul (1 / 2 : ℝ)⟩
      rw [intervalIntegral.integral_sub hsm_num (hi_Aδ2.add hsm_B11)]
      rw [intervalIntegral.integral_smul,
        intervalIntegral.integral_sub (hi_fε.sub hi_f) hsm_Aδ1,
        intervalIntegral.integral_smul]
      dsimp only [rem]
      rw [h_diff_t, hδ₁_sol t ht, hδ₂_sol t ht]
      simp only [smul_sub, smul_add, smul_smul]
      have hinv : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := inv_mul_cancel₀ hε_sq_pos.ne'
      rw [hinv, one_smul]
      abel
    rw [h_eq_rem]
    have h_init_norm :
        ‖(ε ^ 2)⁻¹ • ((xε t₀ - x t₀) - (ε • δx₀ + ε ^ 2 • δx₁))‖ ≤ η_j := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hε_sq_pos]
      simpa [mul_comm] using h_jump_ok
    have h_int_norm :
        ‖∫ s in t₀..t, ((ε ^ 2)⁻¹ •
          (S.f s (xε s) (u s) - S.f s (x s) (u s) - A s (xε s - x s) -
            (1 / 2 : ℝ) • B s (xε s - x s) (xε s - x s)) +
          A s (rem s) +
          (1 / 2 : ℝ) • (ε ^ 2)⁻¹ •
            (B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s)))‖ ≤
        η * C₁ ^ 2 * (S.b - t₀) + ε * (C₁ + K₁) * K₂ * I_B_tot +
          ∫ s in t₀..t, k_gr s * ‖rem s‖ := by
      have hi_krem : IntegrableOn (fun s ↦ k_gr s * ‖rem s‖) (Icc t₀ S.b) := by
        obtain ⟨Mr, hMr⟩ := (isCompact_Icc.image_of_continuousOn hrem_cont.norm).bddAbove
        exact (hk_int.mul_const (max Mr 0)).mono'
          (hk_int.aestronglyMeasurable.mul (hrem_cont.norm.aestronglyMeasurable measurableSet_Icc))
          (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
              rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (norm_nonneg _))]
              exact mul_le_mul_of_nonneg_left ((hMr ⟨s, hs, rfl⟩).trans (le_max_left _ _))
                (by positivity))
      have hi_rhs : IntegrableOn
          (fun s ↦ η * C₁ ^ 2 + ε * (C₁ + K₁) * K₂ * ‖B s‖ + k_gr s * ‖rem s‖)
          (Icc t₀ S.b) :=
        ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add
          (hI_B.const_mul (ε * (C₁ + K₁) * K₂))).add hi_krem
      refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
      rw [intervalIntegral.integral_of_le ht.1]
      have h_mono :
          ∫ s in Ioc t₀ t,
            ‖(ε ^ 2)⁻¹ •
                (S.f s (xε s) (u s) - S.f s (x s) (u s) - A s (xε s - x s) -
                  (1 / 2 : ℝ) • B s (xε s - x s) (xε s - x s)) +
              A s (rem s) +
              (1 / 2 : ℝ) • (ε ^ 2)⁻¹ •
                (B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s))‖ ≤
          ∫ s in Ioc t₀ t, (η * C₁ ^ 2 + ε * (C₁ + K₁) * K₂ * ‖B s‖ + k_gr s * ‖rem s‖) := by
        refine integral_mono_ae ?_
          (hi_rhs.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))) ?_
        · -- integrable norm of integrand: use algebraic form
          have hi_fε := h_fε_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          have hi_f := h_f_int.mono_set (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          have hi_Aδ1 := (h_A_bd δ₁x hδ₁_cont).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          have hi_Aδ2 := (h_A_bd δ₂x hδ₂_cont).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          have hi_B11 := (h_B_bd δ₁x δ₁x hδ₁_cont hδ₁_cont).mono_set
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))
          have h_pt_eq : ∀ s,
              (ε ^ 2)⁻¹ • (S.f s (xε s) (u s) - S.f s (x s) (u s) - A s (xε s - x s) -
                  (1 / 2 : ℝ) • B s (xε s - x s) (xε s - x s)) +
                A s (rem s) +
                (1 / 2 : ℝ) • (ε ^ 2)⁻¹ •
                  (B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s)) =
              (ε ^ 2)⁻¹ • ((S.f s (xε s) (u s) - S.f s (x s) (u s)) - ε • A s (δ₁x s)) -
                (A s (δ₂x s) + (1 / 2 : ℝ) • B s (δ₁x s) (δ₁x s)) := fun s ↦ by
            have hAr : A s (rem s) =
                (ε ^ 2)⁻¹ • (A s (xε s - x s) - ε • A s (δ₁x s)) - A s (δ₂x s) := by
              simp only [rem, map_sub, map_smul]
            have hBe : B s (ε • δ₁x s) (ε • δ₁x s) = (ε ^ 2) • B s (δ₁x s) (δ₁x s) := by
              simp only [map_smul, smul_apply, smul_smul, sq]
            rw [hAr, hBe]
            have hinv : (ε ^ 2)⁻¹ * ε ^ 2 = 1 := inv_mul_cancel₀ hε_sq_pos.ne'
            have hinv' : (1 / 2 : ℝ) * ((ε ^ 2)⁻¹ * ε ^ 2) = 1 / 2 := by rw [hinv, mul_one]
            simp only [smul_sub, smul_smul, hinv']
            rw [mul_comm (ε ^ 2)⁻¹ (1 / 2 : ℝ)]
            abel
          exact ((((hi_fε.sub hi_f).sub (hi_Aδ1.smul ε)).smul (ε ^ 2)⁻¹).sub
            (hi_Aδ2.add (hi_B11.smul (1 / 2 : ℝ)))).norm.congr
              (Eventually.of_forall fun s ↦ congrArg norm (h_pt_eq s).symm)
        · filter_upwards [ae_restrict_of_ae_restrict_of_subset
            (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)) hδ_tay,
            ae_restrict_mem measurableSet_Ioc] with s hts hs
          have hsI : s ∈ Icc t₀ S.b := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hd_le_Cε : ‖xε s - x s‖ ≤ C₁ * ε := h_Oε_ok s hsI
          have hd_le_δ : ‖xε s - x s‖ ≤ δ := hd_le_Cε.trans (by
            have h1 : ε ≤ δ / C₁ := le_trans hε_lt.2.le ((min_le_left _ _).trans (min_le_right _ _))
            have h2 := (le_div_iff₀ hC₁_pos).mp h1
            linarith)
          have h_tay_s : ‖(ε ^ 2)⁻¹ •
              (S.f s (xε s) (u s) - S.f s (x s) (u s) - A s (xε s - x s) -
                (1 / 2 : ℝ) • B s (xε s - x s) (xε s - x s))‖ ≤ η * C₁ ^ 2 := by
            rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_le_iff₀ hε_sq_pos]
            calc ‖_‖ ≤ η * ‖xε s - x s‖ ^ 2 := hts (xε s) hd_le_δ
              _ ≤ η * (C₁ * ε) ^ 2 := mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hd_le_Cε 2) hη_pos.le
              _ = ε ^ 2 * (η * C₁ ^ 2) := by ring
          have h_A_s : ‖A s (rem s)‖ ≤ ‖A s‖ * ‖rem s‖ := (A s).le_opNorm _
          have h_B_diff :
              ‖(1 / 2 : ℝ) • (ε ^ 2)⁻¹ •
                (B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s))‖ ≤
              ε * (C₁ + K₁) * K₂ * ‖B s‖ + ε * (C₁ + K₁) * ‖B s‖ * ‖rem s‖ := by
            have h_id : B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s) =
                B s (xε s - x s - ε • δ₁x s) (xε s - x s) +
                B s (ε • δ₁x s) (xε s - x s - ε • δ₁x s) := by
              have h1 : B s (xε s - x s - ε • δ₁x s) (xε s - x s) =
                  B s (xε s - x s) (xε s - x s) - B s (ε • δ₁x s) (xε s - x s) :=
                congrArg (fun L : E →L[ℝ] E ↦ L (xε s - x s))
                  (map_sub (B s) (xε s - x s) (ε • δ₁x s))
              have h2 : B s (ε • δ₁x s) (xε s - x s - ε • δ₁x s) =
                  B s (ε • δ₁x s) (xε s - x s) - B s (ε • δ₁x s) (ε • δ₁x s) := map_sub _ _ _
              rw [h1, h2]; abel
            have h_diff_eq : xε s - x s - ε • δ₁x s = (ε ^ 2) • (δ₂x s + rem s) := by
              have hε2 : ε ^ 2 * (ε ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hε_sq_pos.ne'
              have hsub : (ε ^ 2) • rem s = xε s - x s - ε • δ₁x s - (ε ^ 2) • δ₂x s := by
                dsimp only [rem]; rw [smul_sub, smul_smul, hε2, one_smul]
              rw [smul_add, hsub]; abel
            have h_diff_bd : ‖xε s - x s - ε • δ₁x s‖ ≤ ε ^ 2 * (K₂ + ‖rem s‖) := by
              rw [h_diff_eq, norm_smul, Real.norm_of_nonneg hε_sq_pos.le]
              exact mul_le_mul_of_nonneg_left
                ((norm_add_le _ _).trans (add_le_add_left (hδ₂_bd s hsI) _)) hε_sq_pos.le
            have h_sum_bd : ‖xε s - x s‖ + ‖ε • δ₁x s‖ ≤ (C₁ + K₁) * ε := by
              rw [norm_smul, Real.norm_of_nonneg hε_pos.le]
              have := mul_le_mul_of_nonneg_right (hδ₁_bd s hsI) hε_pos.le
              linarith
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity),
              Real.norm_of_nonneg (by positivity), h_id]
            have h1 : ‖B s (xε s - x s - ε • δ₁x s) (xε s - x s) +
                B s (ε • δ₁x s) (xε s - x s - ε • δ₁x s)‖ ≤
                ‖B s‖ * ‖xε s - x s - ε • δ₁x s‖ * (‖xε s - x s‖ + ‖ε • δ₁x s‖) := by
              calc _ ≤ ‖B s (xε s - x s - ε • δ₁x s) (xε s - x s)‖ +
                      ‖B s (ε • δ₁x s) (xε s - x s - ε • δ₁x s)‖ := norm_add_le _ _
                _ ≤ (‖B s‖ * ‖xε s - x s - ε • δ₁x s‖) * ‖xε s - x s‖ +
                    (‖B s‖ * ‖ε • δ₁x s‖) * ‖xε s - x s - ε • δ₁x s‖ :=
                    add_le_add
                      ((B s _).le_opNorm _ |>.trans
                        (mul_le_mul_of_nonneg_right ((B s).le_opNorm _) (norm_nonneg _)))
                      ((B s _).le_opNorm _ |>.trans
                        (mul_le_mul_of_nonneg_right ((B s).le_opNorm _) (norm_nonneg _)))
                _ = _ := by ring
            have h2 := h1.trans (mul_le_mul
              (mul_le_mul_of_nonneg_left h_diff_bd (norm_nonneg _)) h_sum_bd
              (by positivity) (by positivity))
            have h_half : (1 / 2 : ℝ) * (ε ^ 2)⁻¹ *
                (‖B s‖ * (ε ^ 2 * (K₂ + ‖rem s‖)) * ((C₁ + K₁) * ε)) =
                (1 / 2 : ℝ) * (ε * (C₁ + K₁) * ‖B s‖ * (K₂ + ‖rem s‖)) := by
              field_simp
            have h_le_bound : (1 / 2 : ℝ) * (ε * (C₁ + K₁) * ‖B s‖ * (K₂ + ‖rem s‖)) ≤
                ε * (C₁ + K₁) * K₂ * ‖B s‖ + ε * (C₁ + K₁) * ‖B s‖ * ‖rem s‖ := by
              have hK₁_nn : 0 ≤ K₁ :=
                (norm_nonneg (δ₁x t₀)).trans (hδ₁_bd t₀ (left_mem_Icc.mpr ht₀.2))
              have hK₂_nn : 0 ≤ K₂ :=
                (norm_nonneg (δ₂x t₀)).trans (hδ₂_bd t₀ (left_mem_Icc.mpr ht₀.2))
              have hnn : 0 ≤ ε * (C₁ + K₁) * ‖B s‖ * (K₂ + ‖rem s‖) :=
                mul_nonneg (mul_nonneg (mul_nonneg hε_pos.le (by linarith [hC₁_pos]))
                  (norm_nonneg _)) (add_nonneg hK₂_nn (norm_nonneg _))
              linarith
            have h_step := mul_le_mul_of_nonneg_left h2
              (show 0 ≤ (1 / 2 : ℝ) * (ε ^ 2)⁻¹ by positivity)
            rw [← mul_assoc]
            exact h_step.trans (h_half.trans_le h_le_bound)
          calc _ ≤ ‖(ε ^ 2)⁻¹ • _‖ + ‖A s (rem s)‖ + ‖(1 / 2 : ℝ) • (ε ^ 2)⁻¹ • _‖ :=
                (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
            _ ≤ η * C₁ ^ 2 + ε * (C₁ + K₁) * K₂ * ‖B s‖ + k_gr s * ‖rem s‖ := by
                dsimp only [k_gr]; linarith
      refine h_mono.trans ?_
      have h_sub_Ioc : Ioc t₀ t ⊆ Icc t₀ S.b :=
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
      have h_c_Ioc : IntegrableOn (fun _ : ℝ ↦ η * C₁ ^ 2) (Ioc t₀ t) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have h_B_Ioc : IntegrableOn (fun s ↦ ε * (C₁ + K₁) * K₂ * ‖B s‖) (Ioc t₀ t) :=
        IntegrableOn.mono_set (hI_B.const_mul (ε * (C₁ + K₁) * K₂)) h_sub_Ioc
      have h_krem_Ioc : IntegrableOn (fun s ↦ k_gr s * ‖rem s‖) (Ioc t₀ t) :=
        hi_krem.mono_set h_sub_Ioc
      have h_cB_Ioc : IntegrableOn (fun s ↦ η * C₁ ^ 2 + ε * (C₁ + K₁) * K₂ * ‖B s‖) (Ioc t₀ t) :=
        h_c_Ioc.add h_B_Ioc
      rw [integral_add h_cB_Ioc h_krem_Ioc, integral_add h_c_Ioc h_B_Ioc]
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.1,
        show ∫ a in Ioc t₀ t, k_gr a * ‖rem a‖ = ∫ s in t₀..t, k_gr s * ‖rem s‖ from
          (intervalIntegral.integral_of_le ht.1).symm]
      have h_vol : t - t₀ ≤ S.b - t₀ := sub_le_sub_right ht.2 t₀
      have h_B_le : ∫ s in Ioc t₀ t, ε * (C₁ + K₁) * K₂ * ‖B s‖ ≤
          ε * (C₁ + K₁) * K₂ * I_B_tot := by
        rw [integral_const_mul]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact setIntegral_mono_set hI_B (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Eventually.of_forall fun s hs ↦ Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) hs)
      have h_c_le : (t - t₀) * (η * C₁ ^ 2) ≤ η * C₁ ^ 2 * (S.b - t₀) := by
        nlinarith [mul_nonneg hη_pos.le (sq_nonneg C₁), h_vol]
      linarith [h_c_le, h_B_le]
    exact (norm_add_le _ _).trans (by dsimp only [c₀]; linarith)
  -- Apply `L¹` Grönwall inequality
  intro t ht
  have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
    (u := fun s ↦ ‖rem s‖) (k := k_gr) (C := c₀)
    (hrem_cont.norm.mono (Icc_subset_Icc_right ht.2))
    (hk_int.mono_set (Icc_subset_Icc_right ht.2))
    (Eventually.of_forall fun _ ↦ by positivity)
    (fun u hu ↦ hrem_gr u ⟨hu.1, hu.2.trans ht.2⟩)
    t (right_mem_Icc.mpr ht.1)
  have h_k_le : ∫ s in t₀..t, k_gr s ≤ I_A_tot + ε * (C₁ + K₁) * I_B_tot := by
    rw [intervalIntegral.integral_of_le ht.1]
    refine (setIntegral_mono_set hk_int (Eventually.of_forall fun _ ↦ by positivity)
      (Eventually.of_forall fun s hs ↦
        Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2) hs)).trans_eq ?_
    rw [integral_add hI_A (hI_B.const_mul _), integral_const_mul]
  have h_c₀_lt : c₀ < γ / (2 * E_G) := by
    have h1 : η_j = γ / (8 * E_G) := rfl
    have h2 : η * C₁ ^ 2 * (S.b - t₀) < γ / (8 * E_G) := by
      dsimp only [η]
      have hpos : 0 < C₁ ^ 2 * (S.b - t₀) + 1 := by nlinarith [ht₀.2]
      calc γ / (8 * E_G * (C₁ ^ 2 * (S.b - t₀) + 1)) * C₁ ^ 2 * (S.b - t₀)
          = γ / (8 * E_G) * (C₁ ^ 2 * (S.b - t₀) / (C₁ ^ 2 * (S.b - t₀) + 1)) := by
            field_simp
        _ < γ / (8 * E_G) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one hpos).mpr (by linarith)) (by positivity)
        _ = γ / (8 * E_G) := mul_one _
    have h3 : ε * (C₁ + K₁) * K₂ * I_B_tot < γ / (8 * E_G) := by
      have hε3 : ε < γ / (8 * E_G * ((C₁ + K₁) * K₂ * I_B_tot + 1)) :=
        lt_of_lt_of_le hε_lt.2 ((min_le_right _ _).trans (min_le_left _ _))
      have hpos : 0 < (C₁ + K₁) * K₂ * I_B_tot + 1 := by positivity
      calc ε * (C₁ + K₁) * K₂ * I_B_tot
          = ε * ((C₁ + K₁) * K₂ * I_B_tot) := by ring
        _ ≤ γ / (8 * E_G * ((C₁ + K₁) * K₂ * I_B_tot + 1)) * ((C₁ + K₁) * K₂ * I_B_tot) :=
            mul_le_mul_of_nonneg_right hε3.le (by positivity)
        _ = γ / (8 * E_G) * (((C₁ + K₁) * K₂ * I_B_tot) / ((C₁ + K₁) * K₂ * I_B_tot + 1)) := by
            field_simp
        _ < γ / (8 * E_G) * 1 := mul_lt_mul_of_pos_left
            ((div_lt_one hpos).mpr (by linarith)) (by positivity)
        _ = γ / (8 * E_G) := mul_one _
    dsimp only [c₀]
    calc η_j + η * C₁ ^ 2 * (S.b - t₀) + ε * (C₁ + K₁) * K₂ * I_B_tot
        < γ / (8 * E_G) + γ / (8 * E_G) + γ / (8 * E_G) := by linarith
      _ < γ / (2 * E_G) := by
          have hpos : 0 < γ / (8 * E_G) := by positivity
          have heq : γ / (2 * E_G) = 4 * (γ / (8 * E_G)) := by ring
          linarith
  have h_exp_le : Real.exp (I_A_tot + ε * (C₁ + K₁) * I_B_tot) ≤ 2 * E_G := by
    have hε4 : ε < Real.log 2 / ((C₁ + K₁) * I_B_tot + 1) :=
      lt_of_lt_of_le hε_lt.2 ((min_le_right _ _).trans (min_le_right _ _))
    have hmul : ε * (C₁ + K₁) * I_B_tot ≤ Real.log 2 := by
      have hpos : 0 < (C₁ + K₁) * I_B_tot + 1 := by positivity
      calc ε * (C₁ + K₁) * I_B_tot = ε * ((C₁ + K₁) * I_B_tot) := by ring
        _ ≤ Real.log 2 / ((C₁ + K₁) * I_B_tot + 1) * ((C₁ + K₁) * I_B_tot) :=
            mul_le_mul_of_nonneg_right hε4.le (by positivity)
        _ ≤ Real.log 2 / ((C₁ + K₁) * I_B_tot + 1) * ((C₁ + K₁) * I_B_tot + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = Real.log 2 := by field_simp
    calc Real.exp (I_A_tot + ε * (C₁ + K₁) * I_B_tot)
        = E_G * Real.exp (ε * (C₁ + K₁) * I_B_tot) := Real.exp_add _ _
      _ ≤ E_G * Real.exp (Real.log 2) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hmul) hEG_pos.le
      _ = 2 * E_G := by rw [Real.exp_log (by norm_num)]; ring
  simp only [hε_pair, and_self, ↓reduceDIte, dist_eq_norm]
  change ‖δ₂x t - (ε ^ 2)⁻¹ • (xε t - x t - ε • δ₁x t)‖ < γ
  have h_neg_eq : δ₂x t - (ε ^ 2)⁻¹ • (xε t - x t - ε • δ₁x t) = -rem t := by
    dsimp only [rem]; abel
  rw [show ‖δ₂x t - (ε ^ 2)⁻¹ • (xε t - x t - ε • δ₁x t)‖ = ‖rem t‖ by rw [h_neg_eq, norm_neg]]
  calc ‖rem t‖ ≤ c₀ * Real.exp (∫ s in t₀..t, k_gr s) := hgr
    _ ≤ c₀ * Real.exp (I_A_tot + ε * (C₁ + K₁) * I_B_tot) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr h_k_le) (by positivity)
    _ ≤ c₀ * (2 * E_G) := mul_le_mul_of_nonneg_left h_exp_le (by positivity)
    _ < (γ / (2 * E_G)) * (2 * E_G) :=
        mul_lt_mul_of_pos_right h_c₀_lt (by positivity)
    _ = γ := by field_simp

end SecondOrderNeedle

section SwitchingTimeDifferentiability

/-- **Hybrid switching-time parameter differentiability of state trajectories** ([vinter2000]).
In any real Banach space `E`, consider a two-mode switched ODE
`x_τ'(t) = f₀ t (x_τ t)` on `[a, τ]` and `x_τ'(t) = f₁ t (x_τ t)` on `[τ, b]`, `x_τ a = x₀`.
At any interior switching time `τ₀ ∈ (a, b)` where `f₀, f₁` are continuous in `(t, x)`, `f₁`
is uniformly Lipschitz and Fréchet-differentiable in state along `x_{τ₀}` with derivative `A₁`,
and `f₀` is Lipschitz on a neighborhood of the switching point `(τ₀, x_{τ₀} τ₀)`, the map
`τ ↦ x_τ t` is differentiable at `τ₀` for every `t ∈ (τ₀, b]` with exact jump sensitivity
`δx t` solving `δx t = (f₀ τ₀ (x_{τ₀} τ₀) - f₁ τ₀ (x_{τ₀} τ₀)) + ∫ s in τ₀..t, A₁ s (δx s)`. -/
@[main_result, cite vinter2000
  "Chapter 6, Section 6.4, Switching-time sensitivity for hybrid trajectories"]
theorem hasDerivAt_switching_time_state
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {a b τ₀ r : ℝ} (hr : 0 < r) (ha : a ≤ τ₀ - r) (hb : τ₀ + r ≤ b)
    {f₀ f₁ : ℝ → E → E} {x : ℝ → ℝ → E}
    (hf₀_cont : ContinuousOn (fun p : ℝ × E ↦ f₀ p.1 p.2) (Icc a b ×ˢ univ))
    (hf₁_cont : ContinuousOn (fun p : ℝ × E ↦ f₁ p.1 p.2) (Icc a b ×ˢ univ))
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hf₀_lip : ∀ s ∈ Icc (τ₀ - r) (τ₀ + r), ∀ y₁ y₂ : E, ‖f₀ s y₁ - f₀ s y₂‖ ≤ L₀ * ‖y₁ - y₂‖)
    (hf₁_lip : ∀ s ∈ Icc a b, ∀ y₁ y₂ : E, ‖f₁ s y₁ - f₁ s y₂‖ ≤ L₁ * ‖y₁ - y₂‖)
    (hx_cont : ∀ τ ∈ Icc (τ₀ - r) (τ₀ + r), ContinuousOn (x τ) (Icc a b))
    (hx_pre : ∀ τ ∈ Icc (τ₀ - r) (τ₀ + r), ∀ s ∈ Icc a τ,
      x τ s = x τ₀ a + ∫ t in a..s, f₀ t (x τ t))
    (hx_post : ∀ τ ∈ Icc (τ₀ - r) (τ₀ + r), ∀ s ∈ Icc τ b,
      x τ s = x τ τ + ∫ t in τ..s, f₁ t (x τ t))
    (hx_eq_pre : ∀ τ ∈ Icc (τ₀ - r) (τ₀ + r), ∀ s ∈ Icc a (min τ τ₀), x τ s = x τ₀ s)
    {A₁ : ℝ → E →L[ℝ] E} (hA₁ : ContinuousOn A₁ (Icc τ₀ b))
    (hf₁_taylor : ∀ η > 0, ∃ δ > 0, ∀ s ∈ Icc τ₀ b, ∀ y,
      ‖y - x τ₀ s‖ ≤ δ →
        ‖f₁ s y - f₁ s (x τ₀ s) - A₁ s (y - x τ₀ s)‖ ≤ η * ‖y - x τ₀ s‖)
    {δx : ℝ → E} (hδx_cont : ContinuousOn δx (Icc τ₀ b))
    (hδx_sol : ∀ t ∈ Icc τ₀ b,
      δx t = (f₀ τ₀ (x τ₀ τ₀) - f₁ τ₀ (x τ₀ τ₀)) + ∫ s in τ₀..t, A₁ s (δx s)) :
    (∀ η > 0, ∀ᶠ τ in 𝓝[≠] τ₀, ∀ t ∈ Icc (max τ τ₀) b,
      ‖(τ - τ₀)⁻¹ • (x τ t - x τ₀ t) - δx t‖ ≤ η) ∧
    ∀ t ∈ Ioc τ₀ b, HasDerivAt (fun τ ↦ x τ t) (δx t) τ₀ := by
  have hτ₀_mem : τ₀ ∈ Icc (τ₀ - r) (τ₀ + r) := ⟨by linarith, by linarith⟩
  have hτ₀_ab : τ₀ ∈ Icc a b := ⟨by linarith, by linarith⟩
  have h_sub_Icc : Icc (τ₀ - r) (τ₀ + r) ⊆ Icc a b := Icc_subset_Icc ha hb
  let jump : E := f₀ τ₀ (x τ₀ τ₀) - f₁ τ₀ (x τ₀ τ₀)
  have hf₀_int : ∀ τ ∈ Icc (τ₀ - r) (τ₀ + r),
      IntegrableOn (fun s ↦ f₀ s (x τ s)) (Icc a b) := fun τ hτ ↦
    (hf₀_cont.comp (continuousOn_id.prodMk (hx_cont τ hτ))
      (fun s hs ↦ ⟨hs, mem_univ _⟩)).integrableOn_Icc
  have hf₁_int : ∀ τ ∈ Icc (τ₀ - r) (τ₀ + r),
      IntegrableOn (fun s ↦ f₁ s (x τ s)) (Icc a b) := fun τ hτ ↦
    (hf₁_cont.comp (continuousOn_id.prodMk (hx_cont τ hτ))
      (fun s hs ↦ ⟨hs, mem_univ _⟩)).integrableOn_Icc
  have hA₁_int : IntegrableOn (fun s ↦ ‖A₁ s‖) (Icc τ₀ b) := hA₁.norm.integrableOn_Icc
  have hA₁_bd : ∃ MA ≥ 0, ∀ s ∈ Icc τ₀ b, ‖A₁ s‖ ≤ MA := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hA₁.norm).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨MA, hMA_nn, hMA⟩ := hA₁_bd
  have hδx_bd : ∃ Md ≥ 0, ∀ s ∈ Icc τ₀ b, ‖δx s‖ ≤ Md := by
    obtain ⟨M, hM⟩ := (isCompact_Icc.image_of_continuousOn hδx_cont.norm).bddAbove
    exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM ⟨s, hs, rfl⟩).trans (le_max_left _ _)⟩
  obtain ⟨Md, hMd_nn, hMd⟩ := hδx_bd
  -- Uniform bound on `f₀(s, x τ₀ s)` and `f₁(s, x τ₀ s)` near `τ₀`
  have hc0 : ContinuousOn (fun s ↦ f₀ s (x τ₀ s)) (Icc a b) :=
    hf₀_cont.comp (continuousOn_id.prodMk (hx_cont τ₀ hτ₀_mem)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  have hc1 : ContinuousOn (fun s ↦ f₁ s (x τ₀ s)) (Icc a b) :=
    hf₁_cont.comp (continuousOn_id.prodMk (hx_cont τ₀ hτ₀_mem)) (fun s hs ↦ ⟨hs, mem_univ _⟩)
  obtain ⟨M0, hM0⟩ := (isCompact_Icc.image_of_continuousOn hc0.norm).bddAbove
  obtain ⟨M1, hM1⟩ := (isCompact_Icc.image_of_continuousOn hc1.norm).bddAbove
  let Mf : ℝ := max (max M0 M1) 1
  have hMf_pos : 0 < Mf := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hf0_bd : ∀ s ∈ Icc a b, ‖f₀ s (x τ₀ s)‖ ≤ Mf := fun s hs ↦
    (hM0 ⟨s, hs, rfl⟩).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hf1_bd : ∀ s ∈ Icc a b, ‖f₁ s (x τ₀ s)‖ ≤ Mf := fun s hs ↦
    (hM1 ⟨s, hs, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _))
  -- Grönwall bound on `[τ₁, τ₂]` for the jump error
  have h_jump_gr : ∀ τ ∈ Icc (τ₀ - r) (τ₀ + r),
      ∀ s ∈ Icc (min τ τ₀) (max τ τ₀),
      ‖x τ s - x τ₀ s‖ ≤ (2 * Mf) * |τ - τ₀| * Real.exp (max L₀ L₁ * |τ - τ₀|) := by
    intro τ hτ s hs
    have hτ1_eq : x τ (min τ τ₀) = x τ₀ (min τ τ₀) :=
      hx_eq_pre τ hτ (min τ τ₀) ⟨le_min (ha.trans hτ.1) hτ₀_ab.1, le_rfl⟩
    have h_gr_ineq : ∀ u ∈ Icc (min τ τ₀) (max τ τ₀),
        ‖x τ u - x τ₀ u‖ ≤ (2 * Mf) * |τ - τ₀| +
          ∫ t in (min τ τ₀)..u, max L₀ L₁ * ‖x τ t - x τ₀ t‖ := by
      intro u hu
      have hu_ab : u ∈ Icc a b :=
        ⟨(le_min (ha.trans hτ.1) hτ₀_ab.1).trans hu.1,
         hu.2.trans (max_le (hτ.2.trans hb) hτ₀_ab.2)⟩
      rcases le_or_gt τ₀ τ with hle | hlt
      · have hmin : min τ τ₀ = τ₀ := min_eq_right hle
        have hmax : max τ τ₀ = τ := max_eq_left hle
        rw [hmin] at hu hτ1_eq ⊢; rw [hmax] at hu
        have h1 : x τ u = x τ τ₀ + ∫ t in τ₀..u, f₀ t (x τ t) := by
          have hp1 := hx_pre τ hτ τ₀ ⟨hτ₀_ab.1, hle⟩
          have hp2 := hx_pre τ hτ u ⟨hτ₀_ab.1.trans hu.1, hu.2⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ₀_ab.1).mpr
              ((hf₀_int τ hτ).mono_set (Icc_subset_Icc_right hτ₀_ab.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
              ((hf₀_int τ hτ).mono_set (Icc_subset_Icc hτ₀_ab.1 hu_ab.2)))
          rw [hp2, hp1, ← hadj]; abel
        have h2 : x τ₀ u = x τ₀ τ₀ + ∫ t in τ₀..u, f₁ t (x τ₀ t) :=
          hx_post τ₀ hτ₀_mem u ⟨hu.1, hu_ab.2⟩
        have hdiff : x τ u - x τ₀ u =
            ∫ t in τ₀..u, (f₀ t (x τ t) - f₀ t (x τ₀ t) + (f₀ t (x τ₀ t) - f₁ t (x τ₀ t))) := by
          rw [h1, h2, hτ1_eq]
          rw [show (x τ₀ τ₀ + ∫ t in τ₀..u, f₀ t (x τ t)) -
              (x τ₀ τ₀ + ∫ t in τ₀..u, f₁ t (x τ₀ t)) =
              (∫ t in τ₀..u, f₀ t (x τ t)) - ∫ t in τ₀..u, f₁ t (x τ₀ t) by abel]
          rw [← intervalIntegral.integral_sub
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
              ((hf₀_int τ hτ).mono_set (Icc_subset_Icc hτ₀_ab.1 hu_ab.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
              ((hf₁_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc hτ₀_ab.1 hu_ab.2)))]
          exact intervalIntegral.integral_congr fun t _ ↦ by abel
        rw [hdiff]
        refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
        have h_hi : IntegrableOn
            (fun t ↦ max L₀ L₁ * ‖x τ t - x τ₀ t‖ + 2 * Mf) (Icc τ₀ u) :=
          (((hx_cont τ hτ).sub (hx_cont τ₀ hτ₀_mem)).norm.const_mul _ |>.mono
            (Icc_subset_Icc hτ₀_ab.1 hu_ab.2)).integrableOn_Icc.add
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
        have h_lo : IntegrableOn
            (fun t ↦ ‖f₀ t (x τ t) - f₀ t (x τ₀ t) + (f₀ t (x τ₀ t) - f₁ t (x τ₀ t))‖) (Icc τ₀ u) :=
          (((hf₀_int τ hτ).sub (hf₁_int τ₀ hτ₀_mem)).mono_set
            (Icc_subset_Icc hτ₀_ab.1 hu_ab.2)).norm.congr
              (Eventually.of_forall fun t ↦ by dsimp; congr 1; abel)
        rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
        have hm :
            ∫ t in Ioc τ₀ u, ‖f₀ t (x τ t) - f₀ t (x τ₀ t) + (f₀ t (x τ₀ t) - f₁ t (x τ₀ t))‖ ≤
            ∫ t in Ioc τ₀ u, (max L₀ L₁ * ‖x τ t - x τ₀ t‖ + 2 * Mf) := by
          refine integral_mono_ae (h_lo.mono_set Ioc_subset_Icc_self)
            (h_hi.mono_set Ioc_subset_Icc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht_r : t ∈ Icc (τ₀ - r) (τ₀ + r) :=
            ⟨by linarith [ht.1], ht.2.trans (hu.2.trans hτ.2)⟩
          have ht_ab : t ∈ Icc a b := h_sub_Icc ht_r
          calc ‖f₀ t (x τ t) - f₀ t (x τ₀ t) + (f₀ t (x τ₀ t) - f₁ t (x τ₀ t))‖
              ≤ ‖f₀ t (x τ t) - f₀ t (x τ₀ t)‖ + ‖f₀ t (x τ₀ t) - f₁ t (x τ₀ t)‖ := norm_add_le _ _
            _ ≤ L₀ * ‖x τ t - x τ₀ t‖ + (‖f₀ t (x τ₀ t)‖ + ‖f₁ t (x τ₀ t)‖) :=
                add_le_add (hf₀_lip t ht_r _ _) (norm_sub_le _ _)
            _ ≤ max L₀ L₁ * ‖x τ t - x τ₀ t‖ + 2 * Mf := by
                have := mul_le_mul_of_nonneg_right (le_max_left L₀ L₁)
                  (norm_nonneg (x τ t - x τ₀ t))
                linarith [hf0_bd t ht_ab, hf1_bd t ht_ab]
        refine hm.trans ?_
        have h_c_i : IntegrableOn (fun t ↦ max L₀ L₁ * ‖x τ t - x τ₀ t‖) (Ioc τ₀ u) :=
          (((hx_cont τ hτ).sub (hx_cont τ₀ hτ₀_mem)).norm.const_mul _ |>.mono
            (Icc_subset_Icc hτ₀_ab.1 hu_ab.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [integral_add h_c_i (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hu.1]
        have habs : |τ - τ₀| = τ - τ₀ := abs_of_nonneg (by linarith)
        rw [habs]; nlinarith [hu.2]
      · have hmin : min τ τ₀ = τ := min_eq_left hlt.le
        have hmax : max τ τ₀ = τ₀ := max_eq_right hlt.le
        rw [hmin] at hu hτ1_eq ⊢; rw [hmax] at hu
        have h1 : x τ u = x τ τ + ∫ t in τ..u, f₁ t (x τ t) :=
          hx_post τ hτ u ⟨hu.1, hu_ab.2⟩
        have h2 : x τ₀ u = x τ₀ τ + ∫ t in τ..u, f₀ t (x τ₀ t) := by
          have hp1 := hx_pre τ₀ hτ₀_mem τ ⟨ha.trans hτ.1, hlt.le⟩
          have hp2 := hx_pre τ₀ hτ₀_mem u ⟨(ha.trans hτ.1).trans hu.1, hu.2⟩
          have hadj := intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans hτ.1)).mpr
              ((hf₀_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc_right (hτ.2.trans hb))))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
              ((hf₀_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc (ha.trans hτ.1) hu_ab.2)))
          rw [hp2, hp1, ← hadj]; abel
        have hdiff : x τ u - x τ₀ u =
            ∫ t in τ..u, (f₁ t (x τ t) - f₁ t (x τ₀ t) + (f₁ t (x τ₀ t) - f₀ t (x τ₀ t))) := by
          rw [h1, h2, hτ1_eq]
          rw [show (x τ₀ τ + ∫ t in τ..u, f₁ t (x τ t)) -
              (x τ₀ τ + ∫ t in τ..u, f₀ t (x τ₀ t)) =
              (∫ t in τ..u, f₁ t (x τ t)) - ∫ t in τ..u, f₀ t (x τ₀ t) by abel]
          rw [← intervalIntegral.integral_sub
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
              ((hf₁_int τ hτ).mono_set (Icc_subset_Icc (ha.trans hτ.1) hu_ab.2)))
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hu.1).mpr
              ((hf₀_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc (ha.trans hτ.1) hu_ab.2)))]
          exact intervalIntegral.integral_congr fun t _ ↦ by abel
        rw [hdiff]
        refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
        have h_hi : IntegrableOn
            (fun t ↦ max L₀ L₁ * ‖x τ t - x τ₀ t‖ + 2 * Mf) (Icc τ u) :=
          (((hx_cont τ hτ).sub (hx_cont τ₀ hτ₀_mem)).norm.const_mul _ |>.mono
            (Icc_subset_Icc (ha.trans hτ.1) hu_ab.2)).integrableOn_Icc.add
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
        have h_lo : IntegrableOn
            (fun t ↦ ‖f₁ t (x τ t) - f₁ t (x τ₀ t) + (f₁ t (x τ₀ t) - f₀ t (x τ₀ t))‖) (Icc τ u) :=
          (((hf₁_int τ hτ).sub (hf₀_int τ₀ hτ₀_mem)).mono_set
            (Icc_subset_Icc (ha.trans hτ.1) hu_ab.2)).norm.congr
              (Eventually.of_forall fun t ↦ by dsimp; congr 1; abel)
        rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
        have hm :
            ∫ t in Ioc τ u, ‖f₁ t (x τ t) - f₁ t (x τ₀ t) + (f₁ t (x τ₀ t) - f₀ t (x τ₀ t))‖ ≤
            ∫ t in Ioc τ u, (max L₀ L₁ * ‖x τ t - x τ₀ t‖ + 2 * Mf) := by
          refine integral_mono_ae (h_lo.mono_set Ioc_subset_Icc_self)
            (h_hi.mono_set Ioc_subset_Icc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          have ht_ab : t ∈ Icc a b := ⟨(ha.trans hτ.1).trans ht.1.le, ht.2.trans hu_ab.2⟩
          calc ‖f₁ t (x τ t) - f₁ t (x τ₀ t) + (f₁ t (x τ₀ t) - f₀ t (x τ₀ t))‖
              ≤ ‖f₁ t (x τ t) - f₁ t (x τ₀ t)‖ + ‖f₁ t (x τ₀ t) - f₀ t (x τ₀ t)‖ := norm_add_le _ _
            _ ≤ L₁ * ‖x τ t - x τ₀ t‖ + (‖f₁ t (x τ₀ t)‖ + ‖f₀ t (x τ₀ t)‖) :=
                add_le_add (hf₁_lip t ht_ab _ _) (norm_sub_le _ _)
            _ ≤ max L₀ L₁ * ‖x τ t - x τ₀ t‖ + 2 * Mf := by
                have := mul_le_mul_of_nonneg_right (le_max_right L₀ L₁)
                  (norm_nonneg (x τ t - x τ₀ t))
                linarith [hf0_bd t ht_ab, hf1_bd t ht_ab]
        refine hm.trans ?_
        have h_c_i : IntegrableOn (fun t ↦ max L₀ L₁ * ‖x τ t - x τ₀ t‖) (Ioc τ u) :=
          (((hx_cont τ hτ).sub (hx_cont τ₀ hτ₀_mem)).norm.const_mul _ |>.mono
            (Icc_subset_Icc (ha.trans hτ.1) hu_ab.2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
        rw [integral_add h_c_i (integrableOn_const (hs := measure_Ioc_lt_top.ne))]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hu.1]
        have habs : |τ - τ₀| = τ₀ - τ := by rw [abs_of_neg (by linarith)]; ring
        rw [habs]; nlinarith [hu.2]
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun t ↦ ‖x τ t - x τ₀ t‖) (k := fun _ ↦ max L₀ L₁) (C := 2 * Mf * |τ - τ₀|)
      (((hx_cont τ hτ).sub (hx_cont τ₀ hτ₀_mem)).norm.mono
        (Icc_subset_Icc (le_min (ha.trans hτ.1) hτ₀_ab.1)
          (max_le (hτ.2.trans hb) hτ₀_ab.2)))
      (integrableOn_const (hs := measure_Icc_lt_top.ne))
      (Eventually.of_forall fun _ ↦ le_trans hL₀ (le_max_left _ _))
      h_gr_ineq s hs
    have hlen : s - min τ τ₀ ≤ |τ - τ₀| := by
      have : max τ τ₀ - min τ τ₀ = |τ - τ₀| := by
        rcases le_or_gt τ₀ τ with h | h
        · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]
        · rw [max_eq_right h.le, min_eq_left h.le, abs_of_neg (by linarith)]; ring
      linarith [hs.2]
    refine hgr.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left hlen (le_trans hL₀ (le_max_left _ _))
  -- Exact first-order jump expansion at `max τ τ₀`
  let C_jump : ℝ := 2 * Mf * Real.exp (max L₀ L₁ * r)
  have hCj_pos : 0 < C_jump := by positivity
  have h_jump_lim : ∀ η > 0, ∀ᶠ τ in 𝓝[≠] τ₀,
      ‖(τ - τ₀)⁻¹ • (x τ (max τ τ₀) - x τ₀ (max τ τ₀)) - jump‖ ≤ η := by
    intro η hη
    let ε_c : ℝ := η / 4
    have hεc : 0 < ε_c := by positivity
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuousOn_iff.mp hc0 τ₀ hτ₀_ab ε_c hεc
    obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousOn_iff.mp hc1 τ₀ hτ₀_ab ε_c hεc
    let δ_t : ℝ := min (min r (min δ₀ δ₁)) (η / (2 * max L₀ L₁ * C_jump + 1))
    have hδt_pos : 0 < δ_t := lt_min (lt_min hr (lt_min hδ₀_pos hδ₁_pos)) (by positivity)
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hδt_pos)] with τ hne hball
    have hdist : |τ - τ₀| < δ_t := by simpa [mem_ball, Real.dist_eq] using hball
    have hτ_r : τ ∈ Icc (τ₀ - r) (τ₀ + r) := by
      have : |τ - τ₀| < r := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩
    have hτ_d0 : |τ - τ₀| < δ₀ :=
      lt_of_lt_of_le hdist ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hτ_d1 : |τ - τ₀| < δ₁ :=
      lt_of_lt_of_le hdist ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hτ_ne : τ - τ₀ ≠ 0 := sub_ne_zero.mpr hne
    have h_gr_τ : ∀ s ∈ Icc (min τ τ₀) (max τ τ₀), ‖x τ s - x τ₀ s‖ ≤ C_jump * |τ - τ₀| := by
      intro s hs
      have h1 := h_jump_gr τ hτ_r s hs
      have h2 : |τ - τ₀| ≤ r :=
        le_of_lt (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
      exact h1.trans (by
        dsimp only [C_jump]
        calc 2 * Mf * |τ - τ₀| * Real.exp (max L₀ L₁ * |τ - τ₀|)
            ≤ 2 * Mf * |τ - τ₀| * Real.exp (max L₀ L₁ * r) :=
              mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
                (mul_le_mul_of_nonneg_left h2 (le_trans hL₀ (le_max_left _ _)))) (by positivity)
          _ = 2 * Mf * Real.exp (max L₀ L₁ * r) * |τ - τ₀| := by ring)
    have h_lip_err : max L₀ L₁ * C_jump * |τ - τ₀| ≤ η / 2 := by
      have hε : |τ - τ₀| < η / (2 * max L₀ L₁ * C_jump + 1) :=
        lt_of_lt_of_le hdist (min_le_right _ _)
      have hpos : 0 < 2 * max L₀ L₁ * C_jump + 1 := by positivity
      calc max L₀ L₁ * C_jump * |τ - τ₀|
          = |τ - τ₀| * (max L₀ L₁ * C_jump) := by ring
        _ ≤ η / (2 * max L₀ L₁ * C_jump + 1) * (max L₀ L₁ * C_jump) :=
            mul_le_mul_of_nonneg_right hε.le (by positivity)
        _ ≤ η / (2 * max L₀ L₁ * C_jump + 1) * (max L₀ L₁ * C_jump + 1 / 2) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = η / 2 := by field_simp
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmax : max τ τ₀ = τ₀ := max_eq_right hlt.le
      have hmin : min τ τ₀ = τ := min_eq_left hlt.le
      rw [hmax]
      have hτ_eq := hx_eq_pre τ hτ_r τ ⟨ha.trans hτ_r.1, by simp [hlt.le]⟩
      have h1 := hx_post τ hτ_r τ₀ ⟨hlt.le, hτ₀_ab.2⟩
      have h2 : x τ₀ τ₀ = x τ₀ τ + ∫ s in τ..τ₀, f₀ s (x τ₀ s) := by
        have hp1 := hx_pre τ₀ hτ₀_mem τ ⟨ha.trans hτ_r.1, hlt.le⟩
        have hp2 := hx_pre τ₀ hτ₀_mem τ₀ ⟨hτ₀_ab.1, le_rfl⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le (ha.trans hτ_r.1)).mpr
            ((hf₀_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc_right (hτ_r.2.trans hb))))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
            ((hf₀_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc (ha.trans hτ_r.1) hτ₀_ab.2)))
        rw [hp2, hp1, ← hadj]; abel
      have hdiff : x τ τ₀ - x τ₀ τ₀ - (τ - τ₀) • jump =
          ∫ s in τ..τ₀, (f₁ s (x τ s) - f₁ s (x τ₀ s) +
            (f₁ s (x τ₀ s) - f₁ τ₀ (x τ₀ τ₀)) - (f₀ s (x τ₀ s) - f₀ τ₀ (x τ₀ τ₀))) := by
        rw [h1, hτ_eq]
        conv_lhs => rw [h2]
        have hconst : (τ - τ₀) • jump = ∫ _ in τ..τ₀, (f₁ τ₀ (x τ₀ τ₀) - f₀ τ₀ (x τ₀ τ₀)) := by
          rw [intervalIntegral.integral_const, show τ₀ - τ = -(τ - τ₀) by ring]
          dsimp only [jump]
          rw [neg_smul, ← smul_neg, neg_sub]
        rw [hconst]
        have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
          ((hf₁_int τ hτ_r).mono_set (Icc_subset_Icc (ha.trans hτ_r.1) hτ₀_ab.2))
        have hi0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hlt.le).mpr
          ((hf₀_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc (ha.trans hτ_r.1) hτ₀_ab.2))
        have h_eq1 : (x τ₀ τ + ∫ s in τ..τ₀, f₁ s (x τ s)) -
            (x τ₀ τ + ∫ s in τ..τ₀, f₀ s (x τ₀ s)) =
            ∫ s in τ..τ₀, (f₁ s (x τ s) - f₀ s (x τ₀ s)) := by
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi1 hi0]
        rw [h_eq1, ← intervalIntegral.integral_sub (hi1.sub hi0) intervalIntegrable_const]
        exact intervalIntegral.integral_congr fun s _ ↦ by abel
      have hpos : 0 < τ₀ - τ := by linarith
      have habs : |τ - τ₀| = τ₀ - τ := by rw [abs_of_neg (by linarith)]; ring
      have h_fact : (τ - τ₀)⁻¹ • (x τ τ₀ - x τ₀ τ₀) - jump =
          (τ - τ₀)⁻¹ • (x τ τ₀ - x τ₀ τ₀ - (τ - τ₀) • jump) := by
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]
      rw [h_fact, norm_smul, Real.norm_eq_abs, abs_inv, habs, inv_mul_le_iff₀ hpos, hdiff]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun s hs ↦ ?_).trans_eq ?_
      · rw [uIoc_of_le hlt.le] at hs
        have hs_ab : s ∈ Icc a b := ⟨(ha.trans hτ_r.1).trans hs.1.le, hs.2.trans hτ₀_ab.2⟩
        have hs_mm : s ∈ Icc (min τ τ₀) (max τ τ₀) := by rw [hmin, hmax]; exact ⟨hs.1.le, hs.2⟩
        have hd0 : ‖f₀ s (x τ₀ s) - f₀ τ₀ (x τ₀ τ₀)‖ ≤ ε_c := by
          have := hδ₀ s hs_ab (by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1, habs])
          rw [← dist_eq_norm]; exact this.le
        have hd1 : ‖f₁ s (x τ₀ s) - f₁ τ₀ (x τ₀ τ₀)‖ ≤ ε_c := by
          have := hδ₁ s hs_ab (by
            rw [Real.dist_eq, abs_of_nonpos (by linarith [hs.2])]; linarith [hs.1, habs])
          rw [← dist_eq_norm]; exact this.le
        have hdl : ‖f₁ s (x τ s) - f₁ s (x τ₀ s)‖ ≤ η / 2 := by
          have h1 := (hf₁_lip s hs_ab _ _).trans
            (mul_le_mul_of_nonneg_left (h_gr_τ s hs_mm) hL₁)
          have h2 := mul_le_mul_of_nonneg_right (le_max_right L₀ L₁)
            (mul_nonneg hCj_pos.le (abs_nonneg (τ - τ₀)))
          linarith
        have htri : ‖f₁ s (x τ s) - f₁ s (x τ₀ s) + (f₁ s (x τ₀ s) - f₁ τ₀ (x τ₀ τ₀)) -
              (f₀ s (x τ₀ s) - f₀ τ₀ (x τ₀ τ₀))‖ ≤
            ‖f₁ s (x τ s) - f₁ s (x τ₀ s)‖ + ‖f₁ s (x τ₀ s) - f₁ τ₀ (x τ₀ τ₀)‖ +
              ‖f₀ s (x τ₀ s) - f₀ τ₀ (x τ₀ τ₀)‖ :=
          (norm_sub_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        dsimp only [ε_c] at hd0 hd1; linarith
      · rw [abs_of_pos hpos]; ring
    · have hmax : max τ τ₀ = τ := max_eq_left hgt.le
      have hmin : min τ τ₀ = τ₀ := min_eq_right hgt.le
      rw [hmax]
      have hτ_eq := hx_eq_pre τ hτ_r τ₀ ⟨hτ₀_ab.1, by simp [hgt.le]⟩
      have h1 : x τ τ = x τ τ₀ + ∫ s in τ₀..τ, f₀ s (x τ s) := by
        have hp1 := hx_pre τ hτ_r τ₀ ⟨hτ₀_ab.1, hgt.le⟩
        have hp2 := hx_pre τ hτ_r τ ⟨ha.trans hτ_r.1, le_rfl⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hτ₀_ab.1).mpr
            ((hf₀_int τ hτ_r).mono_set (Icc_subset_Icc_right hτ₀_ab.2)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
            ((hf₀_int τ hτ_r).mono_set (Icc_subset_Icc hτ₀_ab.1 (hτ_r.2.trans hb))))
        rw [hp2, hp1, ← hadj]; abel
      have h2 := hx_post τ₀ hτ₀_mem τ ⟨hgt.le, hτ_r.2.trans hb⟩
      have hdiff : x τ τ - x τ₀ τ - (τ - τ₀) • jump =
          ∫ s in τ₀..τ, (f₀ s (x τ s) - f₀ s (x τ₀ s) +
            (f₀ s (x τ₀ s) - f₀ τ₀ (x τ₀ τ₀)) - (f₁ s (x τ₀ s) - f₁ τ₀ (x τ₀ τ₀))) := by
        rw [h1, h2, hτ_eq]
        have hconst : (τ - τ₀) • jump = ∫ _ in τ₀..τ, jump := by
          rw [intervalIntegral.integral_const]
        rw [hconst]
        have hi0 := (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
          ((hf₀_int τ hτ_r).mono_set (Icc_subset_Icc hτ₀_ab.1 (hτ_r.2.trans hb)))
        have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hgt.le).mpr
          ((hf₁_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc hτ₀_ab.1 (hτ_r.2.trans hb)))
        have h_eq1 : (x τ₀ τ₀ + ∫ s in τ₀..τ, f₀ s (x τ s)) -
            (x τ₀ τ₀ + ∫ s in τ₀..τ, f₁ s (x τ₀ s)) =
            ∫ s in τ₀..τ, (f₀ s (x τ s) - f₁ s (x τ₀ s)) := by
          rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub hi0 hi1]
        rw [h_eq1, ← intervalIntegral.integral_sub (hi0.sub hi1) intervalIntegrable_const]
        exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [jump]; abel
      have hpos : 0 < τ - τ₀ := by linarith
      have habs : |τ - τ₀| = τ - τ₀ := abs_of_pos hpos
      have h_fact : (τ - τ₀)⁻¹ • (x τ τ - x τ₀ τ) - jump =
          (τ - τ₀)⁻¹ • (x τ τ - x τ₀ τ - (τ - τ₀) • jump) := by
        simp only [smul_sub, smul_smul, inv_mul_cancel₀ hτ_ne, one_smul]
      rw [h_fact, norm_smul, Real.norm_eq_abs, abs_inv, habs, inv_mul_le_iff₀ hpos, hdiff]
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := η) fun s hs ↦ ?_).trans_eq ?_
      · rw [uIoc_of_le hgt.le] at hs
        have hs_r : s ∈ Icc (τ₀ - r) (τ₀ + r) := ⟨by linarith [hs.1], hs.2.trans hτ_r.2⟩
        have hs_ab : s ∈ Icc a b := h_sub_Icc hs_r
        have hs_mm : s ∈ Icc (min τ τ₀) (max τ τ₀) := by rw [hmin, hmax]; exact ⟨hs.1.le, hs.2⟩
        have hd0 : ‖f₀ s (x τ₀ s) - f₀ τ₀ (x τ₀ τ₀)‖ ≤ ε_c := by
          have := hδ₀ s hs_ab (by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2, habs])
          rw [← dist_eq_norm]; exact this.le
        have hd1 : ‖f₁ s (x τ₀ s) - f₁ τ₀ (x τ₀ τ₀)‖ ≤ ε_c := by
          have := hδ₁ s hs_ab (by
            rw [Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2, habs])
          rw [← dist_eq_norm]; exact this.le
        have hdl : ‖f₀ s (x τ s) - f₀ s (x τ₀ s)‖ ≤ η / 2 := by
          have h1 := (hf₀_lip s hs_r _ _).trans
            (mul_le_mul_of_nonneg_left (h_gr_τ s hs_mm) hL₀)
          have h2 := mul_le_mul_of_nonneg_right (le_max_left L₀ L₁)
            (mul_nonneg hCj_pos.le (abs_nonneg (τ - τ₀)))
          linarith
        have htri := (norm_sub_le (f₀ s (x τ s) - f₀ s (x τ₀ s) +
            (f₀ s (x τ₀ s) - f₀ τ₀ (x τ₀ τ₀))) (f₁ s (x τ₀ s) - f₁ τ₀ (x τ₀ τ₀))).trans
            (add_le_add_left (norm_add_le _ _) _)
        dsimp only [ε_c] at hd0 hd1; linarith
      · rw [abs_of_pos hpos]; ring
  -- Main uniform bound on `[max τ τ₀, b]` via Grönwall
  have h_unif : ∀ η > 0, ∀ᶠ τ in 𝓝[≠] τ₀, ∀ t ∈ Icc (max τ τ₀) b,
      ‖(τ - τ₀)⁻¹ • (x τ t - x τ₀ t) - δx t‖ ≤ η := by
    intro η hη
    let E_G : ℝ := Real.exp (MA * (b - τ₀))
    have hEG_pos : 0 < E_G := Real.exp_pos _
    let η_j : ℝ := η / (3 * E_G)
    have hηj_pos : 0 < η_j := by positivity
    let C_post : ℝ := (‖jump‖ + 1) * Real.exp (L₁ * (b - τ₀))
    have hCp_pos : 0 < C_post := by positivity
    let η_tay : ℝ := η / (3 * E_G * (C_post * (b - τ₀) + 1))
    have hηt_pos : 0 < η_tay := by
      have : 0 < C_post * (b - τ₀) + 1 := by
        linarith [mul_nonneg hCp_pos.le (sub_nonneg.mpr hτ₀_ab.2)]
      positivity
    obtain ⟨δ_tay, hδt_pos, hδt⟩ := hf₁_taylor η_tay hηt_pos
    let δ_A : ℝ := η / (3 * E_G * (MA * Md + Mf + 1))
    have hδA_pos : 0 < δ_A := by positivity
    let δ_all : ℝ := min (min r (δ_tay / C_post)) (min δ_A (1 / (C_jump + 1)))
    have hδ_all_pos : 0 < δ_all :=
      lt_min (lt_min hr (by positivity)) (lt_min hδA_pos (by positivity))
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds τ₀ hδ_all_pos),
      h_jump_lim (min η_j 1) (lt_min hηj_pos zero_lt_one)] with τ hne hball hj_ok
    have hdist : |τ - τ₀| < δ_all := by simpa [mem_ball, Real.dist_eq] using hball
    have hτ_r : τ ∈ Icc (τ₀ - r) (τ₀ + r) := by
      have : |τ - τ₀| < r := lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))
      exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩
    have hτ_ne : τ - τ₀ ≠ 0 := sub_ne_zero.mpr hne
    let m : ℝ := max τ τ₀
    have hm_ge_τ : τ ≤ m := le_max_left _ _
    have hm_ge_τ₀ : τ₀ ≤ m := le_max_right _ _
    have hm_le_b : m ≤ b := max_le (hτ_r.2.trans hb) hτ₀_ab.2
    -- First get `‖x τ t - x τ₀ t‖ ≤ C_post * |τ - τ₀|` on `[m, b]`
    have h_m_bd : ‖x τ m - x τ₀ m‖ ≤ (‖jump‖ + 1) * |τ - τ₀| := by
      have h1 : ‖(τ - τ₀)⁻¹ • (x τ m - x τ₀ m) - jump‖ ≤ 1 := hj_ok.trans (min_le_right _ _)
      have h2 : ‖(τ - τ₀)⁻¹ • (x τ m - x τ₀ m)‖ ≤ ‖jump‖ + 1 := by
        calc _ = ‖((τ - τ₀)⁻¹ • (x τ m - x τ₀ m) - jump) + jump‖ := by abel_nf
          _ ≤ ‖(τ - τ₀)⁻¹ • (x τ m - x τ₀ m) - jump‖ + ‖jump‖ := norm_add_le _ _
          _ ≤ ‖jump‖ + 1 := by linarith
      rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hτ_ne)] at h2
      linarith [h2]
    have h_diff_post : ∀ t ∈ Icc m b, x τ t - x τ₀ t = (x τ m - x τ₀ m) +
        ∫ s in m..t, (f₁ s (x τ s) - f₁ s (x τ₀ s)) := by
      intro t ht
      have h1 : x τ t = x τ m + ∫ s in m..t, f₁ s (x τ s) := by
        have hp1 := hx_post τ hτ_r m ⟨hm_ge_τ, hm_le_b⟩
        have hp2 := hx_post τ hτ_r t ⟨hm_ge_τ.trans ht.1, ht.2⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_ge_τ).mpr
            ((hf₁_int τ hτ_r).mono_set (Icc_subset_Icc (ha.trans hτ_r.1) hm_le_b)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hf₁_int τ hτ_r).mono_set (Icc_subset_Icc ((ha.trans hτ_r.1).trans hm_ge_τ) ht.2)))
        rw [hp2, hp1, ← hadj]; abel
      have h2 : x τ₀ t = x τ₀ m + ∫ s in m..t, f₁ s (x τ₀ s) := by
        have hp1 := hx_post τ₀ hτ₀_mem m ⟨hm_ge_τ₀, hm_le_b⟩
        have hp2 := hx_post τ₀ hτ₀_mem t ⟨hm_ge_τ₀.trans ht.1, ht.2⟩
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_ge_τ₀).mpr
            ((hf₁_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc hτ₀_ab.1 hm_le_b)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            ((hf₁_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc (hτ₀_ab.1.trans hm_ge_τ₀) ht.2)))
        rw [hp2, hp1, ← hadj]; abel
      rw [h1, h2, add_sub_add_comm, ← intervalIntegral.integral_sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hf₁_int τ hτ_r).mono_set (Icc_subset_Icc ((ha.trans hτ_r.1).trans hm_ge_τ) ht.2)))
        ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          ((hf₁_int τ₀ hτ₀_mem).mono_set (Icc_subset_Icc (hτ₀_ab.1.trans hm_ge_τ₀) ht.2)))]
    have h_post_O : ∀ t ∈ Icc m b, ‖x τ t - x τ₀ t‖ ≤ C_post * |τ - τ₀| := by
      intro t ht
      have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
        (u := fun s ↦ ‖x τ s - x τ₀ s‖) (k := fun _ ↦ L₁) (C := (‖jump‖ + 1) * |τ - τ₀|)
        (((hx_cont τ hτ_r).sub (hx_cont τ₀ hτ₀_mem)).norm.mono
          (Icc_subset_Icc (hτ₀_ab.1.trans hm_ge_τ₀) le_rfl))
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hL₁)
        (fun u hu ↦ by
          rw [h_diff_post u hu]
          refine (norm_add_le _ _).trans (add_le_add h_m_bd ?_)
          refine (intervalIntegral.norm_integral_le_integral_norm hu.1).trans ?_
          rw [intervalIntegral.integral_of_le hu.1, intervalIntegral.integral_of_le hu.1]
          refine integral_mono_ae
            ((((hf₁_int τ hτ_r).sub (hf₁_int τ₀ hτ₀_mem)).mono_set
              (Ioc_subset_Icc_self.trans (Icc_subset_Icc (hτ₀_ab.1.trans hm_ge_τ₀) hu.2))).norm)
            ((((hx_cont τ hτ_r).sub (hx_cont τ₀ hτ₀_mem)).norm.const_mul L₁ |>.mono
              (Icc_subset_Icc (hτ₀_ab.1.trans hm_ge_τ₀) hu.2)).integrableOn_Icc.mono_set
              Ioc_subset_Icc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          exact hf₁_lip s ⟨(hτ₀_ab.1.trans hm_ge_τ₀).trans hs.1.le, hs.2.trans hu.2⟩ _ _)
        t ht
      refine hgr.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
        (mul_nonneg (add_nonneg (norm_nonneg jump) zero_le_one) (abs_nonneg (τ - τ₀)))).trans_eq
        (by dsimp only [C_post]; ring))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) hL₁
    -- Now Grönwall on `rem t = (τ - τ₀)⁻¹ • (x τ t - x τ₀ t) - δx t` over `[m, b]`
    let rem : ℝ → E := fun t ↦ (τ - τ₀)⁻¹ • (x τ t - x τ₀ t) - δx t
    have hrem_cont : ContinuousOn rem (Icc m b) :=
      ((((hx_cont τ hτ_r).sub (hx_cont τ₀ hτ₀_mem)).mono
        (Icc_subset_Icc (hτ₀_ab.1.trans hm_ge_τ₀) le_rfl)).const_smul (τ - τ₀)⁻¹).sub
        (hδx_cont.mono (Icc_subset_Icc_left hm_ge_τ₀))
    have hδx_m : δx m - jump = ∫ s in τ₀..m, A₁ s (δx s) := by
      have := hδx_sol m ⟨hm_ge_τ₀, hm_le_b⟩
      dsimp only [jump] at this ⊢; rw [this]; abel
    have h_m_rem : ‖rem m‖ ≤ η_j + MA * Md * |τ - τ₀| := by
      have h1 : ‖(τ - τ₀)⁻¹ • (x τ m - x τ₀ m) - jump‖ ≤ η_j := hj_ok.trans (min_le_left _ _)
      have h2 : ‖δx m - jump‖ ≤ MA * Md * |τ - τ₀| := by
        rw [hδx_m]
        have := intervalIntegral.norm_integral_le_of_norm_le_const (C := MA * Md) fun s hs ↦ by
          rw [uIoc_of_le hm_ge_τ₀] at hs
          have hs' : s ∈ Icc τ₀ b := ⟨hs.1.le, hs.2.trans hm_le_b⟩
          exact (A₁ s).le_opNorm _ |>.trans
            (mul_le_mul (hMA s hs') (hMd s hs') (norm_nonneg _) hMA_nn)
        have hlen : m - τ₀ ≤ |τ - τ₀| := by
          rcases le_or_gt τ τ₀ with h | h
          · simp [m, max_eq_right h, abs_nonneg]
          · simp [m, max_eq_left h.le, abs_of_pos (sub_pos.mpr h)]
        rw [abs_of_nonneg (sub_nonneg.mpr hm_ge_τ₀)] at this
        exact this.trans (mul_le_mul_of_nonneg_left hlen (by positivity))
      calc ‖rem m‖
          = ‖((τ - τ₀)⁻¹ • (x τ m - x τ₀ m) - jump) - (δx m - jump)‖ := by dsimp only [rem]; abel_nf
        _ ≤ ‖(τ - τ₀)⁻¹ • (x τ m - x τ₀ m) - jump‖ + ‖δx m - jump‖ := norm_sub_le _ _
        _ ≤ η_j + MA * Md * |τ - τ₀| := add_le_add h1 h2
    have hrem_gr : ∀ t ∈ Icc m b,
        ‖rem t‖ ≤ (η_j + MA * Md * |τ - τ₀| + η_tay * C_post * (b - τ₀)) +
          ∫ s in m..t, MA * ‖rem s‖ := by
      intro t ht
      have hδx_sub : δx t - δx m = ∫ s in m..t, A₁ s (δx s) := by
        have h1 := hδx_sol m ⟨hm_ge_τ₀, hm_le_b⟩
        have h2 := hδx_sol t ⟨hm_ge_τ₀.trans ht.1, ht.2⟩
        have hAδ_int : IntegrableOn (fun s ↦ A₁ s (δx s)) (Icc τ₀ b) :=
          (hA₁.clm_apply hδx_cont).integrableOn_Icc
        have hadj := intervalIntegral.integral_add_adjacent_intervals
          ((intervalIntegrable_iff_integrableOn_Icc_of_le hm_ge_τ₀).mpr
            (hAδ_int.mono_set (Icc_subset_Icc_right hm_le_b)))
          ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
            (hAδ_int.mono_set (Icc_subset_Icc hm_ge_τ₀ ht.2)))
        rw [h2, h1, ← hadj]; abel
      have hi_fdiff := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
        (((hf₁_int τ hτ_r).sub (hf₁_int τ₀ hτ₀_mem)).mono_set
          (Icc_subset_Icc (hτ₀_ab.1.trans hm_ge_τ₀) ht.2))
      have hi_Aδ : IntervalIntegrable (fun s ↦ A₁ s (δx s)) volume m t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hA₁.clm_apply hδx_cont).integrableOn_Icc).mono_set (Icc_subset_Icc hm_ge_τ₀ ht.2))
      have hi_Arem : IntervalIntegrable (fun s ↦ A₁ s (rem s)) volume m t :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
          (((hA₁.mono (Icc_subset_Icc hm_ge_τ₀ ht.2)).clm_apply
            (hrem_cont.mono (Icc_subset_Icc_right ht.2))).integrableOn_Icc)
      have h_eq : rem t = rem m +
          ∫ s in m..t, ((τ - τ₀)⁻¹ • (f₁ s (x τ s) - f₁ s (x τ₀ s) - A₁ s (x τ s - x τ₀ s)) +
            A₁ s (rem s)) := by
        have halg : ∀ s, (τ - τ₀)⁻¹ • (f₁ s (x τ s) - f₁ s (x τ₀ s) - A₁ s (x τ s - x τ₀ s)) +
            A₁ s (rem s) = (τ - τ₀)⁻¹ • (f₁ s (x τ s) - f₁ s (x τ₀ s)) - A₁ s (δx s) := fun s ↦ by
          have : A₁ s (rem s) = (τ - τ₀)⁻¹ • A₁ s (x τ s - x τ₀ s) - A₁ s (δx s) := by
            simp only [rem, map_sub, map_smul]
          rw [this, smul_sub]; abel
        have hsm_f : IntervalIntegrable
            (fun s ↦ (τ - τ₀)⁻¹ • (f₁ s (x τ s) - f₁ s (x τ₀ s))) volume m t :=
          ⟨hi_fdiff.1.smul (τ - τ₀)⁻¹, hi_fdiff.2.smul (τ - τ₀)⁻¹⟩
        rw [intervalIntegral.integral_congr fun s _ ↦ halg s,
          intervalIntegral.integral_sub hsm_f hi_Aδ,
          intervalIntegral.integral_smul]
        dsimp only [rem]
        rw [h_diff_post t ht, show δx t = δx m + ∫ s in m..t, A₁ s (δx s) by rw [← hδx_sub]; abel,
          smul_add]; abel
      rw [h_eq]
      refine (norm_add_le _ _).trans ?_
      have hi_rhs : IntegrableOn (fun s ↦ η_tay * C_post + MA * ‖rem s‖) (Icc m t) :=
        (integrableOn_const (hs := measure_Icc_lt_top.ne)).add
          (((hrem_cont.mono (Icc_subset_Icc_right ht.2)).norm.const_mul MA).integrableOn_Icc)
      have h_in : ‖∫ s in m..t,
            ((τ - τ₀)⁻¹ • (f₁ s (x τ s) - f₁ s (x τ₀ s) - A₁ s (x τ s - x τ₀ s)) +
              A₁ s (rem s))‖ ≤ η_tay * C_post * (b - τ₀) + ∫ s in m..t, MA * ‖rem s‖ := by
        refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans ?_
        rw [intervalIntegral.integral_of_le ht.1, intervalIntegral.integral_of_le ht.1]
        have hi_lo : IntegrableOn (fun s ↦ ‖(τ - τ₀)⁻¹ •
            (f₁ s (x τ s) - f₁ s (x τ₀ s) - A₁ s (x τ s - x τ₀ s)) + A₁ s (rem s)‖) (Ioc m t) := by
          refine ((hi_fdiff.1.smul (τ - τ₀)⁻¹).sub hi_Aδ.1).norm.congr ?_
          refine Eventually.of_forall fun s ↦ congrArg norm ?_
          change (τ - τ₀)⁻¹ • (f₁ s (x τ s) - f₁ s (x τ₀ s)) - A₁ s (δx s) = _
          have : A₁ s (rem s) = (τ - τ₀)⁻¹ • A₁ s (x τ s - x τ₀ s) - A₁ s (δx s) := by
            simp only [rem, map_sub, map_smul]
          rw [this]; simp only [smul_sub]; abel
        have h_mono :
            ∫ s in Ioc m t,
              ‖(τ - τ₀)⁻¹ • (f₁ s (x τ s) - f₁ s (x τ₀ s) - A₁ s (x τ s - x τ₀ s)) +
                A₁ s (rem s)‖ ≤
            ∫ s in Ioc m t, (η_tay * C_post + MA * ‖rem s‖) := by
          refine integral_mono_ae hi_lo (hi_rhs.mono_set Ioc_subset_Icc_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have hs_m : s ∈ Icc m b := ⟨hs.1.le, hs.2.trans ht.2⟩
          have hs_τ₀ : s ∈ Icc τ₀ b := ⟨hm_ge_τ₀.trans hs_m.1, hs_m.2⟩
          have hd_O : ‖x τ s - x τ₀ s‖ ≤ C_post * |τ - τ₀| := h_post_O s hs_m
          have hd_δ : ‖x τ s - x τ₀ s‖ ≤ δ_tay := hd_O.trans (by
            have h1 : |τ - τ₀| ≤ δ_tay / C_post :=
              le_of_lt (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
            have h2 := (le_div_iff₀ hCp_pos).mp h1
            linarith)
          have h_tay_s : ‖(τ - τ₀)⁻¹ •
              (f₁ s (x τ s) - f₁ s (x τ₀ s) - A₁ s (x τ s - x τ₀ s))‖ ≤ η_tay * C_post := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, inv_mul_le_iff₀ (abs_pos.mpr hτ_ne)]
            calc _ ≤ η_tay * ‖x τ s - x τ₀ s‖ := hδt s hs_τ₀ (x τ s) hd_δ
              _ ≤ η_tay * (C_post * |τ - τ₀|) := mul_le_mul_of_nonneg_left hd_O hηt_pos.le
              _ = |τ - τ₀| * (η_tay * C_post) := by ring
          have h_As : ‖A₁ s (rem s)‖ ≤ MA * ‖rem s‖ :=
            (A₁ s).le_opNorm _ |>.trans (mul_le_mul_of_nonneg_right (hMA s hs_τ₀) (norm_nonneg _))
          exact (norm_add_le _ _).trans (add_le_add h_tay_s h_As)
        refine h_mono.trans ?_
        have h_c1 : IntegrableOn (fun _ : ℝ ↦ η_tay * C_post) (Ioc m t) :=
          integrableOn_const (hs := measure_Ioc_lt_top.ne)
        have h_r1 : IntegrableOn (fun s ↦ MA * ‖rem s‖) (Ioc m t) :=
          (((hrem_cont.mono (Icc_subset_Icc_right ht.2)).norm.const_mul MA).integrableOn_Icc
            |>.mono_set Ioc_subset_Icc_self)
        rw [integral_add h_c1 h_r1]
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le ht.1]
        have h_c_le : (t - m) * (η_tay * C_post) ≤ η_tay * C_post * (b - τ₀) := by
          nlinarith [mul_nonneg hηt_pos.le hCp_pos.le, ht.2, hm_ge_τ₀]
        linarith [h_c_le]
      linarith [h_m_rem]
    -- Conclude uniform `≤ η` on `[m, b]`
    intro t ht
    have hgr := ODE.le_mul_exp_integral_of_le_add_integral_mul_l1
      (u := fun s ↦ ‖rem s‖) (k := fun _ ↦ MA)
      (C := η_j + MA * Md * |τ - τ₀| + η_tay * C_post * (b - τ₀))
      hrem_cont.norm
      (integrableOn_const (hs := measure_Icc_lt_top.ne)) (Eventually.of_forall fun _ ↦ hMA_nn)
      hrem_gr t ht
    have h_exp : Real.exp (∫ s in m..t, MA) ≤ E_G := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      exact Real.exp_le_exp.mpr (by nlinarith [ht.2, hm_ge_τ₀])
    have h_t1 : η_j ≤ η / (3 * E_G) := le_rfl
    have h_t2 : MA * Md * |τ - τ₀| ≤ η / (3 * E_G) := by
      have h1 : |τ - τ₀| < δ_A := lt_of_lt_of_le hdist ((min_le_right _ _).trans (min_le_left _ _))
      dsimp only [δ_A] at h1
      have hden_pos : 0 < 3 * E_G * (MA * Md + Mf + 1) := by
        have : 0 < MA * Md + Mf + 1 := by linarith [mul_nonneg hMA_nn hMd_nn, hMf_pos]
        positivity
      calc MA * Md * |τ - τ₀|
          ≤ MA * Md * (η / (3 * E_G * (MA * Md + Mf + 1))) :=
            mul_le_mul_of_nonneg_left h1.le (mul_nonneg hMA_nn hMd_nn)
        _ ≤ (MA * Md + Mf + 1) * (η / (3 * E_G * (MA * Md + Mf + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith [hMf_pos]) (div_nonneg hη.le hden_pos.le)
        _ = η / (3 * E_G) := by field_simp
    have h_t3 : η_tay * C_post * (b - τ₀) ≤ η / (3 * E_G) := by
      dsimp only [η_tay]
      have hpos : 0 < C_post * (b - τ₀) + 1 := by
        linarith [mul_nonneg hCp_pos.le (sub_nonneg.mpr hτ₀_ab.2)]
      calc η / (3 * E_G * (C_post * (b - τ₀) + 1)) * C_post * (b - τ₀)
          = η / (3 * E_G) * ((C_post * (b - τ₀)) / (C_post * (b - τ₀) + 1)) := by field_simp
        _ ≤ η / (3 * E_G) * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one hpos).mpr (by linarith)) (by positivity)
        _ = η / (3 * E_G) := mul_one _
    calc ‖rem t‖
        ≤ (η_j + MA * Md * |τ - τ₀| + η_tay * C_post * (b - τ₀)) * E_G :=
          hgr.trans (mul_le_mul_of_nonneg_left h_exp (by
            linarith [mul_nonneg (mul_nonneg hηt_pos.le hCp_pos.le) (sub_nonneg.mpr hτ₀_ab.2),
              mul_nonneg (mul_nonneg hMA_nn hMd_nn) (abs_nonneg (τ - τ₀)), hηj_pos]))
      _ ≤ (η / (3 * E_G) + η / (3 * E_G) + η / (3 * E_G)) * E_G :=
          mul_le_mul_of_nonneg_right (by linarith) hEG_pos.le
      _ = η := by field_simp; ring
  refine ⟨h_unif, fun t ht ↦ ?_⟩
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have h1 := h_unif (η / 2) (half_pos hη)
  have h2 : ∀ᶠ τ in 𝓝[≠] τ₀, τ ≤ t :=
    Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds ht.1)) fun _ h ↦ h.le
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp h1
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhdsWithin_iff.mp h2
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hne hdist ↦ ?_⟩
  have hm : t ∈ Icc (max τ τ₀) b :=
    ⟨max_le (h2 ⟨lt_of_lt_of_le hdist (min_le_right _ _), hne⟩) ht.1.le, ht.2⟩
  have hk := h1 ⟨lt_of_lt_of_le hdist (min_le_left _ _), hne⟩ t hm
  rw [slope_def_module, dist_eq_norm]
  exact lt_of_le_of_lt hk (half_lt_self hη)

/-- **Adjoint switching-time gradient for hybrid Bolza problems** ([vinter2000]).
In any real Hilbert space `H`, for a two-mode switched trajectory `x_τ` with switching sensitivity
`δx`, running costs `L₀, L₁`, terminal cost `Φ`, and backward adjoint costate `p` solving
`p' = -Df₁* p - ∇L₁` on `[τ₀, b]` with `p b = ∇Φ(x_{τ₀} b)`, the hybrid Bolza objective
`J(τ) = Φ(x_τ b) + ∫_a^τ L₀ s (x_τ s) ds + ∫_τ^b L₁ s (x_τ s) ds` satisfies the exact switching
gradient formula `J'(τ₀) = ⟪p τ₀, f₀ τ₀ (x_{τ₀} τ₀) - f₁ τ₀ (x_{τ₀} τ₀)⟫ + L₀ τ₀ (x_{τ₀} τ₀) -
L₁ τ₀ (x_{τ₀} τ₀)`. -/
@[main_result, cite vinter2000
  "Chapter 6, Section 6.4, Adjoint switching-time gradient formula"]
theorem hasDerivAt_switching_time_bolza
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {a b τ₀ r : ℝ} (hr : 0 < r) (_ha : a ≤ τ₀ - r) (hb : τ₀ + r ≤ b)
    {f₀ f₁ : ℝ → H → H} {L₀ L₁ : ℝ → H → ℝ} {Φ : H → ℝ}
    {x : ℝ → ℝ → H} {δx p : ℝ → H} {A₁ : ℝ → H →L[ℝ] H}
    {g₁ : ℝ → H} {gΦ : H}
    (h_unif : ∀ η > 0, ∀ᶠ τ in 𝓝[≠] τ₀, ∀ t ∈ Icc (max τ τ₀) b,
      ‖(τ - τ₀)⁻¹ • (x τ t - x τ₀ t) - δx t‖ ≤ η)
    (hΦ_d : HasFDerivAt Φ (innerSL ℝ gΦ) (x τ₀ b))
    (hL₀_gap : Tendsto (fun τ ↦ (τ - τ₀)⁻¹ *
      ((∫ s in a..τ, L₀ s (x τ s)) - ∫ s in a..τ₀, L₀ s (x τ₀ s))) (𝓝[≠] τ₀)
      (𝓝 (L₀ τ₀ (x τ₀ τ₀))))
    (hL₁_gap : Tendsto (fun τ ↦ (τ - τ₀)⁻¹ *
      ((∫ s in τ..b, L₁ s (x τ s)) - ∫ s in τ₀..b, L₁ s (x τ₀ s))) (𝓝[≠] τ₀)
      (𝓝 (-L₁ τ₀ (x τ₀ τ₀) + ∫ s in τ₀..b, ⟪g₁ s, δx s⟫)))
    (hδx_ac : AbsolutelyContinuousOnInterval δx τ₀ b)
    (hδx_init : δx τ₀ = f₀ τ₀ (x τ₀ τ₀) - f₁ τ₀ (x τ₀ τ₀))
    (hδx_ode : ∀ᵐ s ∂volume.restrict (Icc τ₀ b), HasDerivAt δx (A₁ s (δx s)) s)
    (hp_ac : AbsolutelyContinuousOnInterval p τ₀ b)
    (hp_end : p b = gΦ)
    (hp_ode : ∀ᵐ s ∂volume.restrict (Icc τ₀ b),
      HasDerivAt p (-(A₁ s).adjoint (p s) - g₁ s) s) :
    HasDerivAt
      (fun τ ↦ Φ (x τ b) + (∫ s in a..τ, L₀ s (x τ s)) + ∫ s in τ..b, L₁ s (x τ s))
      (⟪p τ₀, f₀ τ₀ (x τ₀ τ₀) - f₁ τ₀ (x τ₀ τ₀)⟫ + L₀ τ₀ (x τ₀ τ₀) - L₁ τ₀ (x τ₀ τ₀)) τ₀ := by
  have hτ₀_b : τ₀ ≤ b := by linarith
  have hx_b_deriv : HasDerivAt (fun τ ↦ x τ b) (δx b) τ₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have h1 := h_unif (η / 2) (half_pos hη)
    have h2 : ∀ᶠ τ in 𝓝[≠] τ₀, τ ≤ b :=
      Filter.Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))) fun _ h ↦ h.le
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.mem_nhdsWithin_iff.mp h1
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.mem_nhdsWithin_iff.mp h2
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun τ hne hdist ↦ ?_⟩
    have hm : b ∈ Icc (max τ τ₀) b :=
      ⟨max_le (h2 ⟨lt_of_lt_of_le hdist (min_le_right _ _), hne⟩) hτ₀_b, le_rfl⟩
    have hk := h1 ⟨lt_of_lt_of_le hdist (min_le_left _ _), hne⟩ b hm
    rw [slope_def_module, dist_eq_norm]
    exact lt_of_le_of_lt hk (half_lt_self hη)
  have hΦ_d' : HasDerivAt (fun τ ↦ Φ (x τ b)) ⟪gΦ, δx b⟫ τ₀ := by
    have h1 := hΦ_d.comp_hasDerivAt (f := fun τ ↦ x τ b) τ₀ hx_b_deriv
    change HasDerivAt (fun τ ↦ Φ (x τ b)) (innerSL ℝ gΦ (δx b)) τ₀ at h1
    simpa [innerSL_apply_apply] using h1
  have h_ibp : ⟪gΦ, δx b⟫ - ⟪p τ₀, f₀ τ₀ (x τ₀ τ₀) - f₁ τ₀ (x τ₀ τ₀)⟫ =
      -∫ s in τ₀..b, ⟪g₁ s, δx s⟫ := by
    have hp_cont : ContinuousOn p (Icc τ₀ b) := by
      simpa only [uIcc_of_le hτ₀_b] using hp_ac.continuousOn
    have hδ_cont : ContinuousOn δx (Icc τ₀ b) := by
      simpa only [uIcc_of_le hτ₀_b] using hδx_ac.continuousOn
    have h_inner_ac : AbsolutelyContinuousOnInterval (fun s ↦ inner ℝ (p s) (δx s)) τ₀ b :=
      (hp_ac.prodMk hδx_ac).comp_of_contDiffAt
        (φ := fun q : H × H ↦ inner ℝ q.1 q.2) fun _ _ ↦ contDiff_inner.contDiffAt
    have hftc := h_inner_ac.integral_deriv_eq_sub
    rw [hp_end, hδx_init] at hftc
    rw [← hftc, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr_ae ?_
    have hsub_ioc : uIoc τ₀ b ⊆ Icc τ₀ b := by
      rw [uIoc_of_le hτ₀_b]; exact Ioc_subset_Icc_self
    filter_upwards [ae_restrict_iff' measurableSet_uIoc |>.mp
      (ae_restrict_of_ae_restrict_of_subset hsub_ioc hp_ode),
      ae_restrict_iff' measurableSet_uIoc |>.mp
      (ae_restrict_of_ae_restrict_of_subset hsub_ioc hδx_ode)]
      with s hps hδs hmem
    rw [((hps hmem).inner ℝ (hδs hmem)).deriv, inner_sub_left, inner_neg_left,
      ContinuousLinearMap.adjoint_inner_left]
    ring
  have hL₀_d : HasDerivAt (fun τ ↦ ∫ s in a..τ, L₀ s (x τ s)) (L₀ τ₀ (x τ₀ τ₀)) τ₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    exact hL₀_gap.congr fun τ ↦ by rw [slope_def_field, div_eq_inv_mul]
  have hL₁_d : HasDerivAt (fun τ ↦ ∫ s in τ..b, L₁ s (x τ s))
      (-L₁ τ₀ (x τ₀ τ₀) + ∫ s in τ₀..b, ⟪g₁ s, δx s⟫) τ₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    exact hL₁_gap.congr fun τ ↦ by rw [slope_def_field, div_eq_inv_mul]
  have hsum := (hΦ_d'.add hL₀_d).add hL₁_d
  convert hsum using 1
  linarith [h_ibp]

end SwitchingTimeDifferentiability

end OptimizationDynamics.OptimalControl
