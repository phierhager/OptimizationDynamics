/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Foundations.Analysis.ODE.BanachNagumo
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.Topology.ContinuousMap.Ascoli
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convex.Integral
import Mathlib.Topology.Semicontinuity.Hemicontinuity
public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud

/-! # Nagumo viability for differential inclusions

Proves the Aubin–Cellina / Haddad viability theorem for general Marchaud
(upper-hemicontinuous, compact convex-valued, linear-growth) differential inclusions on
arbitrary closed sets in finite-dimensional real normed spaces, together with necessity
`x ∈ K → (F x ∩ posTangentConeAt K x).Nonempty` in arbitrary real Banach spaces and the
exact characterization `IsMarchaudMap.nagumo_viability_iff`.
-/

public section

open Filter Function MeasureTheory Metric Set
open OptimizationDynamics.VariationalAnalysis
open scoped Topology NNReal

namespace ODE

/-! ### Differential-inclusion Nagumo viability (Haddad / Aubin–Cellina) -/

/-- **Necessity of contingent-cone tangency for differential inclusions** on arbitrary real
Banach spaces: if a compact convex-valued upper-hemicontinuous correspondence `F` admits a
local viable absolutely continuous trajectory from `x ∈ K`, then
`(F x ∩ posTangentConeAt K x).Nonempty`.
Adapted from [aubin1984] (differs from the finite-dimensional formulation by proving
necessity on arbitrary real Banach spaces). -/
@[main_result, cite aubin1984 "Viability Theorem (necessity)" (relation := adapted)]
theorem nonempty_inter_posTangentConeAt_of_viable_curve
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {K : Set E} {F : E → Set E} {x : E}
    (hF_uhc : UpperHemicontinuous F) (hF_compact : IsCompact (F x))
    (hF_conv : Convex ℝ (F x))
    {T : ℝ} (hT : 0 < T) {γ v : ℝ → E}
    (hγ0 : γ 0 = x) (hγK : ∀ t ∈ Icc 0 T, γ t ∈ K)
    (hv_int : IntegrableOn v (Icc 0 T) volume)
    (hγ_eq : ∀ t ∈ Icc 0 T, γ t = x + ∫ r in (0 : ℝ)..t, v r)
    (hv_mem : ∀ᵐ r ∂volume.restrict (Icc 0 T), v r ∈ F (γ r)) :
    (F x ∩ posTangentConeAt K x).Nonempty := by
  -- Use vanishing step sequence `h n = T / (n + 1)` and extract a convergent subsequence
  -- of average slopes in `thickening ε (F x)` using compactness of `F x`.
  let h : ℕ → ℝ := fun n ↦ T / ((n : ℝ) + 1)
  have hh_pos (n : ℕ) : 0 < h n := div_pos hT (by positivity)
  have hh_le (n : ℕ) : h n ≤ T := div_le_self hT.le (by linarith)
  have hh_zero : Tendsto h atTop (𝓝 0) := by
    simpa only [h, div_eq_mul_inv, one_mul, mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
  let s : ℕ → E := fun n ↦ (h n)⁻¹ • (γ (h n) - x)
  have hγ_cont : ContinuousOn γ (Icc 0 T) := by
    have hI := (intervalIntegrable_iff_integrableOn_Icc_of_le hT.le).mpr hv_int
    exact (continuousOn_const.add (by
      simpa only [uIcc_of_le hT.le] using
        intervalIntegral.continuousOn_primitive_interval' hI left_mem_uIcc)).congr
      fun t ht ↦ hγ_eq t ht
  have hs_thick (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ n in atTop, s n ∈ closure (thickening ε (F x)) := by
    have hU := hF_uhc.forall_isOpen x (thickening ε (F x)) isOpen_thickening
      (self_subset_thickening hε (F x))
    obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU
    obtain ⟨η, hη, hη_cont⟩ := Metric.continuousWithinAt_iff.mp
      (hγ_cont.continuousWithinAt (left_mem_Icc.mpr hT.le)) δ hδ
    filter_upwards [hh_zero.eventually (gt_mem_nhds hη)] with n hn
    have hIoc_ne : volume (Ioc 0 (h n)) ≠ 0 := by
      rw [Real.volume_Ioc, sub_zero]; exact (ENNReal.ofReal_pos.mpr (hh_pos n)).ne'
    have hvel : ∀ᵐ r ∂volume.restrict (Ioc 0 (h n)), v r ∈ thickening ε (F x) := by
      have hsub_set : Ioc 0 (h n) ⊆ Icc 0 T := fun r hr ↦ ⟨hr.1.le, hr.2.trans (hh_le n)⟩
      filter_upwards [ae_mono (Measure.restrict_mono hsub_set le_rfl) hv_mem,
        ae_restrict_mem measurableSet_Ioc] with r hr hmem
      have hdist : dist (γ r) x < δ := by
        rw [← hγ0]
        apply hη_cont (hsub_set hmem)
        rw [Real.dist_eq, sub_zero, abs_of_pos hmem.1]
        exact hmem.2.trans_lt hn
      exact hsub (mem_ball.mpr hdist) hr
    have hint_n : IntegrableOn v (Ioc 0 (h n)) volume :=
      hv_int.mono_set fun r hr ↦ ⟨hr.1.le, hr.2.trans (hh_le n)⟩
    have havg := (hF_conv.thickening ε).set_average_mem_closure hIoc_ne
      measure_Ioc_lt_top.ne hvel hint_n
    have heq : (⨍ r in Ioc 0 (h n), v r ∂volume) = s n := by
      rw [setAverage_eq, Real.volume_real_Ioc_of_le (hh_pos n).le, sub_zero,
        intervalIntegral.integral_of_le (hh_pos n).le |>.symm]
      dsimp only [s]
      rw [hγ_eq (h n) ⟨(hh_pos n).le, hh_le n⟩, add_sub_cancel_left]
    rwa [← heq]
  have hs_dist_zero : Tendsto (fun n ↦ Metric.infDist (s n) (F x)) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hs_thick (ε / 2) (half_pos hε)] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
    have hcl : ∀ y ∈ closure (thickening (ε / 2) (F x)), Metric.infDist y (F x) ≤ ε / 2 := by
      intro y hy
      refine (isClosed_le (Metric.continuous_infDist_pt (F x))
        continuous_const).closure_subset_iff.mpr (fun z hz ↦ ?_) hy
      obtain ⟨w, hw, hzw⟩ := Metric.mem_thickening_iff.mp hz
      exact (Metric.infDist_le_dist_of_mem hw).trans hzw.le
    linarith [hcl (s n) hn]
  -- Pick `w n ∈ F x` with `dist (s n) (w n) < infDist (s n) (F x) + 1 / (n + 1)`.
  have hFne : (F x).Nonempty := by
    have := hs_thick 1 zero_lt_one
    obtain ⟨n, hn⟩ := this.exists
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    simp [hemp] at hn
  have hpick (n : ℕ) : ∃ w ∈ F x, dist (s n) w < Metric.infDist (s n) (F x) + 1 / ((n : ℝ) + 1) :=
    (Metric.infDist_lt_iff hFne).mp (lt_add_of_pos_right _ (by positivity))
  choose w hwF hsw using hpick
  obtain ⟨vstar, hvstar_F, φ, hφ, hw_lim⟩ := hF_compact.tendsto_subseq hwF
  have hs_lim : Tendsto (fun k ↦ s (φ k)) atTop (𝓝 vstar) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have hlim_r : Tendsto (fun k ↦ Metric.infDist (s (φ k)) (F x) + 1 / ((φ k : ℝ) + 1) +
        dist (w (φ k)) vstar) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ Metric.infDist (s (φ k)) (F x)) atTop (𝓝 0) :=
        hs_dist_zero.comp hφ.tendsto_atTop
      have h2 : Tendsto (fun k ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
      have h3 : Tendsto (fun k ↦ dist (w (φ k)) vstar) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp hw_lim
      simpa only [add_zero] using (h1.add h2).add h3
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun k ↦ (dist_triangle (s (φ k)) (w (φ k)) vstar).trans
        (add_le_add (hsw (φ k)).le le_rfl)) hlim_r
  refine ⟨vstar, hvstar_F, ?_⟩
  rw [mem_posTangentConeAt_iff_exists_seq_pos]
  refine ⟨fun k ↦ h (φ k), fun k ↦ s (φ k), fun k ↦ hh_pos (φ k),
    hh_zero.comp hφ.tendsto_atTop, hs_lim, fun k ↦ ?_⟩
  have heq : x + h (φ k) • s (φ k) = γ (h (φ k)) := by
    dsimp only [s]
    rw [smul_smul, mul_inv_cancel₀ (hh_pos (φ k)).ne', one_smul, add_sub_cancel]
  rw [heq]
  exact hγK (h (φ k)) ⟨(hh_pos (φ k)).le, hh_le (φ k)⟩

/-- **Aubin–Cellina / Haddad Nagumo viability theorem for Marchaud differential inclusions.**
Let `K` be ANY closed set (no convexity, boundedness, or interior needed) in a
finite-dimensional real normed space `E`, and let `F : E → Set E` be a Marchaud map
(`IsMarchaudMap F`: nonempty compact convex values, upper hemicontinuous, linear growth)
satisfying the Bouligand contingent cone tangency condition
`∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty`.
Then from every `x₀ ∈ K` there exists a global viable trajectory `γ : ℝ → E` with
`γ 0 = x₀`, `∀ t ≥ 0, γ t ∈ K`, local Lipschitz / absolute continuity, and
`∀ᵐ t ∂volume.restrict (Ici 0), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t)`.
Adapted from [aubin1984] (differs from the local viability statement by concatenating
unit-step trajectories into a global solution on `[0, ∞)`). -/
@[main_result, cite aubin1984 "Viability Theorem for Marchaud differential inclusions"
  (relation := adapted)]
theorem IsMarchaudMap.exists_global_viable_solution
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : IsMarchaudMap F)
    {K : Set E} (hK : IsClosed K)
    (htan : ∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty)
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ γ : ℝ → E, γ 0 = x₀ ∧
      (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧
      (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
      (∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
  -- First prove unit-interval viable existence from any `y ∈ K`.
  have hunit (y : E) (hy : y ∈ K) :
      ∃ σ : ℝ → E, σ 0 = y ∧ (∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ K) ∧
        (∃ M : NNReal, LipschitzOnWith M σ (Icc 0 1)) ∧
        ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∃ v, HasDerivAt σ v t ∧ v ∈ F (σ t) := by
    set C : ℝ := (hF.growthCoefficient : ℝ)
    set R : ℝ := (‖y‖ + 2) * Real.exp (C + 1) + ‖y‖ + 1
    set M : ℝ := C * (1 + ‖y‖ + R) + 2
    have hM_pos : 0 < M := by positivity
    have hR_pos : 0 < R := by positivity
    let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2 * M * (C + 1) + 2)
    have hε_pos (n : ℕ) : 0 < ε n :=
      div_pos zero_lt_one
        (by linarith [Nat.cast_nonneg (α := ℝ) n, show 0 ≤ 2 * M * (C + 1) by positivity])
    have hε_zero : Tendsto ε atTop (𝓝 0) := by
      refine squeeze_zero (fun n ↦ (hε_pos n).le) (fun n ↦ ?_)
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      dsimp only [ε]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [show 0 ≤ 2 * M * (C + 1) by positivity])
    have hε_le1 (n : ℕ) : ε n ≤ 1 / 2 := by
      dsimp only [ε]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ M * (C + 1) by positivity]
    have hMε_le1 (n : ℕ) : M * ε n ≤ 1 := by
      dsimp only [ε]; rw [mul_one_div, div_le_one (by positivity)]
      nlinarith [show 0 ≤ C by exact hF.growthCoefficient.coe_nonneg]
    have hCMε_le1 (n : ℕ) : C * M * ε n ≤ 1 / 2 := by
      dsimp only [ε]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [show 0 ≤ C by exact hF.growthCoefficient.coe_nonneg]
    have happrox (n : ℕ) : ∃ γ z v : ℝ → E,
        γ 0 = y ∧ LipschitzOnWith M.toNNReal γ (Icc 0 1) ∧
        (∀ s ∈ Icc 0 1, Metric.infDist (γ s) K ≤ M * ε n) ∧
        (∀ s ∈ Icc 0 1, dist (z s) (γ s) ≤ M * ε n) ∧
        IntegrableOn v (Icc 0 1) volume ∧
        (∀ s ∈ Icc 0 1, γ s = y + ∫ r in (0 : ℝ)..s, v r) ∧
        (∀ s ∈ Ico 0 1, v s ∈ thickening (ε n) (F (z s))) := by
      obtain ⟨γ, z, v, hγ0, _, hγLip, _, hdistK, hzγ, hv_int, hv_eq, _, hv_mem⟩ :=
        exists_viable_approx hK (G := fun x ↦ thickening (ε n) (F x)) hy zero_lt_one
          hM_pos (hε_pos n) hR_pos.le
          (fun x hx hxb δ hδ ↦ by
            obtain ⟨w, hwF, hwT⟩ := htan x hx
            obtain ⟨h, u, hh_pos, hh0, hu, hqK⟩ :=
              mem_posTangentConeAt_iff_exists_seq_pos.mp hwT
            obtain ⟨k, hk1, hk2⟩ :=
              ((hh0.eventually (gt_mem_nhds (lt_min (hε_pos n) hδ))).and
                (hu.eventually (ball_mem_nhds w (hε_pos n)))).exists
            refine ⟨h k, ⟨hh_pos k, hk1⟩, x + h k • u k, hqK k, ?_, ?_⟩
            · have heq : (h k)⁻¹ • (x + h k • u k - x) = u k := by
                rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hh_pos k).ne', one_smul]
              rw [heq]; exact Metric.mem_thickening_iff.mpr ⟨w, hwF, mem_ball.mp hk2⟩
            · have heq : (h k)⁻¹ • (x + h k • u k - x) = u k := by
                rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ (hh_pos k).ne', one_smul]
              rw [heq]
              have hxn : ‖x‖ ≤ ‖y‖ + R := by
                have := dist_triangle x y 0
                simp only [dist_zero_right] at this
                linarith
              have hwn : ‖w‖ ≤ C * (1 + ‖y‖ + R) := by
                have := hF.norm_le_growthCoefficient x w hwF
                nlinarith [hF.growthCoefficient.coe_nonneg]
              have hd : ‖u k - w‖ < ε n := by simpa only [mem_ball, dist_eq_norm] using hk2
              have htri : ‖u k‖ ≤ ‖w‖ + ‖u k - w‖ := by
                simpa only [add_sub_cancel] using norm_add_le w (u k - w)
              linarith [hε_le1 n])
          (fun a ha ↦ by
            -- Grönwall bound keeps `dist (a.γ a.τ) y + M * ε n ≤ R`.
            have hcont_a : ContinuousOn a.γ (Icc 0 a.τ) := a.hLip.continuousOn
            have hgron_ineq : ∀ s ∈ Icc 0 a.τ,
                ‖a.γ s‖ + 1 ≤ (‖y‖ + 2) + ∫ r in (0 : ℝ)..s, (C + 1) * (‖a.γ r‖ + 1) := by
              intro s hs
              have hI : IntervalIntegrable a.v volume 0 s :=
                (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr
                  (a.hv_int.mono_set (Icc_subset_Icc_right hs.2))
              rw [a.hv_eq s hs]
              have htri : ‖y + ∫ r in (0 : ℝ)..s, a.v r‖ ≤ ‖y‖ + ∫ r in (0 : ℝ)..s, ‖a.v r‖ :=
                (norm_add_le _ _).trans
                  (add_le_add le_rfl (intervalIntegral.norm_integral_le_integral_norm hs.1))
              have hmono : ∫ r in (0 : ℝ)..s, ‖a.v r‖ ≤
                  ∫ r in (0 : ℝ)..s, (C + 1) * (‖a.γ r‖ + 1) := by
                have hr_int : IntervalIntegrable (fun r ↦ (C + 1) * (‖a.γ r‖ + 1)) volume 0 s :=
                  (((hcont_a.mono (Icc_subset_Icc_right hs.2)).norm.add continuousOn_const
                    |>.intervalIntegrable_of_Icc hs.1).const_mul (C + 1))
                refine intervalIntegral.integral_mono_ae_restrict hs.1 hI.norm hr_int ?_
                have hne_s : ∀ᵐ r : ℝ, r ≠ s := by simp [ae_iff, measure_singleton]
                filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne_s]
                  with r hr hrs
                have hrI : r ∈ Ico 0 a.τ := ⟨hr.1, (hr.2.lt_of_ne hrs).trans_le hs.2⟩
                obtain ⟨w, hwF, hvw⟩ := Metric.mem_thickening_iff.mp (a.hv_mem r hrI)
                rw [dist_eq_norm] at hvw
                have hwn := hF.norm_le_growthCoefficient (a.z r) w hwF
                have hzn : ‖a.z r‖ ≤ ‖a.γ r‖ + M * ε n := by
                  have htri' := norm_add_le (a.z r - a.γ r) (a.γ r)
                  rw [sub_add_cancel] at htri'
                  have hz_le := a.hzγ r ⟨hr.1, hr.2.trans hs.2⟩
                  rw [dist_eq_norm] at hz_le
                  linarith
                have hvn : ‖a.v r‖ ≤ ‖w‖ + ‖a.v r - w‖ := by
                  simpa only [add_sub_cancel] using norm_add_le w (a.v r - w)
                have hC_nn : 0 ≤ C := hF.growthCoefficient.coe_nonneg
                have hwn' : ‖w‖ ≤ C * (1 + ‖a.z r‖) := hwn
                have h1 : ‖a.v r‖ ≤ C * (1 + ‖a.γ r‖ + M * ε n) + ε n := by
                  have := mul_le_mul_of_nonneg_left
                    (show 1 + ‖a.z r‖ ≤ 1 + ‖a.γ r‖ + M * ε n by linarith) hC_nn
                  linarith
                have h2 : C * (M * ε n) ≤ 1 / 2 := by linarith [hCMε_le1 n]
                linarith [hε_le1 n, norm_nonneg (a.γ r)]
              linarith
            have hgron := le_mul_exp_integral_of_le_add_integral_mul_l1
              (u := fun s ↦ ‖a.γ s‖ + 1) (k := fun _ ↦ C + 1)
              (hcont_a.norm.add continuousOn_const)
              (integrableOn_const (hs := measure_Icc_lt_top.ne))
              (ae_of_all _ fun _ ↦ by linarith [hF.growthCoefficient.coe_nonneg])
              hgron_ineq a.τ (right_mem_Icc.mpr a.hτ0)
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm a.τ (C + 1)]
              at hgron
            have hexp_le : Real.exp ((C + 1) * a.τ) ≤ Real.exp (C + 1) :=
              Real.exp_le_exp.mpr (by nlinarith [hF.growthCoefficient.coe_nonneg, a.hτT, ha])
            have hdist : dist (a.γ a.τ) y ≤ ‖a.γ a.τ‖ + ‖y‖ := by
              rw [dist_eq_norm]; exact norm_sub_le _ _
            dsimp only [R]
            nlinarith [hMε_le1 n, norm_nonneg y, Real.exp_pos (C + 1)])
      exact ⟨γ, z, v, hγ0, hγLip, hdistK, hzγ, hv_int, hv_eq, hv_mem⟩
    choose γ z v hγ0 hγLip hdistK hzγ hv_int hv_eq hv_mem using happrox
    -- Extract a uniformly convergent subsequence via Arzelà–Ascoli.
    let f : ℕ → C(Icc (0 : ℝ) 1, E) := fun n ↦
      ⟨fun t ↦ γ n t, (hγLip n).continuousOn.domRestrict⟩
    have hMnn : (M.toNNReal : ℝ) = M := Real.coe_toNNReal M hM_pos.le
    have hmem_ball (n : ℕ) (t : Icc (0 : ℝ) 1) : f n t ∈ closedBall y M := by
      rw [mem_closedBall]; change dist (γ n t) y ≤ M
      rw [← hγ0 n]
      have hl := (hγLip n).dist_le_mul t t.2 0 (left_mem_Icc.mpr zero_le_one)
      rw [hMnn, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1] at hl
      nlinarith [t.2.2]
    have heq_cont : Equicontinuous (fun n ↦ ⇑(f n)) := fun t ↦ by
      rw [Metric.equicontinuousAt_iff]
      intro δ hδ
      refine ⟨δ / M, div_pos hδ hM_pos, fun u hut n ↦ ?_⟩
      have hl := (hγLip n).dist_le_mul t t.2 u u.2
      rw [hMnn] at hl
      calc dist (f n t) (f n u)
          ≤ M * dist (t : ℝ) u := hl
        _ < M * (δ / M) :=
            mul_lt_mul_of_pos_left (by simpa [Subtype.dist_eq, dist_comm] using hut) hM_pos
        _ = δ := by field_simp
    have hcomp := ContinuousMap.isCompact_closure_range_of_equicontinuous
      (isCompact_closedBall y M) heq_cont hmem_ball
    obtain ⟨g, _, φ, hφ, hlim⟩ := hcomp.tendsto_subseq fun n ↦ subset_closure ⟨n, rfl⟩
    let σ : ℝ → E := IccExtend zero_le_one g
    have hσ0 : σ 0 = y := by
      rw [show σ 0 = g ⟨0, left_mem_Icc.mpr zero_le_one⟩ from
        IccExtend_of_mem zero_le_one g (left_mem_Icc.mpr zero_le_one)]
      exact tendsto_nhds_unique
        ((continuous_eval_const ⟨0, left_mem_Icc.mpr zero_le_one⟩).continuousAt.tendsto.comp hlim)
        (tendsto_const_nhds.congr fun k ↦ (hγ0 (φ k)).symm)
    have hunif : TendstoUniformlyOn (fun k ↦ γ (φ k)) σ atTop (Icc 0 1) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro δ hδ
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim δ hδ
      refine eventually_atTop.mpr ⟨N, fun k hk t ht ↦ ?_⟩
      have hd := (ContinuousMap.dist_apply_le_dist (f := f (φ k)) (g := g) ⟨t, ht⟩).trans_lt
        (hN k hk)
      rw [dist_comm] at hd
      change dist (σ t) (γ (φ k) t) < δ
      rw [show σ t = g ⟨t, ht⟩ from IccExtend_of_mem zero_le_one g ht]
      exact hd
    have hσLip : LipschitzWith M.toNNReal σ := by
      have hgLip : LipschitzWith M.toNNReal g := LipschitzWith.of_dist_le_mul fun s t ↦ by
        have hlim_d : Tendsto (fun k ↦ dist (γ (φ k) s.1) (γ (φ k) t.1))
            atTop (𝓝 (dist (g s) (g t))) := by
          have := (hunif.tendsto_at s.2).dist (hunif.tendsto_at t.2)
          simpa only [σ, IccExtend_of_mem zero_le_one g s.2,
            IccExtend_of_mem zero_le_one g t.2] using this
        exact le_of_tendsto hlim_d (.of_forall fun k ↦ (hγLip (φ k)).dist_le_mul s.1 s.2 t.1 t.2)
      simpa only [σ, IccExtend, mul_one, Function.comp_def] using
        hgLip.comp (LipschitzWith.projIcc zero_le_one)
    have hσK (t : ℝ) (ht : t ∈ Icc 0 1) : σ t ∈ K := by
      have hKne : K.Nonempty := ⟨y, hy⟩
      refine (hK.mem_iff_infDist_zero hKne).mpr (le_antisymm ?_ Metric.infDist_nonneg)
      have hld := (Metric.continuous_infDist_pt K).tendsto (σ t) |>.comp (hunif.tendsto_at ht)
      have hlr : Tendsto (fun k ↦ M * ε (φ k)) atTop (𝓝 0) := by
        have hcomp : Tendsto (fun k ↦ ε (φ k)) atTop (𝓝 0) := hε_zero.comp hφ.tendsto_atTop
        simpa only [mul_zero] using hcomp.const_mul M
      exact le_of_tendsto_of_tendsto' hld hlr fun k ↦ hdistK (φ k) t ht
    -- A.e. derivative belongs to `F (σ t)` by upper hemicontinuity + convexity + closedness.
    have hσ_diff : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∃ w, HasDerivAt σ w t ∧ w ∈ F (σ t) := by
      have hrad := hσLip.ae_differentiableAt (μ := volume)
      have hne1 : ∀ᵐ t : ℝ, t ≠ 1 := by simp [ae_iff, measure_singleton]
      filter_upwards [ae_restrict_of_ae hrad, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hne1] with t hdt ht ht1
      refine ⟨deriv σ t, hdt.hasDerivAt, ?_⟩
      rw [(hF.isClosed (σ t)).mem_iff_infDist_zero (hF.nonempty (σ t))]
      refine le_antisymm (le_of_forall_pos_le_add fun δ hδ ↦ ?_) Metric.infDist_nonneg
      rw [zero_add]
      have hU := hF.upperHemicontinuous.forall_isOpen (σ t) (thickening (δ / 3) (F (σ t)))
        isOpen_thickening (self_subset_thickening (by positivity) (F (σ t)))
      obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.mp hU
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 (1 - t) :=
        Ioo_mem_nhdsGT (sub_pos.mpr (ht.2.lt_of_ne ht1))
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 ((ρ / 3) / (M + 1)) :=
        Ioo_mem_nhdsGT (by positivity)
      have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), dist (s⁻¹ • (σ (t + s) - σ t)) (deriv σ t) < δ / 3 :=
        (hdt.hasDerivAt.tendsto_slope_zero_right.eventually (ball_mem_nhds _ (by positivity))).mono
          fun _ hs ↦ mem_ball.mp hs
      obtain ⟨s, hs1, hs2, hs3⟩ := (h1.and (h2.and h3)).exists
      have hts : t + s ∈ Icc 0 1 := ⟨by linarith [ht.1, hs1.1], by linarith [hs1.2]⟩
      have havg_lim : Tendsto (fun k ↦ s⁻¹ • (∫ r in t..(t + s), v (φ k) r)) atTop
          (𝓝 (s⁻¹ • (σ (t + s) - σ t))) := by
        have hdiff_eq (k : ℕ) : ∫ r in t..(t + s), v (φ k) r = γ (φ k) (t + s) - γ (φ k) t := by
          have hi1 : IntervalIntegrable (v (φ k)) volume 0 t :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
              ((hv_int (φ k)).mono_set (Icc_subset_Icc_right ht.2))
          have hi2 : IntervalIntegrable (v (φ k)) volume t (t + s) :=
            (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hs1.1])).mpr
              ((hv_int (φ k)).mono_set (Icc_subset_Icc ht.1 hts.2))
          have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
          rw [hv_eq (φ k) t ht, hv_eq (φ k) (t + s) hts, add_sub_add_left_eq_sub, ← hadd,
            add_sub_cancel_left]
        simp_rw [hdiff_eq]
        exact ((hunif.tendsto_at hts).sub (hunif.tendsto_at ht)).const_smul s⁻¹
      have hlim_mem : s⁻¹ • (σ (t + s) - σ t) ∈ closure (thickening (δ / 3 + δ / 3) (F (σ t))) := by
        have hmem_ev : ∀ᶠ k in atTop,
            s⁻¹ • (∫ r in t..(t + s), v (φ k) r) ∈
              closure (thickening (δ / 3 + δ / 3) (F (σ t))) := by
          filter_upwards [Metric.tendstoUniformlyOn_iff.mp hunif (ρ / 3) (by positivity),
            (hε_zero.comp hφ.tendsto_atTop).eventually
              (gt_mem_nhds (lt_min (div_pos hρ (by positivity : 0 < 3 * M))
                (by positivity : 0 < δ / 3)))]
            with k hk hεk
          have hε1 : M * ε (φ k) < ρ / 3 := by
            have hlt : ε (φ k) < ρ / (3 * M) := hεk.trans_le (min_le_left _ _)
            have hmul := mul_lt_mul_of_pos_left hlt hM_pos
            have heq : M * (ρ / (3 * M)) = ρ / 3 := by field_simp
            linarith
          have hε2 : ε (φ k) < δ / 3 := hεk.trans_le (min_le_right _ _)
          have hvol_ne : volume (Ioc t (t + s)) ≠ 0 := by
            rw [Real.volume_Ioc, add_sub_cancel_left]; exact (ENNReal.ofReal_pos.mpr hs1.1).ne'
          have hvel : ∀ᵐ r ∂volume.restrict (Ioc t (t + s)),
              v (φ k) r ∈ thickening (δ / 3 + δ / 3) (F (σ t)) := by
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
            have hrI : r ∈ Icc 0 1 := ⟨ht.1.trans hr.1.le, hr.2.trans hts.2⟩
            have hγdist : dist (σ r) (σ t) < ρ / 3 := by
              have hl := hσLip.dist_le_mul r t
              rw [hMnn] at hl
              have hrt : dist r t ≤ s := by
                rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hr.1.le)]; linarith [hr.2]
              have hrt_nn : 0 ≤ dist r t := dist_nonneg
              calc dist (σ r) (σ t) ≤ M * dist r t := hl
                _ ≤ (M + 1) * s := by nlinarith [hrt, hM_pos]
                _ < (M + 1) * ((ρ / 3) / (M + 1)) := mul_lt_mul_of_pos_left hs2.2 (by positivity)
                _ = ρ / 3 := by field_simp
            have hpath : dist (γ (φ k) r) (σ r) < ρ / 3 := by rw [dist_comm]; exact hk r hrI
            have hclose : dist (z (φ k) r) (σ t) < ρ := by
              linarith [dist_triangle (z (φ k) r) (γ (φ k) r) (σ t),
                dist_triangle (γ (φ k) r) (σ r) (σ t), hzγ (φ k) r hrI]
            obtain ⟨w, hwF, hvw⟩ := Metric.mem_thickening_iff.mp
              (hv_mem (φ k) r ⟨hrI.1, hr.2.trans_lt (by linarith [hts.2, hs1.2])⟩)
            obtain ⟨u, huF, hwu⟩ := Metric.mem_thickening_iff.mp
              (hρsub (mem_ball.mpr hclose) hwF)
            exact Metric.mem_thickening_iff.mpr ⟨u, huF,
              (dist_triangle _ w u).trans_lt (by linarith)⟩
          have havg := ((hF.convex (σ t)).thickening (δ / 3 + δ / 3)).set_average_mem_closure
            hvol_ne measure_Ioc_lt_top.ne hvel
            ((hv_int (φ k)).mono_set fun r hr ↦ ⟨ht.1.trans hr.1.le, hr.2.trans hts.2⟩)
          have heq : (⨍ r in Ioc t (t + s), v (φ k) r ∂volume) =
              s⁻¹ • ∫ r in t..(t + s), v (φ k) r := by
            rw [setAverage_eq, Real.volume_real_Ioc_of_le (by linarith [hs1.1]),
              add_sub_cancel_left, intervalIntegral.integral_of_le (by linarith [hs1.1])]
          rwa [← heq]
        exact isClosed_closure.mem_of_tendsto havg_lim hmem_ev
      have hdist_slope : Metric.infDist (s⁻¹ • (σ (t + s) - σ t)) (F (σ t)) ≤ δ / 3 + δ / 3 := by
        refine (isClosed_le (Metric.continuous_infDist_pt _)
          continuous_const).closure_subset_iff.mpr (fun w hw ↦ ?_) hlim_mem
        obtain ⟨u, hu, hwu⟩ := Metric.mem_thickening_iff.mp hw
        exact (Metric.infDist_le_dist_of_mem hu).trans hwu.le
      have htri := Metric.infDist_le_infDist_add_dist (x := deriv σ t)
        (y := s⁻¹ • (σ (t + s) - σ t)) (s := F (σ t))
      rw [dist_comm (deriv σ t)] at htri
      linarith
    exact ⟨σ, hσ0, hσK, ⟨M.toNNReal, hσLip.lipschitzOnWith⟩, hσ_diff⟩
  -- Concatenate unit-interval viable solutions inductively on `[k, k + 1]`.
  classical
  let step : ℕ → {y : E // y ∈ K} × {σ : ℝ → E //
      (∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ K) ∧
      (∃ M : NNReal, LipschitzOnWith M σ (Icc 0 1)) ∧
      ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), ∃ v, HasDerivAt σ v t ∧ v ∈ F (σ t)} :=
    Nat.rec
      (let h := hunit x₀ hx₀
       (⟨x₀, hx₀⟩, ⟨h.choose, h.choose_spec.2⟩))
      fun _ p ↦
        let y : {y : E // y ∈ K} := ⟨p.2.1 1, p.2.2.1 1 (right_mem_Icc.mpr zero_le_one)⟩
        let h := hunit y.1 y.2
        (y, ⟨h.choose, h.choose_spec.2⟩)
  let σ : ℕ → ℝ → E := fun k ↦ (step k).2.1
  have hσ0 (k : ℕ) : σ k 0 = (step k).1.1 := by
    cases k with
    | zero => exact (hunit x₀ hx₀).choose_spec.1
    | succ k =>
      exact (hunit ((step k).2.1 1)
        ((step k).2.2.1 1 (right_mem_Icc.mpr zero_le_one))).choose_spec.1
  have hσ_match (k : ℕ) : σ (k + 1) 0 = σ k 1 := hσ0 (k + 1)
  have hσK (k : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : σ k t ∈ K := (step k).2.2.1 t ht
  have hσLip (k : ℕ) : ∃ M : NNReal, LipschitzOnWith M (σ k) (Icc 0 1) := (step k).2.2.2.1
  have hσDer (k : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ∃ v, HasDerivAt (σ k) v t ∧ v ∈ F (σ k t) := (step k).2.2.2.2
  let γ : ℝ → E := fun t ↦ if t ≤ 0 then x₀ else σ ⌊t⌋₊ (t - ⌊t⌋₊)
  have hγ0 : γ 0 = x₀ := by simp [γ]
  have hγ_nat (k : ℕ) : γ ((k + 1 : ℕ) : ℝ) = σ (k + 1) 0 := by
    have hgt : ¬ (((k + 1 : ℕ) : ℝ) ≤ 0) := by
      have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      linarith
    have hfl : ⌊((k + 1 : ℕ) : ℝ)⌋₊ = k + 1 := Nat.floor_natCast (k + 1)
    dsimp only [γ]; rw [ite_eq_right hgt, hfl, sub_self]
  have hγcell (k : ℕ) : EqOn γ (fun t ↦ σ k (t - k)) (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) := by
    intro t ht
    rcases ht.1.eq_or_lt with rfl | hlt
    · cases k with
      | zero =>
        simp only [Nat.cast_zero, sub_zero, hγ0, hσ0 0]; rfl
      | succ k =>
        change γ ((k + 1 : ℕ) : ℝ) = σ (k + 1) (((k + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ))
        rw [sub_self, hγ_nat k]
    · have hgt : 0 < t := (Nat.cast_nonneg k).trans_lt hlt
      rcases ht.2.eq_or_lt with rfl | hlt'
      · change γ ((k + 1 : ℕ) : ℝ) = σ k (((k + 1 : ℕ) : ℝ) - (k : ℝ))
        rw [hγ_nat k, hσ_match k]; congr 1; push_cast; ring
      · have hfl : ⌊t⌋₊ = k :=
          (Nat.floor_eq_iff hgt.le).mpr ⟨hlt.le, by push_cast at hlt'; linarith⟩
        dsimp only [γ]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hγK : ∀ t ≥ (0 : ℝ), γ t ∈ K := by
    intro t ht
    let k := ⌊t⌋₊
    have ht_cell : t ∈ Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) :=
      ⟨Nat.floor_le ht, by push_cast; exact (Nat.lt_floor_add_one t).le⟩
    rw [hγcell k ht_cell]
    exact hσK k (t - k) ⟨by linarith [ht_cell.1], by push_cast at ht_cell; linarith [ht_cell.2]⟩
  have hglue {f : ℝ → E} {M : NNReal} {a b c : ℝ}
      (hab : a ≤ b) (hbc : b ≤ c)
      (hl : LipschitzOnWith M f (Icc a b)) (hr : LipschitzOnWith M f (Icc b c)) :
      LipschitzOnWith M f (Icc a c) := by
    apply LipschitzOnWith.of_dist_le_mul; intro u hu v hv
    suffices hh : ∀ {p q : ℝ}, p ∈ Icc a c → q ∈ Icc a c → p ≤ q →
        dist (f p) (f q) ≤ (M : ℝ) * dist p q by
      rcases le_total u v with huv | hvu
      · exact hh hu hv huv
      · simpa only [dist_comm] using hh hv hu hvu
    intro p q hp hq hpq
    by_cases hqb : q ≤ b
    · exact hl.dist_le_mul p ⟨hp.1, hpq.trans hqb⟩ q ⟨hq.1, hqb⟩
    by_cases hbp : b ≤ p
    · exact hr.dist_le_mul p ⟨hbp, hp.2⟩ q ⟨hbp.trans hpq, hq.2⟩
    have hpb : p ≤ b := le_of_not_ge hbp
    have hbq : b ≤ q := le_of_not_ge hqb
    have hd : dist p b + dist b q = dist p q := by
      rw [Real.dist_eq, Real.dist_eq, Real.dist_eq,
        abs_of_nonpos (sub_nonpos.mpr hpb), abs_of_nonpos (sub_nonpos.mpr hbq),
        abs_of_nonpos (sub_nonpos.mpr hpq)]; ring
    calc dist (f p) (f q) ≤ dist (f p) (f b) + dist (f b) (f q) := dist_triangle _ _ _
      _ ≤ (M : ℝ) * dist p b + (M : ℝ) * dist b q :=
        add_le_add (hl.dist_le_mul p ⟨hp.1, hpb⟩ b ⟨hab, le_rfl⟩)
          (hr.dist_le_mul b ⟨le_rfl, hbc⟩ q ⟨hbq, hq.2⟩)
      _ = (M : ℝ) * dist p q := by rw [← mul_add, hd]
  have hprefix (N : ℕ) : ∃ M : NNReal, LipschitzOnWith M γ (Icc (0 : ℝ) N) := by
    induction N with
    | zero =>
      exact ⟨0, LipschitzOnWith.of_dist_le_mul fun p hp q hq ↦ by
        simp only [Nat.cast_zero] at hp hq
        simp [le_antisymm hp.2 hp.1, le_antisymm hq.2 hq.1]⟩
    | succ N ih =>
      obtain ⟨M₁, hM₁⟩ := ih
      obtain ⟨M₂, hM₂⟩ := hσLip N
      refine ⟨M₁ + M₂, hglue (Nat.cast_nonneg N) (by push_cast; linarith)
        (hM₁.weaken (le_add_of_nonneg_right (by positivity))) ?_⟩
      apply LipschitzOnWith.of_dist_le_mul
      intro p hp q hq
      rw [hγcell N hp, hγcell N hq]
      have hp' : p - N ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hp.1, by push_cast at hp; linarith [hp.2]⟩
      have hq' : q - N ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hq.1, by push_cast at hq; linarith [hq.2]⟩
      have hd := (hM₂.weaken (le_add_of_nonneg_left (by positivity) : M₂ ≤ M₁ + M₂)).dist_le_mul
        (p - N) hp' (q - N) hq'
      simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hd
  have hγLip : ∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 T) := fun T _ ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt T
    obtain ⟨M, hM⟩ := hprefix N
    exact ⟨M, hM.mono (Icc_subset_Icc_right hN.le)⟩
  have hγAC : ∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T := fun T hT ↦ by
    obtain ⟨L, hL⟩ := hγLip T hT
    exact (by simpa only [uIcc_of_le hT] using hL : LipschitzOnWith L γ (uIcc 0 T))
      |>.absolutelyContinuousOnInterval
  have hγDer : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
    have hcell (k : ℕ) : ∀ᵐ t ∂volume.restrict (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)),
        ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
      have hshift : ∀ᵐ t ∂volume.restrict (Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)),
          ∃ v, HasDerivAt (σ k) v (t - k) ∧ v ∈ F (σ k (t - k)) := by
        have hmap := measurePreserving_add_right volume (-(k : ℝ))
        have hpre : (· + (-(k : ℝ))) ⁻¹' Icc (0 : ℝ) 1 = Icc (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
          ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
            exact ⟨by push_cast at *; linarith [h.1], by push_cast at *; linarith [h.2]⟩
        rw [← hpre]
        have := (hmap.restrict_preimage measurableSet_Icc).quasiMeasurePreserving.ae (hσDer k)
        simpa only [sub_eq_add_neg] using this
      have hne1 : ∀ᵐ t : ℝ, t ≠ (k : ℝ) := by simp [ae_iff, measure_singleton]
      have hne2 : ∀ᵐ t : ℝ, t ≠ ((k + 1 : ℕ) : ℝ) := by simp [ae_iff, measure_singleton]
      filter_upwards [hshift, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hne1, ae_restrict_of_ae hne2] with t ⟨v, hv, hmem⟩ ht ht1 ht2
      refine ⟨v, ?_, by rwa [hγcell k ht]⟩
      have hd_comp : HasDerivAt (fun r ↦ σ k (r - k)) v t := by
        have hcomp := HasDerivAt.scomp t hv ((hasDerivAt_id t).sub_const (k : ℝ))
        rw [one_smul] at hcomp
        exact hcomp
      refine hd_comp.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds (ht.1.lt_of_ne' ht1) (ht.2.lt_of_ne ht2)] with r hr
      exact hγcell k (Ioo_subset_Icc_self hr)
    have hcov : (⋃ k : ℕ, Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) = Ici (0 : ℝ) := by
      ext t; constructor
      · intro ht; obtain ⟨k, hk⟩ := mem_iUnion.mp ht; exact (Nat.cast_nonneg k).trans hk.1
      · intro ht; refine mem_iUnion.mpr ⟨⌊t⌋₊, Nat.floor_le ht, ?_⟩
        push_cast; exact (Nat.lt_floor_add_one t).le
    rw [← hcov, ae_restrict_iUnion_iff]
    exact hcell
  exact ⟨γ, hγ0, hγK, hγAC, hγLip, hγDer⟩

/-- **Exact Marchaud differential-inclusion Nagumo viability equivalence.**
For a Marchaud map `F` on a finite-dimensional real normed space and a closed set `K`,
every feasible point admits a global forward viable solution iff
`∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty`.
Adapted from [aubin1984] (differs from the local equivalence by characterizing global
forward viability on `[0, ∞)`). -/
@[main_result, cite aubin1984 "Viability Theorem (characterization)" (relation := adapted)]
theorem IsMarchaudMap.nagumo_viability_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : IsMarchaudMap F) {K : Set E} (hK : IsClosed K) :
    (∀ x₀ ∈ K, ∃ γ : ℝ → E, γ 0 = x₀ ∧
        (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧
        (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
        (∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 T)) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t)) ↔
      ∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty := by
  refine ⟨fun h x hx ↦ ?_, fun htan x₀ hx₀ ↦ hF.exists_global_viable_solution hK htan hx₀⟩
  obtain ⟨γ, hγ0, hγK, hγAC, hγLip, hγDer⟩ := h x hx
  obtain ⟨L, hL⟩ := hγLip 1 zero_le_one
  have hsub : Icc (0 : ℝ) 1 ⊆ Ici (0 : ℝ) := fun _ hr ↦ hr.1
  let v : ℝ → E := fun t ↦ deriv γ t
  have hv_mem : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), v r ∈ F (γ r) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hγDer] with r ⟨w, hw, hwF⟩
    rwa [show v r = w from hw.deriv]
  have hda : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt γ (v r) r := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hγDer] with r ⟨w, hw, _⟩
    exact hw.congr_deriv hw.deriv.symm
  have hv_bound : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), ‖v r‖ ≤ (L : ℝ) := by
    have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hda, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne1] with r hw hr hr1
    refine le_of_tendsto hw.tendsto_slope_zero_right.norm ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hr.2.lt_of_ne hr1))] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs.1]
    have hl := hL.dist_le_mul (r + s) ⟨by linarith [hr.1, hs.1], by linarith [hs.2]⟩ r hr
    rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hs.1] at hl
    calc s⁻¹ * ‖γ (r + s) - γ r‖ ≤ s⁻¹ * ((L : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hs.1.le)
      _ = (L : ℝ) := by field_simp [hs.1.ne']
  have hv_int : IntegrableOn v (Icc (0 : ℝ) 1) volume := by
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact IntegrableOn.of_bound measure_Icc_lt_top
      (measurable_deriv γ).aestronglyMeasurable (L : ℝ) hv_bound
  have hγ_eq : ∀ t ∈ Icc (0 : ℝ) 1, γ t = x + ∫ r in (0 : ℝ)..t, v r := by
    intro t ht
    have hAC' : AbsolutelyContinuousOnInterval γ 0 1 := hγAC 1 zero_le_one
    have hI : IntegrableOn v (Icc (0 : ℝ) 1) volume := hv_int
    have hda' : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt γ (v r) r := hda
    have := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hI).mp ⟨hAC', hda'⟩
    rw [← hγ0]; exact this t ht
  exact nonempty_inter_posTangentConeAt_of_viable_curve hF.upperHemicontinuous
    (hF.isCompact x) (hF.convex x) zero_lt_one hγ0 (fun t ht ↦ hγK t ht.1) hv_int hγ_eq hv_mem

end ODE
