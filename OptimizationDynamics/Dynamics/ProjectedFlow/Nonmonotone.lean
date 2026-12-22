/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.HilbertRademacher
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Dynamics.MonotoneFlow.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OptimizationDynamics.Dynamics.ProjectedFlow

/-! # Nonmonotone, hypomonotone, Lipschitz, and continuous projected dynamical systems

Extends `OptimizationDynamics.Dynamics.ProjectedFlow` beyond continuous monotone fields:

1. **Forced projected evolution** `u' + N_C(u) + G(u) ∋ g(t)` on arbitrary real Hilbert spaces
   (continuous monotone `G`, Lipschitz forcing `g`), with exact `L¹` stability, uniqueness,
   Brezis time-shift Lipschitz regularity, and a.e. metric-projection derivative.
2. **Continuous `ρ`-hypomonotone projected dynamical systems** on arbitrary real Hilbert
   spaces (no finite dimension, separability, global Lipschitz bound, or growth bound):
   global existence, uniqueness, feasibility, native absolute continuity, a.e. metric-projection
   equation, Grönwall stability `dist (γ₁ t) (γ₂ t) ≤ dist p₁ p₂ * Real.exp (ρ * t)`,
   restart law, and exact variational-inequality equilibrium characterization.
3. **Globally Lipschitz & Lipschitz-on-`C` nonmonotone / pseudomonotone fields** on arbitrary
   real Hilbert spaces (extending Lipschitz-on-`C` fields via `F ∘ metricProjection C`).
4. **General continuous nonmonotone fields with linear growth** (including continuous
   pseudomonotone fields) on nonempty closed convex sets in finite-dimensional real Hilbert
   spaces via piecewise-constant projected Euler, Arzelà–Ascoli, and integral-inequality limit.
-/

public section

open Filter Function MeasureTheory Metric Set
open OptimizationDynamics.VariationalAnalysis
open scoped Topology InnerProductSpace NNReal

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-! ### Solution predicate, integral characterization, and `L¹` stability -/

/-- A curve is a forced projected solution of `γ' + N_C(γ) + G(γ) ∋ g` on `[0, T]` if it is
feasible, natively absolutely continuous, and satisfies the tangent-cone metric-projection
equation almost everywhere on `[0, T]`. -/
@[expose, folklore]
def IsForcedProjectedSolutionOn (C : Set H) (G : H → H) (g : ℝ → H) (T : ℝ)
    (γ : ℝ → H) : Prop :=
  (∀ t ∈ Icc 0 T, γ t ∈ C) ∧
    AbsolutelyContinuousOnInterval γ 0 T ∧
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt γ (metricProjection (posTangentConeAt C (γ t)) (g t - G (γ t))) t

private lemma normalCone_of_metricProjection_tangent [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C) {x u : H} (hx : x ∈ C) :
    u - metricProjection (posTangentConeAt C x) u ∈ SetValuedOperator.normalCone C x := by
  have hconv : Convex ℝ (posTangentConeAt C x) := by
    rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx]
    exact convex_distClarkeTangentCone C x
  have hP := isMetricProjection_metricProjection
    ⟨0, zero_mem_posTangentConeAt_of_mem hx⟩
    (isClosed_posTangentConeAt C x).isComplete hconv u
  set d := metricProjection (posTangentConeAt C x) u
  have hpolar : ∀ w ∈ posTangentConeAt C x, ⟪u - d, w⟫_ℝ ≤ 0 := fun w hw ↦ by
    have hsum : d + w ∈ posTangentConeAt C x := by
      have h1 : d ∈ posTangentConeAt C x := hP.1
      rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx] at h1 hw ⊢
      exact add_mem_distClarkeTangentCone h1 hw
    have := hP.2 hsum
    simpa only [add_sub_cancel_left] using this
  refine ⟨hx, innerSL_mem_normalCone_iff.mpr fun z hz ↦ ?_⟩
  exact hpolar (z - x) (by
    rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx]
    exact sub_mem_distClarkeTangentCone_of_convex hC hx hz)

/-- Along a feasible curve satisfying the Minty-form forced integral inequality with
continuous `g` and continuous `G`, every differentiability point in `(0, T)` satisfies the
exact tangent-cone metric-projection equation. -/
theorem metricProjection_of_forced_minty_integral_ineq [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C) {G : H → H} {g : ℝ → H} {T : ℝ} {γ : ℝ → H}
    (hmem : ∀ t ∈ Icc 0 T, γ t ∈ C)
    (hG_cont : Continuous G)
    (hg_cont : ContinuousOn g (Icc 0 T))
    (hcont : ContinuousOn γ (Icc 0 T))
    (hineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ C,
      (‖γ b - z‖ ^ 2 - ‖γ a - z‖ ^ 2) / 2 ≤ ∫ r in a..b, ⟪g r - G z, γ r - z⟫_ℝ)
    {t : ℝ} (ht : t ∈ Ioo 0 T) {d : H} (hd : HasDerivAt γ d t) :
    metricProjection (posTangentConeAt C (γ t)) (g t - G (γ t)) = d := by
  have hT : 0 ≤ T := ht.1.le.trans ht.2.le
  have hmem_t : γ t ∈ C := hmem t (Ioo_subset_Icc_self ht)
  have hnorm_mem : g t - G (γ t) - d ∈ SetValuedOperator.normalCone C (γ t) := by
    refine ⟨hmem_t, innerSL_mem_normalCone_iff.mpr fun w hw ↦ ?_⟩
    -- First show `⟪d, γ t - z⟫ ≤ ⟪g t - G z, γ t - z⟫` for every `z ∈ C`.
    have hminty (z : H) (hz : z ∈ C) :
        ⟪d, γ t - z⟫_ℝ ≤ ⟪g t - G z, γ t - z⟫_ℝ := by
      have hlhs : Tendsto
          (fun s : ℝ ↦ (‖γ (t + s) - z‖ ^ 2 - ‖γ t - z‖ ^ 2) / (2 * s))
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪d, γ t - z⟫_ℝ) := by
        have hsq : HasDerivAt (fun r ↦ ‖γ r - z‖ ^ 2 / 2) ⟪γ t - z, d⟫_ℝ t := by
          simpa only [mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] using
            (hd.sub_const z).norm_sq.div_const 2
        have hlim := hsq.tendsto_slope_zero_right
        rw [real_inner_comm] at hlim
        exact hlim.congr fun s ↦ by simp [smul_eq_mul]; ring
      let φ : ℝ → ℝ := IccExtend hT (fun r : Icc 0 T ↦ ⟪g r.1 - G z, γ r.1 - z⟫_ℝ)
      have hφ_cont : Continuous φ := by
        have hsub : Continuous (fun r : Icc 0 T ↦ ⟪g r.1 - G z, γ r.1 - z⟫_ℝ) :=
          ((hg_cont.sub continuousOn_const).inner (hcont.sub continuousOn_const)).comp_continuous
            continuous_subtype_val fun r ↦ r.2
        exact hsub.comp (continuous_projIcc (h := hT))
      have hφ_eq (r : ℝ) (hr : r ∈ Icc 0 T) : φ r = ⟪g r - G z, γ r - z⟫_ℝ :=
        IccExtend_of_mem hT (fun r : Icc 0 T ↦ ⟪g r.1 - G z, γ r.1 - z⟫_ℝ) hr
      have hder := intervalIntegral.integral_hasDerivAt_right (hφ_cont.intervalIntegrable t t)
        (hφ_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hφ_cont.continuousAt
      have hrhs : Tendsto (fun s : ℝ ↦ s⁻¹ * ∫ r in t..(t + s), φ r)
          (𝓝[>] (0 : ℝ)) (𝓝 ⟪g t - G z, γ t - z⟫_ℝ) := by
        rw [← hφ_eq t (Ioo_subset_Icc_self ht)]
        exact hder.tendsto_slope_zero_right.congr fun s ↦ by
          simp [smul_eq_mul, intervalIntegral.integral_same]
      have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
          (‖γ (t + s) - z‖ ^ 2 - ‖γ t - z‖ ^ 2) / (2 * s) ≤
            s⁻¹ * ∫ r in t..(t + s), φ r := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with s hs
        have hh := hineq t (t + s) ht.1.le (by linarith [hs.1]) (by linarith [hs.2]) z hz
        have hcongr :
            ∫ r in t..(t + s), ⟪g r - G z, γ r - z⟫_ℝ = ∫ r in t..(t + s), φ r := by
          refine intervalIntegral.integral_congr fun r hr ↦ ?_
          rw [uIcc_of_le (by linarith [hs.1])] at hr
          exact (hφ_eq r ⟨ht.1.le.trans hr.1, hr.2.trans (by linarith [hs.2])⟩).symm
        rw [hcongr] at hh
        have hmul := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hs.1.le)
        calc (‖γ (t + s) - z‖ ^ 2 - ‖γ t - z‖ ^ 2) / (2 * s)
            = s⁻¹ * ((‖γ (t + s) - z‖ ^ 2 - ‖γ t - z‖ ^ 2) / 2) := by ring
          _ ≤ s⁻¹ * ∫ r in t..(t + s), φ r := hmul
      exact le_of_tendsto_of_tendsto hlhs hrhs hev
    -- Minty trick: substitute `z_θ = (1 - θ) • γ t + θ • w ∈ C` and let `θ → 0⁺`.
    have hθ (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
        ⟪d, γ t - w⟫_ℝ ≤ ⟪g t - G (γ t + θ • (w - γ t)), γ t - w⟫_ℝ := by
      have hzC : γ t + θ • (w - γ t) ∈ C := by
        have heq : γ t + θ • (w - γ t) = (1 - θ) • γ t + θ • w := by module
        rw [heq]; exact hC hmem_t hw (by linarith) hθ0.le (by ring)
      have hh := hminty _ hzC
      have hsub : γ t - (γ t + θ • (w - γ t)) = θ • (γ t - w) := by module
      rw [hsub, real_inner_smul_right, real_inner_smul_right] at hh
      exact le_of_mul_le_mul_left hh hθ0
    have hlim_r : Tendsto (fun n : ℕ ↦
        ⟪g t - G (γ t + (1 / ((n : ℝ) + 1)) • (w - γ t)), γ t - w⟫_ℝ)
        atTop (𝓝 ⟪g t - G (γ t), γ t - w⟫_ℝ) := by
      have hz_lim : Tendsto (fun n : ℕ ↦ γ t + (1 / ((n : ℝ) + 1)) • (w - γ t))
          atTop (𝓝 (γ t)) := by
        have h1 : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) • (w - γ t))
            atTop (𝓝 (0 : H)) := by
          simpa only [zero_smul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul_const (w - γ t)
        simpa only [add_zero] using h1.const_add (γ t)
      exact (tendsto_const_nhds.sub (hG_cont.tendsto (γ t) |>.comp hz_lim)).inner
        tendsto_const_nhds
    have hle := ge_of_tendsto' hlim_r fun n ↦
      hθ (1 / ((n : ℝ) + 1)) (by positivity) (div_le_self zero_le_one (by linarith))
    have : ⟪g t - G (γ t) - d, w - γ t⟫_ℝ =
        ⟪d, γ t - w⟫_ℝ - ⟪g t - G (γ t), γ t - w⟫_ℝ := by
      rw [inner_sub_left, ← neg_sub (γ t) w, inner_neg_right, inner_neg_right]; ring
    linarith
  have hfe : ∀ s ≥ (0 : ℝ), (if s ≤ T then γ s else γ T) ∈ C := fun s hs ↦ by
    split_ifs with h
    · exact hmem s ⟨hs, h⟩
    · exact hmem T (right_mem_Icc.mpr hT)
  have hd' : HasDerivAt (fun s ↦ if s ≤ T then γ s else γ T) d t :=
    hd.congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
      exact ite_eq_left hs.2.le)
  have hγeq : (if t ≤ T then γ t else γ T) = γ t := ite_eq_left ht.2.le
  have hres := metricProjection_tangent_of_normal_decomposition hC hfe ht.1 hd'
    (by rwa [hγeq]) (by abel : g t - G (γ t) = d + (g t - G (γ t) - d))
  rwa [hγeq] at hres

/-- **Exact `L¹` stability for forced monotone-shifted projected solutions.**
For any two feasible absolutely continuous curves satisfying
`u_i'(t) + N_C(u_i(t)) + G(u_i(t)) ∋ g_i(t)` a.e. (with monotone `G` and interval-integrable
forcings `g_i`), we have `‖u₁ t - u₂ t‖ ≤ ‖u₁ 0 - u₂ 0‖ + ∫_0^t ‖g₁ r - g₂ r‖ dr`. -/
theorem forced_projected_l1_stability [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C) {G : H → H}
    (hG_mono : (SetValuedOperator.ofFunction G).IsMonotone)
    {g₁ g₂ : ℝ → H} {T : ℝ} (hT : 0 ≤ T)
    (hg₁ : IntervalIntegrable g₁ volume 0 T) (hg₂ : IntervalIntegrable g₂ volume 0 T)
    {u₁ u₂ : ℝ → H}
    (h₁ : IsForcedProjectedSolutionOn C G g₁ T u₁)
    (h₂ : IsForcedProjectedSolutionOn C G g₂ T u₂) :
    ∀ t ∈ Icc 0 T,
      ‖u₁ t - u₂ t‖ ≤ ‖u₁ 0 - u₂ 0‖ + ∫ r in (0 : ℝ)..t, ‖g₁ r - g₂ r‖ := by
  have hdiff_ac : AbsolutelyContinuousOnInterval (fun r ↦ u₁ r - u₂ r) 0 T :=
    h₁.2.1.sub h₂.2.1
  have hsq_ac : AbsolutelyContinuousOnInterval (fun r ↦ ‖u₁ r - u₂ r‖ ^ 2) 0 T :=
    hdiff_ac.comp_of_contDiffAt (φ := fun x : H ↦ ‖x‖ ^ 2)
      fun _ _ ↦ (contDiff_norm_sq ℝ (n := 1) (E := H)).contDiffAt
  have hnormal_of_proj := fun {r : ℝ} (hr : r ∈ Icc 0 T) =>
    normalCone_of_metricProjection_tangent hC (h₁.1 r hr) (u := g₁ r - G (u₁ r))
  have hinner_le : ∀ᵐ r ∂volume.restrict (Icc 0 T),
      ∃ d : H, HasDerivAt (fun s ↦ u₁ s - u₂ s) d r ∧
        ⟪u₁ r - u₂ r, d⟫_ℝ ≤ ‖u₁ r - u₂ r‖ * ‖g₁ r - g₂ r‖ := by
    filter_upwards [h₁.2.2, h₂.2.2, ae_restrict_mem measurableSet_Icc] with r hd1 hd2 hr
    set d₁ := metricProjection (posTangentConeAt C (u₁ r)) (g₁ r - G (u₁ r))
    set d₂ := metricProjection (posTangentConeAt C (u₂ r)) (g₂ r - G (u₂ r))
    have hn₁ := normalCone_of_metricProjection_tangent hC (h₁.1 r hr) (u := g₁ r - G (u₁ r))
    have hn₂ := normalCone_of_metricProjection_tangent hC (h₂.1 r hr) (u := g₂ r - G (u₂ r))
    have hmonoN :
        0 ≤ ⟪(g₁ r - G (u₁ r) - d₁) - (g₂ r - G (u₂ r) - d₂), u₁ r - u₂ r⟫_ℝ :=
      SetValuedOperator.isMonotone_normalCone C hn₁ hn₂
    have hmonoG : 0 ≤ ⟪G (u₁ r) - G (u₂ r), u₁ r - u₂ r⟫_ℝ :=
      hG_mono (u := G (u₁ r)) (v := G (u₂ r)) rfl rfl
    have hsplit : ⟪u₁ r - u₂ r, d₁ - d₂⟫_ℝ =
        ⟪g₁ r - g₂ r, u₁ r - u₂ r⟫_ℝ -
        ⟪G (u₁ r) - G (u₂ r), u₁ r - u₂ r⟫_ℝ -
        ⟪(g₁ r - G (u₁ r) - d₁) - (g₂ r - G (u₂ r) - d₂), u₁ r - u₂ r⟫_ℝ := by
      have hvec : d₁ - d₂ = (g₁ r - g₂ r) - (G (u₁ r) - G (u₂ r)) -
          ((g₁ r - G (u₁ r) - d₁) - (g₂ r - G (u₂ r) - d₂)) := by abel
      rw [real_inner_comm (u₁ r - u₂ r), hvec]
      rw [inner_sub_right (u₁ r - u₂ r) _ _, inner_sub_right (u₁ r - u₂ r) _ _,
        real_inner_comm (G (u₁ r) - G (u₂ r)) (u₁ r - u₂ r),
        real_inner_comm ((g₁ r - G (u₁ r) - d₁) - (g₂ r - G (u₂ r) - d₂)) (u₁ r - u₂ r)]
    refine ⟨d₁ - d₂, hd1.sub hd2, ?_⟩
    have hcs := real_inner_le_norm (g₁ r - g₂ r) (u₁ r - u₂ r)
    linarith
  intro t ht
  have hε_bound (ε : ℝ) (hε : 0 < ε) :
      Real.sqrt (‖u₁ t - u₂ t‖ ^ 2 + ε ^ 2) - Real.sqrt (‖u₁ 0 - u₂ 0‖ ^ 2 + ε ^ 2) ≤
        ∫ r in (0 : ℝ)..t, ‖g₁ r - g₂ r‖ := by
    let ψ : ℝ → ℝ := fun r ↦ Real.sqrt (‖u₁ r - u₂ r‖ ^ 2 + ε ^ 2)
    have hψ_ac : AbsolutelyContinuousOnInterval ψ 0 T :=
      (hsq_ac.add (LipschitzWith.const (ε ^ 2)).lipschitzOnWith.absolutelyContinuousOnInterval)
        |>.comp_of_contDiffAt (φ := Real.sqrt) fun x hx ↦ by
          obtain ⟨r, _, hr⟩ := hx
          have hpos : ‖u₁ r - u₂ r‖ ^ 2 + ε ^ 2 ≠ 0 :=
            ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos hε))
          exact Real.contDiffAt_sqrt (by rwa [← hr])
    have hψ_sub : AbsolutelyContinuousOnInterval ψ 0 t :=
      hψ_ac.mono (by rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hder_le : ∀ᵐ r ∂volume.restrict (Icc 0 t), deriv ψ r ≤ ‖g₁ r - g₂ r‖ := by
      filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht.2) le_rfl) hinner_le]
        with r ⟨d, hd, hle⟩
      have hpos : 0 < ‖u₁ r - u₂ r‖ ^ 2 + ε ^ 2 := by positivity
      have hsq_d : HasDerivAt (fun s ↦ ‖u₁ s - u₂ s‖ ^ 2 + ε ^ 2)
          (2 * ⟪u₁ r - u₂ r, d⟫_ℝ) r :=
        hd.norm_sq.add_const (ε ^ 2)
      have hψ_d : HasDerivAt ψ ((2 * ⟪u₁ r - u₂ r, d⟫_ℝ) / (2 * ψ r)) r :=
        hsq_d.sqrt hpos.ne'
      rw [hψ_d.deriv]
      have hsqrt_pos : 0 < ψ r := Real.sqrt_pos.mpr hpos
      have hnorm_le : ‖u₁ r - u₂ r‖ ≤ ψ r :=
        (Real.sqrt_sq (norm_nonneg _)).symm.le.trans
          (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε]))
      rw [show (2 * ⟪u₁ r - u₂ r, d⟫_ℝ) / (2 * ψ r) =
            ⟪u₁ r - u₂ r, d⟫_ℝ / ψ r by ring,
        div_le_iff₀ hsqrt_pos]
      nlinarith [norm_nonneg (g₁ r - g₂ r)]
    have hgi : IntervalIntegrable (fun r ↦ ‖g₁ r - g₂ r‖) volume 0 t :=
      ((hg₁.sub hg₂).norm).mono_set (by
        rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2)
    have hint := intervalIntegral.integral_mono_ae_restrict ht.1
      hψ_sub.intervalIntegrable_deriv hgi hder_le
    rwa [hψ_sub.integral_deriv_eq_sub] at hint
  have hlim_l : Tendsto (fun n : ℕ ↦
      Real.sqrt (‖u₁ t - u₂ t‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2) -
      Real.sqrt (‖u₁ 0 - u₂ 0‖ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2))
      atTop (𝓝 (‖u₁ t - u₂ t‖ - ‖u₁ 0 - u₂ 0‖)) := by
    have hz : Tendsto (fun n : ℕ ↦ (1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2
    have h1 := ((hz.const_add (‖u₁ t - u₂ t‖ ^ 2)).sqrt)
    have h2 := ((hz.const_add (‖u₁ 0 - u₂ 0‖ ^ 2)).sqrt)
    rw [add_zero, Real.sqrt_sq (norm_nonneg _)] at h1 h2
    exact h1.sub h2
  have hle := le_of_tendsto hlim_l
    (.of_forall fun n ↦ hε_bound (1 / ((n : ℝ) + 1)) (by positivity))
  linarith

/-! ### Piecewise-constant forced monotone-shifted projected evolution -/

lemma mono_sub_const {G : H → H} (hmono : (SetValuedOperator.ofFunction G).IsMonotone)
    (c : H) : (SetValuedOperator.ofFunction (fun x ↦ G x - c)).IsMonotone := by
  rintro x y _ _ rfl rfl
  simpa only [sub_sub_sub_cancel_right] using hmono (u := G x) (v := G y) rfl rfl

private lemma const_forced_projected_spec [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {G : H → H} (hmono : (SetValuedOperator.ofFunction G).IsMonotone) (hcont : Continuous G)
    (c : H) {p : H} (hp : p ∈ C) {T : ℝ} (hT : 0 ≤ T) :
    let u := fun t ↦ projectedEvolution hne hclosed hconv (mono_sub_const hmono c)
      (hcont.sub continuous_const) t p
    u 0 = p ∧ IsForcedProjectedSolutionOn C G (fun _ ↦ c) T u ∧
      LipschitzOnWith ‖G p - c‖₊ u (Ici 0) := by
  intro u
  obtain ⟨hu0, ⟨hmem, hAC, hder⟩, hLip⟩ := projectedEvolution_hilbert_spec hne hclosed hconv
    (mono_sub_const hmono c) (hcont.sub continuous_const) hp
  refine ⟨hu0, ⟨fun t ht ↦ hmem t ht.1, hAC T hT, ?_⟩, hLip⟩
  have hsub : Ioc 0 T ⊆ Ioi 0 := fun _ ht ↦ ht.1
  have h1 : ∀ᵐ t ∂volume.restrict (Ioc 0 T),
      HasDerivAt u (metricProjection (posTangentConeAt C (u t)) (c - G (u t))) t := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hder] with t ht
    simpa only [neg_sub] using ht
  have heq : Measure.restrict volume (Ioc 0 T) = Measure.restrict volume (Icc 0 T) :=
    Measure.restrict_congr_set Ioc_ae_eq_Icc
  rwa [heq] at h1

theorem const_forced_integral_ineq [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {G : H → H} (hmono : (SetValuedOperator.ofFunction G).IsMonotone) (hcont : Continuous G)
    (c : H) {p : H} (hp : p ∈ C) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {z : H} (hz : z ∈ C) :
    let u := fun t ↦ projectedEvolution hne hclosed hconv (mono_sub_const hmono c)
      (hcont.sub continuous_const) t p
    (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 ≤ ∫ r in a..b, ⟪c - G z, u r - z⟫_ℝ := by
  intro u
  have hA : ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction (fun x ↦ G x - c))).IsMaximallyMonotone :=
    (SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
      (mono_sub_const hmono c) (hcont.sub continuous_const)
  have hpcl : p ∈ closure ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction (fun x ↦ G x - c))).domain :=
    subset_closure ⟨G p - c, 0, ⟨hp, by simp⟩, G p - c, rfl, zero_add _⟩
  have hzv : G z - c ∈ ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction (fun x ↦ G x - c))) z :=
    ⟨0, ⟨hz, by simp⟩, G z - c, rfl, zero_add _⟩
  have hh := (SetValuedOperator.IsMaximallyMonotone.mildEvolution_isIntegralSolution hA hpcl).2
    ha hab hzv
  change (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 ≤ _ at hh
  refine hh.trans_eq ?_
  refine intervalIntegral.integral_congr fun r _ ↦ ?_
  change -⟪G z - c, u r - z⟫_ℝ = ⟪c - G z, u r - z⟫_ℝ
  rw [← inner_neg_left, neg_sub]

private lemma lipschitzOnWith_Icc_of_small_step
    {X : Type*} [PseudoMetricSpace X] {f : ℝ → X} {a b h L : ℝ}
    (_hab : a ≤ b) (hh : 0 < h) (hL : 0 ≤ L)
    (hsmall : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t → t - s ≤ h →
      dist (f s) (f t) ≤ L * (t - s)) :
    LipschitzOnWith L.toNNReal f (Icc a b) := by
  apply LipschitzOnWith.of_dist_le_mul
  rw [Real.coe_toNNReal L hL]
  suffices hord : ∀ s t, s ∈ Icc a b → t ∈ Icc a b → s ≤ t →
      dist (f s) (f t) ≤ L * (t - s) by
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hst), neg_sub]; exact hord s t hs ht hst
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]; exact hord t s ht hs hts
  intro s t hs ht hst
  obtain ⟨m, hm⟩ := exists_nat_gt ((t - s) / h)
  have hm_pos : 0 < m := by
    by_contra h0; push Not at h0; have : m = 0 := Nat.eq_zero_of_le_zero h0
    rw [this] at hm; linarith [div_nonneg (sub_nonneg.mpr hst) hh.le]
  set δ : ℝ := (t - s) / (m : ℝ)
  have hδ_le : δ ≤ h := by
    rw [div_le_iff₀ (Nat.cast_pos.mpr hm_pos)]
    have := (div_lt_iff₀ hh).mp hm
    linarith
  have hδ_nn : 0 ≤ δ := div_nonneg (sub_nonneg.mpr hst) (Nat.cast_nonneg m)
  have hchain (k : ℕ) (hk : k ≤ m) :
      dist (f s) (f (s + (k : ℝ) * δ)) ≤ L * ((k : ℝ) * δ) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_le : k ≤ m := Nat.le_of_succ_le hk
      have h1 : s + (k : ℝ) * δ ∈ Icc a b := ⟨by nlinarith [hs.1], by
        have hle : (k : ℝ) * δ ≤ (m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk_le) hδ_nn
        have hmδ : (m : ℝ) * δ = t - s := by
          dsimp only [δ]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
        linarith [ht.2]⟩
      have h2 : s + ((k + 1 : ℕ) : ℝ) * δ ∈ Icc a b := ⟨by push_cast; nlinarith [hs.1], by
        have hle : ((k + 1 : ℕ) : ℝ) * δ ≤ (m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hδ_nn
        have hmδ : (m : ℝ) * δ = t - s := by
          dsimp only [δ]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
        linarith [ht.2]⟩
      have hstep := hsmall (s + (k : ℝ) * δ) (s + ((k + 1 : ℕ) : ℝ) * δ) h1 h2
        (by push_cast; linarith) (by push_cast; linarith)
      have hdiff : s + ((k + 1 : ℕ) : ℝ) * δ - (s + (k : ℝ) * δ) = δ := by push_cast; ring
      rw [hdiff] at hstep
      have htri := dist_triangle (f s) (f (s + (k : ℝ) * δ)) (f (s + ((k + 1 : ℕ) : ℝ) * δ))
      have ihk := ih hk_le
      have hcast : ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ := by push_cast; ring
      rw [hcast] at htri hstep ⊢
      rw [mul_add]
      linarith [hstep, ihk]
  have hmδ : (m : ℝ) * δ = t - s := by
    dsimp only [δ]; field_simp [(Nat.cast_pos.mpr hm_pos).ne']
  have hfin := hchain m le_rfl
  rwa [hmδ, add_sub_cancel] at hfin

/-! ### Forced projected evolution on arbitrary real Hilbert spaces -/

private lemma lipschitzOnWith_glue_Icc {X : Type*} [PseudoMetricSpace X]
    {γ : ℝ → X} {K : NNReal} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (hl : LipschitzOnWith K γ (Icc a b)) (hr : LipschitzOnWith K γ (Icc b c)) :
    LipschitzOnWith K γ (Icc a c) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro u hu v hv
  suffices hh : ∀ {p q : ℝ}, p ∈ Icc a c → q ∈ Icc a c → p ≤ q →
      dist (γ p) (γ q) ≤ (K : ℝ) * dist p q by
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
  calc dist (γ p) (γ q) ≤ dist (γ p) (γ b) + dist (γ b) (γ q) := dist_triangle _ _ _
    _ ≤ (K : ℝ) * dist p b + (K : ℝ) * dist b q :=
      add_le_add (hl.dist_le_mul p ⟨hp.1, hpb⟩ b ⟨hab, le_rfl⟩)
        (hr.dist_le_mul b ⟨le_rfl, hbc⟩ q ⟨hbq, hq.2⟩)
    _ = (K : ℝ) * dist p q := by rw [← mul_add, hd]

private lemma const_forced_shift_le [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {G : H → H} (hmono : (SetValuedOperator.ofFunction G).IsMonotone) (hcont : Continuous G)
    (c : H) {q : H} (hq : q ∈ C) {a b δ : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hδ : 0 ≤ δ) :
    let u := fun t ↦ projectedEvolution hne hclosed hconv (mono_sub_const hmono c)
      (hcont.sub continuous_const) t q
    dist (u (b + δ)) (u b) ≤ dist (u (a + δ)) (u a) := by
  intro u
  have hadd1 := projectedEvolution_add hne hclosed hconv (mono_sub_const hmono c)
    (hcont.sub continuous_const) hq (a := b - a) (b := a + δ) (sub_nonneg.mpr hab) (by linarith)
  have hadd2 := projectedEvolution_add hne hclosed hconv (mono_sub_const hmono c)
    (hcont.sub continuous_const) hq (a := b - a) (b := a) (sub_nonneg.mpr hab) ha
  have heq1 : (b - a) + (a + δ) = b + δ := by ring
  have heq2 : (b - a) + a = b := by ring
  rw [heq1] at hadd1
  rw [heq2] at hadd2
  dsimp only [u]
  rw [hadd1, hadd2]
  exact projectedEvolution_contraction hne hclosed hconv (mono_sub_const hmono c)
    (hcont.sub continuous_const)
    (projectedEvolution_mem hne hclosed hconv _ _ hq (by linarith))
    (projectedEvolution_mem hne hclosed hconv _ _ hq ha) (b - a)

/-- **Forced monotone-shifted projected evolution on arbitrary real Hilbert spaces.**
For any nonempty closed convex `C ⊆ H`, continuous monotone `G : H → H`, `Lg`-Lipschitz
forcing `g : ℝ → H`, initial point `p ∈ C`, and horizon `T ≥ 0`, constructs a forced
projected solution `u` on `[0, T]` with the Brezis time-shift Lipschitz constant
`‖G p - g 0‖ + Lg * T` and zero boundedness assumption on `G`.
Adapted from [brezis1973] (differs from the source theorem by specializing to
`∂δ_C + G` with Lipschitz additive forcing `g` and retaining an explicit Lipschitz bound). -/
@[main_result, cite brezis1973 "Forced maximal-monotone evolution on Hilbert spaces"
  (relation := adapted)]
theorem exists_forced_projected_solution_lipschitz [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {G : H → H} (hmono : (SetValuedOperator.ofFunction G).IsMonotone) (hcont : Continuous G)
    {g : ℝ → H} {Lg : NNReal} (hg : LipschitzWith Lg g)
    {p : H} (hp : p ∈ C) {T : ℝ} (hT : 0 ≤ T) :
    ∃ u : ℝ → H, u 0 = p ∧ IsForcedProjectedSolutionOn C G g T u ∧
      LipschitzOnWith ⟨‖G p - g 0‖ + (Lg : ℝ) * T, by positivity⟩ u (Icc 0 T) := by
  by_cases hT0 : T = 0
  · subst hT0
    refine ⟨fun _ ↦ p, rfl,
      ⟨fun t ht ↦ by have : t = 0 := le_antisymm ht.2 ht.1; rwa [this],
        (LipschitzWith.const p).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩,
      LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
        simp [le_antisymm ha.2 ha.1, le_antisymm hb.2 hb.1]⟩
    simp
  have hT_pos : 0 < T := hT.lt_of_ne' hT0
  let step (n : ℕ) : ℝ := T / ((n : ℝ) + 1)
  have hstep_pos (n : ℕ) : 0 < step n := div_pos hT_pos (by positivity)
  have hstep_zero : Tendsto step atTop (𝓝 0) := by
    have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul T
    rw [mul_zero] at h1
    refine h1.congr fun n ↦ ?_; dsimp only [step]; ring
  let gn (n : ℕ) (r : ℝ) : H := g ((⌊r / step n⌋₊ : ℝ) * step n)
  have hgn_dist (n : ℕ) (r : ℝ) (hr : 0 ≤ r) : ‖gn n r - g r‖ ≤ (Lg : ℝ) * step n := by
    have hfl : (⌊r / step n⌋₊ : ℝ) * step n ≤ r :=
      (le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg hr (hstep_pos n).le))
    have hup : r < ((⌊r / step n⌋₊ : ℝ) + 1) * step n :=
      (div_lt_iff₀ (hstep_pos n)).mp (Nat.lt_floor_add_one (r / step n))
    have hdist : dist ((⌊r / step n⌋₊ : ℝ) * step n) r ≤ step n := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hfl)]; linarith
    calc ‖gn n r - g r‖ = dist (gn n r) (g r) := (dist_eq_norm _ _).symm
      _ ≤ (Lg : ℝ) * dist ((⌊r / step n⌋₊ : ℝ) * step n) r := hg.dist_le_mul _ _
      _ ≤ (Lg : ℝ) * step n := mul_le_mul_of_nonneg_left hdist Lg.coe_nonneg
  let flowC (c : H) := projectedEvolution hne hclosed hconv (mono_sub_const hmono c)
    (hcont.sub continuous_const)
  let nodeState (n : ℕ) : ℕ → {q : H // q ∈ C} :=
    Nat.rec ⟨p, hp⟩ fun k q ↦
      ⟨flowC (g ((k : ℝ) * step n)) (step n) q.1,
        projectedEvolution_mem hne hclosed hconv (mono_sub_const hmono _)
          (hcont.sub continuous_const) q.2 (hstep_pos n).le⟩
  let un (n : ℕ) (r : ℝ) : H :=
    if r ≤ 0 then p
    else
      let k := ⌊r / step n⌋₊
      flowC (g ((k : ℝ) * step n)) (r - (k : ℝ) * step n) (nodeState n k).1
  have hun_0 (n : ℕ) : un n 0 = p := by simp [un]
  have hun_cell (n k : ℕ) {r : ℝ}
      (hr1 : (k : ℝ) * step n ≤ r) (hr2 : r ≤ ((k + 1 : ℕ) : ℝ) * step n) :
      un n r = flowC (g ((k : ℝ) * step n)) (r - (k : ℝ) * step n) (nodeState n k).1 := by
    rcases hr1.eq_or_lt with rfl | hlt
    · cases k with
      | zero =>
        simp [un, flowC, nodeState, projectedEvolution_initial hne hclosed hconv _ _ hp]
      | succ k =>
        have hgt : ¬ (((k + 1 : ℕ) : ℝ) * step n ≤ 0) :=
          not_le_of_gt (mul_pos (by exact_mod_cast Nat.succ_pos k) (hstep_pos n))
        have hfl : ⌊((k + 1 : ℕ) : ℝ) * step n / step n⌋₊ = k + 1 := by
          rw [mul_div_cancel_right₀ _ (hstep_pos n).ne', Nat.floor_natCast]
        dsimp only [un]; rw [ite_eq_right hgt, hfl, sub_self]
    · have hgt : 0 < r := (mul_nonneg (Nat.cast_nonneg k) (hstep_pos n).le).trans_lt hlt
      rcases hr2.eq_or_lt with rfl | hlt'
      · have hfl : ⌊((k + 1 : ℕ) : ℝ) * step n / step n⌋₊ = k + 1 := by
          rw [mul_div_cancel_right₀ _ (hstep_pos n).ne', Nat.floor_natCast]
        dsimp only [un]
        rw [ite_eq_right (not_le_of_gt hgt), hfl, sub_self]
        change flowC (g (((k + 1 : ℕ) : ℝ) * step n)) 0 (nodeState n (k + 1)).1 = _
        rw [show flowC (g (((k + 1 : ℕ) : ℝ) * step n)) 0 (nodeState n (k + 1)).1 =
          (nodeState n (k + 1)).1 from
          projectedEvolution_initial hne hclosed hconv _ _ (nodeState n (k + 1)).2]
        have hdiff : ((k + 1 : ℕ) : ℝ) * step n - (k : ℝ) * step n = step n := by push_cast; ring
        rw [hdiff]
      · have hfl : ⌊r / step n⌋₊ = k := (Nat.floor_eq_iff (div_nonneg hgt.le (hstep_pos n).le)).mpr
          ⟨(le_div_iff₀ (hstep_pos n)).mpr hr1,
            (div_lt_iff₀ (hstep_pos n)).mpr (by push_cast at hlt'; linarith)⟩
        dsimp only [un]; rw [ite_eq_right (not_le_of_gt hgt), hfl]
  have hun_sol (n : ℕ) : IsForcedProjectedSolutionOn C G (gn n) T (un n) := by
    have hmem : ∀ r ∈ Icc 0 T, un n r ∈ C := fun r hr ↦ by
      let k := ⌊r / step n⌋₊
      have h1 : (k : ℝ) * step n ≤ r :=
        (le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg hr.1 (hstep_pos n).le))
      have h2 : r ≤ ((k + 1 : ℕ) : ℝ) * step n :=
        ((div_lt_iff₀ (hstep_pos n)).mp (Nat.lt_floor_add_one (r / step n))).le.trans_eq
          (by push_cast; rfl)
      rw [hun_cell n k h1 h2]
      exact projectedEvolution_mem hne hclosed hconv _ _ (nodeState n k).2 (by linarith)
    have hprefix_lip (m : ℕ) :
        ∃ K : NNReal, LipschitzOnWith K (un n) (Icc 0 ((m : ℝ) * step n)) := by
      induction m with
      | zero =>
        exact ⟨0, LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ by
          simp [le_antisymm (by simpa using ha.2) ha.1, le_antisymm (by simpa using hb.2) hb.1]⟩
      | succ m ih =>
        obtain ⟨K₁, hK₁⟩ := ih
        have hspec := const_forced_projected_spec hne hclosed hconv hmono hcont
          (g ((m : ℝ) * step n)) (nodeState n m).2 (hstep_pos n).le
        have hK₂ : ‖G (nodeState n m).1 - g ((m : ℝ) * step n)‖₊ ≤
            K₁ + ‖G (nodeState n m).1 - g ((m : ℝ) * step n)‖₊ :=
          le_add_of_nonneg_left (by positivity)
        refine ⟨K₁ + ‖G (nodeState n m).1 - g ((m : ℝ) * step n)‖₊,
          lipschitzOnWith_glue_Icc (mul_nonneg (Nat.cast_nonneg m) (hstep_pos n).le)
          (by push_cast; linarith [hstep_pos n])
          (hK₁.weaken (le_add_of_nonneg_right (by positivity))) ?_⟩
        apply LipschitzOnWith.of_dist_le_mul
        intro a ha b hb
        rw [hun_cell n m ha.1 ha.2, hun_cell n m hb.1 hb.2]
        have hL2 : LipschitzOnWith (K₁ + ‖G (nodeState n m).1 - g ((m : ℝ) * step n)‖₊)
            (fun t ↦ flowC (g ((m : ℝ) * step n)) t (nodeState n m).1) (Ici 0) :=
          hspec.2.2.weaken hK₂
        have hd := hL2.dist_le_mul (a - (m : ℝ) * step n) (sub_nonneg.mpr ha.1)
          (b - (m : ℝ) * step n) (sub_nonneg.mpr hb.1)
        simpa only [Real.dist_eq, sub_sub_sub_cancel_right] using hd
    have hAC : AbsolutelyContinuousOnInterval (un n) 0 T := by
      obtain ⟨K, hK⟩ := hprefix_lip (n + 1)
      have hEq : ((n + 1 : ℕ) : ℝ) * step n = T := by dsimp only [step]; push_cast; field_simp
      rw [hEq] at hK
      exact (by simpa only [uIcc_of_le hT] using hK : LipschitzOnWith K (un n) (uIcc 0 T))
        |>.absolutelyContinuousOnInterval
    have hcell_der (k : ℕ) :
        ∀ᵐ r ∂volume.restrict (Icc ((k : ℝ) * step n) (((k + 1 : ℕ) : ℝ) * step n)),
          HasDerivAt (un n) (metricProjection (posTangentConeAt C (un n r))
            (gn n r - G (un n r))) r := by
      have hspec := const_forced_projected_spec hne hclosed hconv hmono hcont
        (g ((k : ℝ) * step n)) (nodeState n k).2 (hstep_pos n).le
      have hshift :
          ∀ᵐ r ∂volume.restrict (Icc ((k : ℝ) * step n) (((k + 1 : ℕ) : ℝ) * step n)),
          HasDerivAt (flowC (g ((k : ℝ) * step n)) · (nodeState n k).1)
            (metricProjection (posTangentConeAt C
              (flowC (g ((k : ℝ) * step n)) (r - (k : ℝ) * step n) (nodeState n k).1))
              (g ((k : ℝ) * step n) - G (flowC (g ((k : ℝ) * step n))
                (r - (k : ℝ) * step n) (nodeState n k).1)))
            (r - (k : ℝ) * step n) := by
        have hmap := measurePreserving_add_right volume (-((k : ℝ) * step n))
        have hpre : (· + (-((k : ℝ) * step n))) ⁻¹' Icc 0 (step n) =
            Icc ((k : ℝ) * step n) (((k + 1 : ℕ) : ℝ) * step n) := by
          ext r; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
            exact ⟨by push_cast at *; linarith [h.1], by push_cast at *; linarith [h.2]⟩
        have hqmp := (hmap.restrict_preimage (s := Icc (0 : ℝ) (step n))
          measurableSet_Icc).quasiMeasurePreserving
        have hres := hqmp.ae (hspec.2.1.2.2)
        rw [hpre] at hres
        filter_upwards [hres] with r hr
        simpa only [sub_eq_add_neg, flowC] using hr
      have hne1 : ∀ᵐ r : ℝ, r ≠ (k : ℝ) * step n := by simp [ae_iff, measure_singleton]
      have hne2 : ∀ᵐ r : ℝ, r ≠ ((k + 1 : ℕ) : ℝ) * step n := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hshift, ae_restrict_mem measurableSet_Icc,
        ae_restrict_of_ae hne1, ae_restrict_of_ae hne2] with r hr hrm hr1 hr2
      have hroo : r ∈ Ioo ((k : ℝ) * step n) (((k + 1 : ℕ) : ℝ) * step n) :=
        ⟨hrm.1.lt_of_ne' hr1, hrm.2.lt_of_ne hr2⟩
      have hfl : ⌊r / step n⌋₊ = k := (Nat.floor_eq_iff (div_nonneg
        ((mul_nonneg (Nat.cast_nonneg k) (hstep_pos n).le).trans hrm.1) (hstep_pos n).le)).mpr
        ⟨(le_div_iff₀ (hstep_pos n)).mpr hrm.1,
          (div_lt_iff₀ (hstep_pos n)).mpr (by push_cast at hroo; linarith [hroo.2])⟩
      have hgn_eq : gn n r = g ((k : ℝ) * step n) := by dsimp only [gn]; rw [hfl]
      have hu_eq : un n r =
          flowC (g ((k : ℝ) * step n)) (r - (k : ℝ) * step n) (nodeState n k).1 :=
        hun_cell n k hrm.1 hrm.2
      have hd_comp : HasDerivAt (fun s ↦ flowC (g ((k : ℝ) * step n))
          (s - (k : ℝ) * step n) (nodeState n k).1)
          (metricProjection (posTangentConeAt C (un n r)) (gn n r - G (un n r))) r := by
        have hcomp := hr.scomp r ((hasDerivAt_id r).sub_const ((k : ℝ) * step n))
        rw [one_smul] at hcomp
        change HasDerivAt (fun s ↦ flowC (g ((k : ℝ) * step n))
          (s - (k : ℝ) * step n) (nodeState n k).1) _ r at hcomp
        rwa [hu_eq, hgn_eq]
      exact hd_comp.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds hroo.1 hroo.2] with s hs
        exact hun_cell n k hs.1.le hs.2.le)
    have hcov : (⋃ k ∈ Finset.range (n + 1),
        Icc ((k : ℝ) * step n) (((k + 1 : ℕ) : ℝ) * step n)) = Icc 0 T := by
      ext r; constructor
      · intro hr
        obtain ⟨k, hk, hkr⟩ := mem_iUnion₂.mp hr
        have hkle : k + 1 ≤ n + 1 := Finset.mem_range.mp hk
        refine ⟨(mul_nonneg (Nat.cast_nonneg k) (hstep_pos n).le).trans hkr.1, hkr.2.trans ?_⟩
        calc ((k + 1 : ℕ) : ℝ) * step n
            ≤ ((n + 1 : ℕ) : ℝ) * step n :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hkle) (hstep_pos n).le
          _ = T := by dsimp only [step]; push_cast; field_simp
      · intro hr
        by_cases hreq : r = T
        · rw [hreq]
          refine mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_self n), ?_, ?_⟩
          · calc (n : ℝ) * step n ≤ ((n + 1 : ℕ) : ℝ) * step n :=
                  mul_le_mul_of_nonneg_right (by push_cast; linarith) (hstep_pos n).le
              _ = T := by dsimp only [step]; push_cast; field_simp
          · dsimp only [step]; push_cast; field_simp; exact le_rfl
        · have hlt : r < T := hr.2.lt_of_ne hreq
          let k := ⌊r / step n⌋₊
          have hk_lt : k < n + 1 := by
            refine (Nat.floor_lt (div_nonneg hr.1 (hstep_pos n).le)).mpr ?_
            rw [div_lt_iff₀ (hstep_pos n)]
            have : ((n + 1 : ℕ) : ℝ) * step n = T := by dsimp only [step]; push_cast; field_simp
            linarith
          exact mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr hk_lt,
            (le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg hr.1 (hstep_pos n).le)),
            ((div_lt_iff₀ (hstep_pos n)).mp (Nat.lt_floor_add_one (r / step n))).le.trans_eq
              (by push_cast; rfl)⟩
    have hder : ∀ᵐ r ∂volume.restrict (Icc 0 T),
        HasDerivAt (un n) (metricProjection (posTangentConeAt C (un n r))
          (gn n r - G (un n r))) r := by
      rw [← hcov, ae_restrict_iff' (Finset.measurableSet_biUnion _ fun _ _ ↦ measurableSet_Icc)]
      have hall := ae_all_iff.mpr fun k : ℕ ↦
        (ae_restrict_iff' measurableSet_Icc).mp (hcell_der k)
      filter_upwards [hall] with r hr hmem
      obtain ⟨k, _, hkr⟩ := mem_iUnion₂.mp hmem
      exact hr k hkr
    exact ⟨hmem, hAC, hder⟩
  have hgn_aestrong (n : ℕ) : AEStronglyMeasurable (gn n) (volume.restrict (Icc 0 T)) := by
    let s : ℝ → H := fun r ↦ ∑ k ∈ Finset.range (n + 2),
      (Ico ((k : ℝ) * step n) (((k + 1 : ℕ) : ℝ) * step n)).indicator
        (fun _ ↦ g ((k : ℝ) * step n)) r
    have hsm : StronglyMeasurable s :=
      Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
        stronglyMeasurable_const.indicator measurableSet_Ico
    have hEqT : ((n + 1 : ℕ) : ℝ) * step n = T := by dsimp only [step]; push_cast; field_simp
    refine hsm.aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem measurableSet_Icc fun r hr ↦ ?_)
    set k₀ := ⌊r / step n⌋₊
    have hk₀_lt : k₀ < n + 2 := by
      refine (Nat.floor_lt (div_nonneg hr.1 (hstep_pos n).le)).mpr ?_
      rw [div_lt_iff₀ (hstep_pos n)]
      have h1 : ((n + 2 : ℕ) : ℝ) * step n = ((n + 1 : ℕ) : ℝ) * step n + step n := by
        push_cast; ring
      linarith [hr.2, hEqT, hstep_pos n]
    have hmem_k₀ : r ∈ Ico ((k₀ : ℝ) * step n) (((k₀ + 1 : ℕ) : ℝ) * step n) :=
      ⟨(le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg hr.1 (hstep_pos n).le)),
        (div_lt_iff₀ (hstep_pos n)).mp (by
          simpa only [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (r / step n))⟩
    dsimp only [s, gn]
    rw [Finset.sum_eq_single k₀]
    · exact Set.indicator_of_mem hmem_k₀ _
    · intro k _ hk
      refine Set.indicator_of_notMem (fun hmk ↦ hk ?_) _
      have hfl : ⌊r / step n⌋₊ = k := (Nat.floor_eq_iff (div_nonneg hr.1 (hstep_pos n).le)).mpr
        ⟨(le_div_iff₀ (hstep_pos n)).mpr hmk.1,
          (div_lt_iff₀ (hstep_pos n)).mpr (by push_cast at hmk; linarith [hmk.2])⟩
      exact hfl.symm
    · intro h; exact (h (Finset.mem_range.mpr hk₀_lt)).elim
  have hgn_int (n : ℕ) : IntervalIntegrable (gn n) volume 0 T := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT]
    refine IntegrableOn.of_bound measure_Icc_lt_top (hgn_aestrong n)
      (‖g 0‖ + (Lg : ℝ) * T + (Lg : ℝ) * step n) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    have h1 := hgn_dist n r hr.1
    have h2 : ‖g r - g 0‖ ≤ (Lg : ℝ) * T := by
      have hl := hg.dist_le_mul r 0
      rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg hr.1] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hr.2 Lg.coe_nonneg)
    have ht1 := norm_add_le (gn n r - g r) (g r)
    have ht2 := norm_add_le (g r - g 0) (g 0)
    rw [sub_add_cancel] at ht1 ht2
    linarith
  -- Uniform Cauchy property of `un`.
  have hcauchy_pt (n m : ℕ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      dist (un n t) (un m t) ≤ (Lg : ℝ) * T * (step n + step m) := by
    rw [dist_eq_norm]
    have hh := forced_projected_l1_stability hconv hmono hT (hgn_int n) (hgn_int m)
      (hun_sol n) (hun_sol m) t ht
    rw [hun_0 n, hun_0 m, sub_self, norm_zero, zero_add] at hh
    have hbound : ∫ r in (0 : ℝ)..t, ‖gn n r - gn m r‖ ≤
        ∫ _ in (0 : ℝ)..t, (Lg : ℝ) * (step n + step m) := by
      refine intervalIntegral.integral_mono_on ht.1
        (((hgn_int n).sub (hgn_int m)).norm.mono_set (by
          rw [uIcc_of_le ht.1, uIcc_of_le hT]; exact Icc_subset_Icc_right ht.2))
        intervalIntegrable_const fun r hr ↦ ?_
      have ht1 := norm_sub_le (gn n r - g r) (gn m r - g r)
      have heq : (gn n r - g r) - (gn m r - g r) = gn n r - gn m r := by abel
      rw [heq] at ht1
      have h1 := hgn_dist n r hr.1
      have h2 := hgn_dist m r hr.1
      linarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hbound
    have hmul : t * ((Lg : ℝ) * (step n + step m)) ≤ (Lg : ℝ) * T * (step n + step m) := by
      have hfac : 0 ≤ (Lg : ℝ) * (step n + step m) := by positivity
      have := mul_le_mul_of_nonneg_right ht.2 hfac
      linarith
    exact hh.trans (hbound.trans hmul)
  have hpt_cauchy (t : ℝ) (ht : t ∈ Icc 0 T) : CauchySeq (fun n ↦ un n t) := by
    rw [Metric.cauchySeq_iff]; intro δ hδ
    have hlim : Tendsto (fun n ↦ (Lg : ℝ) * T * (2 * step n)) atTop (𝓝 0) := by
      simpa only [mul_zero] using (hstep_zero.const_mul 2).const_mul ((Lg : ℝ) * T)
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hδ)).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hs1 : step m ≤ step N := by dsimp only [step]; gcongr
    have hs2 : step n ≤ step N := by dsimp only [step]; gcongr
    have hsum : step m + step n ≤ 2 * step N := by linarith
    have hle := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ (Lg : ℝ) * T)
    exact (hcauchy_pt m n t ht).trans_lt (hle.trans_lt (hN N le_rfl))
  let u : ℝ → H := fun t ↦ if ht : t ∈ Icc 0 T then
    (cauchySeq_tendsto_of_complete (hpt_cauchy t ht)).choose else p
  have hu_lim (t : ℝ) (ht : t ∈ Icc 0 T) : Tendsto (fun n ↦ un n t) atTop (𝓝 (u t)) := by
    dsimp only [u]; rw [dite_eq_left ht]
    exact (cauchySeq_tendsto_of_complete (hpt_cauchy t ht)).choose_spec
  have hu_unif : TendstoUniformlyOn un u atTop (Icc 0 T) := by
    rw [Metric.tendstoUniformlyOn_iff]; intro δ hδ
    have hlim : Tendsto (fun n ↦ (Lg : ℝ) * T * step n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hstep_zero.const_mul ((Lg : ℝ) * T)
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn t ht
    have hle : dist (un n t) (u t) ≤ (Lg : ℝ) * T * step n := by
      have hl : Tendsto (fun m ↦ dist (un n t) (un m t)) atTop (𝓝 (dist (un n t) (u t))) :=
        tendsto_const_nhds.dist (hu_lim t ht)
      have hr : Tendsto (fun m ↦ (Lg : ℝ) * T * (step n + step m))
          atTop (𝓝 ((Lg : ℝ) * T * step n)) := by
        simpa only [add_zero] using (hstep_zero.const_add (step n)).const_mul ((Lg : ℝ) * T)
      exact le_of_tendsto_of_tendsto hl hr (.of_forall fun m ↦ hcauchy_pt n m t ht)
    rw [dist_comm]; exact hle.trans_lt hn
  have hu_0 : u 0 = p := tendsto_nhds_unique (hu_lim 0 (left_mem_Icc.mpr hT))
    (tendsto_const_nhds.congr fun n ↦ (hun_0 n).symm)
  have hu_mem : ∀ t ∈ Icc 0 T, u t ∈ C := fun t ht ↦
    hclosed.mem_of_tendsto (hu_lim t ht) (.of_forall fun n ↦ (hun_sol n).1 t ht)
  -- Uniform Lipschitz bound on `un n` via knot shift contraction (zero boundedness on `G`!).
  have hun_small_lip (n : ℕ) :
      LipschitzOnWith ⟨‖G p - g 0‖ + (Lg : ℝ) * T, by positivity⟩ (un n) (Icc 0 T) := by
    have hL_eq : (⟨‖G p - g 0‖ + (Lg : ℝ) * T, by positivity⟩ : NNReal) =
        (‖G p - g 0‖ + (Lg : ℝ) * T).toNNReal := by
      ext; exact (Real.coe_toNNReal _ (by positivity)).symm
    rw [hL_eq]
    apply lipschitzOnWith_Icc_of_small_step hT (hstep_pos n) (by positivity)
    -- General knot bound for any `δ' ∈ [0, step n]` and `k ≤ n`.
    have hknot (δ' : ℝ) (hδ' : 0 ≤ δ') (hδ'_le : δ' ≤ step n) (k : ℕ) (hk : k ≤ n) :
        dist (un n ((k : ℝ) * step n + δ')) (un n ((k : ℝ) * step n)) ≤
          (‖G p - g 0‖ + (k : ℝ) * (Lg : ℝ) * step n) * δ' := by
      induction k with
      | zero =>
        simp only [Nat.cast_zero, zero_mul, zero_add]
        have heq0 : un n 0 = p := hun_0 n
        have heqδ : un n δ' = flowC (g 0) δ' p := by
          rw [hun_cell n 0 (by simpa using hδ') (by push_cast; linarith)]
          simp [nodeState]
        have hspec := const_forced_projected_spec hne hclosed hconv hmono hcont (g 0) hp
          (hstep_pos n).le
        have hl := hspec.2.2.dist_le_mul δ' hδ' 0 le_rfl
        have h0 : projectedEvolution hne hclosed hconv (mono_sub_const hmono (g 0))
            (hcont.sub continuous_const) 0 p = p := hspec.1
        rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg hδ'] at hl
        rw [heqδ, heq0]
        simpa only [flowC, coe_nnnorm, add_zero] using hl
      | succ k ih =>
        have hk_le : k ≤ n := Nat.le_of_succ_le hk
        set tk := (k : ℝ) * step n
        set tk1 := ((k + 1 : ℕ) : ℝ) * step n
        have htk_eq : tk1 = tk + step n := by dsimp only [tk, tk1]; push_cast; ring
        have hsub1 : dist (un n tk1) (un n (tk1 - δ')) ≤
            dist (un n (tk + δ')) (un n tk) := by
          have hc1 : un n tk1 = flowC (g tk) (step n) (nodeState n k).1 := by
            rw [hun_cell n k (by linarith [hstep_pos n]) le_rfl]; congr 1; linarith [htk_eq]
          have hc2 : un n (tk1 - δ') = flowC (g tk) (step n - δ') (nodeState n k).1 := by
            rw [hun_cell n k (by linarith) (by linarith)]; congr 1; linarith [htk_eq]
          have hc3 : un n (tk + δ') = flowC (g tk) δ' (nodeState n k).1 := by
            rw [hun_cell n k (by linarith) (by linarith)]; congr 1; ring
          have hc4 : un n tk = flowC (g tk) 0 (nodeState n k).1 := by
            rw [hun_cell n k le_rfl (by linarith [hstep_pos n])]; simp [tk]
          rw [hc1, hc2, hc3, hc4]
          have hs := const_forced_shift_le hne hclosed hconv hmono hcont (g tk) (nodeState n k).2
            le_rfl (sub_nonneg.mpr hδ'_le) hδ'
          rwa [zero_add, sub_add_cancel] at hs
        have hstab : dist (un n (tk1 + δ')) (un n tk1) ≤
            dist (un n tk1) (un n (tk1 - δ')) + δ' * ‖g tk1 - g tk‖ := by
          let v₁ := fun r ↦ flowC (g tk1) r (nodeState n (k + 1)).1
          let v₂ := fun r ↦ flowC (g tk) (step n - δ' + r) (nodeState n k).1
          have hv₁ := (const_forced_projected_spec hne hclosed hconv hmono hcont
            (g tk1) (nodeState n (k + 1)).2 hδ').2.1
          have hv₂ : IsForcedProjectedSolutionOn C G (fun _ ↦ g tk) δ' v₂ := by
            have hspec_base := const_forced_projected_spec hne hclosed hconv hmono hcont
              (g tk) (nodeState n k).2 (hstep_pos n).le
            have hbase := hspec_base.2.1
            refine ⟨fun r hr ↦ hbase.1 (step n - δ' + r)
                ⟨by linarith [hr.1], by linarith [hr.2]⟩,
              ?_, ?_⟩
            · have hLip_v₂ :
                  LipschitzOnWith ‖G (nodeState n k).1 - g tk‖₊ v₂ (uIcc 0 δ') := by
                rw [uIcc_of_le hδ']
                apply LipschitzOnWith.of_dist_le_mul
                intro r₁ hr₁ r₂ hr₂
                have hd := hspec_base.2.2.dist_le_mul (step n - δ' + r₁)
                  (show 0 ≤ step n - δ' + r₁ by linarith [hr₁.1])
                  (step n - δ' + r₂) (show 0 ≤ step n - δ' + r₂ by linarith [hr₂.1])
                simpa only [Real.dist_eq, add_sub_add_left_eq_sub] using hd
              exact hLip_v₂.absolutelyContinuousOnInterval
            · have hmap := measurePreserving_add_right volume (step n - δ')
              have hpre : (· + (step n - δ')) ⁻¹' Icc (step n - δ') (step n) = Icc 0 δ' := by
                ext r; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
                  exact ⟨by linarith [h.1], by linarith [h.2]⟩
              have hsub := ae_mono (Measure.restrict_mono
                (Icc_subset_Icc_left (sub_nonneg.mpr hδ'_le)) le_rfl) hbase.2.2
              have hres := (hmap.restrict_preimage measurableSet_Icc).quasiMeasurePreserving.ae hsub
              rw [hpre] at hres
              filter_upwards [hres] with r hr
              have hcomp := hr.scomp r ((hasDerivAt_id r).add_const (step n - δ'))
              simp only [Function.comp_def, one_smul, id_eq] at hcomp
              simpa only [v₂, flowC, add_comm (step n - δ')] using hcomp
          have hs := forced_projected_l1_stability hconv hmono hδ'
            intervalIntegrable_const intervalIntegrable_const hv₁ hv₂ δ' (right_mem_Icc.mpr hδ')
          rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hs
          have e1 : v₁ δ' = un n (tk1 + δ') := by
            rw [hun_cell n (k + 1) (by linarith) (by push_cast; linarith [htk_eq])]; simp [v₁, tk1]
          have e2 : v₂ δ' = un n tk1 := by
            rw [hun_cell n k (by linarith [hstep_pos n]) le_rfl]
            dsimp only [v₂]; congr 1; linarith [htk_eq]
          have e3 : v₁ 0 = un n tk1 := by
            rw [hun_cell n (k + 1) le_rfl (by push_cast; linarith [htk_eq])]; simp [v₁, tk1]
          have e4 : v₂ 0 = un n (tk1 - δ') := by
            rw [hun_cell n k (by linarith) (by linarith)]
            dsimp only [v₂]; congr 1; linarith [htk_eq]
          change ‖v₁ δ' - v₂ δ'‖ ≤ ‖v₁ 0 - v₂ 0‖ + δ' * ‖g tk1 - g tk‖ at hs
          rw [e1, e2, e3, e4] at hs
          simpa only [dist_eq_norm] using hs
        have hg_step : ‖g tk1 - g tk‖ ≤ (Lg : ℝ) * step n := by
          have := hg.dist_le_mul tk1 tk
          rw [dist_eq_norm, Real.dist_eq, htk_eq, add_sub_cancel_left,
            abs_of_pos (hstep_pos n)] at this
          simpa only [htk_eq] using this
        have hih := ih hk_le
        push_cast at hih ⊢
        have hmul := mul_le_mul_of_nonneg_left hg_step hδ'
        linarith
    have hknot_T (k : ℕ) (hk : k ≤ n) (δ' : ℝ) (hδ' : 0 ≤ δ') (hδ'_le : δ' ≤ step n) :
        dist (un n ((k : ℝ) * step n + δ')) (un n ((k : ℝ) * step n)) ≤
          (‖G p - g 0‖ + (Lg : ℝ) * T) * δ' := by
      have hkT : (k : ℝ) * step n ≤ T := by
        calc (k : ℝ) * step n ≤ ((n + 1 : ℕ) : ℝ) * step n :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.le_succ_of_le hk)) (hstep_pos n).le
          _ = T := by dsimp only [step]; push_cast; field_simp
      exact (hknot δ' hδ' hδ'_le k hk).trans
        (mul_le_mul_of_nonneg_right (by nlinarith [Lg.coe_nonneg]) hδ')
    intro a b ha hb hab hδ_le
    by_cases haT : a = T
    · have hbT : b = T := le_antisymm hb.2 (haT ▸ hab); simp [haT, hbT]
    have ha_lt : a < T := ha.2.lt_of_ne haT
    set k := ⌊a / step n⌋₊
    have hEqT : ((n + 1 : ℕ) : ℝ) * step n = T := by dsimp only [step]; push_cast; field_simp
    have hk_le : k ≤ n := Nat.lt_succ_iff.mp ((Nat.floor_lt (div_nonneg ha.1 (hstep_pos n).le)).mpr
      (by rw [div_lt_iff₀ (hstep_pos n)]; linarith))
    have h1 : (k : ℝ) * step n ≤ a :=
      (le_div_iff₀ (hstep_pos n)).mp (Nat.floor_le (div_nonneg ha.1 (hstep_pos n).le))
    have h2 : a < ((k + 1 : ℕ) : ℝ) * step n :=
      (div_lt_iff₀ (hstep_pos n)).mp (by
        push_cast; exact Nat.lt_floor_add_one (a / step n))
    have hcell_bound {s t : ℝ} (hs1 : (k : ℝ) * step n ≤ s) (hst : s ≤ t)
        (ht2 : t ≤ ((k + 1 : ℕ) : ℝ) * step n) :
        dist (un n s) (un n t) ≤ (‖G p - g 0‖ + (Lg : ℝ) * T) * (t - s) := by
      have hdt_le : t - s ≤ step n := by push_cast at ht2; linarith
      have hs := const_forced_shift_le hne hclosed hconv hmono hcont
        (g ((k : ℝ) * step n)) (nodeState n k).2 le_rfl (sub_nonneg.mpr hs1) (sub_nonneg.mpr hst)
      rw [zero_add] at hs
      have e1 : un n s =
          flowC (g ((k : ℝ) * step n)) (s - (k : ℝ) * step n) (nodeState n k).1 :=
        hun_cell n k hs1 (hst.trans ht2)
      have e2 : un n t =
          flowC (g ((k : ℝ) * step n)) (s - (k : ℝ) * step n + (t - s)) (nodeState n k).1 := by
        rw [hun_cell n k (hs1.trans hst) ht2]; congr 1; ring
      have e3 : un n ((k : ℝ) * step n + (t - s)) =
          flowC (g ((k : ℝ) * step n)) (t - s) (nodeState n k).1 := by
        rw [hun_cell n k (by linarith) (by push_cast; linarith)]; congr 1; ring
      have e4 : un n ((k : ℝ) * step n) = flowC (g ((k : ℝ) * step n)) 0 (nodeState n k).1 := by
        rw [hun_cell n k le_rfl (by push_cast; linarith [hstep_pos n])]; simp
      have hkb := hknot_T k hk_le (t - s) (sub_nonneg.mpr hst) hdt_le
      rw [e3, e4] at hkb
      rw [dist_comm, e1, e2]
      exact hs.trans hkb
    by_cases hsame : b ≤ ((k + 1 : ℕ) : ℝ) * step n
    · exact hcell_bound h1 hab hsame
    · set tk1 := ((k + 1 : ℕ) : ℝ) * step n
      have htk1_lt_b : tk1 < b := lt_of_not_ge hsame
      have hk1_le : k + 1 ≤ n := by
        have hlt : ((k + 1 : ℕ) : ℝ) * step n < ((n + 1 : ℕ) : ℝ) * step n :=
          htk1_lt_b.trans_le (hb.2.trans_eq hEqT.symm)
        have hnat : k + 1 < n + 1 := by
          exact_mod_cast lt_of_mul_lt_mul_right hlt (hstep_pos n).le
        exact Nat.lt_succ_iff.mp hnat
      have hp1 := hcell_bound h1 h2.le le_rfl
      have hp2 := hknot_T (k + 1) hk1_le (b - tk1) (sub_nonneg.mpr htk1_lt_b.le) (by linarith)
      rw [add_sub_cancel, dist_comm] at hp2
      have htri := dist_triangle (un n a) (un n tk1) (un n b)
      linarith
  -- Pass `hun_small_lip` to the uniform limit `u`.
  have hu_lip : LipschitzOnWith ⟨‖G p - g 0‖ + (Lg : ℝ) * T, by positivity⟩ u (Icc 0 T) := by
    apply LipschitzOnWith.of_dist_le_mul; intro a ha b hb
    exact le_of_tendsto ((hu_lim a ha).dist (hu_lim b hb))
      (.of_forall fun n ↦ (hun_small_lip n).dist_le_mul a ha b hb)
  have hAC : AbsolutelyContinuousOnInterval u 0 T := by
    have hu_uIcc :
        LipschitzOnWith ⟨‖G p - g 0‖ + (Lg : ℝ) * T, by positivity⟩ u (uIcc 0 T) := by
      simpa only [uIcc_of_le hT] using hu_lip
    exact hu_uIcc.absolutelyContinuousOnInterval
  -- Minty integral inequality passes from `un n` to `u`.
  have hu_ineq : ∀ a b, 0 ≤ a → a ≤ b → b ≤ T → ∀ z ∈ C,
      (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 ≤ ∫ r in a..b, ⟪g r - G z, u r - z⟫_ℝ := by
    intro a b ha hab hb z hz
    have hcell_ineq (n k : ℕ) {p₁ p₂ : ℝ}
        (h1 : (k : ℝ) * step n ≤ p₁) (h12 : p₁ ≤ p₂)
        (h2 : p₂ ≤ ((k + 1 : ℕ) : ℝ) * step n) :
        (‖un n p₂ - z‖ ^ 2 - ‖un n p₁ - z‖ ^ 2) / 2 ≤
          ∫ r in p₁..p₂, ⟪gn n r - G z, un n r - z⟫_ℝ := by
      have hh := const_forced_integral_ineq hne hclosed hconv hmono hcont
        (g ((k : ℝ) * step n)) (nodeState n k).2
        (sub_nonneg.mpr h1) (sub_le_sub_right h12 _) hz
      dsimp only at hh
      change (‖flowC (g ((k : ℝ) * step n)) (p₂ - (k : ℝ) * step n) (nodeState n k).1 - z‖ ^ 2 -
        ‖flowC (g ((k : ℝ) * step n)) (p₁ - (k : ℝ) * step n) (nodeState n k).1 - z‖ ^ 2) / 2 ≤
          ∫ r in (p₁ - (k : ℝ) * step n)..(p₂ - (k : ℝ) * step n),
            ⟪g ((k : ℝ) * step n) - G z,
              flowC (g ((k : ℝ) * step n)) r (nodeState n k).1 - z⟫_ℝ at hh
      rw [← hun_cell n k h1 (h12.trans h2), ← hun_cell n k (h1.trans h12) h2] at hh
      refine hh.trans_eq ?_
      have hshift : ∫ r in (p₁ - (k : ℝ) * step n)..(p₂ - (k : ℝ) * step n),
          ⟪g ((k : ℝ) * step n) - G z,
            flowC (g ((k : ℝ) * step n)) r (nodeState n k).1 - z⟫_ℝ =
          ∫ r in p₁..p₂,
            ⟪g ((k : ℝ) * step n) - G z,
              flowC (g ((k : ℝ) * step n)) (r - (k : ℝ) * step n) (nodeState n k).1 - z⟫_ℝ := by
        simpa only [sub_eq_add_neg] using
          (intervalIntegral.integral_comp_sub_right
            (fun r ↦ ⟪g ((k : ℝ) * step n) - G z,
              flowC (g ((k : ℝ) * step n)) r (nodeState n k).1 - z⟫_ℝ)
            ((k : ℝ) * step n) (a := p₁) (b := p₂)).symm
      rw [hshift]
      refine intervalIntegral.integral_congr_ae ?_
      have hne2 : ∀ᵐ r : ℝ, r ≠ ((k + 1 : ℕ) : ℝ) * step n := by
        simp [ae_iff, measure_singleton]
      filter_upwards [hne2] with r hr hmem
      rw [uIoc_of_le h12] at hmem
      have hfl : ⌊r / step n⌋₊ = k := (Nat.floor_eq_iff (div_nonneg
        ((mul_nonneg (Nat.cast_nonneg k) (hstep_pos n).le).trans (h1.trans hmem.1.le))
        (hstep_pos n).le)).mpr
        ⟨(le_div_iff₀ (hstep_pos n)).mpr (h1.trans hmem.1.le),
          (div_lt_iff₀ (hstep_pos n)).mpr (by
            have := (hmem.2.trans h2).lt_of_ne hr; push_cast at this; linarith)⟩
      have hgn_eq : gn n r = g ((k : ℝ) * step n) := by dsimp only [gn]; rw [hfl]
      have hu_eq : un n r =
          flowC (g ((k : ℝ) * step n)) (r - (k : ℝ) * step n) (nodeState n k).1 :=
        hun_cell n k (h1.trans hmem.1.le) (hmem.2.trans h2)
      rw [hgn_eq, hu_eq]
    have hgn_int_sub (n : ℕ) (p₁ p₂ : ℝ)
        (hp₁ : 0 ≤ p₁) (hp₁₂ : p₁ ≤ p₂) (hp₂ : p₂ ≤ T) :
        IntervalIntegrable (fun r ↦ ⟪gn n r - G z, un n r - z⟫_ℝ) volume p₁ p₂ := by
      have hm1 : AEStronglyMeasurable (fun r ↦ gn n r - G z) (volume.restrict (Icc p₁ p₂)) :=
        ((hgn_aestrong n).mono_measure
          (Measure.restrict_mono (Icc_subset_Icc hp₁ hp₂) le_rfl)).sub aestronglyMeasurable_const
      have hc2 : ContinuousOn (fun r ↦ un n r - z) (Icc p₁ p₂) :=
        ((hun_small_lip n).continuousOn.mono (Icc_subset_Icc hp₁ hp₂)).sub continuousOn_const
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hp₁₂]
      obtain ⟨M₂, hM₂⟩ := (isCompact_Icc.image_of_continuousOn hc2).isBounded.exists_norm_le
      have hinner_m : AEStronglyMeasurable (fun r ↦ ⟪gn n r - G z, un n r - z⟫_ℝ)
          (volume.restrict (Icc p₁ p₂)) :=
        continuous_inner.comp_aestronglyMeasurable
          (hm1.prodMk (hc2.aestronglyMeasurable measurableSet_Icc))
      refine IntegrableOn.of_bound measure_Icc_lt_top hinner_m
        ((‖g 0‖ + (Lg : ℝ) * T + (Lg : ℝ) * step n + ‖G z‖) * M₂) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
      have h1 := hgn_dist n r (hp₁.trans hr.1)
      have h2 : ‖g r - g 0‖ ≤ (Lg : ℝ) * T := by
        have := hg.dist_le_mul r 0
        rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg (hp₁.trans hr.1)] at this
        exact this.trans (mul_le_mul_of_nonneg_left (hr.2.trans hp₂) Lg.coe_nonneg)
      have ht1 := norm_add_le (gn n r - g r) (g r)
      have ht2 := norm_add_le (g r - g 0) (g 0)
      rw [sub_add_cancel] at ht1 ht2
      have ht3 := norm_sub_le (gn n r) (G z)
      have hm := hM₂ _ ⟨r, hr, rfl⟩
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (by linarith) hm (norm_nonneg _) (by positivity))
    -- Sum `hcell_ineq` over the cells intersecting `[a, b]`.
    have hsum_ineq (n : ℕ) :
        (‖un n b - z‖ ^ 2 - ‖un n a - z‖ ^ 2) / 2 ≤
          ∫ r in a..b, ⟪gn n r - G z, un n r - z⟫_ℝ := by
      have hrec (m : ℕ) (hm : m ≤ n + 1) : ∀ p₁ p₂,
          0 ≤ p₁ → p₁ ≤ p₂ → p₂ ≤ (m : ℝ) * step n →
          (‖un n p₂ - z‖ ^ 2 - ‖un n p₁ - z‖ ^ 2) / 2 ≤
            ∫ r in p₁..p₂, ⟪gn n r - G z, un n r - z⟫_ℝ := by
        induction m with
        | zero =>
          intro p₁ p₂ hp₁ hp₁₂ hp₂
          simp only [Nat.cast_zero, zero_mul] at hp₂
          have : p₁ = p₂ := le_antisymm hp₁₂ (by linarith)
          subst this; simp
        | succ m ih =>
          intro p₁ p₂ hp₁ hp₁₂ hp₂
          set tm := (m : ℝ) * step n
          have hmT : tm ≤ T := by
            calc (m : ℝ) * step n ≤ ((n + 1 : ℕ) : ℝ) * step n :=
                  mul_le_mul_of_nonneg_right
                    (by exact_mod_cast (Nat.le_of_succ_le hm)) (hstep_pos n).le
              _ = T := by dsimp only [step]; push_cast; field_simp
          have hp₂T : p₂ ≤ T := hp₂.trans (by
            calc ((m + 1 : ℕ) : ℝ) * step n ≤ ((n + 1 : ℕ) : ℝ) * step n :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hm) (hstep_pos n).le
              _ = T := by dsimp only [step]; push_cast; field_simp)
          by_cases h1 : p₂ ≤ tm
          · exact ih (Nat.le_of_succ_le hm) p₁ p₂ hp₁ hp₁₂ h1
          by_cases h2 : tm ≤ p₁
          · exact hcell_ineq n m h2 hp₁₂ hp₂
          have hi1 := hgn_int_sub n p₁ tm hp₁ (le_of_not_ge h2) hmT
          have hi2 := hgn_int_sub n tm p₂ (mul_nonneg (Nat.cast_nonneg m) (hstep_pos n).le)
            (le_of_not_ge h1) hp₂T
          have hL := ih (Nat.le_of_succ_le hm) p₁ tm hp₁ (le_of_not_ge h2) le_rfl
          have hR := hcell_ineq n m le_rfl (le_of_not_ge h1) hp₂
          rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
          linarith
      exact hrec (n + 1) le_rfl a b ha hab
        (hb.trans_eq (by dsimp only [step]; push_cast; field_simp))
    -- Pass to the limit as `n → ∞` using uniform convergence of `un n → u` and `gn n → g`.
    have hlhs : Tendsto (fun n ↦ (‖un n b - z‖ ^ 2 - ‖un n a - z‖ ^ 2) / 2)
        atTop (𝓝 ((‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2)) :=
      ((((hu_lim b ⟨ha.trans hab, hb⟩).sub_const z).norm.pow 2).sub
        (((hu_lim a ⟨ha, hab.trans hb⟩).sub_const z).norm.pow 2)).div_const 2
    have hrhs : Tendsto (fun n ↦ ∫ r in a..b, ⟪gn n r - G z, un n r - z⟫_ℝ)
        atTop (𝓝 (∫ r in a..b, ⟪g r - G z, u r - z⟫_ℝ)) := by
      have hfc_u : ContinuousOn (fun r ↦ ⟪g r - G z, u r - z⟫_ℝ) (Icc 0 T) :=
        ((hg.continuous.continuousOn.sub continuousOn_const).inner
          (hu_lip.continuousOn.sub continuousOn_const))
      have hint_u : IntervalIntegrable (fun r ↦ ⟪g r - G z, u r - z⟫_ℝ) volume a b :=
        (hfc_u.mono (Icc_subset_Icc ha hb)).intervalIntegrable_of_Icc hab
      obtain ⟨Mu, hMu⟩ := (isCompact_Icc.image_of_continuousOn
        (hu_lip.continuousOn.sub continuousOn_const)).isBounded.exists_norm_le
      set Mg : ℝ := ‖g 0‖ + (Lg : ℝ) * T + ‖G z‖
      have hMg_nn : 0 ≤ Mg := by positivity
      have hMu_nn : 0 ≤ Mu := (norm_nonneg (u 0 - z)).trans (hMu _ ⟨0, left_mem_Icc.mpr hT, rfl⟩)
      rw [Metric.tendsto_nhds]; intro ε hε
      have hlim_err : Tendsto (fun n ↦
          ((Lg : ℝ) * step n * Mu + Mg * ((Lg : ℝ) * T * step n) +
            (Lg : ℝ) * step n * ((Lg : ℝ) * T * step n)) * (b - a)) atTop (𝓝 0) := by
        simpa using ((((hstep_zero.const_mul (Lg : ℝ)).mul_const Mu).add
          ((hstep_zero.const_mul ((Lg : ℝ) * T)).const_mul Mg)).add
          ((hstep_zero.const_mul (Lg : ℝ)).mul (hstep_zero.const_mul ((Lg : ℝ) * T)))).mul_const
            (b - a)
      filter_upwards [hlim_err.eventually (gt_mem_nhds hε)] with n hn
      rw [Real.dist_eq, ← intervalIntegral.integral_sub (hgn_int_sub n a b ha hab hb) hint_u,
        ← Real.norm_eq_abs]
      refine (intervalIntegral.norm_integral_le_integral_norm hab).trans_lt ?_
      have hpt : ∀ r ∈ Icc a b,
          ‖⟪gn n r - G z, un n r - z⟫_ℝ - ⟪g r - G z, u r - z⟫_ℝ‖ ≤
            (Lg : ℝ) * step n * Mu + Mg * ((Lg : ℝ) * T * step n) +
              (Lg : ℝ) * step n * ((Lg : ℝ) * T * step n) := fun r hr ↦ by
        have hrI : r ∈ Icc 0 T := ⟨ha.trans hr.1, hr.2.trans hb⟩
        have hsp : ⟪gn n r - G z, un n r - z⟫_ℝ - ⟪g r - G z, u r - z⟫_ℝ =
            ⟪gn n r - g r, u r - z⟫_ℝ + ⟪g r - G z, un n r - u r⟫_ℝ +
            ⟪gn n r - g r, un n r - u r⟫_ℝ := by
          have : gn n r - G z = (g r - G z) + (gn n r - g r) := by abel
          have : un n r - z = (u r - z) + (un n r - u r) := by abel
          rw [‹gn n r - G z = _›, ‹un n r - z = _›, inner_add_left, inner_add_right,
            inner_add_right]; ring
        have hgn_e := hgn_dist n r hrI.1
        have hu_e : ‖un n r - u r‖ ≤ (Lg : ℝ) * T * step n := by
          rw [← dist_eq_norm]
          exact le_of_tendsto_of_tendsto (tendsto_const_nhds.dist (hu_lim r hrI))
            (by simpa only [add_zero] using
              (hstep_zero.const_add (step n)).const_mul ((Lg : ℝ) * T))
            (.of_forall fun m ↦ hcauchy_pt n m r hrI)
        have hgr : ‖g r - G z‖ ≤ Mg := by
          have h2 : ‖g r - g 0‖ ≤ (Lg : ℝ) * T := by
            have := hg.dist_le_mul r 0
            rw [dist_eq_norm, Real.dist_eq, sub_zero, abs_of_nonneg hrI.1] at this
            exact this.trans (mul_le_mul_of_nonneg_left hrI.2 Lg.coe_nonneg)
          have ht1 := norm_add_le (g r - g 0) (g 0)
          rw [sub_add_cancel] at ht1
          linarith [norm_sub_le (g r) (G z)]
        have hur : ‖u r - z‖ ≤ Mu := hMu _ ⟨r, hrI, rfl⟩
        rw [hsp, Real.norm_eq_abs]
        have b1 := (abs_real_inner_le_norm (gn n r - g r) (u r - z)).trans
          (mul_le_mul hgn_e hur (norm_nonneg _) (by positivity))
        have b2 := (abs_real_inner_le_norm (g r - G z) (un n r - u r)).trans
          (mul_le_mul hgr hu_e (norm_nonneg _) hMg_nn)
        have b3 := (abs_real_inner_le_norm (gn n r - g r) (un n r - u r)).trans
          (mul_le_mul hgn_e hu_e (norm_nonneg _) (by positivity))
        exact ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)).trans (by linarith)
      have hmono := intervalIntegral.integral_mono_on hab
        ((hgn_int_sub n a b ha hab hb).sub hint_u).norm intervalIntegrable_const hpt
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at hmono
      exact hmono.trans_lt hn
    exact le_of_tendsto_of_tendsto hlhs hrhs (.of_forall hsum_ineq)
  have hder : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt u (metricProjection (posTangentConeAt C (u t)) (g t - G (u t))) t := by
    have hrad : ∀ᵐ t ∂volume.restrict (Ioo 0 T), DifferentiableAt ℝ u t := by
      have hlip_ext : LipschitzWith ⟨‖G p - g 0‖ + (Lg : ℝ) * T, by positivity⟩
          (IccExtend hT fun s : Icc 0 T ↦ u s.1) := by
        have hcomp := (LipschitzWith.of_dist_le_mul
          fun s t : Icc 0 T ↦ hu_lip.dist_le_mul s.1 s.2 t.1 t.2).comp (LipschitzWith.projIcc hT)
        exact mul_one (⟨‖G p - g 0‖ + (Lg : ℝ) * T, by positivity⟩ : NNReal) ▸ hcomp
      filter_upwards [ae_mono (Measure.restrict_mono Ioo_subset_Icc_self le_rfl)
        (hlip_ext.ae_hasDerivAt_hilbert_Icc hT),
        ae_restrict_mem measurableSet_Ioo] with t hd ht
      exact (hd.congr_of_eventuallyEq (by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
        exact (IccExtend_of_mem hT (fun s : Icc 0 T ↦ u s.1)
          (Ioo_subset_Icc_self hs)).symm)).differentiableAt
    have hne0 : ∀ᵐ t : ℝ, t ≠ 0 := by simp [ae_iff, measure_singleton]
    have hneT : ∀ᵐ t : ℝ, t ≠ T := by simp [ae_iff, measure_singleton]
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
    filter_upwards [hrad, ae_restrict_mem measurableSet_Ioo] with t hdt ht
    exact hdt.hasDerivAt.congr_deriv (metricProjection_of_forced_minty_integral_ineq hconv hu_mem
      hcont hg.continuous.continuousOn hu_lip.continuousOn hu_ineq ht hdt.hasDerivAt).symm
  exact ⟨u, hu_0, ⟨hu_mem, hAC, hder⟩, hu_lip⟩

end OptimizationDynamics
