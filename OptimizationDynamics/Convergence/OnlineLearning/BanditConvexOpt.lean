/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.OnlineLearning.SphericalSmoothing
public import Mathlib.Probability.Process.Filtration
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Convergence.OnlineLearning.OnlineConvexOpt
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Bandit Convex Optimization: One-Point and Two-Point Regret Bounds (`12.17`)

Establishes sequential expected regret bounds for Flaxman–Kalai–McMahan (`[flaxman2005]`)
one-point bandit convex optimization (`O(d^{1/2} T^{3/4})`) and Agarwal–Dekel–Xiao
(`[agarwal2010]`) two-point bandit convex optimization (`O(d √T)`) on bounded closed convex
subsets `K ⊆ ℝ^d` (`closedBall 0 r ⊆ K ⊆ closedBall 0 R`, `0 < r ≤ R`), using the spherical
smoothing gradient inequality from `SphericalSmoothing`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Real Set Metric
open scoped RealInnerProductSpace ENNReal Topology Pointwise

namespace OptimizationDynamics.OnlineLearning

section BCOWrapper

/-! ### Part 2: Sequential Bandit Convex Optimization Regret Bounds -/

section BCORegret

private lemma ae_mem_ball_unifBall (d : ℕ) : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := by
  rw [ae_iff, unifBall]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply' measurableSet_ball]
  rw [show {a : Euc d | a ∉ ball (0 : Euc d) 1} ∩ ball (0 : Euc d) 1 = ∅ by ext x; simp,
    measure_empty, mul_zero]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ mΩ}

/-- **Flaxman–Kalai–McMahan (2005) general one-point BCO expected regret bound** (`[flaxman2005]`):
for any sequence of `L`-Lipschitz convex losses bounded by `|f_t| ≤ C` on a closed convex set
`K ⊆ ℝ^d` (`d ≥ 1`) with `closedBall 0 r ⊆ K ⊆ closedBall 0 R`, any smoothing radius `0 < δ < r`,
and projected OGD on `K_δ = (1 - δ/r) • K` using the one-point estimator
`g_t = (d / δ) f_t(y_t + δ u_t) u_t` with step size `η > 0`:
`E[∑_{t<T} (f_t(y_t + δ u_t) - f_t(x^*))] ≤ 2 R² / η + (η / 2) T (d C / δ)² + T (3 L + L R / r) δ`.
This statement differs from `[flaxman2005]` by leaving `δ` and `η` untuned and requiring an
explicit closedness assumption on `K` for measurability on the shrunk set `K_δ`. -/
@[main_result, cite flaxman2005 "Theorem 1, one-point bandit convex optimization regret bound"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "2 R^2 / eta + (eta / 2) T (d C / delta)^2 + T (3 L + L R / r) delta")]
theorem flaxman_bco_one_point_general_regret_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Euc d)} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r R δ η C L : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hK_in : closedBall (0 : Euc d) r ⊆ K) (hK_out : K ⊆ closedBall (0 : Euc d) R)
    (hδ0 : 0 < δ) (hδr : δ < r) (hη : 0 < η) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (f : ℕ → Euc d → ℝ)
    (hf_conv : ∀ t, ConvexOn ℝ K (f t))
    (hf_lip : ∀ t, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ L * ‖x - y‖)
    (hf_bdd : ∀ t, ∀ x ∈ K, |f t x| ≤ C)
    (y u : ℕ → Ω → Euc d)
    (hy_mem : ∀ t ω, y t ω ∈ (1 - δ / r) • K)
    (hu_norm : ∀ t ω, ‖u t ω‖ = 1)
    (hproj : ∀ t ω, ∀ w ∈ (1 - δ / r) • K,
      ‖(y t ω - η • onePointEst d (f t) δ (y t ω) (u t ω)) - y (t + 1) ω‖ ≤
        ‖(y t ω - η • onePointEst d (f t) δ (y t ω) (u t ω)) - w‖)
    (hcond : ∀ t, ∀ᵐ ω ∂P,
      P[fun ω' ↦ onePointEst d (f t) δ (y t ω') (u t ω') | ℱ t] ω =
        smoothedGrad d (f t) δ (y t ω))
    (hy_meas : ∀ t, StronglyMeasurable[ℱ t] (y t))
    (hreg_int : ∀ t, Integrable (fun ω ↦ f t (y t ω + δ • u t ω)) P)
    (hg_int : ∀ t, Integrable (fun ω ↦ onePointEst d (f t) δ (y t ω) (u t ω)) P)
    {xStar : Euc d} (hxStar : xStar ∈ K)
    (hdist_int : ∀ t, Integrable (fun ω ↦ ‖y t ω - (1 - δ / r) • xStar‖ ^ 2) P) (T : ℕ) :
    ∫ ω, (∑ t ∈ range T, (f t (y t ω + δ • u t ω) - f t xStar)) ∂P ≤
      2 * R ^ 2 / η + (η / 2) * (T : ℝ) * ((d : ℝ) * C / δ) ^ 2 +
        (T : ℝ) * (3 * L + L * R / r) * δ := by
  let Kδ := (1 - δ / r) • K
  have hKδ_conv : Convex ℝ Kδ := hK_conv.smul _
  set yStar : Euc d := (1 - δ / r) • xStar
  have hyStar : yStar ∈ Kδ := ⟨xStar, hxStar, rfl⟩
  have hα_pos : 0 < δ / r := div_pos hδ0 hr
  have hα_lt1 : δ / r < 1 := (div_lt_one hr).mpr hδr
  have hKδ_sub_K : Kδ ⊆ K := by
    rintro _ ⟨k, hk, rfl⟩
    have h1 := hK_conv hk (hK_in (mem_closedBall_self hr.le))
      (by linarith : 0 ≤ 1 - δ / r) hα_pos.le (by ring)
    simpa only [smul_zero, add_zero] using h1
  have hball_in_K {z : Euc d} (hz : z ∈ Kδ) : closedBall z δ ⊆ K := by
    obtain ⟨k, hk, rfl⟩ := hz
    intro p hp
    have hdist : ‖p - (1 - δ / r) • k‖ ≤ δ := by
      simpa [mem_closedBall, dist_eq_norm] using hp
    have hp_eq : p = (1 - δ / r) • k + (δ / r) • ((δ / r)⁻¹ • (p - (1 - δ / r) • k)) := by
      rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]; abel
    have hnorm : ‖(δ / r)⁻¹ • (p - (1 - δ / r) • k)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      calc (δ / r)⁻¹ * ‖p - (1 - δ / r) • k‖ ≤ (δ / r)⁻¹ * δ :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hα_pos.le)
        _ = r := by field_simp [hδ0.ne', hr.ne']
    rw [hp_eq]
    exact hK_conv hk (hK_in (mem_closedBall_zero_iff.mpr hnorm)) (by linarith) hα_pos.le (by ring)
  -- Per-round OGD telescoping on Kδ.
  have hper_ogd (t : ℕ) (ω : Ω) :
      ⟪onePointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ≤
        (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η) +
          (η / 2) * ((d : ℝ) * C / δ) ^ 2 := by
    set g := onePointEst d (f t) δ (y t ω) (u t ω)
    have hproj_sq := norm_sub_sq_proj_le (hy_mem (t + 1) ω) (hproj t ω) hKδ_conv hyStar
    have hexp : ‖(y t ω - η • g) - yStar‖ ^ 2 =
        ‖y t ω - yStar‖ ^ 2 - 2 * η * ⟪g, y t ω - yStar⟫ + η ^ 2 * ‖g‖ ^ 2 := by
      have hsub : (y t ω - η • g) - yStar = (y t ω - yStar) - η • g := by abel
      rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (y t ω - yStar) g,
        norm_smul, Real.norm_of_nonneg hη.le]
      ring
    have hg_norm : ‖g‖ ≤ (d : ℝ) * C / δ := by
      dsimp [g, onePointEst]
      have hpt : y t ω + δ • u t ω ∈ K := hball_in_K (hy_mem t ω) (mem_closedBall.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ (u t ω),
          Real.norm_of_nonneg hδ0.le, hu_norm, mul_one]))
      rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hu_norm,
        mul_one]
      calc ((d : ℝ) / δ) * |f t (y t ω + δ • u t ω)| ≤ ((d : ℝ) / δ) * C :=
            mul_le_mul_of_nonneg_left (hf_bdd t _ hpt) (by positivity)
        _ = (d : ℝ) * C / δ := by ring
    have hg_sq : ‖g‖ ^ 2 ≤ ((d : ℝ) * C / δ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hg_norm 2
    have h1 : ⟪g, y t ω - yStar⟫ * (2 * η) ≤
        ‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2 + η ^ 2 * ((d : ℝ) * C / δ) ^ 2 := by
      nlinarith [sq_nonneg η]
    calc ⟪g, y t ω - yStar⟫
        ≤ (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2 +
            η ^ 2 * ((d : ℝ) * C / δ) ^ 2) / (2 * η) :=
          (le_div_iff₀ (by linarith)).mpr h1
      _ = (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η) +
            (η / 2) * ((d : ℝ) * C / δ) ^ 2 := by field_simp [hη.ne']
  -- Bias bounds: |f(y + δ u) - f̂_δ(y)| ≤ 2 L δ and f̂_δ(yStar) - f(xStar) ≤ (L + L R / r) δ.
  have hf_cont (t : ℕ) : ContinuousOn (f t) K := fun x hx ↦
    Metric.continuousWithinAt_iff.mpr fun ε hε ↦ by
      by_cases hL0 : L = 0
      · exact ⟨1, zero_lt_one, fun y hy _ ↦ by
          rw [Real.dist_eq]
          have h0 := hf_lip t y hy x hx
          simp only [hL0, zero_mul] at h0; linarith⟩
      · have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
        refine ⟨ε / L, div_pos hε hLp, fun y hy hdist ↦ ?_⟩
        rw [Real.dist_eq]
        rw [dist_eq_norm] at hdist
        exact lt_of_le_of_lt (hf_lip t y hy x hx) ((lt_div_iff₀' hLp).mp hdist)
  have hsmooth_int (t : ℕ) {z : Euc d} (hz : z ∈ Kδ) :
      Integrable (fun v ↦ f t (z + δ • v)) (unifBall d) := by
    have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
    refine (integrable_const C).mono' ?_ ?_
    · have hc : ContinuousOn (fun v : Euc d ↦ f t (z + δ • v)) (ball 0 1) :=
        (hf_cont t).comp
          (continuousOn_const.add (continuousOn_id.const_smul δ))
          fun v hv ↦ hball_in_K hz (mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := (mem_ball_zero_iff.mp hv).le; nlinarith))
      have h := hc.aestronglyMeasurable (μ := unifBall d) measurableSet_ball
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
    · filter_upwards [hae] with v hv
      rw [Real.norm_eq_abs]
      exact hf_bdd t _ (hball_in_K hz (mem_closedBall.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
        have := (mem_ball_zero_iff.mp hv).le; nlinarith)))
  have hsmooth_diff (t : ℕ) {z : Euc d} (hz : z ∈ Kδ) :
      |smoothedLoss d (f t) δ z - f t z| ≤ L * δ := by
    have hsub : smoothedLoss d (f t) δ z - f t z =
        ∫ v, (f t (z + δ • v) - f t z) ∂(unifBall d) := by
      unfold smoothedLoss
      rw [integral_sub (hsmooth_int t hz) (integrable_const _), integral_const]; simp
    rw [hsub]
    calc |∫ v, (f t (z + δ • v) - f t z) ∂(unifBall d)|
        ≤ ∫ v, |f t (z + δ • v) - f t z| ∂(unifBall d) := abs_integral_le_integral_abs
      _ ≤ ∫ _v, L * δ ∂(unifBall d) := by
          have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
          refine integral_mono_ae ((hsmooth_int t hz).sub (integrable_const _)).abs
            (integrable_const _) ?_
          filter_upwards [hae] with v hv
          have hp : z + δ • v ∈ K := hball_in_K hz (mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := (mem_ball_zero_iff.mp hv).le; nlinarith))
          calc |f t (z + δ • v) - f t z|
              ≤ L * ‖(z + δ • v) - z‖ := hf_lip t _ hp z (hKδ_sub_K hz)
            _ = L * (δ * ‖v‖) := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            _ ≤ L * δ := by
                have hv1 : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le
                exact mul_le_mul_of_nonneg_left (by nlinarith [hδ0]) hL
      _ = L * δ := by simp
  have hbias_round (t : ℕ) (ω : Ω) :
      f t (y t ω + δ • u t ω) - f t xStar ≤
        (smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) +
          (3 * L + L * R / r) * δ := by
    have h1 : f t (y t ω + δ • u t ω) - f t (y t ω) ≤ L * δ := by
      have hp : y t ω + δ • u t ω ∈ K := hball_in_K (hy_mem t ω) (mem_closedBall.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ (u t ω),
          Real.norm_of_nonneg hδ0.le, hu_norm, mul_one]))
      calc _ ≤ |f t (y t ω + δ • u t ω) - f t (y t ω)| := le_abs_self _
        _ ≤ L * ‖(y t ω + δ • u t ω) - y t ω‖ := hf_lip t _ hp _ (hKδ_sub_K (hy_mem t ω))
        _ = L * δ := by
            rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, hu_norm, mul_one]
    have h2 : f t (y t ω) - smoothedLoss d (f t) δ (y t ω) ≤ L * δ := by
      have := hsmooth_diff t (hy_mem t ω); linarith [(abs_le.mp this).1]
    have h3 : smoothedLoss d (f t) δ yStar - f t yStar ≤ L * δ := by
      have := hsmooth_diff t hyStar; linarith [(abs_le.mp this).2]
    have h4 : f t yStar - f t xStar ≤ L * R / r * δ := by
      calc _ ≤ |f t yStar - f t xStar| := le_abs_self _
        _ ≤ L * ‖yStar - xStar‖ := hf_lip t _ (hKδ_sub_K hyStar) _ hxStar
        _ = L * ((δ / r) * ‖xStar‖) := by
            have : yStar - xStar = -(δ / r) • xStar := by
              dsimp [yStar]; rw [sub_smul, one_smul, neg_smul]; abel
            rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
        _ ≤ L * ((δ / r) * R) := by
            have hxnorm : ‖xStar‖ ≤ R := mem_closedBall_zero_iff.mp (hK_out hxStar)
            gcongr
        _ = L * R / r * δ := by ring
    linarith
  have hdiam : ∀ ω, ‖y 0 ω - yStar‖ ^ 2 ≤ 4 * R ^ 2 := fun ω ↦ by
    have h1 : ‖y 0 ω‖ ≤ R := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem 0 ω)))
    have h2 : ‖yStar‖ ≤ R := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
    have htri : ‖y 0 ω - yStar‖ ≤ 2 * R := by linarith [norm_sub_le (y 0 ω) yStar]
    nlinarith [norm_nonneg (y 0 ω - yStar)]
  -- Tower property: E[f̂_t(y_t) - f̂_t(yStar)] ≤ E[⟪g_t, y_t - yStar⟫].
  have hg_norm_le (t : ℕ) (ω : Ω) :
      ‖onePointEst d (f t) δ (y t ω) (u t ω)‖ ≤ (d : ℝ) * C / δ := by
    unfold onePointEst
    have hpt : y t ω + δ • u t ω ∈ K := hball_in_K (hy_mem t ω) (mem_closedBall.mpr (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, hu_norm]; simp))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hu_norm,
      mul_one]
    calc ((d : ℝ) / δ) * |f t (y t ω + δ • u t ω)| ≤ ((d : ℝ) / δ) * C :=
          mul_le_mul_of_nonneg_left (hf_bdd t _ hpt) (by positivity)
      _ = (d : ℝ) * C / δ := by ring
  have hinner_int (t : ℕ) :
      Integrable (fun ω ↦ ⟪onePointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫) P := by
    refine (integrable_const (((d : ℝ) * C / δ) * (2 * R))).mono'
      ((hg_int t).aestronglyMeasurable.inner
        (((hy_meas t).sub stronglyMeasurable_const).mono (ℱ.le t)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
    have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
    have hyn : ‖y t ω - yStar‖ ≤ 2 * R := by linarith [norm_sub_le (y t ω) yStar]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hg_norm_le t ω) hyn (norm_nonneg _) (by positivity))
  have hsmooth_int_ω (t : ℕ) :
      Integrable (fun ω ↦ smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) P := by
    have hcont_sm : ContinuousOn (smoothedLoss d (f t) δ) Kδ := fun z hz ↦
      Metric.continuousWithinAt_iff.mpr fun ε hε ↦ by
        by_cases hL0 : L = 0
        · refine ⟨1, zero_lt_one, fun w hw _ ↦ ?_⟩
          rw [Real.dist_eq]
          have hd1 := hsmooth_diff t hz
          have hd2 := hsmooth_diff t hw
          have hf0 := hf_lip t w (hKδ_sub_K hw) z (hKδ_sub_K hz)
          simp only [hL0, zero_mul] at hd1 hd2 hf0
          have heq0 : smoothedLoss d (f t) δ w - smoothedLoss d (f t) δ z = 0 := by
            linarith [(abs_le.mp hd1).1, (abs_le.mp hd1).2, (abs_le.mp hd2).1, (abs_le.mp hd2).2,
              (abs_le.mp hf0).1, (abs_le.mp hf0).2]
          rw [heq0, abs_zero]; exact hε
        · have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
          refine ⟨ε / L, div_pos hε hLp, fun w hw hdw ↦ ?_⟩
          rw [Real.dist_eq]
          unfold smoothedLoss
          rw [← integral_sub (hsmooth_int t hw) (hsmooth_int t hz)]
          have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
          calc |∫ v, (f t (w + δ • v) - f t (z + δ • v)) ∂(unifBall d)|
              ≤ ∫ v, |f t (w + δ • v) - f t (z + δ • v)| ∂(unifBall d) :=
                abs_integral_le_integral_abs
            _ ≤ ∫ _v, L * ‖w - z‖ ∂(unifBall d) := by
                refine integral_mono_ae ((hsmooth_int t hw).sub (hsmooth_int t hz)).abs
                  (integrable_const _) ?_
                filter_upwards [hae] with v hv
                have h1 := hball_in_K hw (mem_closedBall.mpr (by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ v, Real.norm_of_nonneg hδ0.le]
                  exact mul_le_of_le_one_right hδ0.le (mem_ball_zero_iff.mp hv).le))
                have h2 := hball_in_K hz (mem_closedBall.mpr (by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ v, Real.norm_of_nonneg hδ0.le]
                  exact mul_le_of_le_one_right hδ0.le (mem_ball_zero_iff.mp hv).le))
                exact (hf_lip t _ h1 _ h2).trans_eq (by rw [add_sub_add_right_eq_sub])
            _ = L * ‖w - z‖ := by simp
            _ < ε := by rw [dist_eq_norm] at hdw; exact (lt_div_iff₀' hLp).mp hdw
    refine (integrable_const (2 * C)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have hae : ∀ᵐ ω ∂P, y t ω ∈ Kδ := Eventually.of_forall (hy_mem t)
      have hKδ_closed : IsClosed Kδ := by
        have hne : (1 - δ / r : ℝ) ≠ 0 := by linarith
        have heq : Kδ = (fun z : Euc d ↦ (1 - δ / r)⁻¹ • z) ⁻¹' K := by
          ext z; constructor
          · rintro ⟨k, hk, rfl⟩; simpa [smul_smul, inv_mul_cancel₀ hne] using hk
          · intro hz; exact ⟨(1 - δ / r)⁻¹ • z, hz, by simp [smul_smul, mul_inv_cancel₀ hne]⟩
        rw [heq]; exact hK_closed.preimage (continuous_id.const_smul (1 - δ / r)⁻¹)
      have hsm_aem : AEStronglyMeasurable (fun ω ↦ smoothedLoss d (f t) δ (y t ω)) P := by
        have hmap_ae : ∀ᵐ z ∂(P.map (y t)), z ∈ Kδ :=
          (ae_map_iff (p := fun z ↦ z ∈ Kδ) ((hy_meas t).mono (ℱ.le t)).aemeasurable
            hKδ_closed.measurableSet).mpr hae
        have hsm_map : AEStronglyMeasurable (smoothedLoss d (f t) δ) (P.map (y t)) := by
          have h := hcont_sm.aestronglyMeasurable (μ := P.map (y t)) hKδ_closed.measurableSet
          rwa [Measure.restrict_eq_self_of_ae_mem hmap_ae] at h
        exact hsm_map.comp_aemeasurable ((hy_meas t).mono (ℱ.le t)).aemeasurable
      exact hsm_aem.sub aestronglyMeasurable_const
    · have hbd (z : Euc d) (hz : z ∈ Kδ) : |smoothedLoss d (f t) δ z| ≤ C := by
        have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
        calc |∫ v, f t (z + δ • v) ∂(unifBall d)|
            ≤ ∫ v, |f t (z + δ • v)| ∂(unifBall d) := abs_integral_le_integral_abs
          _ ≤ ∫ _v, C ∂(unifBall d) :=
              integral_mono_ae (hsmooth_int t hz).abs (integrable_const C)
                (by filter_upwards [hae] with v hv
                    exact hf_bdd t _ (hball_in_K hz (mem_closedBall.mpr (by
                      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
                      have := (mem_ball_zero_iff.mp hv).le; nlinarith))))
          _ = C := by simp
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hbd _ (hy_mem t ω), hbd _ hyStar])
  have htower (t : ℕ) :
      ∫ ω, (smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) ∂P ≤
        ∫ ω, ⟪onePointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ∂P := by
    have hce_inner : P[fun ω ↦ ⟪onePointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ | ℱ t] =ᵐ[P]
        fun ω ↦ ⟪smoothedGrad d (f t) δ (y t ω), y t ω - yStar⟫ := by
      -- Coordinatewise pull-out via condExp_stronglyMeasurable_mul_of_bound!
      have hcoord (j : Fin d) :
          P[fun ω ↦ (y t ω - yStar) j * (onePointEst d (f t) δ (y t ω) (u t ω)) j | ℱ t] =ᵐ[P]
          fun ω ↦ (y t ω - yStar) j * (smoothedGrad d (f t) δ (y t ω)) j := by
        have hmeas_j : StronglyMeasurable[ℱ t] (fun ω ↦ (y t ω - yStar) j) :=
          (EuclideanSpace.proj j).continuous.comp_stronglyMeasurable
            ((hy_meas t).sub stronglyMeasurable_const)
        have hint_j : Integrable (fun ω ↦ (onePointEst d (f t) δ (y t ω) (u t ω)) j) P :=
          (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).integrable_comp (hg_int t)
        have hbdd_j : ∀ᵐ ω ∂P, ‖(y t ω - yStar) j‖ ≤ 2 * R := Eventually.of_forall fun ω ↦ by
          have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
          have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
          calc ‖(y t ω - yStar) j‖ ≤ ‖y t ω - yStar‖ := PiLp.norm_apply_le _ j
            _ ≤ 2 * R := by linarith [norm_sub_le (y t ω) yStar]
        have hprod_int : Integrable
            (fun ω ↦ (y t ω - yStar) j * (onePointEst d (f t) δ (y t ω) (u t ω)) j) P :=
          (integrable_const ((2 * R) * ((d : ℝ) * C / δ))).mono'
            (((hmeas_j.mono (ℱ.le t)).aestronglyMeasurable).mul hint_j.aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ by
              rw [norm_mul]
              have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
              have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
              have hyn : ‖(y t ω - yStar) j‖ ≤ 2 * R :=
                (PiLp.norm_apply_le _ j).trans (by linarith [norm_sub_le (y t ω) yStar])
              have hgn : ‖(onePointEst d (f t) δ (y t ω) (u t ω)) j‖ ≤ (d : ℝ) * C / δ :=
                (PiLp.norm_apply_le _ j).trans (hg_norm_le t ω)
              exact mul_le_mul hyn hgn (norm_nonneg _) (by linarith : 0 ≤ 2 * R))
        have hpull := condExp_mul_of_stronglyMeasurable_left hmeas_j hprod_int hint_j
        have hcomm := (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).comp_condExp_comm
          (m := ℱ t) (hg_int t)
        filter_upwards [hpull, hcomm, hcond t] with ω hp hcm hc
        calc P[fun ω' ↦ (y t ω' - yStar) j * (onePointEst d (f t) δ (y t ω') (u t ω')) j | ℱ t] ω
            = (y t ω - yStar) j *
                P[fun ω' ↦ (onePointEst d (f t) δ (y t ω') (u t ω')) j | ℱ t] ω := hp
          _ = (y t ω - yStar) j *
                (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)
                  (P[fun ω' ↦ onePointEst d (f t) δ (y t ω') (u t ω') | ℱ t] ω) := by
              congr 1; exact hcm.symm
          _ = (y t ω - yStar) j * (smoothedGrad d (f t) δ (y t ω)) j := by rw [hc]; rfl
      have hsum_eq (v w : Euc d) : ⟪v, w⟫ = ∑ j : Fin d, w j * v j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [dotProduct, mul_comm]
      have hce_sum :
          P[fun ω ↦ ∑ j : Fin d, (y t ω - yStar) j *
              (onePointEst d (f t) δ (y t ω) (u t ω)) j | ℱ t] =ᵐ[P]
          fun ω ↦ ∑ j : Fin d,
            P[fun ω' ↦ (y t ω' - yStar) j *
              (onePointEst d (f t) δ (y t ω') (u t ω')) j | ℱ t] ω := by
        have h := condExp_finsetSum (μ := P) (s := (univ : Finset (Fin d)))
          (f := fun j ω ↦ (y t ω - yStar) j * (onePointEst d (f t) δ (y t ω) (u t ω)) j)
          (fun j _ ↦ by
            refine (integrable_const ((2 * R) * ((d : ℝ) * C / δ))).mono'
              ((((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
                ((hy_meas t).sub stronglyMeasurable_const)).mono (ℱ.le t)).aestronglyMeasurable.mul
                ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).integrable_comp
                  (hg_int t)).aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ ?_)
            rw [norm_mul]
            have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
            have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
            have hyn : ‖(y t ω - yStar) j‖ ≤ 2 * R :=
              (PiLp.norm_apply_le _ j).trans (by linarith [norm_sub_le (y t ω) yStar])
            have hgn : ‖(onePointEst d (f t) δ (y t ω) (u t ω)) j‖ ≤ (d : ℝ) * C / δ :=
              (PiLp.norm_apply_le _ j).trans (hg_norm_le t ω)
            exact mul_le_mul hyn hgn (norm_nonneg _) (by linarith : 0 ≤ 2 * R))
          (ℱ t)
        filter_upwards [h] with ω hω
        have hl : (∑ j : Fin d, fun ω ↦ (y t ω - yStar) j *
            (onePointEst d (f t) δ (y t ω) (u t ω)) j) =
            fun ω ↦ ∑ j : Fin d, (y t ω - yStar) j *
              (onePointEst d (f t) δ (y t ω) (u t ω)) j := by
          ext ω'; simp
        rw [hl] at hω
        simpa [Finset.sum_apply] using hω
      simp_rw [hsum_eq]
      filter_upwards [hce_sum, (eventually_all_finset univ).mpr fun j _ ↦ hcoord j] with ω hs hj
      rw [hs]
      exact sum_congr rfl fun j _ ↦ hj j (mem_univ j)
    have hgrad_int : Integrable (fun ω ↦ ⟪smoothedGrad d (f t) δ (y t ω), y t ω - yStar⟫) P :=
      integrable_condExp.congr hce_inner
    have hrhs_eq : ∫ ω, ⟪onePointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ∂P =
        ∫ ω, ⟪smoothedGrad d (f t) δ (y t ω), y t ω - yStar⟫ ∂P := by
      rw [← integral_condExp (ℱ.le t), integral_congr_ae hce_inner]
    rw [hrhs_eq]
    refine integral_mono (hsmooth_int_ω t) hgrad_int fun ω ↦ ?_
    exact fkm_smoothed_subgradient_le hd hK_conv hK_in hr hδ0 hδr (hf_conv t)
      (hf_cont t) (hy_mem t ω) hyStar
  -- Combine per-round expectations and telescope!
  have hround (t : ℕ) :
      ∫ ω, (f t (y t ω + δ • u t ω) - f t xStar) ∂P ≤
        (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) / (2 * η) +
          (η / 2) * ((d : ℝ) * C / δ) ^ 2 + (3 * L + L * R / r) * δ := by
    have hdist_diff_int : Integrable
        (fun ω ↦ (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η)) P :=
      ((hdist_int t).sub (hdist_int (t + 1))).div_const _
    calc ∫ ω, (f t (y t ω + δ • u t ω) - f t xStar) ∂P
        ≤ ∫ ω, ((smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) +
            (3 * L + L * R / r) * δ) ∂P :=
          integral_mono ((hreg_int t).sub (integrable_const _))
            ((hsmooth_int_ω t).add (integrable_const _)) (hbias_round t)
      _ = (∫ ω, (smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) ∂P) +
            (3 * L + L * R / r) * δ := by
          rw [integral_add (hsmooth_int_ω t) (integrable_const _), integral_const]; simp
      _ ≤ (∫ ω, ⟪onePointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ∂P) +
            (3 * L + L * R / r) * δ := add_le_add (htower t) le_rfl
      _ ≤ (∫ ω, ((‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η) +
            (η / 2) * ((d : ℝ) * C / δ) ^ 2) ∂P) + (3 * L + L * R / r) * δ :=
          add_le_add
            (integral_mono (hinner_int t) (hdist_diff_int.add (integrable_const _)) (hper_ogd t))
            le_rfl
      _ = (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) / (2 * η) +
            (η / 2) * ((d : ℝ) * C / δ) ^ 2 + (3 * L + L * R / r) * δ := by
          rw [integral_add hdist_diff_int (integrable_const _), integral_div,
            integral_sub (hdist_int t) (hdist_int (t + 1)), integral_const]; simp
  have hsum_int : ∀ t ∈ range T, Integrable (fun ω ↦ f t (y t ω + δ • u t ω) - f t xStar) P :=
    fun t _ ↦ (hreg_int t).sub (integrable_const _)
  rw [integral_finsetSum (range T) hsum_int]
  calc ∑ t ∈ range T, ∫ ω, (f t (y t ω + δ • u t ω) - f t xStar) ∂P
      ≤ ∑ t ∈ range T,
          ((∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) / (2 * η) +
            (η / 2) * ((d : ℝ) * C / δ) ^ 2 + (3 * L + L * R / r) * δ) :=
        sum_le_sum fun t _ ↦ hround t
    _ = (∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P) / (2 * η) +
          (η / 2) * (T : ℝ) * ((d : ℝ) * C / δ) ^ 2 +
          (T : ℝ) * (3 * L + L * R / r) * δ := by
        rw [sum_add_distrib, sum_add_distrib, ← sum_div]
        have htel : ∑ t ∈ range T,
            (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) =
            ∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P := by
          have ht := Finset.sum_range_sub (fun t ↦ ∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P) T
          have hneg : ∑ t ∈ range T,
              (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) =
              -(∑ t ∈ range T,
                (∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P)) := by
            rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ ↦ by ring
          rw [hneg, ht]; ring
        rw [htel, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ 2 * R ^ 2 / η + (η / 2) * (T : ℝ) * ((d : ℝ) * C / δ) ^ 2 +
          (T : ℝ) * (3 * L + L * R / r) * δ := by
        have h0_le : ∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P ≤ 4 * R ^ 2 :=
          (integral_mono (hdist_int 0) (integrable_const _) hdiam).trans_eq (by simp)
        have hT_nn : 0 ≤ ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P :=
          integral_nonneg fun ω ↦ sq_nonneg _
        have hdiv : (∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P) / (2 * η) ≤
            2 * R ^ 2 / η := by
          have h1 : (∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P) / (2 * η) ≤
              (4 * R ^ 2) / (2 * η) := div_le_div_of_nonneg_right (by linarith) (by linarith)
          exact h1.trans_eq (by ring)
        linarith

/-- **Flaxman–Kalai–McMahan (2005) `O(d^{1/2} T^{3/4})` BCO expected regret bound**
(`[flaxman2005]`): tuning `δ = √(2 R d C / ((3 L + L R / r) √T))` and `η = 2 R δ / (d C √T)`
in `flaxman_bco_one_point_general_regret_le` gives expected regret at most
`2 √(2 R C (3 L + L R / r)) d^{1/2} T^{3/4}`.
This statement differs from `[flaxman2005]` by giving the explicit constant
`2 √(2 R C (3 L + L R / r))` and formulating the algorithm on a general filtered probability space
with explicit `δ < r`. -/
@[main_result, cite flaxman2005 "Theorem 1, O(d^{1/2} T^{3/4}) one-point BCO regret"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "2 * sqrt(2 * R * C * (3 * L + L * R / r)) * d^{1/2} * T^{3/4}")]
theorem flaxman_bco_one_point_regret_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Euc d)} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r R C L : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hK_in : closedBall (0 : Euc d) r ⊆ K) (hK_out : K ⊆ closedBall (0 : Euc d) R)
    (hC : 0 < C) (hL : 0 < L) (T : ℕ) (hT : 1 ≤ T)
    (hδr : Real.sqrt (2 * R * (d : ℝ) * C / ((3 * L + L * R / r) * Real.sqrt (T : ℝ))) < r)
    (f : ℕ → Euc d → ℝ)
    (hf_conv : ∀ t, ConvexOn ℝ K (f t))
    (hf_lip : ∀ t, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ L * ‖x - y‖)
    (hf_bdd : ∀ t, ∀ x ∈ K, |f t x| ≤ C)
    (y u : ℕ → Ω → Euc d)
    (hy_mem : ∀ t ω, y t ω ∈ (1 - Real.sqrt (2 * R * (d : ℝ) * C /
      ((3 * L + L * R / r) * Real.sqrt (T : ℝ))) / r) • K)
    (hu_norm : ∀ t ω, ‖u t ω‖ = 1)
    (hproj : ∀ t ω, ∀ w ∈ (1 - Real.sqrt (2 * R * (d : ℝ) * C /
      ((3 * L + L * R / r) * Real.sqrt (T : ℝ))) / r) • K,
      let δ := Real.sqrt (2 * R * (d : ℝ) * C / ((3 * L + L * R / r) * Real.sqrt (T : ℝ)))
      let η := 2 * R * δ / ((d : ℝ) * C * Real.sqrt (T : ℝ))
      ‖(y t ω - η • onePointEst d (f t) δ (y t ω) (u t ω)) - y (t + 1) ω‖ ≤
        ‖(y t ω - η • onePointEst d (f t) δ (y t ω) (u t ω)) - w‖)
    (hcond : ∀ t, ∀ᵐ ω ∂P,
      let δ := Real.sqrt (2 * R * (d : ℝ) * C / ((3 * L + L * R / r) * Real.sqrt (T : ℝ)))
      P[fun ω' ↦ onePointEst d (f t) δ (y t ω') (u t ω') | ℱ t] ω =
        smoothedGrad d (f t) δ (y t ω))
    (hy_meas : ∀ t, StronglyMeasurable[ℱ t] (y t))
    (hreg_int : ∀ t, Integrable (fun ω ↦ f t (y t ω +
      Real.sqrt (2 * R * (d : ℝ) * C / ((3 * L + L * R / r) * Real.sqrt (T : ℝ))) • u t ω)) P)
    (hg_int : ∀ t, Integrable (fun ω ↦ onePointEst d (f t)
      (Real.sqrt (2 * R * (d : ℝ) * C / ((3 * L + L * R / r) * Real.sqrt (T : ℝ))))
      (y t ω) (u t ω)) P)
    {xStar : Euc d} (hxStar : xStar ∈ K)
    (hdist_int : ∀ t, Integrable (fun ω ↦ ‖y t ω - (1 - Real.sqrt (2 * R * (d : ℝ) * C /
      ((3 * L + L * R / r) * Real.sqrt (T : ℝ))) / r) • xStar‖ ^ 2) P) :
    let δ := Real.sqrt (2 * R * (d : ℝ) * C / ((3 * L + L * R / r) * Real.sqrt (T : ℝ)))
    ∫ ω, (∑ t ∈ range T, (f t (y t ω + δ • u t ω) - f t xStar)) ∂P ≤
      2 * Real.sqrt (2 * R * C * (3 * L + L * R / r)) *
        Real.sqrt (d : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
  intro δ
  set η := 2 * R * δ / ((d : ℝ) * C * Real.sqrt (T : ℝ))
  set B := 3 * L + L * R / r
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hd_pos : (0 : ℝ) < d := by positivity
  have hT_pos : (0 : ℝ) < T := by positivity
  have hB_pos : 0 < B := by positivity
  have hδ_pos : 0 < δ := by positivity
  have hη_pos : 0 < η := by positivity
  have hgen := flaxman_bco_one_point_general_regret_le hd hK_conv hK_closed hr hR hK_in hK_out
    hδ_pos hδr hη_pos hC.le hL.le f hf_conv hf_lip hf_bdd y u hy_mem hu_norm hproj hcond
    hy_meas hreg_int hg_int hxStar hdist_int T
  have hogd_eq : 2 * R ^ 2 / η + (η / 2) * (T : ℝ) * ((d : ℝ) * C / δ) ^ 2 =
      2 * R * (d : ℝ) * C * Real.sqrt (T : ℝ) / δ := by
    dsimp [η]
    have hsr : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) ^ 2 := (Real.sq_sqrt hT_pos.le).symm
    field_simp [hR_pos.ne', hδ_pos.ne', hd_pos.ne', hC.ne', hsr]
    nlinarith [hT_eq]
  have hδ_sq : δ ^ 2 = 2 * R * (d : ℝ) * C / (B * Real.sqrt (T : ℝ)) :=
    Real.sq_sqrt (by positivity)
  have hbal : 2 * R * (d : ℝ) * C * Real.sqrt (T : ℝ) / δ = (T : ℝ) * B * δ := by
    rw [div_eq_iff hδ_pos.ne']
    have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) ^ 2 := (Real.sq_sqrt hT_pos.le).symm
    calc 2 * R * (d : ℝ) * C * Real.sqrt (T : ℝ)
        = (B * Real.sqrt (T : ℝ) ^ 2) * (2 * R * (d : ℝ) * C / (B * Real.sqrt (T : ℝ))) := by
          have hsr : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
          field_simp [hB_pos.ne', hsr]
      _ = (T : ℝ) * B * δ * δ := by rw [← hδ_sq, ← hT_eq]; ring
  have hpow : Real.sqrt (T : ℝ) * (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hT_pos]; norm_num
  have hfinal : 2 * ((T : ℝ) * B * δ) =
      2 * Real.sqrt (2 * R * C * B) * Real.sqrt (d : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
    have hδ_val : δ = Real.sqrt (2 * R * C / B) * Real.sqrt (d : ℝ) / (T : ℝ) ^ (1 / 4 : ℝ) := by
      dsimp [δ]
      rw [show 2 * R * (d : ℝ) * C / (B * Real.sqrt (T : ℝ)) =
          (2 * R * C / B) * (d : ℝ) / Real.sqrt (T : ℝ) by ring,
        Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.sqrt_eq_rpow (Real.sqrt (T : ℝ)), Real.sqrt_eq_rpow (T : ℝ),
        ← Real.rpow_mul hT_pos.le]
      norm_num
    rw [hδ_val]
    have hBsr : B * Real.sqrt (2 * R * C / B) = Real.sqrt (2 * R * C * B) := by
      calc B * Real.sqrt (2 * R * C / B)
          = Real.sqrt (B ^ 2) * Real.sqrt (2 * R * C / B) := by rw [Real.sqrt_sq hB_pos.le]
        _ = Real.sqrt (B ^ 2 * (2 * R * C / B)) := (Real.sqrt_mul (sq_nonneg _) _).symm
        _ = Real.sqrt (2 * R * C * B) := by congr 1; field_simp [hB_pos.ne']
    have hTdiv : (T : ℝ) / (T : ℝ) ^ (1 / 4 : ℝ) = (T : ℝ) ^ (3 / 4 : ℝ) := by
      rw [div_eq_iff (Real.rpow_pos_of_pos hT_pos _).ne', ← Real.rpow_add hT_pos]
      norm_num
    calc 2 * ((T : ℝ) * B * (Real.sqrt (2 * R * C / B) * Real.sqrt (d : ℝ) /
            (T : ℝ) ^ (1 / 4 : ℝ)))
        = 2 * (B * Real.sqrt (2 * R * C / B)) * Real.sqrt (d : ℝ) *
            ((T : ℝ) / (T : ℝ) ^ (1 / 4 : ℝ)) := by ring
      _ = 2 * Real.sqrt (2 * R * C * B) * Real.sqrt (d : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := by
          rw [hBsr, hTdiv]
  calc ∫ ω, (∑ t ∈ range T, (f t (y t ω + δ • u t ω) - f t xStar)) ∂P
      ≤ 2 * R ^ 2 / η + (η / 2) * (T : ℝ) * ((d : ℝ) * C / δ) ^ 2 + (T : ℝ) * B * δ := hgen
    _ = 2 * ((T : ℝ) * B * δ) := by rw [hogd_eq, hbal]; ring
    _ = 2 * Real.sqrt (2 * R * C * B) * Real.sqrt (d : ℝ) * (T : ℝ) ^ (3 / 4 : ℝ) := hfinal

/-- **Agarwal–Dekel–Xiao (2010) two-point BCO `O(d √T)` expected regret bound** (`[agarwal2010]`):
because `‖(d / (2 δ)) (f_t(y_t + δ u_t) - f_t(y_t - δ u_t)) u_t‖ ≤ d L` independently of `δ`,
projected OGD with `η = 2 R / (d L √T)` achieves expected regret at most
`2 R d L √T + (3 L + L R / r) δ T`. Setting `δ = min (r / 2) (1 / √T)` yields `O(d √T)`.
This statement differs from `[agarwal2010]` by bounding the average two-point query loss with the
explicit smoothing bias `(3 L + L R / r) δ T` and explicit `δ < r` on a filtered probability
space. -/
@[main_result,
  cite agarwal2010 "Theorem 2, two-point bandit convex optimization O(d sqrt(T)) regret"
    (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "2 * R * d * L * sqrt(T) + (3 * L + L * R / r) * delta * T")]
theorem agarwal_bco_two_point_regret_le {d : ℕ} (hd : 1 ≤ d)
    {K : Set (Euc d)} (hK_conv : Convex ℝ K) (hK_closed : IsClosed K)
    {r R δ L : ℝ} (hr : 0 < r) (hR : r ≤ R)
    (hK_in : closedBall (0 : Euc d) r ⊆ K) (hK_out : K ⊆ closedBall (0 : Euc d) R)
    (hδ0 : 0 < δ) (hδr : δ < r) (hL : 0 < L) (T : ℕ) (hT : 1 ≤ T)
    (f : ℕ → Euc d → ℝ)
    (hf_conv : ∀ t, ConvexOn ℝ K (f t))
    (hf_lip : ∀ t, ∀ x ∈ K, ∀ y ∈ K, |f t x - f t y| ≤ L * ‖x - y‖)
    (y u : ℕ → Ω → Euc d)
    (hy_mem : ∀ t ω, y t ω ∈ (1 - δ / r) • K)
    (hu_norm : ∀ t ω, ‖u t ω‖ = 1)
    (hy_meas : ∀ t, StronglyMeasurable[ℱ t] (y t))
    (hproj : ∀ t ω, ∀ w ∈ (1 - δ / r) • K,
      let η := 2 * R / ((d : ℝ) * L * Real.sqrt (T : ℝ))
      ‖(y t ω - η • twoPointEst d (f t) δ (y t ω) (u t ω)) - y (t + 1) ω‖ ≤
        ‖(y t ω - η • twoPointEst d (f t) δ (y t ω) (u t ω)) - w‖)
    (hcond : ∀ t, ∀ᵐ ω ∂P,
      P[fun ω' ↦ twoPointEst d (f t) δ (y t ω') (u t ω') | ℱ t] ω =
        smoothedGrad d (f t) δ (y t ω))
    (hg_int : ∀ t, Integrable (fun ω ↦ twoPointEst d (f t) δ (y t ω) (u t ω)) P)
    (hreg_int : ∀ t, Integrable (fun ω ↦ (f t (y t ω + δ • u t ω) +
      f t (y t ω - δ • u t ω)) / 2) P)
    {xStar : Euc d} (hxStar : xStar ∈ K)
    (hdist_int : ∀ t, Integrable (fun ω ↦ ‖y t ω - (1 - δ / r) • xStar‖ ^ 2) P) :
    ∫ ω, (∑ t ∈ range T,
      ((f t (y t ω + δ • u t ω) + f t (y t ω - δ • u t ω)) / 2 - f t xStar)) ∂P ≤
      2 * R * (d : ℝ) * L * Real.sqrt (T : ℝ) + (T : ℝ) * (3 * L + L * R / r) * δ := by
  let Kδ := (1 - δ / r) • K
  have hKδ_conv : Convex ℝ Kδ := hK_conv.smul _
  set yStar : Euc d := (1 - δ / r) • xStar
  have hyStar : yStar ∈ Kδ := ⟨xStar, hxStar, rfl⟩
  set η : ℝ := 2 * R / ((d : ℝ) * L * Real.sqrt (T : ℝ))
  have hR_pos : 0 < R := lt_of_lt_of_le hr hR
  have hd_pos : (0 : ℝ) < d := by positivity
  have hT_pos : (0 : ℝ) < T := by positivity
  have hη_pos : 0 < η := by positivity
  have hα_pos : 0 < δ / r := div_pos hδ0 hr
  have hα_lt1 : δ / r < 1 := (div_lt_one hr).mpr hδr
  have hKδ_sub_K : Kδ ⊆ K := by
    rintro _ ⟨k, hk, rfl⟩
    simpa using hK_conv hk (hK_in (mem_closedBall_self hr.le)) (by linarith) hα_pos.le (by ring)
  have hball_in_K {z : Euc d} (hz : z ∈ Kδ) : closedBall z δ ⊆ K := by
    obtain ⟨k, hk, rfl⟩ := hz
    intro p hp
    have hdist : ‖p - (1 - δ / r) • k‖ ≤ δ := by simpa [mem_closedBall, dist_eq_norm] using hp
    have hp_eq : p = (1 - δ / r) • k + (δ / r) • ((δ / r)⁻¹ • (p - (1 - δ / r) • k)) := by
      rw [smul_smul, mul_inv_cancel₀ hα_pos.ne', one_smul]; abel
    have hnorm : ‖(δ / r)⁻¹ • (p - (1 - δ / r) • k)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα_pos.le)]
      calc (δ / r)⁻¹ * ‖p - (1 - δ / r) • k‖ ≤ (δ / r)⁻¹ * δ :=
            mul_le_mul_of_nonneg_left hdist (inv_nonneg.mpr hα_pos.le)
        _ = r := by field_simp [hδ0.ne', hr.ne']
    rw [hp_eq]
    exact hK_conv hk (hK_in (mem_closedBall_zero_iff.mpr hnorm)) (by linarith) hα_pos.le (by ring)
  have hKδ_closed : IsClosed Kδ := by
    have hne : (1 - δ / r : ℝ) ≠ 0 := by linarith
    have heq : Kδ = (fun z : Euc d ↦ (1 - δ / r)⁻¹ • z) ⁻¹' K := by
      ext z; constructor
      · rintro ⟨k, hk, rfl⟩; simpa [smul_smul, inv_mul_cancel₀ hne] using hk
      · intro hz; exact ⟨(1 - δ / r)⁻¹ • z, hz, by simp [smul_smul, mul_inv_cancel₀ hne]⟩
    rw [heq]; exact hK_closed.preimage (continuous_id.const_smul (1 - δ / r)⁻¹)
  have hf_cont (t : ℕ) : ContinuousOn (f t) K := fun x hx ↦
    Metric.continuousWithinAt_iff.mpr fun ε hε ↦
      ⟨ε / L, div_pos hε hL, fun y hy hdist ↦ by
        rw [Real.dist_eq]; rw [dist_eq_norm] at hdist
        exact lt_of_le_of_lt (hf_lip t y hy x hx) ((lt_div_iff₀' hL).mp hdist)⟩
  have hf_bdd_K (t : ℕ) : ∃ C : ℝ, ∀ x ∈ K, |f t x| ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall (0 : Euc d) R).of_isClosed_subset hK_closed hK_out)
      |>.exists_bound_of_continuousOn (hf_cont t)
    exact ⟨C, fun x hx ↦ by simpa [Real.norm_eq_abs] using hC x hx⟩
  -- Key two-point bound: ‖g_t‖ ≤ d * L independently of δ!
  have hg_norm_le (t : ℕ) (ω : Ω) :
      ‖twoPointEst d (f t) δ (y t ω) (u t ω)‖ ≤ (d : ℝ) * L := by
    unfold twoPointEst
    have hp1 : y t ω + δ • u t ω ∈ K := hball_in_K (hy_mem t ω) (mem_closedBall.mpr (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le, hu_norm]; simp))
    have hp2 : y t ω - δ • u t ω ∈ K := hball_in_K (hy_mem t ω) (mem_closedBall.mpr (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg hδ0.le, hu_norm]; simp))
    have hdiff : |f t (y t ω + δ • u t ω) - f t (y t ω - δ • u t ω)| ≤ 2 * L * δ := by
      have := hf_lip t _ hp1 _ hp2
      have hsub : (y t ω + δ • u t ω) - (y t ω - δ • u t ω) = (2 * δ) • u t ω := by
        rw [two_mul, add_smul]; abel
      rw [hsub, norm_smul, Real.norm_of_nonneg (by positivity), hu_norm, mul_one] at this
      linarith
    rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, hu_norm,
      mul_one]
    calc ((d : ℝ) / (2 * δ)) * |f t (y t ω + δ • u t ω) - f t (y t ω - δ • u t ω)|
        ≤ ((d : ℝ) / (2 * δ)) * (2 * L * δ) := mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = (d : ℝ) * L := by field_simp [hδ0.ne']
  have hper_ogd (t : ℕ) (ω : Ω) :
      ⟪twoPointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ≤
        (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η) +
          (η / 2) * ((d : ℝ) * L) ^ 2 := by
    set g := twoPointEst d (f t) δ (y t ω) (u t ω)
    have hproj_sq := norm_sub_sq_proj_le (hy_mem (t + 1) ω) (hproj t ω) hKδ_conv hyStar
    have hexp : ‖(y t ω - η • g) - yStar‖ ^ 2 =
        ‖y t ω - yStar‖ ^ 2 - 2 * η * ⟪g, y t ω - yStar⟫ + η ^ 2 * ‖g‖ ^ 2 := by
      have hsub : (y t ω - η • g) - yStar = (y t ω - yStar) - η • g := by abel
      rw [hsub, norm_sub_sq_real, inner_smul_right, real_inner_comm (y t ω - yStar) g,
        norm_smul, Real.norm_of_nonneg hη_pos.le]; ring
    have hg_sq : ‖g‖ ^ 2 ≤ ((d : ℝ) * L) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg_norm_le t ω) 2
    have h1 : ⟪g, y t ω - yStar⟫ * (2 * η) ≤
        ‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2 + η ^ 2 * ((d : ℝ) * L) ^ 2 := by
      nlinarith [sq_nonneg η]
    calc ⟪g, y t ω - yStar⟫
        ≤ (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2 +
            η ^ 2 * ((d : ℝ) * L) ^ 2) / (2 * η) := (le_div_iff₀ (by linarith)).mpr h1
      _ = (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η) +
            (η / 2) * ((d : ℝ) * L) ^ 2 := by field_simp [hη_pos.ne']
  have hsmooth_int (t : ℕ) {z : Euc d} (hz : z ∈ Kδ) :
      Integrable (fun v ↦ f t (z + δ • v)) (unifBall d) := by
    obtain ⟨C, hC⟩ := hf_bdd_K t
    have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
    refine (integrable_const C).mono' ?_ ?_
    · have hc : ContinuousOn (fun v : Euc d ↦ f t (z + δ • v)) (ball 0 1) :=
        (hf_cont t).comp (continuousOn_const.add (continuousOn_id.const_smul δ))
          fun v hv ↦ hball_in_K hz (mem_closedBall.mpr (by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
            have := (mem_ball_zero_iff.mp hv).le; nlinarith))
      have h := hc.aestronglyMeasurable (μ := unifBall d) measurableSet_ball
      rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
    · filter_upwards [hae] with v hv
      rw [Real.norm_eq_abs]
      exact hC _ (hball_in_K hz (mem_closedBall.mpr (by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
        have := (mem_ball_zero_iff.mp hv).le; nlinarith)))
  have hsmooth_diff (t : ℕ) {z : Euc d} (hz : z ∈ Kδ) :
      |smoothedLoss d (f t) δ z - f t z| ≤ L * δ := by
    have hsub : smoothedLoss d (f t) δ z - f t z =
        ∫ v, (f t (z + δ • v) - f t z) ∂(unifBall d) := by
      unfold smoothedLoss
      rw [integral_sub (hsmooth_int t hz) (integrable_const _), integral_const]; simp
    rw [hsub]
    have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
    calc |∫ v, (f t (z + δ • v) - f t z) ∂(unifBall d)|
        ≤ ∫ v, |f t (z + δ • v) - f t z| ∂(unifBall d) := abs_integral_le_integral_abs
      _ ≤ ∫ _v, L * δ ∂(unifBall d) :=
          integral_mono_ae ((hsmooth_int t hz).sub (integrable_const _)).abs (integrable_const _)
            (by filter_upwards [hae] with v hv
                have hp := hball_in_K hz (mem_closedBall.mpr (by
                  rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ v, Real.norm_of_nonneg hδ0.le]
                  exact mul_le_of_le_one_right hδ0.le (mem_ball_zero_iff.mp hv).le))
                calc |f t (z + δ • v) - f t z| ≤ L * ‖(z + δ • v) - z‖ :=
                      hf_lip t _ hp z (hKδ_sub_K hz)
                  _ = L * (δ * ‖v‖) := by
                      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
                  _ ≤ L * δ := by
                      have hv1 : ‖v‖ ≤ 1 := (mem_ball_zero_iff.mp hv).le
                      exact mul_le_mul_of_nonneg_left (by nlinarith [hδ0]) hL.le)
      _ = L * δ := by simp
  have hbias_round (t : ℕ) (ω : Ω) :
      (f t (y t ω + δ • u t ω) + f t (y t ω - δ • u t ω)) / 2 - f t xStar ≤
        (smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) +
          (3 * L + L * R / r) * δ := by
    have hp1 := hball_in_K (hy_mem t ω) (mem_closedBall.mpr (by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ (u t ω),
        Real.norm_of_nonneg hδ0.le, hu_norm]; simp))
    have hp2 := hball_in_K (hy_mem t ω) (mem_closedBall.mpr (by
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul δ (u t ω),
        Real.norm_of_nonneg hδ0.le, hu_norm]; simp))
    have h1 : f t (y t ω + δ • u t ω) - f t (y t ω) ≤ L * δ :=
      (le_abs_self _).trans ((hf_lip t _ hp1 _ (hKδ_sub_K (hy_mem t ω))).trans_eq (by
        rw [add_sub_cancel_left, norm_smul δ (u t ω), Real.norm_of_nonneg hδ0.le,
          hu_norm, mul_one]))
    have h2 : f t (y t ω - δ • u t ω) - f t (y t ω) ≤ L * δ :=
      (le_abs_self _).trans ((hf_lip t _ hp2 _ (hKδ_sub_K (hy_mem t ω))).trans_eq (by
        rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ0.le,
          hu_norm, mul_one]))
    have h3 : f t (y t ω) - smoothedLoss d (f t) δ (y t ω) ≤ L * δ := by
      linarith [(abs_le.mp (hsmooth_diff t (hy_mem t ω))).1]
    have h4 : smoothedLoss d (f t) δ yStar - f t yStar ≤ L * δ := by
      linarith [(abs_le.mp (hsmooth_diff t hyStar)).2]
    have h5 : f t yStar - f t xStar ≤ L * R / r * δ := by
      calc _ ≤ |f t yStar - f t xStar| := le_abs_self _
        _ ≤ L * ‖yStar - xStar‖ := hf_lip t _ (hKδ_sub_K hyStar) _ hxStar
        _ = L * ((δ / r) * ‖xStar‖) := by
            have : yStar - xStar = -(δ / r) • xStar := by
              dsimp [yStar]; rw [sub_smul, one_smul, neg_smul]; abel
            rw [this, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hα_pos]
        _ ≤ L * ((δ / r) * R) := by
            have := mem_closedBall_zero_iff.mp (hK_out hxStar); gcongr
        _ = L * R / r * δ := by ring
    linarith
  have hinner_int (t : ℕ) :
      Integrable (fun ω ↦ ⟪twoPointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫) P := by
    refine (integrable_const (((d : ℝ) * L) * (2 * R))).mono'
      ((hg_int t).aestronglyMeasurable.inner
        (((hy_meas t).sub stronglyMeasurable_const).mono (ℱ.le t)).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
    have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul (hg_norm_le t ω) (by linarith [norm_sub_le (y t ω) yStar]) (norm_nonneg _)
        (by positivity))
  have hsmooth_int_ω (t : ℕ) :
      Integrable (fun ω ↦ smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) P := by
    obtain ⟨C, hC⟩ := hf_bdd_K t
    have hcont_sm : ContinuousOn (smoothedLoss d (f t) δ) Kδ := fun z hz ↦
      Metric.continuousWithinAt_iff.mpr fun ε hε ↦
        ⟨ε / L, div_pos hε hL, fun w hw hdw ↦ by
          rw [Real.dist_eq]; unfold smoothedLoss
          rw [← integral_sub (hsmooth_int t hw) (hsmooth_int t hz)]
          have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
          calc |∫ v, (f t (w + δ • v) - f t (z + δ • v)) ∂(unifBall d)|
              ≤ ∫ v, |f t (w + δ • v) - f t (z + δ • v)| ∂(unifBall d) :=
                  abs_integral_le_integral_abs
            _ ≤ ∫ _v, L * ‖w - z‖ ∂(unifBall d) :=
                integral_mono_ae ((hsmooth_int t hw).sub (hsmooth_int t hz)).abs
                  (integrable_const _)
                  (by filter_upwards [hae] with v hv
                      have h1 := hball_in_K hw (mem_closedBall.mpr (by
                        rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ v,
                          Real.norm_of_nonneg hδ0.le]
                        exact mul_le_of_le_one_right hδ0.le (mem_ball_zero_iff.mp hv).le))
                      have h2 := hball_in_K hz (mem_closedBall.mpr (by
                        rw [dist_eq_norm, add_sub_cancel_left, norm_smul δ v,
                          Real.norm_of_nonneg hδ0.le]
                        exact mul_le_of_le_one_right hδ0.le (mem_ball_zero_iff.mp hv).le))
                      exact (hf_lip t _ h1 _ h2).trans_eq (by rw [add_sub_add_right_eq_sub]))
            _ = L * ‖w - z‖ := by simp
            _ < ε := by rw [dist_eq_norm] at hdw; exact (lt_div_iff₀' hL).mp hdw⟩
    refine (integrable_const (2 * max 0 C)).mono' ?_ (Eventually.of_forall fun ω ↦ ?_)
    · have hae_Kδ : ∀ᵐ ω ∂P, y t ω ∈ Kδ := Eventually.of_forall (hy_mem t)
      have hmeas_sm : AEStronglyMeasurable (fun ω ↦ smoothedLoss d (f t) δ (y t ω)) P := by
        have hmap_ae : ∀ᵐ z ∂(P.map (y t)), z ∈ Kδ :=
          (ae_map_iff (p := fun z ↦ z ∈ Kδ) ((hy_meas t).mono (ℱ.le t)).aemeasurable
            hKδ_closed.measurableSet).mpr hae_Kδ
        have hsm_map : AEStronglyMeasurable (smoothedLoss d (f t) δ) (P.map (y t)) := by
          have h := hcont_sm.aestronglyMeasurable (μ := P.map (y t)) hKδ_closed.measurableSet
          rwa [Measure.restrict_eq_self_of_ae_mem hmap_ae] at h
        exact hsm_map.comp_aemeasurable ((hy_meas t).mono (ℱ.le t)).aemeasurable
      exact hmeas_sm.sub aestronglyMeasurable_const
    · have hbd (z : Euc d) (hz : z ∈ Kδ) : |smoothedLoss d (f t) δ z| ≤ max 0 C := by
        have hae : ∀ᵐ v ∂(unifBall d), v ∈ ball (0 : Euc d) 1 := ae_mem_ball_unifBall d
        calc |∫ v, f t (z + δ • v) ∂(unifBall d)|
            ≤ ∫ v, |f t (z + δ • v)| ∂(unifBall d) := abs_integral_le_integral_abs
          _ ≤ ∫ _v, max 0 C ∂(unifBall d) :=
              integral_mono_ae (hsmooth_int t hz).abs (integrable_const _)
                (by filter_upwards [hae] with v hv
                    exact (hC _ (hball_in_K hz (mem_closedBall.mpr (by
                      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hδ0.le]
                      have := (mem_ball_zero_iff.mp hv).le; nlinarith)))).trans (le_max_right _ _))
          _ = max 0 C := by simp
      rw [Real.norm_eq_abs]
      exact (abs_sub _ _).trans (by linarith [hbd _ (hy_mem t ω), hbd _ hyStar])
  have htower (t : ℕ) :
      ∫ ω, (smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) ∂P ≤
        ∫ ω, ⟪twoPointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ∂P := by
    have hce_inner : P[fun ω ↦ ⟪twoPointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ | ℱ t] =ᵐ[P]
        fun ω ↦ ⟪smoothedGrad d (f t) δ (y t ω), y t ω - yStar⟫ := by
      have hcoord (j : Fin d) :
          P[fun ω ↦ (y t ω - yStar) j * (twoPointEst d (f t) δ (y t ω) (u t ω)) j | ℱ t] =ᵐ[P]
          fun ω ↦ (y t ω - yStar) j * (smoothedGrad d (f t) δ (y t ω)) j := by
        have hmeas_j : StronglyMeasurable[ℱ t] (fun ω ↦ (y t ω - yStar) j) :=
          (EuclideanSpace.proj j).continuous.comp_stronglyMeasurable
            ((hy_meas t).sub stronglyMeasurable_const)
        have hint_j : Integrable (fun ω ↦ (twoPointEst d (f t) δ (y t ω) (u t ω)) j) P :=
          (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).integrable_comp (hg_int t)
        have hbdd_j : ∀ᵐ ω ∂P, ‖(y t ω - yStar) j‖ ≤ 2 * R := Eventually.of_forall fun ω ↦ by
          have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
          have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
          exact (PiLp.norm_apply_le _ j).trans (by linarith [norm_sub_le (y t ω) yStar])
        have hprod_int : Integrable
            (fun ω ↦ (y t ω - yStar) j * (twoPointEst d (f t) δ (y t ω) (u t ω)) j) P :=
          (integrable_const ((2 * R) * ((d : ℝ) * L))).mono'
            (((hmeas_j.mono (ℱ.le t)).aestronglyMeasurable).mul hint_j.aestronglyMeasurable)
            (Eventually.of_forall fun ω ↦ by
              rw [norm_mul]
              have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
              have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
              exact mul_le_mul
                ((PiLp.norm_apply_le _ j).trans (by linarith [norm_sub_le (y t ω) yStar]))
                ((PiLp.norm_apply_le _ j).trans (hg_norm_le t ω)) (norm_nonneg _)
                (by positivity : 0 ≤ 2 * R))
        have hpull := condExp_mul_of_stronglyMeasurable_left hmeas_j hprod_int hint_j
        have hcomm := (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).comp_condExp_comm
          (m := ℱ t) (hg_int t)
        filter_upwards [hpull, hcomm, hcond t] with ω hp hcm hc
        calc P[fun ω' ↦ (y t ω' - yStar) j * (twoPointEst d (f t) δ (y t ω') (u t ω')) j | ℱ t] ω
            = (y t ω - yStar) j *
                P[fun ω' ↦ (twoPointEst d (f t) δ (y t ω') (u t ω')) j | ℱ t] ω := hp
          _ = (y t ω - yStar) j *
                (EuclideanSpace.proj j : Euc d →L[ℝ] ℝ)
                  (P[fun ω' ↦ twoPointEst d (f t) δ (y t ω') (u t ω') | ℱ t] ω) := by
              congr 1; exact hcm.symm
          _ = (y t ω - yStar) j * (smoothedGrad d (f t) δ (y t ω)) j := by rw [hc]; rfl
      have hsum_eq (v w : Euc d) : ⟪v, w⟫ = ∑ j : Fin d, w j * v j := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]; simp [dotProduct, mul_comm]
      have hce_sum :
          P[fun ω ↦ ∑ j : Fin d, (y t ω - yStar) j *
              (twoPointEst d (f t) δ (y t ω) (u t ω)) j | ℱ t] =ᵐ[P]
          fun ω ↦ ∑ j : Fin d,
            P[fun ω' ↦ (y t ω' - yStar) j *
              (twoPointEst d (f t) δ (y t ω') (u t ω')) j | ℱ t] ω := by
        have h := condExp_finsetSum (μ := P) (s := (univ : Finset (Fin d)))
          (f := fun j ω ↦ (y t ω - yStar) j * (twoPointEst d (f t) δ (y t ω) (u t ω)) j)
          (fun j _ ↦
            (integrable_const ((2 * R) * ((d : ℝ) * L))).mono'
              ((((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).continuous.comp_stronglyMeasurable
                ((hy_meas t).sub stronglyMeasurable_const)).mono (ℱ.le t)).aestronglyMeasurable.mul
                ((EuclideanSpace.proj j : Euc d →L[ℝ] ℝ).integrable_comp
                  (hg_int t)).aestronglyMeasurable)
              (Eventually.of_forall fun ω ↦ by
                rw [norm_mul]
                have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem t ω)))
                have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
                exact mul_le_mul
                  ((PiLp.norm_apply_le _ j).trans (by linarith [norm_sub_le (y t ω) yStar]))
                  ((PiLp.norm_apply_le _ j).trans (hg_norm_le t ω)) (norm_nonneg _)
                  (by positivity)))
          (ℱ t)
        filter_upwards [h] with ω hω
        have hl : (∑ j : Fin d, fun ω ↦ (y t ω - yStar) j *
            (twoPointEst d (f t) δ (y t ω) (u t ω)) j) =
            fun ω ↦ ∑ j : Fin d, (y t ω - yStar) j *
              (twoPointEst d (f t) δ (y t ω) (u t ω)) j := by
          ext ω'; simp
        rw [hl] at hω
        simpa [Finset.sum_apply] using hω
      simp_rw [hsum_eq]
      filter_upwards [hce_sum, (eventually_all_finset univ).mpr fun j _ ↦ hcoord j] with ω hs hj
      rw [hs]; exact sum_congr rfl fun j _ ↦ hj j (mem_univ j)
    have hgrad_int : Integrable (fun ω ↦ ⟪smoothedGrad d (f t) δ (y t ω), y t ω - yStar⟫) P :=
      integrable_condExp.congr hce_inner
    have hrhs_eq : ∫ ω, ⟪twoPointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ∂P =
        ∫ ω, ⟪smoothedGrad d (f t) δ (y t ω), y t ω - yStar⟫ ∂P := by
      rw [← integral_condExp (ℱ.le t), integral_congr_ae hce_inner]
    rw [hrhs_eq]
    refine integral_mono (hsmooth_int_ω t) hgrad_int
      fun ω ↦ fkm_smoothed_subgradient_le hd hK_conv hK_in hr hδ0 hδr (hf_conv t) (hf_cont t)
        (hy_mem t ω) hyStar
  have hround (t : ℕ) :
      ∫ ω, ((f t (y t ω + δ • u t ω) + f t (y t ω - δ • u t ω)) / 2 - f t xStar) ∂P ≤
        (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) / (2 * η) +
          (η / 2) * ((d : ℝ) * L) ^ 2 + (3 * L + L * R / r) * δ := by
    have hdd : Integrable (fun ω ↦ (‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η)) P :=
      ((hdist_int t).sub (hdist_int (t + 1))).div_const _
    calc _ ≤ ∫ ω, ((smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) +
            (3 * L + L * R / r) * δ) ∂P :=
          integral_mono ((hreg_int t).sub (integrable_const _))
            ((hsmooth_int_ω t).add (integrable_const _)) (hbias_round t)
      _ = (∫ ω, (smoothedLoss d (f t) δ (y t ω) - smoothedLoss d (f t) δ yStar) ∂P) +
            (3 * L + L * R / r) * δ := by
          rw [integral_add (hsmooth_int_ω t) (integrable_const _), integral_const]; simp
      _ ≤ (∫ ω, ⟪twoPointEst d (f t) δ (y t ω) (u t ω), y t ω - yStar⟫ ∂P) +
            (3 * L + L * R / r) * δ := add_le_add (htower t) le_rfl
      _ ≤ (∫ ω, ((‖y t ω - yStar‖ ^ 2 - ‖y (t + 1) ω - yStar‖ ^ 2) / (2 * η) +
            (η / 2) * ((d : ℝ) * L) ^ 2) ∂P) + (3 * L + L * R / r) * δ :=
          add_le_add
            (integral_mono (hinner_int t) (hdd.add (integrable_const _)) (hper_ogd t)) le_rfl
      _ = (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) / (2 * η) +
            (η / 2) * ((d : ℝ) * L) ^ 2 + (3 * L + L * R / r) * δ := by
          rw [integral_add hdd (integrable_const _), integral_div,
            integral_sub (hdist_int t) (hdist_int (t + 1)), integral_const]; simp
  have hsum_int : ∀ t ∈ range T,
      Integrable (fun ω ↦ (f t (y t ω + δ • u t ω) + f t (y t ω - δ • u t ω)) / 2 - f t xStar) P :=
    fun t _ ↦ (hreg_int t).sub (integrable_const _)
  rw [integral_finsetSum (range T) hsum_int]
  have htel_bd : ∑ t ∈ range T,
      ((∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) / (2 * η) +
        (η / 2) * ((d : ℝ) * L) ^ 2 + (3 * L + L * R / r) * δ) ≤
      2 * R ^ 2 / η + (η / 2) * (T : ℝ) * ((d : ℝ) * L) ^ 2 +
        (T : ℝ) * (3 * L + L * R / r) * δ := by
    rw [sum_add_distrib, sum_add_distrib, ← sum_div]
    have htel : ∑ t ∈ range T, (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) =
        ∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P := by
      have ht := Finset.sum_range_sub (fun t ↦ ∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P) T
      have hneg : ∑ t ∈ range T,
          (∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) =
          -(∑ t ∈ range T,
            (∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P)) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun t _ ↦ by ring
      rw [hneg, ht]; ring
    have h0_le : ∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P ≤ 4 * R ^ 2 :=
      (integral_mono (hdist_int 0) (integrable_const (4 * R ^ 2)) fun ω ↦ by
        have h1 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K (hy_mem 0 ω)))
        have h2 := mem_closedBall_zero_iff.mp (hK_out (hKδ_sub_K hyStar))
        have htri : ‖y 0 ω - yStar‖ ≤ 2 * R := by linarith [norm_sub_le (y 0 ω) yStar]
        nlinarith [norm_nonneg (y 0 ω - yStar)]).trans_eq (by simp)
    have hT_nn : 0 ≤ ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    rw [htel, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
    have hdiv : (∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P) / (2 * η) ≤
        2 * R ^ 2 / η :=
      (div_le_div_of_nonneg_right
        (by linarith : ∫ ω, ‖y 0 ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y T ω - yStar‖ ^ 2 ∂P ≤ 4 * R ^ 2)
        (by positivity : 0 ≤ 2 * η)).trans_eq (by field_simp [hη_pos.ne']; ring)
    linarith
  have hη_val : 2 * R ^ 2 / η + (η / 2) * (T : ℝ) * ((d : ℝ) * L) ^ 2 =
      2 * R * (d : ℝ) * L * Real.sqrt (T : ℝ) := by
    dsimp [η]
    have hsr : Real.sqrt (T : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hT_pos).ne'
    have hT_eq : (T : ℝ) = Real.sqrt (T : ℝ) ^ 2 := (Real.sq_sqrt hT_pos.le).symm
    field_simp [hR_pos.ne', hd_pos.ne', hL.ne', hsr]
    nlinarith [hT_eq]
  calc _ ≤ ∑ t ∈ range T,
          ((∫ ω, ‖y t ω - yStar‖ ^ 2 ∂P - ∫ ω, ‖y (t + 1) ω - yStar‖ ^ 2 ∂P) / (2 * η) +
            (η / 2) * ((d : ℝ) * L) ^ 2 + (3 * L + L * R / r) * δ) :=
        sum_le_sum fun t _ ↦ hround t
    _ ≤ 2 * R ^ 2 / η + (η / 2) * (T : ℝ) * ((d : ℝ) * L) ^ 2 +
          (T : ℝ) * (3 * L + L * R / r) * δ := htel_bd
    _ = 2 * R * (d : ℝ) * L * Real.sqrt (T : ℝ) + (T : ℝ) * (3 * L + L * R / r) * δ := by
        rw [hη_val]

end BCORegret

end BCOWrapper

end OptimizationDynamics.OnlineLearning
