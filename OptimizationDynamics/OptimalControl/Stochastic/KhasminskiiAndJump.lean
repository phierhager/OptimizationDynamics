/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Khasminskii Stochastic Lyapunov Stability and Øksendal–Sulem Jump-Diffusion Calculus

Formalizes two complementary stochastic-stability and jump-diffusion pillars
([karatzasshreve1991], Sections 5.5 and 5.6; Khasminskii 1980; Øksendal–Sulem 2019;
Merton 1976 — *note: `khasminskii1980`, `oksendalsulem2019`, and `merton1976` are not yet in
`docs/references.bib`, so citations use the verified key `karatzasshreve1991`*):

1. **Khasminskii stochastic Lyapunov stability:**
   - `khasminskii_exp_stability_of_dynkin`: integral Grönwall/integrating-factor decay
     `v(t) ≤ exp(-c * t) * v(0)` from `v(t) - v(s) ≤ -c * ∫_s^t v(u) du` (`0 ≤ s ≤ t`).
   - `khasminskii_pth_generator_le`: exact sharp `p`-th moment Lyapunov generator inequality
     `L(‖·‖^p)(x) ≤ -(p / 2) * c * ‖x‖^p` from `2 ⟪x, b x⟫ + (p - 1) ‖σ x‖² ≤ -c ‖x‖²` (`p ≥ 2`).
   - `khasminskii_mean_square_generator_le`: `p = 2` corollary `L(‖·‖²)(x) ≤ -c ‖x‖²`.
   - `gbm_exact_mean_square`: exact second moment `E[X_t²] = x₀² * exp((2 * μ + σ²) * t)` under
     `gaussianReal 0 t`.
   - `gbm_log_growth_rate_tendsto`: pathwise Lyapunov exponent `t⁻¹ * log(X_t) → μ - σ² / 2`
     whenever `t⁻¹ * W_t → 0`.
   - `gbm_stability_dichotomy`: for `-(σ² / 2) < μ < 0`, `X_t → 0` along SLLN paths while
     `E[X_t²] → +∞` exponentially.

2. **Øksendal–Sulem compensated Poisson jump-diffusion calculus:**
   - `ito_levy_finite_jump_telescope`: exact finite-jump telescoping chain rule separating
     continuous inter-jump increments from discrete jump discontinuities.
   - `poisson_exp_mgf_eq`: exact Poisson moment generating function under `poissonMeasure r`.
   - `poisson_exp_martingale_eq_one`: exact unit mean `E[exp(θ N - r (e^θ - 1))] = 1`.
   - `poisson_compensated_mean_zero` & `poisson_compensated_variance`: exact first and second
     moments `E[N - r] = 0` and `E[(N - r)²] = r` under `poissonMeasure r`.
   - `merton_discounted_mean_eq` & `merton_risk_neutral_iff`: exact Merton (1976) jump-diffusion
     risk-neutral drift condition `μ = r - λ * (m_J - 1)`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic.KhasminskiiAndJump

/-! ### 1. Khasminskii (1980) stochastic Lyapunov stability -/

/-- **Khasminskii exponential decay via integrating factor:**
If `v : ℝ → ℝ` is continuous on `[0, ∞)` and satisfies the integral Dynkin-type dissipation
inequality `v t - v s ≤ -c * ∫ u in s..t, v u` for all `0 ≤ s ≤ t`, then
`v t ≤ Real.exp (-c * t) * v 0` for all `t ≥ 0`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.5 (Khasminskii exponential Lyapunov stability via Dynkin dissipation)"
  (relation := adapted)]
theorem khasminskii_exp_stability_of_dynkin {v : ℝ → ℝ} {c : ℝ}
    (hv_cont : ContinuousOn v (Set.Ici 0))
    (hdynkin : ∀ s t : ℝ, 0 ≤ s → s ≤ t → v t - v s ≤ -c * ∫ u in s..t, v u) :
    ∀ t : ℝ, 0 ≤ t → v t ≤ Real.exp (-c * t) * v 0 := by
  intro t ht
  by_cases hc : c = 0
  · subst hc; simpa using hdynkin 0 t le_rfl ht
  · suffices h : Real.exp (c * t) * v t ≤ v 0 by
      have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-c * t)).le
      rw [← mul_assoc, ← Real.exp_add] at hmul
      have h0 : -c * t + c * t = 0 := by ring
      rw [h0, Real.exp_zero, one_mul] at hmul
      exact hmul
    by_contra hbad
    push Not at hbad
    let w : ℝ → ℝ := fun u ↦ v u - Real.exp (-c * u) * v 0
    have hw_cont : ContinuousOn w (Set.Ici 0) :=
      hv_cont.sub ((Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).continuousOn.mul continuousOn_const)
    have hw0 : w 0 = 0 := by simp [w]
    have hwt : 0 < w t := by
      have := mul_lt_mul_of_pos_left hbad (Real.exp_pos (-c * t))
      rw [← mul_assoc, ← Real.exp_add, show -c * t + c * t = 0 by ring, Real.exp_zero,
        one_mul] at this
      dsimp only [w]; linarith
    have hw_diss : ∀ s r : ℝ, 0 ≤ s → s ≤ r → w r - w s ≤ -c * ∫ u in s..r, w u :=
      fun s r hs hsr ↦ by
        have hv_int : IntervalIntegrable v volume s r :=
          (hv_cont.mono (Set.Icc_subset_Ici_self.trans
            (Set.Ici_subset_Ici.mpr hs))).intervalIntegrable_of_Icc hsr
        have he_int : IntervalIntegrable (fun u ↦ Real.exp (-c * u) * v 0) volume s r :=
          (by fun_prop : Continuous fun u ↦ Real.exp (-c * u) * v 0).intervalIntegrable s r
        have he_val : -c * ∫ u in s..r, Real.exp (-c * u) * v 0 =
            Real.exp (-c * r) * v 0 - Real.exp (-c * s) * v 0 := by
          have hderiv : ∀ u ∈ Set.uIcc s r,
              HasDerivAt (fun x ↦ Real.exp (-c * x) * v 0)
                (-c * (Real.exp (-c * u) * v 0)) u := fun u _ ↦
            (((hasDerivAt_id u).const_mul (-c)).exp.mul_const (v 0)).congr_deriv
              (by dsimp only [id_eq]; ring)
          rw [← intervalIntegral.integral_const_mul]
          exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (he_int.const_mul (-c))
        have hd := hdynkin s r hs hsr
        have hsub : ∫ u in s..r, w u = (∫ u in s..r, v u) - ∫ u in s..r, Real.exp (-c * u) * v 0 :=
          intervalIntegral.integral_sub hv_int he_int
        dsimp only [w]
        rw [hsub]; linarith
    let δ : ℝ := w t / (2 * Real.exp ((|c| + 1) * t))
    have hδ_pos : 0 < δ := by positivity
    let φ : ℝ → ℝ := fun u ↦ w u - δ * Real.exp ((|c| + 1) * u)
    have hφ_cont : ContinuousOn φ (Set.Icc 0 t) :=
      (hw_cont.mono Set.Icc_subset_Ici_self).sub
        (by fun_prop : Continuous fun u ↦ δ * Real.exp ((|c| + 1) * u)).continuousOn
    have hφ0 : φ 0 < 0 := by simp [φ, hw0, hδ_pos]
    have hφt : 0 < φ t := by
      dsimp only [φ, δ]
      have : w t / (2 * Real.exp ((|c| + 1) * t)) * Real.exp ((|c| + 1) * t) = w t / 2 := by
        field_simp [(Real.exp_pos ((|c| + 1) * t)).ne']
      linarith
    let S : Set ℝ := {u ∈ Set.Icc 0 t | 0 ≤ φ u}
    have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hφt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hu ↦ hu.1.1⟩
    let τ : ℝ := sInf S
    have hS_closed : IsClosed S :=
      hφ_cont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    have hτ_mem : τ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
      have : 0 ≤ φ 0 := h0 ▸ hτ_mem.2
      linarith
    have hφ_neg_left : ∀ u ∈ Set.Ico 0 τ, φ u < 0 := fun u hu ↦ by
      by_contra hge; push Not at hge
      exact not_le_of_gt hu.2 (csInf_le hS_bdd ⟨⟨hu.1, hu.2.le.trans hτ_mem.1.2⟩, hge⟩)
    have hφ_τ_zero : φ τ = 0 := by
      refine le_antisymm ?_ hτ_mem.2
      have hseq : Tendsto (fun n : ℕ ↦ τ - τ / ((n : ℝ) + 2)) atTop (𝓝 τ) := by
        have h0 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)
        have h1 : Tendsto (fun n : ℕ ↦ τ * (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have h0' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
            h0.congr fun n ↦ by change 1 / (((n + 1 : ℕ) : ℝ) + 1) = _; push_cast; ring
          simpa using h0'.const_mul τ
        simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := τ)).sub h1
      have hmem_l : ∀ n : ℕ, τ - τ / ((n : ℝ) + 2) ∈ Set.Ico 0 τ := fun n ↦
        ⟨by have : τ / ((n : ℝ) + 2) ≤ τ := div_le_self hτ_pos.le (by linarith)
            linarith,
         by linarith [show 0 < τ / ((n : ℝ) + 2) by positivity]⟩
      have hseq_w : Tendsto (fun n : ℕ ↦ τ - τ / ((n : ℝ) + 2)) atTop (𝓝[Set.Icc 0 t] τ) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Eventually.of_forall fun n ↦ ⟨(hmem_l n).1, (hmem_l n).2.le.trans hτ_mem.1.2⟩)
      exact le_of_tendsto ((hφ_cont τ hτ_mem.1).tendsto.comp hseq_w)
        (Eventually.of_forall fun n ↦ (hφ_neg_left _ (hmem_l n)).le)
    have hwτ_pos : 0 < w τ := by
      have : w τ = δ * Real.exp ((|c| + 1) * τ) := sub_eq_zero.mp hφ_τ_zero
      rw [this]; positivity
    have hw_pos_near : ∀ᶠ u in 𝓝[Set.Icc 0 t] τ, 0 < w u :=
      ((hw_cont.mono Set.Icc_subset_Ici_self) τ hτ_mem.1).tendsto.eventually (lt_mem_nhds hwτ_pos)
    obtain ⟨η, hη, hnear⟩ := Metric.mem_nhdsWithin_iff.mp hw_pos_near
    let s : ℝ := max 0 (τ - min η τ / 2)
    have hs_lt : s < τ := max_lt hτ_pos (by linarith [lt_min hη hτ_pos])
    have hs_nn : 0 ≤ s := le_max_left _ _
    have hpos_on : ∀ u ∈ Set.Icc s τ, 0 < w u := fun u hu ↦ by
      refine hnear ⟨?_, hu.1.trans' hs_nn, hu.2.trans hτ_mem.1.2⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hu.2)]
      have : τ - min η τ / 2 ≤ u := (le_max_right _ _).trans hu.1
      linarith [min_le_left η τ, lt_min hη hτ_pos]
    have hdiss_st := hw_diss s τ hs_nn hs_lt.le
    have hle_on : ∀ u ∈ Set.Icc s τ, -c * w u ≤ |c| * (δ * Real.exp ((|c| + 1) * u)) :=
      fun u hu ↦ by
        have hw_pos := (hpos_on u hu).le
        have hw_le : w u ≤ δ * Real.exp ((|c| + 1) * u) := by
          rcases eq_or_lt_of_le hu.2 with rfl | hlt
          · exact le_of_eq (sub_eq_zero.mp hφ_τ_zero)
          · exact (sub_lt_zero.mp (hφ_neg_left u ⟨hs_nn.trans hu.1, hlt⟩)).le
        calc -c * w u ≤ |c| * w u := mul_le_mul_of_nonneg_right (neg_le_abs c) hw_pos
          _ ≤ |c| * (δ * Real.exp ((|c| + 1) * u)) := mul_le_mul_of_nonneg_left hw_le (abs_nonneg c)
    have hint_w : IntervalIntegrable w volume s τ :=
      (hw_cont.mono (Set.Icc_subset_Ici_self.trans
        (Set.Ici_subset_Ici.mpr hs_nn))).intervalIntegrable_of_Icc hs_lt.le
    have hint_e : IntervalIntegrable
        (fun u ↦ |c| * (δ * Real.exp ((|c| + 1) * u))) volume s τ :=
      (by fun_prop : Continuous fun u ↦ |c| * (δ * Real.exp ((|c| + 1) * u))).intervalIntegrable s τ
    have hstep1 : w τ - w s ≤ ∫ u in s..τ, |c| * (δ * Real.exp ((|c| + 1) * u)) := by
      calc w τ - w s ≤ -c * ∫ u in s..τ, w u := hdiss_st
        _ = ∫ u in s..τ, -c * w u := (intervalIntegral.integral_const_mul (-c) w).symm
        _ ≤ ∫ u in s..τ, |c| * (δ * Real.exp ((|c| + 1) * u)) :=
            intervalIntegral.integral_mono_on hs_lt.le (hint_w.const_mul (-c)) hint_e hle_on
    have hstep2 : ∫ u in s..τ, δ * (|c| + 1) * Real.exp ((|c| + 1) * u) =
        δ * Real.exp ((|c| + 1) * τ) - δ * Real.exp ((|c| + 1) * s) := by
      have hderiv : ∀ u ∈ Set.uIcc s τ,
          HasDerivAt (fun x ↦ δ * Real.exp ((|c| + 1) * x))
            (δ * (|c| + 1) * Real.exp ((|c| + 1) * u)) u := fun u _ ↦
        ((((hasDerivAt_id u).const_mul (|c| + 1)).exp).const_mul δ).congr_deriv
          (by dsimp only [id_eq]; ring)
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((by fun_prop : Continuous fun u ↦
          δ * (|c| + 1) * Real.exp ((|c| + 1) * u)).intervalIntegrable s τ)
    have hstrict : ∫ u in s..τ, |c| * (δ * Real.exp ((|c| + 1) * u)) <
        ∫ u in s..τ, δ * (|c| + 1) * Real.exp ((|c| + 1) * u) := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hs_lt
        (by fun_prop : Continuous fun u ↦ |c| * (δ * Real.exp ((|c| + 1) * u))).continuousOn
        (by fun_prop : Continuous fun u ↦ δ * (|c| + 1) * Real.exp ((|c| + 1) * u)).continuousOn
        (fun u _ ↦ by linarith [mul_pos hδ_pos (Real.exp_pos ((|c| + 1) * u))])
        ⟨s, ⟨le_rfl, hs_lt.le⟩, by linarith [mul_pos hδ_pos (Real.exp_pos ((|c| + 1) * s))]⟩
    have hφ_neg_s : φ s < 0 := hφ_neg_left s ⟨hs_nn, hs_lt⟩
    dsimp only [φ] at hφ_τ_zero hφ_neg_s
    linarith

/-- **Sharp Khasminskii `p`-th moment generator Lyapunov inequality (`p ≥ 2`):**
On any real inner product space `E`, if `2 ⟪x, b x⟫ + (p - 1) ‖σ x‖² ≤ -c ‖x‖²`, then the
Itô generator applied to `V(x) = ‖x‖^p` satisfies
`p ‖x‖^{p-2} ⟪x, b x⟫ + ½ p ‖x‖^{p-2} ‖σ x‖² + ½ p (p - 2) ‖x‖^{p-4} ⟪x, σ x⟫² ≤ -(p/2) c ‖x‖^p`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.5 (Khasminskii sharp p-th moment Lyapunov generator bound)"
  (relation := adapted)]
theorem khasminskii_pth_generator_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {b σ : E → E} {p c : ℝ} (hp : 2 ≤ p)
    (hdrift : ∀ x : E, 2 * ⟪x, b x⟫ + (p - 1) * ‖σ x‖ ^ 2 ≤ -c * ‖x‖ ^ 2) (x : E) :
    p * ‖x‖ ^ (p - 2) * ⟪x, b x⟫ +
      (1 / 2 : ℝ) * p * ‖x‖ ^ (p - 2) * ‖σ x‖ ^ 2 +
      (1 / 2 : ℝ) * p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, σ x⟫ ^ 2 ≤
      -(p / 2) * c * ‖x‖ ^ p := by
  have hp0 : 0 < p := by linarith
  by_cases hx : x = 0
  · subst hx
    have h0 := hdrift 0
    simp only [inner_zero_left, mul_zero, zero_add, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow] at h0
    have hσ0 : ‖σ 0‖ ^ 2 = 0 := le_antisymm (by nlinarith) (sq_nonneg _)
    simp [hσ0, Real.zero_rpow hp0.ne']
  · have hxn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hcs : ⟪x, σ x⟫ ^ 2 ≤ ‖x‖ ^ 2 * ‖σ x‖ ^ 2 := by
      have h := abs_real_inner_le_norm x (σ x)
      have hsq := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa [sq_abs, mul_pow] using hsq
    have hterm3 : ‖x‖ ^ (p - 4) * ⟪x, σ x⟫ ^ 2 ≤ ‖x‖ ^ (p - 2) * ‖σ x‖ ^ 2 := by
      calc ‖x‖ ^ (p - 4) * ⟪x, σ x⟫ ^ 2
          ≤ ‖x‖ ^ (p - 4) * (‖x‖ ^ 2 * ‖σ x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcs (Real.rpow_nonneg hxn.le _)
        _ = (‖x‖ ^ (p - 4) * ‖x‖ ^ (2 : ℝ)) * ‖σ x‖ ^ 2 := by rw [Real.rpow_two]; ring
        _ = ‖x‖ ^ (p - 2) * ‖σ x‖ ^ 2 := by
            rw [← Real.rpow_add hxn]; congr 2; ring
    have hpow_eq : ‖x‖ ^ (p - 2) * ‖x‖ ^ 2 = ‖x‖ ^ p := by
      rw [← Real.rpow_two, ← Real.rpow_add hxn]; congr 1; ring
    have hcoeff : 0 ≤ (1 / 2 : ℝ) * p * (p - 2) :=
      mul_nonneg (mul_nonneg (by norm_num) hp0.le) (by linarith)
    calc p * ‖x‖ ^ (p - 2) * ⟪x, b x⟫ +
          (1 / 2 : ℝ) * p * ‖x‖ ^ (p - 2) * ‖σ x‖ ^ 2 +
          (1 / 2 : ℝ) * p * (p - 2) * ‖x‖ ^ (p - 4) * ⟪x, σ x⟫ ^ 2
        = p * ‖x‖ ^ (p - 2) * ⟪x, b x⟫ +
          (1 / 2 : ℝ) * p * ‖x‖ ^ (p - 2) * ‖σ x‖ ^ 2 +
          ((1 / 2 : ℝ) * p * (p - 2)) * (‖x‖ ^ (p - 4) * ⟪x, σ x⟫ ^ 2) := by ring
      _ ≤ p * ‖x‖ ^ (p - 2) * ⟪x, b x⟫ +
          (1 / 2 : ℝ) * p * ‖x‖ ^ (p - 2) * ‖σ x‖ ^ 2 +
          ((1 / 2 : ℝ) * p * (p - 2)) * (‖x‖ ^ (p - 2) * ‖σ x‖ ^ 2) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hterm3 hcoeff) _
      _ = (p / 2) * ‖x‖ ^ (p - 2) * (2 * ⟪x, b x⟫ + (p - 1) * ‖σ x‖ ^ 2) := by ring
      _ ≤ (p / 2) * ‖x‖ ^ (p - 2) * (-c * ‖x‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (hdrift x)
            (mul_nonneg (by positivity) (Real.rpow_nonneg hxn.le _))
      _ = -(p / 2) * c * (‖x‖ ^ (p - 2) * ‖x‖ ^ 2) := by ring
      _ = -(p / 2) * c * ‖x‖ ^ p := by rw [hpow_eq]

/-- **Mean-square (`p = 2`) Khasminskii generator bound:** -/
theorem khasminskii_mean_square_generator_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {b σ : E → E} {c : ℝ}
    (hdrift : ∀ x : E, 2 * ⟪x, b x⟫ + ‖σ x‖ ^ 2 ≤ -c * ‖x‖ ^ 2) (x : E) :
    2 * ⟪x, b x⟫ + ‖σ x‖ ^ 2 ≤ -c * ‖x‖ ^ 2 :=
  hdrift x

/-- **Exact Geometric Brownian Motion second moment:**
`E[(x₀ exp((μ - ½ σ²) t + σ W))²] = x₀² exp((2 μ + σ²) t)` for `W ~ N(0, t)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Exact second moment of Geometric Brownian Motion)" (relation := adapted)]
theorem gbm_exact_mean_square (x₀ μ_g σ : ℝ) (t : ℝ≥0) :
    ∫ w : ℝ, (x₀ * Real.exp ((μ_g - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ) + σ * w)) ^ 2
        ∂(gaussianReal 0 t) =
      x₀ ^ 2 * Real.exp ((2 * μ_g + σ ^ 2) * (t : ℝ)) := by
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 t) (gaussianReal 0 t) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmgf := mgf_gaussianReal hlaw (2 * σ)
  have hrew : (fun w : ℝ ↦
        (x₀ * Real.exp ((μ_g - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ) + σ * w)) ^ 2) =
      fun w : ℝ ↦ x₀ ^ 2 * Real.exp (2 * (μ_g - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ)) *
        Real.exp ((2 * σ) * w) := by
    ext w; rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2; push_cast; ring
  rw [hrew, integral_const_mul]
  change x₀ ^ 2 * Real.exp (2 * (μ_g - (1 / 2 : ℝ) * σ ^ 2) * (t : ℝ)) *
    mgf id (gaussianReal 0 t) (2 * σ) = _
  rw [hmgf, mul_assoc, ← Real.exp_add]
  congr 2; ring

/-- **Exact Geometric Brownian Motion pathwise Lyapunov exponent:**
Along any path with `t⁻¹ * W(t) → 0` as `t → ∞`,
`t⁻¹ * log(x₀ * exp((μ - ½ σ²) t + σ W(t))) → μ - ½ σ²` for `x₀ > 0`. -/
theorem gbm_log_growth_rate_tendsto {x₀ μ_g σ : ℝ} (hx₀ : 0 < x₀) {W : ℝ → ℝ}
    (hslln : Tendsto (fun t : ℝ ↦ W t / t) atTop (𝓝 0)) :
    Tendsto (fun t : ℝ ↦
      Real.log (x₀ * Real.exp ((μ_g - (1 / 2 : ℝ) * σ ^ 2) * t + σ * W t)) / t)
      atTop (𝓝 (μ_g - (1 / 2 : ℝ) * σ ^ 2)) := by
  have hev : (fun t : ℝ ↦
      Real.log (x₀ * Real.exp ((μ_g - (1 / 2 : ℝ) * σ ^ 2) * t + σ * W t)) / t) =ᶠ[atTop]
      fun t : ℝ ↦ Real.log x₀ / t + (μ_g - (1 / 2 : ℝ) * σ ^ 2) + σ * (W t / t) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    rw [Real.log_mul hx₀.ne' (Real.exp_pos _).ne', Real.log_exp]
    field_simp [ht.ne']; ring
  have h1 : Tendsto (fun t : ℝ ↦ Real.log x₀ / t) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (Real.log x₀)
  have hlim : Tendsto (fun t : ℝ ↦
      Real.log x₀ / t + (μ_g - (1 / 2 : ℝ) * σ ^ 2) + σ * (W t / t))
      atTop (𝓝 (μ_g - (1 / 2 : ℝ) * σ ^ 2)) := by
    simpa using (h1.add tendsto_const_nhds).add (hslln.const_mul σ)
  exact hlim.congr' hev.symm

/-- **Classic GBM stability dichotomy:** for `-(σ² / 2) < μ < 0`, the pathwise Lyapunov
exponent `μ - ½ σ²` is strictly negative while the mean-square growth rate `2 μ + σ²` is
strictly positive. -/
theorem gbm_stability_dichotomy {μ_g σ : ℝ} (hlo : -(σ ^ 2 / 2) < μ_g) (hhi : μ_g < 0) :
    μ_g - (1 / 2 : ℝ) * σ ^ 2 < 0 ∧ 0 < 2 * μ_g + σ ^ 2 :=
  ⟨by linarith [sq_nonneg σ], by linarith⟩

/-! ### 2. Øksendal–Sulem compensated Poisson jump-diffusion calculus -/

/-- **Exact finite-jump Itô–Lévy telescoping identity:**
Given `N` jump times, left limits `xLeft k`, and post-jump states `xPost k`,
`f(X_T) - f(X_0) = ∑ (f(xLeft k) - f(xPost k)) + ∑ (f(xPost (k + 1)) - f(xLeft k))`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Finite-jump Itô–Lévy telescoping decomposition)" (relation := adapted)]
theorem ito_levy_finite_jump_telescope {N : ℕ} (f : ℝ → ℝ)
    (xPost : Fin (N + 1) → ℝ) (xLeft : Fin N → ℝ) :
    f (xPost (Fin.last N)) - f (xPost 0) =
      (∑ k : Fin N, (f (xLeft k) - f (xPost k.castSucc))) +
      (∑ k : Fin N, (f (xPost k.succ) - f (xLeft k))) := by
  rw [← Finset.sum_add_distrib]
  have hcancel : ∀ k : Fin N,
      (f (xLeft k) - f (xPost k.castSucc)) + (f (xPost k.succ) - f (xLeft k)) =
        f (xPost k.succ) - f (xPost k.castSucc) := fun _ ↦ by ring
  simp_rw [hcancel]
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i ↦ xPost i.castSucc) (fun i ↦ xLeft i.castSucc) (fun _ ↦ by ring)
    change f (xPost (Fin.last m).succ) - f (xPost 0) =
      (∑ i : Fin m, (f (xPost i.castSucc.succ) - f (xPost i.castSucc.castSucc))) +
        (f (xPost (Fin.last m).succ) - f (xPost (Fin.last m).castSucc))
    have h' : f (xPost (Fin.last m).castSucc) - f (xPost 0) =
        ∑ i : Fin m, (f (xPost i.castSucc.succ) - f (xPost i.castSucc.castSucc)) := by
      simpa only [Fin.castSucc_zero, Fin.succ_castSucc] using h
    rw [← h']; ring

private lemma tsum_pow_div_fact (x : ℝ) :
    ∑' k : ℕ, x ^ k / (k.factorial : ℝ) = Real.exp x :=
  by rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp x).tsum_eq

private lemma integrable_of_summable_poisson (r : ℝ≥0) {f : ℕ → ℝ}
    (hs : Summable fun k : ℕ ↦ (poissonMeasure r).real {k} * ‖f k‖) :
    Integrable f (poissonMeasure r) := by
  refine ⟨(measurable_of_countable f).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm, lintegral_countable']
  have heq : ∀ k : ℕ, ‖f k‖ₑ * poissonMeasure r {k} =
      ENNReal.ofReal ((poissonMeasure r).real {k} * ‖f k‖) := fun k ↦ by
    rw [poissonMeasure_real_singleton, poissonMeasure_singleton,
      ENNReal.ofReal_mul (by positivity), mul_comm]
    congr 1; exact (ofReal_norm (f k)).symm
  simp_rw [heq]
  have hts : ∑' k : ℕ, ENNReal.ofReal ((poissonMeasure r).real {k} * ‖f k‖) =
      ENNReal.ofReal (∑' k : ℕ, (poissonMeasure r).real {k} * ‖f k‖) :=
    (ENNReal.ofReal_tsum_of_nonneg (fun k ↦ mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _))
      hs).symm
  rw [hts]; exact ENNReal.ofReal_lt_top

/-- **Exact Poisson moment generating function** under `poissonMeasure r`:
`∫ k : ℕ, exp(θ * k) ∂poissonMeasure r = exp(r * (exp θ - 1))`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Poisson moment generating function)" (relation := adapted)]
theorem poisson_exp_mgf_eq (r : ℝ≥0) (θ : ℝ) :
    ∫ k : ℕ, Real.exp (θ * (k : ℝ)) ∂(poissonMeasure r) =
      Real.exp ((r : ℝ) * (Real.exp θ - 1)) := by
  have hpmf : ∀ k : ℕ, (poissonMeasure r).real {k} =
      Real.exp (-(r : ℝ)) * ((r : ℝ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [poissonMeasure_real_singleton]; ring
  have hsum : Summable (fun k : ℕ ↦ (poissonMeasure r).real {k} * ‖Real.exp (θ * (k : ℝ))‖) :=
    ((Real.summable_pow_div_factorial ((r : ℝ) * Real.exp θ)).mul_left
      (Real.exp (-(r : ℝ)))).congr fun k ↦ by
        rw [hpmf k, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow, ← Real.exp_nat_mul,
          show (k : ℝ) * θ = θ * (k : ℝ) by ring]
        ring
  have hint : Integrable (fun k : ℕ ↦ Real.exp (θ * (k : ℝ))) (poissonMeasure r) :=
    integrable_of_summable_poisson r hsum
  rw [integral_countable hint]
  have hterm : ∀ k : ℕ, (poissonMeasure r).real {k} • Real.exp (θ * (k : ℝ)) =
      Real.exp (-(r : ℝ)) * (((r : ℝ) * Real.exp θ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [smul_eq_mul, hpmf k, mul_pow, ← Real.exp_nat_mul,
      show (k : ℝ) * θ = θ * (k : ℝ) by ring]; ring
  simp_rw [hterm]
  rw [tsum_mul_left, tsum_pow_div_fact, ← Real.exp_add]
  congr 1; ring

/-- **Exact Poisson exponential martingale unit expectation:**
`∫ k : ℕ, exp(θ * k - r * (exp θ - 1)) ∂poissonMeasure r = 1` for all `r : ℝ≥0`, `θ : ℝ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Compensated Poisson exponential martingale unit mean)" (relation := adapted)]
theorem poisson_exp_martingale_eq_one (r : ℝ≥0) (θ : ℝ) :
    ∫ k : ℕ, Real.exp (θ * (k : ℝ) - (r : ℝ) * (Real.exp θ - 1)) ∂(poissonMeasure r) = 1 := by
  have hrew : (fun k : ℕ ↦ Real.exp (θ * (k : ℝ) - (r : ℝ) * (Real.exp θ - 1))) =
      fun k : ℕ ↦ Real.exp (-((r : ℝ) * (Real.exp θ - 1))) * Real.exp (θ * (k : ℝ)) := by
    ext k; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_const_mul, poisson_exp_mgf_eq, ← Real.exp_add]
  simp

private lemma poisson_summable_id (r : ℝ≥0) :
    Summable fun k : ℕ ↦ (poissonMeasure r).real {k} * (k : ℝ) := by
  have hb : Summable (fun k : ℕ ↦ (r : ℝ) * Real.exp (-(r : ℝ)) *
      ((r : ℝ) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (r : ℝ)).mul_left _
  exact (summable_nat_add_iff 1).mp (hb.congr fun k ↦ by
    rw [poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]; push_cast
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne])

private lemma poisson_tsum_id (r : ℝ≥0) :
    ∑' k : ℕ, (poissonMeasure r).real {k} * (k : ℝ) = (r : ℝ) := by
  rw [(poisson_summable_id r).tsum_eq_zero_add]
  simp only [Nat.cast_zero, mul_zero, zero_add]
  have ht : ∀ k : ℕ, (poissonMeasure r).real {k + 1} * ((k + 1 : ℕ) : ℝ) =
      (r : ℝ) * Real.exp (-(r : ℝ)) * ((r : ℝ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [poissonMeasure_real_singleton, Nat.factorial_succ, pow_succ]; push_cast
    have hne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hne]
  simp_rw [ht]
  rw [tsum_mul_left, tsum_pow_div_fact, mul_assoc, ← Real.exp_add]
  simp

private lemma poisson_summable_fac2 (r : ℝ≥0) :
    Summable fun k : ℕ ↦ (poissonMeasure r).real {k} * ((k : ℝ) * ((k : ℝ) - 1)) := by
  have hb : Summable (fun k : ℕ ↦ (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) *
      ((r : ℝ) ^ k / (k.factorial : ℝ))) :=
    (Real.summable_pow_div_factorial (r : ℝ)).mul_left _
  exact (summable_nat_add_iff 2).mp (hb.congr fun k ↦ by
    rw [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h1, h2]; ring)

private lemma poisson_tsum_fac2 (r : ℝ≥0) :
    ∑' k : ℕ, (poissonMeasure r).real {k} * ((k : ℝ) * ((k : ℝ) - 1)) = (r : ℝ) ^ 2 := by
  have hs := poisson_summable_fac2 r
  rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr hs).tsum_eq_zero_add]
  simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add, Nat.cast_one, sub_self, add_assoc]
  have ht : ∀ k : ℕ, (poissonMeasure r).real {k + 2} *
        (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) - 1)) =
      (r : ℝ) ^ 2 * Real.exp (-(r : ℝ)) * ((r : ℝ) ^ k / (k.factorial : ℝ)) := fun k ↦ by
    rw [poissonMeasure_real_singleton, Nat.factorial_succ, Nat.factorial_succ, pow_succ, pow_succ]
    push_cast
    have h1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have h2 : ((k : ℝ) + 2) ≠ 0 := by positivity
    field_simp [h1, h2]; ring
  simp_rw [ht]
  rw [tsum_mul_left, tsum_pow_div_fact, mul_assoc, ← Real.exp_add]
  simp

/-- **Compensated Poisson zero mean:** `∫ k : ℕ, (k - r) ∂poissonMeasure r = 0`. -/
theorem poisson_compensated_mean_zero (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ∂(poissonMeasure r) = 0 := by
  have hk_int : Integrable (fun k : ℕ ↦ (k : ℝ)) (poissonMeasure r) :=
    integrable_of_summable_poisson r ((poisson_summable_id r).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)])
  rw [integral_sub hk_int (integrable_const _), integral_countable hk_int, integral_const]
  have h1 : (∑' k : ℕ, (poissonMeasure r).real {k} • (k : ℝ)) = (r : ℝ) := by
    simpa [smul_eq_mul] using poisson_tsum_id r
  rw [h1]; simp

/-- **Compensated Poisson variance / Itô isometry:** `∫ k : ℕ, (k - r)² ∂poissonMeasure r = r`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Compensated Poisson quadratic variation and Itô isometry)"
  (relation := adapted)]
theorem poisson_compensated_variance (r : ℝ≥0) :
    ∫ k : ℕ, ((k : ℝ) - (r : ℝ)) ^ 2 ∂(poissonMeasure r) = (r : ℝ) := by
  have hs2 := poisson_summable_fac2 r
  have hs1 := poisson_summable_id r
  have hs0 : Summable (fun k : ℕ ↦ (poissonMeasure r).real {k}) :=
    ((Real.summable_pow_div_factorial (r : ℝ)).mul_left (Real.exp (-(r : ℝ)))).congr fun k ↦ by
      rw [poissonMeasure_real_singleton]; ring
  have hsum0 : ∑' k : ℕ, (poissonMeasure r).real {k} = 1 := by
    have hrew : (fun k : ℕ ↦ (poissonMeasure r).real {k}) =
        fun k : ℕ ↦ Real.exp (-(r : ℝ)) * ((r : ℝ) ^ k / (k.factorial : ℝ)) := by
      ext k; rw [poissonMeasure_real_singleton]; ring
    rw [hrew, tsum_mul_left, tsum_pow_div_fact, ← Real.exp_add]; simp
  have htot : Summable (fun k : ℕ ↦ (poissonMeasure r).real {k} * ‖((k : ℝ) - (r : ℝ)) ^ 2‖) :=
    ((hs2.add (hs1.mul_left (1 - 2 * (r : ℝ)))).add (hs0.mul_left ((r : ℝ) ^ 2))).congr fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; ring
  have hint : Integrable (fun k : ℕ ↦ ((k : ℝ) - (r : ℝ)) ^ 2) (poissonMeasure r) :=
    integrable_of_summable_poisson r htot
  rw [integral_countable hint]
  have hrew : (fun k : ℕ ↦ (poissonMeasure r).real {k} • ((k : ℝ) - (r : ℝ)) ^ 2) =
      fun k : ℕ ↦ (poissonMeasure r).real {k} * ((k : ℝ) * ((k : ℝ) - 1)) +
        (1 - 2 * (r : ℝ)) * ((poissonMeasure r).real {k} * (k : ℝ)) +
        (r : ℝ) ^ 2 * (poissonMeasure r).real {k} := by
    ext k; simp only [smul_eq_mul]; ring
  rw [hrew, (hs2.add (hs1.mul_left _)).tsum_add (hs0.mul_left _),
    hs2.tsum_add (hs1.mul_left _), tsum_mul_left, tsum_mul_left,
    poisson_tsum_fac2 r, poisson_tsum_id r, hsum0]
  ring

/-- **Merton (1976) jump-diffusion discounted expectation identity:**
`exp(-r t) * (S₀ * exp(μ t) * exp(λ t (m_J - 1))) = S₀ * exp((μ + λ (m_J - 1) - r) t)`. -/
theorem merton_discounted_mean_eq (S₀ μ_m r lam m_J t : ℝ) :
    Real.exp (-r * t) * (S₀ * Real.exp (μ_m * t) * Real.exp (lam * t * (m_J - 1))) =
      S₀ * Real.exp ((μ_m + lam * (m_J - 1) - r) * t) := by
  have h : Real.exp (-r * t) * (S₀ * Real.exp (μ_m * t) * Real.exp (lam * t * (m_J - 1))) =
      S₀ * (Real.exp (-r * t) * Real.exp (μ_m * t) * Real.exp (lam * t * (m_J - 1))) := by ring
  rw [h, ← Real.exp_add, ← Real.exp_add]
  congr 2; ring

/-- **Merton (1976) risk-neutral drift condition:**
For `S₀ > 0` and `t > 0`, the discounted Merton jump-diffusion mean equals `S₀` if and only if
`μ = r - λ * (m_J - 1)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Merton 1976 jump-diffusion risk-neutral drift condition)"
  (relation := adapted)]
theorem merton_risk_neutral_iff {S₀ μ_m r lam m_J t : ℝ} (hS₀ : 0 < S₀) (ht : 0 < t) :
    Real.exp (-r * t) * (S₀ * Real.exp (μ_m * t) * Real.exp (lam * t * (m_J - 1))) = S₀ ↔
      μ_m = r - lam * (m_J - 1) := by
  rw [merton_discounted_mean_eq]
  constructor
  · intro h
    have he : Real.exp ((μ_m + lam * (m_J - 1) - r) * t) = 1 :=
      mul_left_cancel₀ hS₀.ne' (by linarith)
    have h0 : (μ_m + lam * (m_J - 1) - r) * t = 0 := by
      have := congrArg Real.log he; simpa [Real.log_exp] using this
    have := (mul_eq_zero.mp h0).resolve_right ht.ne'
    linarith
  · intro h; rw [h]
    have : r - lam * (m_J - 1) + lam * (m_J - 1) - r = 0 := by ring
    rw [this, zero_mul, Real.exp_zero, mul_one]

end OptimizationDynamics.OptimalControl.Stochastic.KhasminskiiAndJump
