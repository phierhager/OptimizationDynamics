/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Convergence.GradientDescent.QuadraticGrowth
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Operator.SmoothGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Convergence.StochasticOptimization.Basic
import OptimizationDynamics.Probability.MartingaleBernstein
import OptimizationDynamics.Probability.MartingaleFreedman

/-!
# High-probability and anytime convergence bounds for stochastic gradient descent

Finite-time fixed-horizon Bernstein and time-uniform Freedman exponential tail bounds for smooth
convex and smooth nonconvex stochastic gradient descent `x (n + 1) = x n - η n • (F (x n) + ξ n)`:

* `sgd_convex_high_probability_bernstein`: fixed-horizon Bernstein exponential tail bound on the
  averaged objective gap for smooth convex SGD ([nemirovski2009], [freedman1975]).
* `sgd_convex_time_uniform_freedman`: anytime (all-time `∃ N`) Freedman exponential tail bound on
  the averaged objective gap for smooth convex SGD ([freedman1975]).
* `sgd_nonconvex_high_probability_bernstein`: fixed-horizon Bernstein exponential tail bound on the
  best-iterate squared gradient norm for smooth nonconvex SGD ([ghadimi2013], [freedman1975]).
* `sgd_nonconvex_time_uniform_freedman`: anytime Freedman exponential tail bound on the
  best-iterate squared gradient norm for smooth nonconvex SGD ([freedman1975]).
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
  {f : E → ℝ} {F : E → E} {L : NNReal} {η : ℕ → ℝ} {ξ : ℕ → Ω → E} {x₀ : E}

/-! ### Private martingale-difference and convex-descent helpers -/

omit [CompleteSpace E] in
private lemma convex_min_le_of_grad_zero_hp (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) {xStar : E} (hmin : F xStar = 0) (u : E) :
    f xStar ≤ f u := by
  have h := hf.fderiv_apply_sub_le (mem_univ xStar) (mem_univ u) (hF xStar)
  rw [innerSL_apply_apply, hmin, inner_zero_left] at h
  linarith

omit [CompleteSpace E] in
private lemma norm_grad_sq_le_two_mul_lipschitz_gap_hp
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0) (x : E) :
    ‖F x‖ ^ 2 ≤ 2 * (L : ℝ) * (f x - f xStar) := by
  by_cases hLpos : 0 < (L : ℝ)
  · exact gradientStep_gradient_norm_sq_le_objective_gap
      hF hL hLpos (convex_min_le_of_grad_zero_hp hf hF hmin) x
  · have hL0 : (L : ℝ) = 0 := le_antisymm (not_lt.mp hLpos) L.coe_nonneg
    have hdist : ‖F x - F xStar‖ ≤ 0 := by
      simpa only [hL0, zero_mul] using hL.norm_sub_le x xStar
    have hFx : F x = 0 := by
      have := norm_eq_zero.mp (le_antisymm hdist (norm_nonneg _))
      rwa [hmin, sub_zero] at this
    rw [hFx, norm_zero, zero_pow two_ne_zero, hL0, mul_zero, zero_mul]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma ae_memLp_two_of_norm_le {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {g : Ω → E} (hgm : StronglyMeasurable[m] g) {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ᵐ ω ∂μ, ‖g ω‖ ≤ M) : MemLp g 2 μ := by
  refine (memLp_const M : MemLp (fun _ : Ω ↦ M) 2 μ).of_le
    (hgm.mono hm).aestronglyMeasurable ?_
  filter_upwards [hg] with ω hω
  rwa [Real.norm_of_nonneg hM]

omit [CompleteSpace E] in
private lemma integrable_of_ae_abs_le {g : Ω → ℝ}
    (hgm : AEStronglyMeasurable g μ) (B : ℝ)
    (hg : ∀ᵐ ω ∂μ, |g ω| ≤ B) : Integrable g μ := by
  refine (integrable_const B).mono' hgm ?_
  filter_upwards [hg] with ω hω
  rwa [Real.norm_eq_abs]

omit [InnerProductSpace ℝ E] [CompleteSpace E] in
private lemma condExp_noise_sq_centered_properties {n : ℕ} {w : Ω → E}
    (hwm : StronglyMeasurable[ℱ (n + 1)] w) {M σ2 : ℝ} (hM : 0 ≤ M)
    (hwM : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ M)
    (hvar : μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2) :
    let v := μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n]
    Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ ∧
      (∀ᵐ ω ∂μ, 0 ≤ v ω ∧ v ω ≤ M ^ 2 ∧ v ω ≤ σ2) ∧
      μ[fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ M ^ 2 * σ2 := by
  let v := μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n]
  have hw2 : MemLp w 2 μ := ae_memLp_two_of_norm_le (ℱ.le (n + 1)) hwm hM hwM
  have hi_sq : Integrable (fun ω ↦ ‖w ω‖ ^ 2) μ := hw2.norm.integrable_sq
  have hv_nn : 0 ≤ᵐ[μ] v := condExp_nonneg (ae_of_all _ fun ω ↦ sq_nonneg ‖w ω‖)
  have hv_M2 : v ≤ᵐ[μ] fun _ ↦ M ^ 2 := by
    have hpt : (fun ω ↦ ‖w ω‖ ^ 2) ≤ᵐ[μ] fun _ ↦ M ^ 2 := by
      filter_upwards [hwM] with ω hω
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hm := condExp_mono hi_sq (integrable_const (M ^ 2)) hpt (m := ℱ n)
    filter_upwards [hm] with ω hω
    rw [condExp_const (μ := μ) (ℱ.le n) (M ^ 2)] at hω
    exact hω
  have hv_all : ∀ᵐ ω ∂μ, 0 ≤ v ω ∧ v ω ≤ M ^ 2 ∧ v ω ≤ σ2 := by
    filter_upwards [hv_nn, hv_M2, hvar] with ω h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hv_sm : StronglyMeasurable[ℱ n] v := stronglyMeasurable_condExp
  have hv_meas : AEStronglyMeasurable v μ := (hv_sm.mono (ℱ.le n)).aestronglyMeasurable
  have hw_sq_meas : AEStronglyMeasurable (fun ω ↦ ‖w ω‖ ^ 2) μ :=
    ((hwm.mono (ℱ.le (n + 1))).norm.pow 2).aestronglyMeasurable
  have hi_diff2 : Integrable (fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2) μ := by
    refine integrable_of_ae_abs_le ((hw_sq_meas.sub hv_meas).pow 2) (M ^ 4) ?_
    filter_upwards [hwM, hv_all] with ω h1 ⟨h2, h3, _⟩
    have hsq : ‖w ω‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hsub_le : |‖w ω‖ ^ 2 - v ω| ≤ M ^ 2 := abs_sub_le_iff.mpr
      ⟨by linarith [sq_nonneg ‖w ω‖], by linarith [sq_nonneg ‖w ω‖]⟩
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) hsub_le 2).trans_eq (by ring)
  have hi_vw : Integrable (fun ω ↦ v ω * ‖w ω‖ ^ 2) μ := by
    refine integrable_of_ae_abs_le (hv_meas.mul hw_sq_meas) (M ^ 4) ?_
    filter_upwards [hwM, hv_all] with ω h1 ⟨h2, h3, _⟩
    have hsq : ‖w ω‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    rw [abs_of_nonneg (mul_nonneg h2 (sq_nonneg _))]
    exact (mul_le_mul h3 hsq (sq_nonneg _) (by positivity)).trans_eq (by ring)
  have hi_v2 : Integrable (fun ω ↦ v ω ^ 2) μ := by
    refine integrable_of_ae_abs_le (hv_meas.pow 2) (M ^ 4) ?_
    filter_upwards [hv_all] with ω ⟨h2, h3, _⟩
    rw [abs_pow, abs_of_nonneg h2]
    exact (pow_le_pow_left₀ h2 h3 2).trans_eq (by ring)
  have hi_maj : Integrable (fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 - 2 * (v ω * ‖w ω‖ ^ 2) + v ω ^ 2) μ :=
    ((hi_sq.const_mul (M ^ 2)).sub (hi_vw.const_mul 2)).add hi_v2
  have hpt_maj : (fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2) ≤ᵐ[μ]
      fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 - 2 * (v ω * ‖w ω‖ ^ 2) + v ω ^ 2 := by
    filter_upwards [hwM] with ω h1
    have hsq : ‖w ω‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hquad : ‖w ω‖ ^ 2 * ‖w ω‖ ^ 2 ≤ M ^ 2 * ‖w ω‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
    linarith [show (‖w ω‖ ^ 2 - v ω) ^ 2 =
        ‖w ω‖ ^ 2 * ‖w ω‖ ^ 2 - 2 * (v ω * ‖w ω‖ ^ 2) + v ω ^ 2 by ring]
  have hce_mono := condExp_mono hi_diff2 hi_maj hpt_maj (m := ℱ n)
  have hce_add := condExp_add ((hi_sq.const_mul (M ^ 2)).sub (hi_vw.const_mul 2)) hi_v2 (ℱ n)
  have hce_sub := condExp_sub (hi_sq.const_mul (M ^ 2)) (hi_vw.const_mul 2) (ℱ n)
  have hce_sm1 := condExp_smul (μ := μ) (M ^ 2) (fun ω ↦ ‖w ω‖ ^ 2) (ℱ n)
  have hce_sm2 := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ v ω * ‖w ω‖ ^ 2) (ℱ n)
  have hce_pull : μ[fun ω ↦ v ω * ‖w ω‖ ^ 2 | ℱ n] =ᵐ[μ] fun ω ↦ v ω * v ω := by
    have hp := MeasureTheory.condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℝ)
      hv_sm hi_vw hi_sq (m := ℱ n)
    filter_upwards [hp] with ω hω
    simpa [ContinuousLinearMap.mul_apply'] using hω
  have hce_v2 : μ[fun ω ↦ v ω ^ 2 | ℱ n] = fun ω ↦ v ω ^ 2 :=
    condExp_of_stronglyMeasurable (ℱ.le n) (hv_sm.pow 2) hi_v2
  refine ⟨hi_sq, hv_all, ?_⟩
  filter_upwards [hce_mono, hce_add, hce_sub, hce_sm1, hce_sm2, hce_pull, hv_all] with
    ω hm ha hs sm1 sm2 hp ⟨h0, _, hσ⟩
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hs sm1 sm2
  have hv2_eq : μ[fun ω ↦ v ω ^ 2 | ℱ n] ω = v ω ^ 2 := congrFun hce_v2 ω
  have hm' : μ[fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω ≤
      M ^ 2 * v ω - 2 * (v ω * v ω) + v ω ^ 2 := by
    have ha' : μ[fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 - 2 * (v ω * ‖w ω‖ ^ 2) + v ω ^ 2 | ℱ n] ω =
        μ[fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 - 2 * (v ω * ‖w ω‖ ^ 2) | ℱ n] ω +
          μ[fun ω ↦ v ω ^ 2 | ℱ n] ω := ha
    have hs' : μ[fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 - 2 * (v ω * ‖w ω‖ ^ 2) | ℱ n] ω =
        μ[fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 | ℱ n] ω -
          μ[fun ω ↦ 2 * (v ω * ‖w ω‖ ^ 2) | ℱ n] ω := hs
    have sm1' : μ[fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 | ℱ n] ω = M ^ 2 * v ω := sm1
    have sm2' : μ[fun ω ↦ 2 * (v ω * ‖w ω‖ ^ 2) | ℱ n] ω =
        2 * μ[fun ω ↦ v ω * ‖w ω‖ ^ 2 | ℱ n] ω := sm2
    calc μ[fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω
        ≤ μ[fun ω ↦ M ^ 2 * ‖w ω‖ ^ 2 - 2 * (v ω * ‖w ω‖ ^ 2) + v ω ^ 2 | ℱ n] ω := hm
      _ = M ^ 2 * v ω - 2 * (v ω * v ω) + v ω ^ 2 := by
          rw [ha', hs', sm1', sm2', hp, hv2_eq]
  have hvv : 0 ≤ v ω ^ 2 := sq_nonneg _
  have hMσ : M ^ 2 * v ω ≤ M ^ 2 * σ2 := mul_le_mul_of_nonneg_left hσ (sq_nonneg M)
  linarith

private lemma martingale_diff_pairing_properties {n : ℕ}
    {u w : Ω → E} (hum : StronglyMeasurable[ℱ n] u) (hwm : StronglyMeasurable[ℱ (n + 1)] w)
    {R M σ2 a b ca cb : ℝ} (hR : 0 ≤ R) (hM : 0 ≤ M) (_hσ2 : 0 ≤ σ2)
    (hca : |a| ≤ ca) (hcb : |b| ≤ cb)
    (huR : ∀ᵐ ω ∂μ, ‖u ω‖ ≤ R) (hwM : ∀ᵐ ω ∂μ, ‖w ω‖ ≤ M)
    (hmean : μ[w | ℱ n] =ᵐ[μ] 0)
    (hvar : μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2) :
    let v := μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n]
    let d : Ω → ℝ := fun ω ↦ a * ⟪u ω, w ω⟫_ℝ + b * (‖w ω‖ ^ 2 - v ω)
    StronglyMeasurable[ℱ (n + 1)] d ∧
      μ[d | ℱ n] =ᵐ[μ] 0 ∧
      (∀ᵐ ω ∂μ, ‖d ω‖ ≤ ca * R * M + cb * M ^ 2) ∧
      μ[fun ω ↦ (d ω) ^ 2 | ℱ n] ≤ᵐ[μ]
        fun _ ↦ 2 * a ^ 2 * R ^ 2 * σ2 + 2 * b ^ 2 * M ^ 2 * σ2 := by
  let v := μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n]
  let d : Ω → ℝ := fun ω ↦ a * ⟪u ω, w ω⟫_ℝ + b * (‖w ω‖ ^ 2 - v ω)
  obtain ⟨hi_sq, hv_all, hce_vdiff⟩ := condExp_noise_sq_centered_properties hwm hM hwM hvar
  have hu_meas_n1 : StronglyMeasurable[ℱ (n + 1)] u := hum.mono (ℱ.mono n.le_succ)
  have hv_sm : StronglyMeasurable[ℱ n] v := stronglyMeasurable_condExp
  have hv_meas_n1 : StronglyMeasurable[ℱ (n + 1)] v := hv_sm.mono (ℱ.mono n.le_succ)
  have hd_sm : StronglyMeasurable[ℱ (n + 1)] d :=
    ((hu_meas_n1.inner hwm).const_mul a).add (((hwm.norm.pow 2).sub hv_meas_n1).const_mul b)
  have hu2 : MemLp u 2 μ := ae_memLp_two_of_norm_le (ℱ.le n) hum hR huR
  have hw2 : MemLp w 2 μ := ae_memLp_two_of_norm_le (ℱ.le (n + 1)) hwm hM hwM
  have hi_uw : Integrable (fun ω ↦ ⟪u ω, w ω⟫_ℝ) μ := by
    refine (hu2.norm.integrable_sq.add hi_sq).mono'
      (hu2.aestronglyMeasurable.inner hw2.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    change ‖u ω‖ * ‖w ω‖ ≤ ‖u ω‖ ^ 2 + ‖w ω‖ ^ 2
    nlinarith [sq_nonneg (‖u ω‖ - ‖w ω‖)]
  have hi_vdiff : Integrable (fun ω ↦ ‖w ω‖ ^ 2 - v ω) μ := hi_sq.sub integrable_condExp
  have hce_uw : μ[fun ω ↦ ⟪u ω, w ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    have hp := MeasureTheory.condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hum hi_uw
      (hw2.integrable one_le_two) (m := ℱ n)
    filter_upwards [hp, hmean] with ω h1 h2
    have h1' : μ[fun ω ↦ ⟪u ω, w ω⟫_ℝ | ℱ n] ω = ⟪u ω, μ[w | ℱ n] ω⟫_ℝ := h1
    have h2' : μ[w | ℱ n] ω = 0 := h2
    simp only [Pi.zero_apply]
    rw [h1', h2', inner_zero_right]
  have hce_vdiff0 : μ[fun ω ↦ ‖w ω‖ ^ 2 - v ω | ℱ n] =ᵐ[μ] 0 := by
    have hiv : Integrable v μ := integrable_condExp
    have hs := condExp_sub hi_sq hiv (ℱ n)
    have hself : μ[v | ℱ n] = v := condExp_of_stronglyMeasurable (ℱ.le n) hv_sm hiv
    filter_upwards [hs] with ω hω
    simp only [Pi.sub_apply] at hω
    have hω' : μ[fun ω ↦ ‖w ω‖ ^ 2 - v ω | ℱ n] ω = v ω - μ[v | ℱ n] ω := hω
    simp only [Pi.zero_apply]
    rw [hω', congrFun hself ω, sub_self]
  have hce_d : μ[d | ℱ n] =ᵐ[μ] 0 := by
    have ha := condExp_add (hi_uw.const_mul a) (hi_vdiff.const_mul b) (ℱ n)
    have hs1 := condExp_smul (μ := μ) a (fun ω ↦ ⟪u ω, w ω⟫_ℝ) (ℱ n)
    have hs2 := condExp_smul (μ := μ) b (fun ω ↦ ‖w ω‖ ^ 2 - v ω) (ℱ n)
    filter_upwards [ha, hs1, hs2, hce_uw, hce_vdiff0] with ω h1 h2 h3 h4 h5
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 h3 h4 h5 ⊢
    have h1' : μ[d | ℱ n] ω =
        μ[fun ω ↦ a * ⟪u ω, w ω⟫_ℝ | ℱ n] ω + μ[fun ω ↦ b * (‖w ω‖ ^ 2 - v ω) | ℱ n] ω := h1
    have h2' : μ[fun ω ↦ a * ⟪u ω, w ω⟫_ℝ | ℱ n] ω =
        a * μ[fun ω ↦ ⟪u ω, w ω⟫_ℝ | ℱ n] ω := h2
    have h3' : μ[fun ω ↦ b * (‖w ω‖ ^ 2 - v ω) | ℱ n] ω =
        b * μ[fun ω ↦ ‖w ω‖ ^ 2 - v ω | ℱ n] ω := h3
    rw [h1', h2', h3', h4, h5]
    ring
  have hd_bd : ∀ᵐ ω ∂μ, ‖d ω‖ ≤ ca * R * M + cb * M ^ 2 := by
    filter_upwards [huR, hwM, hv_all] with ω huw hww ⟨hv0, hvM2, _⟩
    have h1 : |⟪u ω, w ω⟫_ℝ| ≤ R * M :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul huw hww (norm_nonneg _) hR)
    have h2 : |‖w ω‖ ^ 2 - v ω| ≤ M ^ 2 := by
      have hwsq : ‖w ω‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hww 2
      exact abs_sub_le_iff.mpr ⟨by linarith [sq_nonneg ‖w ω‖], by linarith [sq_nonneg ‖w ω‖]⟩
    have h3 : |a * ⟪u ω, w ω⟫_ℝ| ≤ ca * R * M := by
      rw [abs_mul]
      calc |a| * |⟪u ω, w ω⟫_ℝ| ≤ ca * (R * M) :=
            mul_le_mul hca h1 (abs_nonneg _) (le_trans (abs_nonneg _) hca)
        _ = ca * R * M := by ring
    have h4 : |b * (‖w ω‖ ^ 2 - v ω)| ≤ cb * M ^ 2 := by
      rw [abs_mul]
      exact mul_le_mul hcb h2 (abs_nonneg _) (le_trans (abs_nonneg _) hcb)
    dsimp only [d]
    rw [Real.norm_eq_abs]
    exact (abs_add_le _ _).trans (add_le_add h3 h4)
  have hd_sq : μ[fun ω ↦ (d ω) ^ 2 | ℱ n] ≤ᵐ[μ]
      fun _ ↦ 2 * a ^ 2 * R ^ 2 * σ2 + 2 * b ^ 2 * M ^ 2 * σ2 := by
    have hd_meas : AEStronglyMeasurable d μ := (hd_sm.mono (ℱ.le (n + 1))).aestronglyMeasurable
    have hca0 : 0 ≤ ca := (abs_nonneg a).trans hca
    have hcb0 : 0 ≤ cb := (abs_nonneg b).trans hcb
    have hi_d2 : Integrable (fun ω ↦ (d ω) ^ 2) μ := by
      refine integrable_of_ae_abs_le (hd_meas.pow 2) ((ca * R * M + cb * M ^ 2) ^ 2) ?_
      filter_upwards [hd_bd] with ω hω
      rw [abs_pow, ← Real.norm_eq_abs]
      exact pow_le_pow_left₀ (norm_nonneg _) hω 2
    have hi_uw2 : Integrable (fun ω ↦ ⟪u ω, w ω⟫_ℝ ^ 2) μ := by
      refine integrable_of_ae_abs_le
        ((hu2.aestronglyMeasurable.inner hw2.aestronglyMeasurable).pow 2) ((R * M) ^ 2) ?_
      filter_upwards [huR, hwM] with ω h1 h2
      have h3 : |⟪u ω, w ω⟫_ℝ| ≤ R * M :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) hR)
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h3 2
    have hi_vd2 : Integrable (fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2) μ := by
      refine integrable_of_ae_abs_le
        ((hw2.norm.aestronglyMeasurable.pow 2 |>.sub
          (hv_sm.mono (ℱ.le n)).aestronglyMeasurable).pow 2) ((M ^ 2) ^ 2) ?_
      filter_upwards [hwM, hv_all] with ω h1 ⟨h2, h3, _⟩
      have hwsq : ‖w ω‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hsub : |‖w ω‖ ^ 2 - v ω| ≤ M ^ 2 := abs_sub_le_iff.mpr
        ⟨by linarith [sq_nonneg ‖w ω‖], by linarith [sq_nonneg ‖w ω‖]⟩
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hsub 2
    have hi_rhs : Integrable (fun ω ↦
        (2 * a ^ 2 * R ^ 2) * ‖w ω‖ ^ 2 + (2 * b ^ 2) * (‖w ω‖ ^ 2 - v ω) ^ 2) μ :=
      (hi_sq.const_mul _).add (hi_vd2.const_mul _)
    have hpt_d2 : (fun ω ↦ (d ω) ^ 2) ≤ᵐ[μ] fun ω ↦
        (2 * a ^ 2 * R ^ 2) * ‖w ω‖ ^ 2 + (2 * b ^ 2) * (‖w ω‖ ^ 2 - v ω) ^ 2 := by
      filter_upwards [huR] with ω huw
      have h1 : (d ω) ^ 2 ≤ 2 * (a * ⟪u ω, w ω⟫_ℝ) ^ 2 + 2 * (b * (‖w ω‖ ^ 2 - v ω)) ^ 2 := by
        dsimp only [d]
        nlinarith [sq_nonneg (a * ⟪u ω, w ω⟫_ℝ - b * (‖w ω‖ ^ 2 - v ω))]
      have h2 : ⟪u ω, w ω⟫_ℝ ^ 2 ≤ R ^ 2 * ‖w ω‖ ^ 2 := by
        have hi : |⟪u ω, w ω⟫_ℝ| ≤ R * ‖w ω‖ :=
          (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right huw (norm_nonneg _))
        have hsq : |⟪u ω, w ω⟫_ℝ| ^ 2 ≤ (R * ‖w ω‖) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hi 2
        rw [sq_abs, mul_pow] at hsq
        exact hsq
      have h2' : 2 * (a * ⟪u ω, w ω⟫_ℝ) ^ 2 ≤ (2 * a ^ 2 * R ^ 2) * ‖w ω‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * a ^ 2 by positivity)]
      nlinarith [show 2 * (b * (‖w ω‖ ^ 2 - v ω)) ^ 2 = (2 * b ^ 2) * (‖w ω‖ ^ 2 - v ω) ^ 2 by ring]
    have hce_mono := condExp_mono hi_d2 hi_rhs hpt_d2 (m := ℱ n)
    have hce_add := condExp_add (hi_sq.const_mul (2 * a ^ 2 * R ^ 2))
      (hi_vd2.const_mul (2 * b ^ 2)) (ℱ n)
    have hce_sm1 := condExp_smul (μ := μ) (2 * a ^ 2 * R ^ 2) (fun ω ↦ ‖w ω‖ ^ 2) (ℱ n)
    have hce_sm2 := condExp_smul (μ := μ) (2 * b ^ 2) (fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2) (ℱ n)
    filter_upwards [hce_mono, hce_add, hce_sm1, hce_sm2, hvar, hce_vdiff] with
      ω hm ha sm1 sm2 hv1 hv2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha sm1 sm2
    have h1 : μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n] ω ≤ σ2 := hv1
    have h2 : μ[fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω ≤ M ^ 2 * σ2 := hv2
    have ha' : μ[fun ω ↦ (2 * a ^ 2 * R ^ 2) * ‖w ω‖ ^ 2 +
        (2 * b ^ 2) * (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω =
        μ[fun ω ↦ (2 * a ^ 2 * R ^ 2) * ‖w ω‖ ^ 2 | ℱ n] ω +
          μ[fun ω ↦ (2 * b ^ 2) * (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω := ha
    have sm1' : μ[fun ω ↦ (2 * a ^ 2 * R ^ 2) * ‖w ω‖ ^ 2 | ℱ n] ω =
        (2 * a ^ 2 * R ^ 2) * μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n] ω := sm1
    have sm2' : μ[fun ω ↦ (2 * b ^ 2) * (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω =
        (2 * b ^ 2) * μ[fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω := sm2
    have hm' : μ[fun ω ↦ (d ω) ^ 2 | ℱ n] ω ≤
        (2 * a ^ 2 * R ^ 2) * μ[fun ω ↦ ‖w ω‖ ^ 2 | ℱ n] ω +
          (2 * b ^ 2) * μ[fun ω ↦ (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω := by
      calc μ[fun ω ↦ (d ω) ^ 2 | ℱ n] ω
          ≤ μ[fun ω ↦ (2 * a ^ 2 * R ^ 2) * ‖w ω‖ ^ 2 +
              (2 * b ^ 2) * (‖w ω‖ ^ 2 - v ω) ^ 2 | ℱ n] ω := hm
        _ = _ := by rw [ha', sm1', sm2']
    nlinarith [mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * a ^ 2 * R ^ 2 by positivity),
      mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 * b ^ 2 by positivity)]
  exact ⟨hd_sm, hce_d, hd_bd, hd_sq⟩

private lemma measureReal_le_of_ae_imp {S₁ S₂ : Set Ω}
    (h : ∀ᵐ ω ∂μ, ω ∈ S₁ → ω ∈ S₂) : μ.real S₁ ≤ μ.real S₂ := by
  have hle : S₁ ≤ᵐ[μ] S₂ := by
    filter_upwards [h] with ω hω h1
    exact hω h1
  exact ENNReal.toReal_mono (measure_ne_top μ S₂) (measure_mono_ae hle)

/-! ### 1. Smooth convex SGD high-probability (Bernstein) and time-uniform (Freedman) bounds -/

private lemma convex_sgd_martingale_setup
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    (hη : ∀ n, 0 ≤ η n) {ηmax R M σ2 : ℝ}
    (hη_max : ∀ n, η n ≤ ηmax) (hstep : ∀ n, 2 * η n * (L : ℝ) ≤ 1)
    (hR_nn : 0 ≤ R) (hM_nn : 0 ≤ M) (hσ2 : 0 ≤ σ2)
    (hR : ∀ n, ∀ᵐ ω ∂μ, ‖robbinsMonro F η ξ (fun _ ↦ x₀) n ω - xStar‖ ≤ R)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξM : ∀ n, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ M)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let u : ℕ → Ω → E := fun n ω ↦ (x n ω - xStar) - η n • F (x n ω)
    let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
    let d : ℕ → Ω → ℝ := fun n ω ↦
      (-2 * η n) * ⟪u n ω, ξ n ω⟫_ℝ + η n ^ 2 * (‖ξ n ω‖ ^ 2 - v n ω)
    (∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) ∧
      (∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) ∧
      (∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ 2 * ηmax * R * M + ηmax ^ 2 * M ^ 2) ∧
      (∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ≤ᵐ[μ]
        fun _ ↦ 8 * η n ^ 2 * R ^ 2 * σ2 + 2 * η n ^ 4 * M ^ 2 * σ2) ∧
      (∀ᵐ ω ∂μ, ∀ T : ℕ, 0 < ∑ n ∈ range T, η n →
        (∑ n ∈ range T, η n) *
            (f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar) ≤
          ‖x₀ - xStar‖ ^ 2 + σ2 * ∑ n ∈ range T, η n ^ 2 + ∑ n ∈ range T, d n ω) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let u : ℕ → Ω → E := fun n ω ↦ (x n ω - xStar) - η n • F (x n ω)
  let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
  let d : ℕ → Ω → ℝ := fun n ω ↦
    (-2 * η n) * ⟪u n ω, ξ n ω⟫_ℝ + η n ^ 2 * (‖ξ n ω‖ ^ 2 - v n ω)
  have hξ2 : ∀ n, MemLp (ξ n) 2 μ := fun n ↦
    ae_memLp_two_of_norm_le (ℱ.le (n + 1)) (hξm n) hM_nn (hξM n)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hu_sm (n : ℕ) : StronglyMeasurable[ℱ n] (u n) :=
    ((hfacts.adapted n).sub stronglyMeasurable_const).sub
      ((hL.continuous.comp_stronglyMeasurable (hfacts.adapted n)).const_smul (η n))
  have hu_norm_le_pt (n : ℕ) (ω : Ω) : ‖u n ω‖ ≤ ‖x n ω - xStar‖ := by
    have hgrad : ‖F (x n ω)‖ ^ 2 ≤ 2 * (L : ℝ) * (f (x n ω) - f xStar) :=
      norm_grad_sq_le_two_mul_lipschitz_gap_hp hf hF hL hmin (x n ω)
    have hcv : f (x n ω) - f xStar ≤ ⟪F (x n ω), x n ω - xStar⟫_ℝ := by
      have h := hf.fderiv_apply_sub_le (mem_univ (x n ω)) (mem_univ xStar) (hF (x n ω))
      rw [innerSL_apply_apply, ← neg_sub (x n ω) xStar, inner_neg_right] at h
      linarith
    have hgap0 : 0 ≤ f (x n ω) - f xStar :=
      sub_nonneg.mpr (convex_min_le_of_grad_zero_hp hf hF hmin (x n ω))
    have hsq : ‖u n ω‖ ^ 2 ≤ ‖x n ω - xStar‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (hη n), mul_pow,
        real_inner_comm (F (x n ω)) (x n ω - xStar)]
      have h1 : 2 * η n * (1 - η n * (L : ℝ)) * (f (x n ω) - f xStar) ≤
          2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ - η n ^ 2 * ‖F (x n ω)‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hcv (show 0 ≤ 2 * η n by linarith [hη n]),
          mul_le_mul_of_nonneg_left hgrad (sq_nonneg (η n))]
      have h2 : 0 ≤ 2 * η n * (1 - η n * (L : ℝ)) * (f (x n ω) - f xStar) := by
        have hstep' : 0 ≤ 1 - η n * (L : ℝ) := by linarith [hstep n]
        positivity [hη n]
      linarith
    exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have huR (n : ℕ) : ∀ᵐ ω ∂μ, ‖u n ω‖ ≤ R := by
    filter_upwards [hR n] with ω hω
    exact (hu_norm_le_pt n ω).trans hω
  have hη_max0 : 0 ≤ ηmax := (hη 0).trans (hη_max 0)
  have hmd (n : ℕ) :
      StronglyMeasurable[ℱ (n + 1)] (d n) ∧
        μ[d n | ℱ n] =ᵐ[μ] 0 ∧
        (∀ᵐ ω ∂μ, ‖d n ω‖ ≤ 2 * ηmax * R * M + ηmax ^ 2 * M ^ 2) ∧
        μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ≤ᵐ[μ]
          fun _ ↦ 8 * η n ^ 2 * R ^ 2 * σ2 + 2 * η n ^ 4 * M ^ 2 * σ2 := by
    have hca : |-2 * η n| ≤ 2 * ηmax := by
      rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two, abs_of_nonneg (hη n)]
      exact mul_le_mul_of_nonneg_left (hη_max n) zero_le_two
    have hcb : |η n ^ 2| ≤ ηmax ^ 2 := by
      rw [abs_pow, abs_of_nonneg (hη n)]
      exact pow_le_pow_left₀ (hη n) (hη_max n) 2
    have hm := martingale_diff_pairing_properties (hum := hu_sm n) (hwm := hξm n)
      hR_nn hM_nn hσ2 hca hcb (huR n) (hξM n) (hmean n) (hvar n)
    refine ⟨hm.1, hm.2.1, ?_, ?_⟩
    · filter_upwards [hm.2.2.1] with ω hω
      exact hω.trans_eq (by ring)
    · filter_upwards [hm.2.2.2] with ω hω
      exact hω.trans_eq (by ring)
  have hae_v : ∀ᵐ ω ∂μ, ∀ n, v n ω ≤ σ2 := ae_all_iff.mpr hvar
  have hae_ineq : ∀ᵐ ω ∂μ, ∀ T : ℕ, 0 < ∑ n ∈ range T, η n →
      (∑ n ∈ range T, η n) *
          (f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar) ≤
        ‖x₀ - xStar‖ ^ 2 + σ2 * ∑ n ∈ range T, η n ^ 2 + ∑ n ∈ range T, d n ω := by
    filter_upwards [hae_v] with ω hω T hT
    have hstep_pt (n : ℕ) : η n * (f (x n ω) - f xStar) ≤
        ‖x n ω - xStar‖ ^ 2 - ‖x (n + 1) ω - xStar‖ ^ 2 + η n ^ 2 * σ2 + d n ω := by
      have hsucc : x (n + 1) ω - xStar = u n ω - η n • ξ n ω := by
        dsimp only [u, x]; rw [robbinsMonro_succ, smul_add]; abel
      have hdist_eq : ‖x (n + 1) ω - xStar‖ ^ 2 =
          ‖u n ω‖ ^ 2 - 2 * η n * ⟪u n ω, ξ n ω⟫_ℝ + η n ^ 2 * ‖ξ n ω‖ ^ 2 := by
        rw [hsucc, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (hη n),
          mul_pow]
        ring
      have hgrad : ‖F (x n ω)‖ ^ 2 ≤ 2 * (L : ℝ) * (f (x n ω) - f xStar) :=
        norm_grad_sq_le_two_mul_lipschitz_gap_hp hf hF hL hmin (x n ω)
      have hcv : f (x n ω) - f xStar ≤ ⟪F (x n ω), x n ω - xStar⟫_ℝ := by
        have h := hf.fderiv_apply_sub_le (mem_univ (x n ω)) (mem_univ xStar) (hF (x n ω))
        rw [innerSL_apply_apply, ← neg_sub (x n ω) xStar, inner_neg_right] at h
        linarith
      have hgap0 : 0 ≤ f (x n ω) - f xStar :=
        sub_nonneg.mpr (convex_min_le_of_grad_zero_hp hf hF hmin (x n ω))
      have hu_eq : ‖u n ω‖ ^ 2 ≤ ‖x n ω - xStar‖ ^ 2 - η n * (f (x n ω) - f xStar) := by
        dsimp only [u]
        rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (hη n), mul_pow,
          real_inner_comm (F (x n ω)) (x n ω - xStar)]
        have h1 : 2 * η n * (1 - η n * (L : ℝ)) * (f (x n ω) - f xStar) ≤
            2 * η n * ⟪F (x n ω), x n ω - xStar⟫_ℝ - η n ^ 2 * ‖F (x n ω)‖ ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_left hcv (show 0 ≤ 2 * η n by linarith [hη n]),
            mul_le_mul_of_nonneg_left hgrad (sq_nonneg (η n))]
        have h2 : η n * (f (x n ω) - f xStar) ≤
            2 * η n * (1 - η n * (L : ℝ)) * (f (x n ω) - f xStar) := by
          have hcoeff : η n ≤ 2 * η n * (1 - η n * (L : ℝ)) := by
            nlinarith [hstep n, hη n]
          exact mul_le_mul_of_nonneg_right hcoeff hgap0
        linarith
      have hvσ : η n ^ 2 * v n ω ≤ η n ^ 2 * σ2 :=
        mul_le_mul_of_nonneg_left (hω n) (sq_nonneg (η n))
      dsimp only [d] at *
      linarith
    have htel : ∑ n ∈ range T, η n * (f (x n ω) - f xStar) ≤
        ‖x₀ - xStar‖ ^ 2 + σ2 * ∑ n ∈ range T, η n ^ 2 + ∑ n ∈ range T, d n ω := by
      have hsum : ∀ m, ∑ n ∈ range m, η n * (f (x n ω) - f xStar) ≤
          ‖x 0 ω - xStar‖ ^ 2 - ‖x m ω - xStar‖ ^ 2 +
            ∑ n ∈ range m, (η n ^ 2 * σ2 + d n ω) := by
        intro m
        induction m with
        | zero => simp
        | succ k ih =>
          rw [sum_range_succ, sum_range_succ]
          linarith [hstep_pt k]
      have hx0 : ‖x 0 ω - xStar‖ ^ 2 = ‖x₀ - xStar‖ ^ 2 := by
        dsimp only [x]; rw [robbinsMonro_zero]
      have hT0 : 0 ≤ ‖x T ω - xStar‖ ^ 2 := sq_nonneg _
      have hCsum : ∑ n ∈ range T, (η n ^ 2 * σ2 + d n ω) =
          σ2 * ∑ n ∈ range T, η n ^ 2 + ∑ n ∈ range T, d n ω := by
        rw [sum_add_distrib, mul_sum]
        congr 1
        refine sum_congr rfl fun n _ ↦ by ring
      linarith [hsum T]
    have havg : (∑ n ∈ range T, η n) *
        (f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar) ≤
        ∑ n ∈ range T, η n * (f (x n ω) - f xStar) := by
      have hj := hf.map_centerMass_le (p := fun t ↦ x t ω) (fun t _ ↦ hη t) hT
        (fun _ _ ↦ mem_univ _)
      simp only [centerMass, smul_eq_mul, Function.comp_apply, inv_mul_eq_div] at hj ⊢
      have hmul := (le_div_iff₀ hT).mp hj
      have hsum_eq : ∑ n ∈ range T, η n * (f (x n ω) - f xStar) =
          (∑ n ∈ range T, η n * f (x n ω)) - (∑ n ∈ range T, η n) * f xStar := by
        simp only [mul_sub, sum_sub_distrib, sum_mul]
      rw [hsum_eq]
      linarith
    exact havg.trans htel
  exact ⟨fun n ↦ (hmd n).1, fun n ↦ (hmd n).2.1, fun n ↦ (hmd n).2.2.1,
    fun n ↦ (hmd n).2.2.2, hae_ineq⟩

/-- **Finite-horizon Bernstein high-probability bound for smooth convex SGD.** Under `L`-smooth
convexity with `F xStar = 0`, bounded iterate radius `‖x n - xStar‖ ≤ R` a.e., bounded centered
noise `‖ξ n‖ ≤ M` a.e., conditional variance `μ[‖ξ n‖² | ℱ n] ≤ σ²` a.e., and stepsizes
`0 ≤ η n ≤ ηmax` with `2 η n L ≤ 1`, deviations of the weighted average above the baseline
decay exponentially with variance proxy `∑ (8 η n² R² σ² + 2 η n⁴ M² σ²)`. This differs from
[nemirovski2009] and [freedman1975] by combining `MartingaleBernstein` directly with the convex
`robbinsMonro` descent recursion. -/
@[main_result, cite nemirovski2009 "Section 2.2, high-probability convex SGD via Bernstein"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := highProbability)
    (rate := "exp(-ε² / (4 V_T + 2 C ε)) tail bound for averaged convex SGD")]
theorem sgd_convex_high_probability_bernstein
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    (hη : ∀ n, 0 ≤ η n) {ηmax R M σ2 : ℝ}
    (hη_max : ∀ n, η n ≤ ηmax) (hstep : ∀ n, 2 * η n * (L : ℝ) ≤ 1)
    (hR_nn : 0 ≤ R) (hM_nn : 0 ≤ M) (hσ2 : 0 ≤ σ2)
    (hR : ∀ n, ∀ᵐ ω ∂μ, ‖robbinsMonro F η ξ (fun _ ↦ x₀) n ω - xStar‖ ≤ R)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξM : ∀ n, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ M)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2)
    {T : ℕ} (hT : 0 < ∑ n ∈ range T, η n) {ε : ℝ} (hε : 0 ≤ ε) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    μ.real {ω | (‖x₀ - xStar‖ ^ 2 + σ2 * ∑ n ∈ range T, η n ^ 2 + ε) /
        (∑ n ∈ range T, η n) ≤
        f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar} ≤
      Real.exp (-ε ^ 2 /
        (4 * ∑ n ∈ range T, (8 * η n ^ 2 * R ^ 2 * σ2 + 2 * η n ^ 4 * M ^ 2 * σ2) +
          2 * (2 * ηmax * R * M + ηmax ^ 2 * M ^ 2) * ε)) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let u : ℕ → Ω → E := fun n ω ↦ (x n ω - xStar) - η n • F (x n ω)
  let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
  let d : ℕ → Ω → ℝ := fun n ω ↦
    (-2 * η n) * ⟪u n ω, ξ n ω⟫_ℝ + η n ^ 2 * (‖ξ n ω‖ ^ 2 - v n ω)
  have hsetup := convex_sgd_martingale_setup hf hF hL hmin hη hη_max hstep hR_nn hM_nn hσ2 hR
    hξm hξM hmean hvar
  rcases hsetup with ⟨hdm, hdc, hdC, hdv, hae⟩
  have hη_max0 : 0 ≤ ηmax := (hη 0).trans (hη_max 0)
  let Cnn : ℝ≥0 := ⟨2 * ηmax * R * M + ηmax ^ 2 * M ^ 2, by positivity⟩
  let vnn : ℕ → ℝ≥0 := fun n ↦ ⟨8 * η n ^ 2 * R ^ 2 * σ2 + 2 * η n ^ 4 * M ^ 2 * σ2, by positivity⟩
  have hbern := bounded_martingale_difference_bernstein_upper_tail hdm hdc Cnn hdC vnn hdv T hε
  have hsub : μ.real {ω | (‖x₀ - xStar‖ ^ 2 + σ2 * ∑ n ∈ range T, η n ^ 2 + ε) /
      (∑ n ∈ range T, η n) ≤
      f ((range T).centerMass η (fun t ↦ x t ω)) - f xStar} ≤
      μ.real {ω | ε ≤ ∑ n ∈ range T, d n ω} := by
    refine measureReal_le_of_ae_imp ?_
    filter_upwards [hae] with ω hω hmem
    have h1 := (div_le_iff₀ hT).mp hmem
    have h2 := hω T hT
    linarith
  exact hsub.trans hbern

/-- **Anytime (time-uniform) Freedman bound for smooth convex SGD.** Under the hypotheses of
`sgd_convex_high_probability_bernstein` together with uniform bounds `∑_{n<N} η n² ≤ S₂` and
`∑_{n<N} η n⁴ ≤ S₄` for all `N`, the probability that the weighted average ever exceeds the baseline
plus `ε / ∑ η n` at any horizon `N` is bounded exponentially. This differs from
[freedman1975] by specializing the anytime martingale bound to smooth convex SGD iterates. -/
@[main_result, cite freedman1975 "Theorem 1.6, anytime convex SGD tail bound via Freedman"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := timeUniform)
    (rate := "All-time exp(-ε² / (4 V + 2 C ε)) tail bound for averaged convex SGD")]
theorem sgd_convex_time_uniform_freedman
    (hf : ConvexOn ℝ univ f) (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x)
    (hL : LipschitzWith L F) {xStar : E} (hmin : F xStar = 0)
    (hη : ∀ n, 0 ≤ η n) {ηmax R M σ2 S2 S4 : ℝ}
    (hη_max : ∀ n, η n ≤ ηmax) (hstep : ∀ n, 2 * η n * (L : ℝ) ≤ 1)
    (hR_nn : 0 ≤ R) (hM_nn : 0 ≤ M) (hσ2 : 0 ≤ σ2) (hS2_nn : 0 ≤ S2) (hS4_nn : 0 ≤ S4)
    (hS2 : ∀ N, ∑ n ∈ range N, η n ^ 2 ≤ S2) (hS4 : ∀ N, ∑ n ∈ range N, η n ^ 4 ≤ S4)
    (hR : ∀ n, ∀ᵐ ω ∂μ, ‖robbinsMonro F η ξ (fun _ ↦ x₀) n ω - xStar‖ ≤ R)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξM : ∀ n, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ M)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    μ.real {ω | ∃ N : ℕ, 0 < ∑ n ∈ range N, η n ∧
        (‖x₀ - xStar‖ ^ 2 + σ2 * ∑ n ∈ range N, η n ^ 2 + ε) /
          (∑ n ∈ range N, η n) ≤
          f ((range N).centerMass η (fun t ↦ x t ω)) - f xStar} ≤
      Real.exp (-ε ^ 2 /
        (4 * (8 * R ^ 2 * σ2 * S2 + 2 * M ^ 2 * σ2 * S4) +
          2 * (2 * ηmax * R * M + ηmax ^ 2 * M ^ 2) * ε)) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let u : ℕ → Ω → E := fun n ω ↦ (x n ω - xStar) - η n • F (x n ω)
  let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
  let d : ℕ → Ω → ℝ := fun n ω ↦
    (-2 * η n) * ⟪u n ω, ξ n ω⟫_ℝ + η n ^ 2 * (‖ξ n ω‖ ^ 2 - v n ω)
  have hsetup := convex_sgd_martingale_setup hf hF hL hmin hη hη_max hstep hR_nn hM_nn hσ2 hR
    hξm hξM hmean hvar
  rcases hsetup with ⟨hdm, hdc, hdC, hdv, hae⟩
  have hη_max0 : 0 ≤ ηmax := (hη 0).trans (hη_max 0)
  let Cnn : ℝ≥0 := ⟨2 * ηmax * R * M + ηmax ^ 2 * M ^ 2, by positivity⟩
  let vnn : ℝ≥0 := ⟨8 * R ^ 2 * σ2 * S2 + 2 * M ^ 2 * σ2 * S4, by positivity⟩
  have hfreed := bounded_martingale_difference_freedman hdm hdc Cnn hdC vnn hε
  have hae_pv : ∀ᵐ ω ∂μ, ∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω ≤
      8 * η n ^ 2 * R ^ 2 * σ2 + 2 * η n ^ 4 * M ^ 2 * σ2 := ae_all_iff.mpr hdv
  have hsub : μ.real {ω | ∃ N : ℕ, 0 < ∑ n ∈ range N, η n ∧
      (‖x₀ - xStar‖ ^ 2 + σ2 * ∑ n ∈ range N, η n ^ 2 + ε) /
        (∑ n ∈ range N, η n) ≤
        f ((range N).centerMass η (fun t ↦ x t ω)) - f xStar} ≤
      μ.real {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ (vnn : ℝ)} := by
    refine measureReal_le_of_ae_imp ?_
    filter_upwards [hae, hae_pv] with ω hω hpv ⟨N, hNT, hmem⟩
    refine ⟨N, ?_, ?_⟩
    · have h1 := (div_le_iff₀ hNT).mp hmem
      have h2 := hω N hNT
      linarith
    · calc predictableVariance μ ℱ d N ω
          = ∑ n ∈ range N, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω := rfl
        _ ≤ ∑ n ∈ range N, (8 * η n ^ 2 * R ^ 2 * σ2 + 2 * η n ^ 4 * M ^ 2 * σ2) :=
            sum_le_sum fun n _ ↦ hpv n
        _ = (8 * R ^ 2 * σ2) * (∑ n ∈ range N, η n ^ 2) +
              (2 * M ^ 2 * σ2) * (∑ n ∈ range N, η n ^ 4) := by
            rw [sum_add_distrib, mul_sum, mul_sum]
            congr 1 <;> refine sum_congr rfl fun n _ ↦ by ring
        _ ≤ (8 * R ^ 2 * σ2) * S2 + (2 * M ^ 2 * σ2) * S4 := by
            gcongr
            · exact hS2 N
            · exact hS4 N
        _ = (vnn : ℝ) := by
            have hv_val : (vnn : ℝ) = 8 * R ^ 2 * σ2 * S2 + 2 * M ^ 2 * σ2 * S4 := rfl
            rw [hv_val]
  exact hsub.trans hfreed

/-! ### 2. Smooth nonconvex SGD high-probability (Bernstein) and time-uniform (Freedman) bounds -/

private lemma nonconvex_sgd_martingale_setup
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    (hη : ∀ n, 0 ≤ η n) {ηmax G M σ2 : ℝ}
    (hη_max : ∀ n, η n ≤ ηmax) (hstep : ∀ n, (L : ℝ) * η n ≤ 1)
    (hG_nn : 0 ≤ G) (hM_nn : 0 ≤ M) (hσ2 : 0 ≤ σ2)
    (hG : ∀ n, ∀ᵐ ω ∂μ, ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ≤ G)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξM : ∀ n, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ M)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
    let d : ℕ → Ω → ℝ := fun n ω ↦
      -(η n * (1 - (L : ℝ) * η n)) * ⟪F (x n ω), ξ n ω⟫_ℝ +
        ((L : ℝ) * η n ^ 2 / 2) * (‖ξ n ω‖ ^ 2 - v n ω)
    (∀ n, StronglyMeasurable[ℱ (n + 1)] (d n)) ∧
      (∀ n, μ[d n | ℱ n] =ᵐ[μ] 0) ∧
      (∀ n, ∀ᵐ ω ∂μ, ‖d n ω‖ ≤ ηmax * G * M + ((L : ℝ) * ηmax ^ 2 / 2) * M ^ 2) ∧
      (∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ≤ᵐ[μ]
        fun _ ↦ 2 * η n ^ 2 * G ^ 2 * σ2 + (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2) ∧
      (∀ᵐ ω ∂μ, ∀ T : ℕ,
        ∑ n ∈ range T, (η n / 2) * ‖F (x n ω)‖ ^ 2 ≤
          f x₀ - fmin + ((L : ℝ) * σ2 / 2) * ∑ n ∈ range T, η n ^ 2 +
            ∑ n ∈ range T, d n ω) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
  let d : ℕ → Ω → ℝ := fun n ω ↦
    -(η n * (1 - (L : ℝ) * η n)) * ⟪F (x n ω), ξ n ω⟫_ℝ +
      ((L : ℝ) * η n ^ 2 / 2) * (‖ξ n ω‖ ^ 2 - v n ω)
  have hξ2 : ∀ n, MemLp (ξ n) 2 μ := fun n ↦
    ae_memLp_two_of_norm_le (ℱ.le (n + 1)) (hξm n) hM_nn (hξM n)
  have hfacts := mkSGDFacts hF hL η ξ x₀ hξm hξ2
  have hη_max0 : 0 ≤ ηmax := (hη 0).trans (hη_max 0)
  have hmd (n : ℕ) :
      StronglyMeasurable[ℱ (n + 1)] (d n) ∧
        μ[d n | ℱ n] =ᵐ[μ] 0 ∧
        (∀ᵐ ω ∂μ, ‖d n ω‖ ≤ ηmax * G * M + ((L : ℝ) * ηmax ^ 2 / 2) * M ^ 2) ∧
        μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ≤ᵐ[μ]
          fun _ ↦ 2 * η n ^ 2 * G ^ 2 * σ2 + (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2 := by
    have h1L0 : 0 ≤ 1 - (L : ℝ) * η n := sub_nonneg.mpr (hstep n)
    have h1L1 : 1 - (L : ℝ) * η n ≤ 1 := sub_le_self _ (mul_nonneg L.coe_nonneg (hη n))
    have hca : |-(η n * (1 - (L : ℝ) * η n))| ≤ ηmax := by
      rw [abs_neg, abs_of_nonneg (mul_nonneg (hη n) h1L0)]
      exact (mul_le_of_le_one_right (hη n) h1L1).trans (hη_max n)
    have hcb : |(L : ℝ) * η n ^ 2 / 2| ≤ (L : ℝ) * ηmax ^ 2 / 2 := by
      rw [abs_of_nonneg (by positivity)]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hη n) (hη_max n) 2) L.coe_nonneg) zero_le_two
    have hFsm : StronglyMeasurable[ℱ n] (fun ω ↦ F (x n ω)) :=
      hL.continuous.comp_stronglyMeasurable (hfacts.adapted n)
    have hm := martingale_diff_pairing_properties (hum := hFsm) (hwm := hξm n)
      hG_nn hM_nn hσ2 hca hcb (hG n) (hξM n) (hmean n) (hvar n)
    refine ⟨hm.1, hm.2.1, hm.2.2.1, ?_⟩
    have hmono_var : 2 * (-(η n * (1 - (L : ℝ) * η n))) ^ 2 * G ^ 2 * σ2 +
        2 * ((L : ℝ) * η n ^ 2 / 2) ^ 2 * M ^ 2 * σ2 ≤
        2 * η n ^ 2 * G ^ 2 * σ2 + (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2 := by
      have hsq : (-(η n * (1 - (L : ℝ) * η n))) ^ 2 ≤ η n ^ 2 := by
        have h1 : |-(η n * (1 - (L : ℝ) * η n))| ≤ η n := by
          rw [abs_neg, abs_of_nonneg (mul_nonneg (hη n) h1L0)]
          exact mul_le_of_le_one_right (hη n) h1L1
        rw [← sq_abs (-(η n * (1 - (L : ℝ) * η n)))]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have h2 : 2 * ((L : ℝ) * η n ^ 2 / 2) ^ 2 * M ^ 2 * σ2 =
          (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2 := by ring
      nlinarith [mul_le_mul_of_nonneg_right hsq (show 0 ≤ 2 * G ^ 2 * σ2 by positivity)]
    filter_upwards [hm.2.2.2] with ω hω
    exact hω.trans hmono_var
  have hae_v : ∀ᵐ ω ∂μ, ∀ n, v n ω ≤ σ2 := ae_all_iff.mpr hvar
  have hae_ineq : ∀ᵐ ω ∂μ, ∀ T : ℕ,
      ∑ n ∈ range T, (η n / 2) * ‖F (x n ω)‖ ^ 2 ≤
        f x₀ - fmin + ((L : ℝ) * σ2 / 2) * ∑ n ∈ range T, η n ^ 2 +
          ∑ n ∈ range T, d n ω := by
    filter_upwards [hae_v] with ω hω T
    have hstep_pt (n : ℕ) : (η n / 2) * ‖F (x n ω)‖ ^ 2 ≤
        (f (x n ω) - fmin) - (f (x (n + 1) ω) - fmin) +
          ((L : ℝ) * η n ^ 2 / 2) * σ2 + d n ω := by
      have hdesc := descentLemma convex_univ (mem_univ (x n ω)) (mem_univ (x (n + 1) ω))
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hdiff : x (n + 1) ω - x n ω = -(η n • (F (x n ω) + ξ n ω)) := by
        dsimp only [x]; rw [robbinsMonro_succ]; abel_nf
      have hsq : ‖F (x n ω) + ξ n ω‖ ^ 2 =
          ‖F (x n ω)‖ ^ 2 + 2 * ⟪F (x n ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 := norm_add_sq_real _ _
      rw [hdiff, inner_neg_right, real_inner_smul_right, inner_add_right,
        real_inner_self_eq_norm_sq, norm_neg, norm_smul, Real.norm_of_nonneg (hη n),
        mul_pow, hsq] at hdesc
      have hcoeff : η n / 2 ≤ η n - (L : ℝ) * η n ^ 2 / 2 := by
        nlinarith [mul_le_mul_of_nonneg_right (hstep n) (hη n)]
      have hmul_G := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖F (x n ω)‖)
      have hvσ : ((L : ℝ) * η n ^ 2 / 2) * v n ω ≤ ((L : ℝ) * η n ^ 2 / 2) * σ2 :=
        mul_le_mul_of_nonneg_left (hω n) (by positivity)
      dsimp only [d] at *
      linarith
    have hsum : ∀ m, ∑ n ∈ range m, (η n / 2) * ‖F (x n ω)‖ ^ 2 ≤
        (f (x 0 ω) - fmin) - (f (x m ω) - fmin) +
          ∑ n ∈ range m, (((L : ℝ) * η n ^ 2 / 2) * σ2 + d n ω) := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        rw [sum_range_succ, sum_range_succ]
        linarith [hstep_pt k]
    have hx0 : f (x 0 ω) - fmin = f x₀ - fmin := by
      dsimp only [x]; rw [robbinsMonro_zero]
    have hT0 : 0 ≤ f (x T ω) - fmin := sub_nonneg.mpr (hlower (x T ω))
    have hCsum : ∑ n ∈ range T, (((L : ℝ) * η n ^ 2 / 2) * σ2 + d n ω) =
        ((L : ℝ) * σ2 / 2) * ∑ n ∈ range T, η n ^ 2 + ∑ n ∈ range T, d n ω := by
      rw [sum_add_distrib, mul_sum]
      congr 1
      refine sum_congr rfl fun n _ ↦ by ring
    linarith [hsum T]
  exact ⟨fun n ↦ (hmd n).1, fun n ↦ (hmd n).2.1, fun n ↦ (hmd n).2.2.1,
    fun n ↦ (hmd n).2.2.2, hae_ineq⟩

/-- **Finite-horizon Bernstein high-probability bound for smooth nonconvex SGD.** For an
`L`-smooth objective `f` bounded below by `fmin`, bounded gradients `‖F (x n)‖ ≤ G` a.e.,
bounded centered noise `‖ξ n‖ ≤ M` a.e. with conditional variance `≤ σ²`, and stepsizes
`0 ≤ η n ≤ ηmax` satisfying `L η n ≤ 1`, the probability that all iterates in `range T` have
`‖F (x n)‖²` above the best-iterate baseline plus `2 ε / ∑ η n` decays exponentially. This
differs from [ghadimi2013] and [freedman1975] by proving concentration via martingale Bernstein
without sub-Gaussian assumptions. -/
@[main_result, cite ghadimi2013 "Theorem 2.1, nonconvex SGD high-probability bound"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := highProbability)
    (rate := "exp(-ε² / (4 V_T + 2 C ε)) tail bound on best-iterate ‖∇f(x)‖²")]
theorem sgd_nonconvex_high_probability_bernstein
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    (hη : ∀ n, 0 ≤ η n) {ηmax G M σ2 : ℝ}
    (hη_max : ∀ n, η n ≤ ηmax) (hstep : ∀ n, (L : ℝ) * η n ≤ 1)
    (hG_nn : 0 ≤ G) (hM_nn : 0 ≤ M) (hσ2 : 0 ≤ σ2)
    (hG : ∀ n, ∀ᵐ ω ∂μ, ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ≤ G)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξM : ∀ n, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ M)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2)
    {T : ℕ} (hT : 0 < ∑ n ∈ range T, η n) {ε : ℝ} (hε : 0 ≤ ε) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    μ.real {ω | ∀ n ∈ range T,
        (2 * (f x₀ - fmin) + (L : ℝ) * σ2 * ∑ k ∈ range T, η k ^ 2 + 2 * ε) /
          (∑ k ∈ range T, η k) ≤ ‖F (x n ω)‖ ^ 2} ≤
      Real.exp (-ε ^ 2 /
        (4 * ∑ n ∈ range T, (2 * η n ^ 2 * G ^ 2 * σ2 + (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2) +
          2 * (ηmax * G * M + ((L : ℝ) * ηmax ^ 2 / 2) * M ^ 2) * ε)) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
  let d : ℕ → Ω → ℝ := fun n ω ↦
    -(η n * (1 - (L : ℝ) * η n)) * ⟪F (x n ω), ξ n ω⟫_ℝ +
      ((L : ℝ) * η n ^ 2 / 2) * (‖ξ n ω‖ ^ 2 - v n ω)
  have hsetup := nonconvex_sgd_martingale_setup hF hL hlower hη hη_max hstep hG_nn hM_nn hσ2 hG
    hξm hξM hmean hvar
  rcases hsetup with ⟨hdm, hdc, hdC, hdv, hae⟩
  have hη_max0 : 0 ≤ ηmax := (hη 0).trans (hη_max 0)
  let Cnn : ℝ≥0 := ⟨ηmax * G * M + ((L : ℝ) * ηmax ^ 2 / 2) * M ^ 2, by positivity⟩
  let vnn : ℕ → ℝ≥0 := fun n ↦
    ⟨2 * η n ^ 2 * G ^ 2 * σ2 + (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2, by positivity⟩
  have hbern := bounded_martingale_difference_bernstein_upper_tail hdm hdc Cnn hdC vnn hdv T hε
  have hsub : μ.real {ω | ∀ n ∈ range T,
      (2 * (f x₀ - fmin) + (L : ℝ) * σ2 * ∑ k ∈ range T, η k ^ 2 + 2 * ε) /
        (∑ k ∈ range T, η k) ≤ ‖F (x n ω)‖ ^ 2} ≤
      μ.real {ω | ε ≤ ∑ n ∈ range T, d n ω} := by
    refine measureReal_le_of_ae_imp ?_
    filter_upwards [hae] with ω hω hmem
    let B := (2 * (f x₀ - fmin) + (L : ℝ) * σ2 * ∑ k ∈ range T, η k ^ 2 + 2 * ε) /
      (∑ k ∈ range T, η k)
    have hlow : (∑ n ∈ range T, η n / 2) * B ≤
        ∑ n ∈ range T, (η n / 2) * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 := by
      rw [sum_mul]
      refine sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hmem n hn) (by linarith [hη n])
    have hsum_half : ∑ n ∈ range T, η n / 2 = (∑ n ∈ range T, η n) / 2 := by
      rw [← sum_div]
    have hB_eq : (∑ n ∈ range T, η n) / 2 * B =
        f x₀ - fmin + ((L : ℝ) * σ2 / 2) * ∑ k ∈ range T, η k ^ 2 + ε := by
      dsimp only [B]
      have hne := hT.ne'
      field_simp
    have h2 := hω T
    linarith [hsum_half ▸ hlow, hB_eq]
  exact hsub.trans hbern

/-- **Anytime (time-uniform) Freedman bound for smooth nonconvex SGD.** Under the hypotheses of
`sgd_nonconvex_high_probability_bernstein` together with uniform bounds `∑_{n<N} η n² ≤ S₂` and
`∑_{n<N} η n⁴ ≤ S₄` for all `N`, the probability that all iterates up to some horizon `N` remain
above the stationary-point threshold plus `2 ε / ∑ η n` is bounded exponentially.
This differs from [freedman1975] by applying the anytime inequality to smooth nonconvex SGD. -/
@[main_result, cite freedman1975 "Theorem 1.6, anytime nonconvex SGD tail bound via Freedman"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := timeUniform)
    (rate := "All-time exp(-ε² / (4 V + 2 C ε)) tail bound on best-iterate ‖∇f(x)‖²")]
theorem sgd_nonconvex_time_uniform_freedman
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    (hη : ∀ n, 0 ≤ η n) {ηmax G M σ2 S2 S4 : ℝ}
    (hη_max : ∀ n, η n ≤ ηmax) (hstep : ∀ n, (L : ℝ) * η n ≤ 1)
    (hG_nn : 0 ≤ G) (hM_nn : 0 ≤ M) (hσ2 : 0 ≤ σ2) (hS2_nn : 0 ≤ S2) (hS4_nn : 0 ≤ S4)
    (hS2 : ∀ N, ∑ n ∈ range N, η n ^ 2 ≤ S2) (hS4 : ∀ N, ∑ n ∈ range N, η n ^ 4 ≤ S4)
    (hG : ∀ n, ∀ᵐ ω ∂μ, ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ≤ G)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξM : ∀ n, ∀ᵐ ω ∂μ, ‖ξ n ω‖ ≤ M)
    (hmean : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hvar : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ2)
    {ε : ℝ} (hε : 0 ≤ ε) :
    let x := robbinsMonro F η ξ (fun _ ↦ x₀)
    μ.real {ω | ∃ N : ℕ, 0 < ∑ n ∈ range N, η n ∧ ∀ n ∈ range N,
        (2 * (f x₀ - fmin) + (L : ℝ) * σ2 * ∑ k ∈ range N, η k ^ 2 + 2 * ε) /
          (∑ k ∈ range N, η k) ≤ ‖F (x n ω)‖ ^ 2} ≤
      Real.exp (-ε ^ 2 /
        (4 * (2 * G ^ 2 * σ2 * S2 + (L : ℝ) ^ 2 * M ^ 2 * σ2 * S4 / 2) +
          2 * (ηmax * G * M + ((L : ℝ) * ηmax ^ 2 / 2) * M ^ 2) * ε)) := by
  let x := robbinsMonro F η ξ (fun _ ↦ x₀)
  let v : ℕ → Ω → ℝ := fun n ↦ μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n]
  let d : ℕ → Ω → ℝ := fun n ω ↦
    -(η n * (1 - (L : ℝ) * η n)) * ⟪F (x n ω), ξ n ω⟫_ℝ +
      ((L : ℝ) * η n ^ 2 / 2) * (‖ξ n ω‖ ^ 2 - v n ω)
  have hsetup := nonconvex_sgd_martingale_setup hF hL hlower hη hη_max hstep hG_nn hM_nn hσ2 hG
    hξm hξM hmean hvar
  rcases hsetup with ⟨hdm, hdc, hdC, hdv, hae⟩
  have hη_max0 : 0 ≤ ηmax := (hη 0).trans (hη_max 0)
  let Cnn : ℝ≥0 := ⟨ηmax * G * M + ((L : ℝ) * ηmax ^ 2 / 2) * M ^ 2, by positivity⟩
  let vnn : ℝ≥0 := ⟨2 * G ^ 2 * σ2 * S2 + (L : ℝ) ^ 2 * M ^ 2 * σ2 * S4 / 2, by positivity⟩
  have hfreed := bounded_martingale_difference_freedman hdm hdc Cnn hdC vnn hε
  have hae_pv : ∀ᵐ ω ∂μ, ∀ n, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω ≤
      2 * η n ^ 2 * G ^ 2 * σ2 + (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2 := ae_all_iff.mpr hdv
  have hsub : μ.real {ω | ∃ N : ℕ, 0 < ∑ n ∈ range N, η n ∧ ∀ n ∈ range N,
      (2 * (f x₀ - fmin) + (L : ℝ) * σ2 * ∑ k ∈ range N, η k ^ 2 + 2 * ε) /
        (∑ k ∈ range N, η k) ≤ ‖F (x n ω)‖ ^ 2} ≤
      μ.real {ω | ∃ N, ε ≤ ∑ n ∈ range N, d n ω ∧ predictableVariance μ ℱ d N ω ≤ (vnn : ℝ)} := by
    refine measureReal_le_of_ae_imp ?_
    filter_upwards [hae, hae_pv] with ω hω hpv ⟨N, hNT, hmem⟩
    refine ⟨N, ?_, ?_⟩
    · let B := (2 * (f x₀ - fmin) + (L : ℝ) * σ2 * ∑ k ∈ range N, η k ^ 2 + 2 * ε) /
        (∑ k ∈ range N, η k)
      have hlow : (∑ n ∈ range N, η n / 2) * B ≤
          ∑ n ∈ range N, (η n / 2) * ‖F (robbinsMonro F η ξ (fun _ ↦ x₀) n ω)‖ ^ 2 := by
        rw [sum_mul]
        refine sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hmem n hn) (by linarith [hη n])
      have hsum_half : ∑ n ∈ range N, η n / 2 = (∑ n ∈ range N, η n) / 2 := by
        rw [← sum_div]
      have hB_eq : (∑ n ∈ range N, η n) / 2 * B =
          f x₀ - fmin + ((L : ℝ) * σ2 / 2) * ∑ k ∈ range N, η k ^ 2 + ε := by
        have hne := hNT.ne'
        dsimp only [B]
        field_simp
      have h2 := hω N
      linarith [hsum_half ▸ hlow, hB_eq]
    · calc predictableVariance μ ℱ d N ω
          = ∑ n ∈ range N, μ[fun ω ↦ (d n ω) ^ 2 | ℱ n] ω := rfl
        _ ≤ ∑ n ∈ range N,
            (2 * η n ^ 2 * G ^ 2 * σ2 + (L : ℝ) ^ 2 * η n ^ 4 * M ^ 2 * σ2 / 2) :=
            sum_le_sum fun n _ ↦ hpv n
        _ = (2 * G ^ 2 * σ2) * (∑ n ∈ range N, η n ^ 2) +
              ((L : ℝ) ^ 2 * M ^ 2 * σ2 / 2) * (∑ n ∈ range N, η n ^ 4) := by
            rw [sum_add_distrib, mul_sum, mul_sum]
            congr 1 <;> refine sum_congr rfl fun n _ ↦ by ring
        _ ≤ (2 * G ^ 2 * σ2) * S2 + ((L : ℝ) ^ 2 * M ^ 2 * σ2 / 2) * S4 := by
            gcongr
            · exact hS2 N
            · exact hS4 N
        _ = (vnn : ℝ) := by
            have hv_val : (vnn : ℝ) = 2 * G ^ 2 * σ2 * S2 + (L : ℝ) ^ 2 * M ^ 2 * σ2 * S4 / 2 := rfl
            rw [hv_val]
            ring
  exact hsub.trans hfreed

end OptimizationDynamics.StochasticOptimization
