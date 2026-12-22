/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Martingale.ContinuousVilleInfinite
import OptimizationDynamics.Foundations.MeasureTheory.Integral.MeanSquareLimits
import OptimizationDynamics.Probability.WienerEulerConvergence
public import OptimizationDynamics.Probability.MultiplicativeStability
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.NormNum.RealSqrt
public import OptimizationDynamics.Probability.GlobalWienerSDE
import OptimizationDynamics.Probability.GlobalWienerAttraction
import OptimizationDynamics.Probability.WienerEulerDissipative

/-! # Actual original nonlinear dissipative Wiener dynamics

Raw globally Lipschitz scalar coefficients and quadratic dissipativity give
actual exponential second-moment control and almost-sure full-time
attraction of one constructed original global strong solution. Original
Euler convergence and bounded rational Lyapunov calculus derive every
moment and path-limit assertion.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal

namespace OptimizationDynamics

/-- The actual dissipative Euler geometric factors converge to the
continuous exponential bound under refining finite meshes. -/
theorem tendsto_dissipative_euler_factor (κ : ℝ) (Lb : ℝ≥0) (T : ℝ≥0) :
    Tendsto (fun N : ℕ ↦
      (1 - κ * (T / (N + 1 : ℕ) : ℝ≥0) +
        (Lb : ℝ) ^ 2 * (T / (N + 1 : ℕ) : ℝ≥0) ^ 2) ^ (N + 1))
      atTop (𝓝 (Real.exp (-κ * (T : ℝ)))) := by
  let g (n : ℕ) : ℝ := -κ * (T : ℝ) / n + ((Lb : ℝ) * (T : ℝ)) ^ 2 / (n : ℝ) ^ 2
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop (𝓝 (-κ * (T : ℝ))) := by
    have ht : Tendsto (fun n : ℕ ↦ -κ * (T : ℝ) +
        ((Lb : ℝ) * (T : ℝ)) ^ 2 / n) atTop (𝓝 (-κ * (T : ℝ))) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat (((Lb : ℝ) * (T : ℝ)) ^ 2))
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    dsimp [g]
    field_simp
  have hp := (Real.tendsto_one_add_pow_exp_of_tendsto hlim).comp (tendsto_add_atTop_nat 1)
  convert hp using 1
  funext N
  simp only [g, NNReal.coe_div, NNReal.coe_natCast]
  congr 1
  ring

/-- The actual original Euler strong limit transfers its raw dissipative
second-moment bounds to the same original finite-horizon SDE solution. -/
theorem IsWienerSDESolution.dissipative_second_moment {T : ℝ≥0} {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T b σ x₀ X H) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (hb0 : b 0 = 0) {κ : ℝ}
    (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) :
    (∫ ω, X T ω ^ 2 ∂wienerMeasure) ≤ x₀ ^ 2 * Real.exp (-κ * (T : ℝ)) := by
  obtain ⟨K, _hK, hmoment⟩ := hX.exists_uniform_second_moment hb
  let Y (N : ℕ) := wienerEulerState b σ (T / (N + 1 : ℕ)) x₀ (N + 1)
  have hY (N : ℕ) : MemLp (Y N) 2 wienerMeasure := wienerEulerState_memLp hb hσ _ _ _
  have herror : Tendsto (fun N ↦ ∫ ω, (Y N ω - X T ω) ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
    apply (hX.euler_mean_square_convergence hb hσ).congr'
    apply Eventually.of_forall
    intro N
    apply integral_congr_ae
    exact ae_of_all _ (fun ω ↦ by dsimp [Y]; ring)
  have hactual := integral_sq_tendsto_of_mean_square (hmoment T le_rfl).1 hY herror
  have hupper := (tendsto_dissipative_euler_factor κ Lb T).const_mul (x₀ ^ 2)
  exact le_of_tendsto_of_tendsto hactual hupper (Eventually.of_forall fun N ↦
    wienerEulerState_dissipative_second_moment hb hσ hb0 hd _ x₀ (N + 1))

/-- The same actual original global solution has the exponential
second-moment bound at every original time. -/
theorem IsGlobalWienerSDESolution.dissipative_second_moment {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (hb0 : b 0 = 0) {κ : ℝ}
    (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) (t : ℝ≥0) :
    (∫ ω, X t ω ^ 2 ∂wienerMeasure) ≤ x₀ ^ 2 * Real.exp (-κ * (t : ℝ)) :=
  (hX t).choose_spec.dissipative_second_moment hb hσ hb0 hd

/-- Strict raw quadratic dissipativity gives mean-square convergence
of the actual original global solution on the full continuous time axis. -/
theorem IsGlobalWienerSDESolution.dissipative_second_moment_tendsto_zero {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (hb0 : b 0 = 0) {κ : ℝ}
    (hκ : 0 < κ) (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
  have hco : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he := Real.tendsto_exp_atBot.comp (hco.const_mul_atTop_of_neg (neg_neg_of_pos hκ))
  have hlim : Tendsto (fun t : ℝ≥0 ↦ x₀ ^ 2 * Real.exp (-κ * (t : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero, Function.comp_def] using he.const_mul (x₀ ^ 2)
  exact squeeze_zero (fun t ↦ integral_nonneg (fun ω ↦ sq_nonneg (X t ω)))
    (hX.dissipative_second_moment hb hσ hb0 hd) hlim

/-- Raw quadratic dissipativity makes the bounded rational Lyapunov
generator nonpositive without differentiability assumptions on coefficients. -/
theorem dissipative_boundedQuadratic_generator_nonpos {b σ : ℝ → ℝ} {κ : ℝ} (hκ : 0 ≤ κ)
    (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) (x : ℝ) :
    scalarDiffusionGenerator b σ boundedQuadraticLyapunov' boundedQuadraticLyapunov'' x ≤ 0 := by
  have heq : scalarDiffusionGenerator b σ boundedQuadraticLyapunov'
      boundedQuadraticLyapunov'' x =
      ((2 * x * b x + σ x ^ 2) * (1 + x ^ 2) - 4 * σ x ^ 2 * x ^ 2) /
        (1 + x ^ 2) ^ 3 := by
    dsimp [scalarDiffusionGenerator, boundedQuadraticLyapunov', boundedQuadraticLyapunov'']
    field_simp
    ring
  rw [heq]
  apply div_nonpos_of_nonpos_of_nonneg
  · have hfirst : 2 * x * b x + σ x ^ 2 ≤ 0 :=
      (hd x).trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ) (sq_nonneg x))
    have hprod := mul_nonpos_of_nonpos_of_nonneg hfirst (by positivity : 0 ≤ 1 + x ^ 2)
    have hsecond : 0 ≤ 4 * σ x ^ 2 * x ^ 2 := by positivity
    linarith
  · positivity

/-- The actual original global nonlinear dissipative solution converges
almost surely to zero over the full continuous time axis. -/
theorem IsGlobalWienerSDESolution.dissipative_tendsto_zero_ae {b σ : ℝ → ℝ}
    {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (hb0 : b 0 = 0) {κ : ℝ}
    (hκ : 0 < κ) (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) :
    ∀ᵐ ω ∂wienerMeasure, Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0) := by
  have hSuper := hX.lyapunov_supermartingale hb
    boundedQuadraticLyapunov_hasDerivAt boundedQuadraticLyapunov'_hasDerivAt
    boundedQuadraticLyapunov''_continuous boundedQuadraticLyapunov'_abs_le
    boundedQuadraticLyapunov''_abs_le (dissipative_boundedQuadratic_generator_nonpos hκ.le hd)
  have hVcont : Continuous boundedQuadraticLyapunov :=
    Differentiable.continuous (fun x ↦ (boundedQuadraticLyapunov_hasDerivAt x).differentiableAt)
  have hcts : ∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ boundedQuadraticLyapunov (X t ω)) :=
    (hX.continuous hb).mono (fun ω hω ↦ hVcont.comp hω)
  have hsquare (t : ℝ≥0) : Integrable (fun ω ↦ X t ω ^ 2) wienerMeasure := by
    obtain ⟨K, _hK, hm⟩ := (hX t).choose_spec.exists_uniform_second_moment hb
    exact (hm t le_rfl).1.integrable_sq
  have hVle (x : ℝ) : boundedQuadraticLyapunov x ≤ x ^ 2 :=
    div_le_self (sq_nonneg x) (by linarith [sq_nonneg x])
  have hbound (t : ℝ≥0) : (∫ ω, boundedQuadraticLyapunov (X t ω) ∂wienerMeasure) ≤
      ∫ ω, X t ω ^ 2 ∂wienerMeasure :=
    integral_mono (hSuper.integrable t) (hsquare t) (fun ω ↦ hVle (X t ω))
  have hmean : Tendsto (fun t : ℝ≥0 ↦ ∫ ω, boundedQuadraticLyapunov (X t ω) ∂wienerMeasure)
      atTop (𝓝 0) :=
    squeeze_zero (fun t ↦ integral_nonneg (fun ω ↦ boundedQuadraticLyapunov_nonneg (X t ω)))
      hbound (hX.dissipative_second_moment_tendsto_zero hb hσ hb0 hκ hd)
  have hAE := hSuper.continuous_attraction_of_mean_tendsto_zero
    (fun t ω ↦ boundedQuadraticLyapunov_nonneg (X t ω)) hcts hmean
  filter_upwards [hAE] with ω hV
  have habs : Tendsto (fun t : ℝ≥0 ↦ |X t ω|) atTop (𝓝 0) := by
    apply tendsto_order.mpr
    constructor
    · intro a ha
      exact Eventually.of_forall (fun t ↦ ha.trans_le (abs_nonneg (X t ω)))
    · intro b hb
      have hlevel : 0 < b ^ 2 / (1 + b ^ 2) := div_pos (sq_pos_of_pos hb) (by positivity)
      filter_upwards [hV.eventually (Iio_mem_nhds hlevel)] with t ht
      by_contra hnot
      exact (not_le_of_gt ht) (boundedQuadraticLyapunov_level hb (le_of_not_gt hnot))
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by
    simpa only [sub_zero, Real.norm_eq_abs] using habs)

/-- **Constructed original nonlinear dissipative Wiener attraction.**
This differs from [mathfin2026calculus] by deriving actual exponential
second-moment decay from raw nonlinear quadratic dissipativity through the
original coupled Euler strong limit. One original global strong solution
has genuine L2 slices, the bound at every time, mean-square convergence,
almost-sure continuous-time attraction and original pathwise uniqueness.
The actual bounded rational Lyapunov generator and its vanishing means are
derived; coefficient differentiability and supplied moments or path limits
are not hypotheses.
-/
@[main_result, cite mathfin2026calculus "Filtered.SDEGlobal and ItoFormulaL2"
  (relation := adapted)]
theorem exists_global_wiener_dissipative_attracting {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (hb0 : b 0 = 0) {κ : ℝ}
    (hκ : 0 < κ) (hd : ∀ x, 2 * x * b x + σ x ^ 2 ≤ -κ * x ^ 2) (x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution b σ x₀ X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      (∀ t : ℝ≥0, MemLp (X t) 2 wienerMeasure ∧
        (∫ ω, X t ω ^ 2 ∂wienerMeasure) ≤ x₀ ^ 2 * Real.exp (-κ * (t : ℝ))) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (𝓝 0) ∧
      (∀ᵐ ω ∂wienerMeasure, Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (𝓝 0)) ∧
      (∀ Y, IsGlobalWienerSDESolution b σ x₀ Y →
        ∀ᵐ ω ∂wienerMeasure, ∀ t, Y t ω = X t ω) := by
  obtain ⟨X, hX, hcts, hu⟩ := exists_unique_global_wiener_lipschitz_sde hb hσ x₀
  refine ⟨X, hX, hcts, ?_, hX.dissipative_second_moment_tendsto_zero hb hσ hb0 hκ hd,
    hX.dissipative_tendsto_zero_ae hb hσ hb0 hκ hd, hu⟩
  intro t
  obtain ⟨K, _hK, hm⟩ := (hX t).choose_spec.exists_uniform_second_moment hb
  exact ⟨(hm t le_rfl).1, hX.dissipative_second_moment hb hσ hb0 hd t⟩

end OptimizationDynamics
