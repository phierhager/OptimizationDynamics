/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.StochasticOptimization.ZerothOrderGaussian
public import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Convergence.StochasticOptimization.BiasedSGD
import OptimizationDynamics.Operator.SmoothGradient

/-!
# Zeroth-order stochastic optimization

Smoothing regularity, Nesterov–Spokoiny [nesterov2017] bias/variance bounds, Gaussian Stein's
lemma, and finite-time zeroth-order SGD convergence bounds (reusing `robbinsMonro`,
`biasedSgd_nonconvex_expected_gradient_sq_le`, and
`biasedSgd_convex_ergodic_expected_objective_gap_le`).

## Main results

* `zo_gaussian_stein_unbiased`: Gaussian Stein's lemma identifying the expectation of both the
  forward and central two-point estimators with `∇ f_μ(x)`.
* `zo_smoothed_approx_le`: smoothing accuracy `|f_μ(x) - f(x)| ≤ μ² L d / 2`.
* `zo_directional_bias_le` and `zo_two_point_bias_le`: dimension-free `|μ| L / 2` directional
  smoothing bias contrasted with the explicit `|μ| L M₃ / 2` isotropic randomization bias.
* `zo_two_point_second_moment_le`: `E[‖g_μ(x, u)‖²] ≤ 2 C₂ ‖∇f(x)‖² + L² μ² M₆ / 2`.
* `zo_nonconvex_expected_gradient_sq_le` and `zo_nonconvex_noisy_expected_gradient_sq_le`:
  smooth nonconvex zeroth-order SGD convergence for exact and noisy two-point oracles.
* `zo_convex_ergodic_expected_objective_gap_le`: `O(L R² √(C₂ / T))` ergodic objective gap
  bound for smooth convex zeroth-order SGD.
-/

noncomputable section

public section

open Finset MeasureTheory ProbabilityTheory Set Filter Topology
open scoped InnerProductSpace NNReal ENNReal

namespace OptimizationDynamics.StochasticOptimization

/-! ### 1. Smoothing regularity and growth helpers -/

private lemma smooth_growth_bound {d : ℕ} {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F) (x₀ x : Euc d) :
    |f x - f x₀| ≤ ‖F x₀‖ * ‖x - x₀‖ + (L : ℝ) * ‖x - x₀‖ ^ 2 / 2 ∧
      ‖F x‖ ≤ ‖F x₀‖ + (L : ℝ) * ‖x - x₀‖ := by
  have hlip : ‖F x‖ ≤ ‖F x₀‖ + (L : ℝ) * ‖x - x₀‖ := by
    calc ‖F x‖ = ‖(F x - F x₀) + F x₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖F x - F x₀‖ + ‖F x₀‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * ‖x - x₀‖ + ‖F x₀‖ := by gcongr; exact hL.norm_sub_le x x₀
      _ = ‖F x₀‖ + (L : ℝ) * ‖x - x₀‖ := add_comm _ _
  have hup := descentLemma convex_univ (mem_univ x₀) (mem_univ x)
    (fun z _ ↦ hF z) hL.lipschitzOnWith
  have hneg := descentLemma convex_univ (mem_univ x₀) (mem_univ x)
    (f := -f) (F := fun z ↦ -F z)
    (fun z _ ↦ by rw [map_neg]; exact (hF z).neg) hL.neg.lipschitzOnWith
  have h1 : f x - f x₀ ≤ ‖F x₀‖ * ‖x - x₀‖ + (L : ℝ) * ‖x - x₀‖ ^ 2 / 2 := by
    linarith [real_inner_le_norm (F x₀) (x - x₀)]
  have h2 : f x₀ - f x ≤ ‖F x₀‖ * ‖x - x₀‖ + (L : ℝ) * ‖x - x₀‖ ^ 2 / 2 := by
    have hneg' : -f x ≤ -f x₀ + ⟪-F x₀, x - x₀⟫_ℝ + (L : ℝ) * ‖x - x₀‖ ^ 2 / 2 := by
      simpa only [Pi.neg_apply, innerSL_apply_apply] using hneg
    rw [inner_neg_left] at hneg'
    have hcs0 : -⟪F x₀, x - x₀⟫_ℝ ≤ ‖F x₀‖ * ‖x - x₀‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm (F x₀) (x - x₀))
    linarith
  exact ⟨abs_le.mpr ⟨by linarith, h1⟩, hlip⟩

private lemma two_point_scalar_err {d : ℕ} {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μ : ℝ} (hμ : μ ≠ 0) (x u : Euc d) :
    |(f (x + μ • u) - f (x - μ • u)) / (2 * μ) - ⟪F x, u⟫_ℝ| ≤
      (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 2 := by
  have h1 := descentLemma convex_univ (mem_univ x) (mem_univ (x + μ • u))
    (fun z _ ↦ hF z) hL.lipschitzOnWith
  have h2 := descentLemma convex_univ (mem_univ x) (mem_univ (x + μ • u))
    (f := -f) (F := fun z ↦ -F z)
    (fun z _ ↦ by rw [map_neg]; exact (hF z).neg) hL.neg.lipschitzOnWith
  have h3 := descentLemma convex_univ (mem_univ x) (mem_univ (x - μ • u))
    (fun z _ ↦ hF z) hL.lipschitzOnWith
  have h4 := descentLemma convex_univ (mem_univ x) (mem_univ (x - μ • u))
    (f := -f) (F := fun z ↦ -F z)
    (fun z _ ↦ by rw [map_neg]; exact (hF z).neg) hL.neg.lipschitzOnWith
  have hnp : ‖x + μ • u - x‖ ^ 2 = μ ^ 2 * ‖u‖ ^ 2 := by
    rw [show x + μ • u - x = μ • u by abel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hnm : ‖x - μ • u - x‖ ^ 2 = μ ^ 2 * ‖u‖ ^ 2 := by
    rw [show x - μ • u - x = -(μ • u) by abel, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
  rw [hnp, show x + μ • u - x = μ • u by abel, real_inner_smul_right] at h1
  have h2' : -f (x + μ • u) + f x ≤ -μ * ⟪F x, u⟫_ℝ + (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
    have h2s : -f (x + μ • u) ≤ -f x + -(μ * ⟪F x, u⟫_ℝ) + (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
      simpa only [Pi.neg_apply, innerSL_apply_apply, show x + μ • u - x = μ • u by abel,
        norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_neg_left, real_inner_smul_right] using h2
    linarith
  rw [hnm, show x - μ • u - x = -(μ • u) by abel, inner_neg_right, real_inner_smul_right] at h3
  have h4' : -f (x - μ • u) + f x ≤ μ * ⟪F x, u⟫_ℝ + (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
    have h4s : -f (x - μ • u) ≤ -f x + μ * ⟪F x, u⟫_ℝ + (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
      simpa only [Pi.neg_apply, innerSL_apply_apply, show x - μ • u - x = -(μ • u) by abel,
        norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
        inner_neg_left, inner_neg_right, real_inner_smul_right, neg_neg] using h4
    linarith
  have hnum : |f (x + μ • u) - f (x - μ • u) - 2 * μ * ⟪F x, u⟫_ℝ| ≤
      (L : ℝ) * μ ^ 2 * ‖u‖ ^ 2 := by rw [abs_le]; constructor <;> linarith
  have heq : (f (x + μ • u) - f (x - μ • u)) / (2 * μ) - ⟪F x, u⟫_ℝ =
      (f (x + μ • u) - f (x - μ • u) - 2 * μ * ⟪F x, u⟫_ℝ) / (2 * μ) := by field_simp
  rw [heq, abs_div, abs_mul, abs_of_pos (two_pos : (0 : ℝ) < 2)]
  calc _ ≤ ((L : ℝ) * μ ^ 2 * ‖u‖ ^ 2) / (2 * |μ|) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 2 := by
        rw [show μ ^ 2 = |μ| ^ 2 from (sq_abs μ).symm]; field_simp

private lemma integrable_obj_shift {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (μ : ℝ) (x : Euc d) :
    Integrable (fun u : Euc d ↦ f (x + μ • u)) ν := by
  have := hν.isProbability
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  have hdom : Integrable (fun u : Euc d ↦
      |f x| + (‖F x‖ * |μ|) * ‖u‖ ^ 1 + ((L : ℝ) * μ ^ 2 / 2) * ‖u‖ ^ 2) ν :=
    ((integrable_const _).fun_add
      ((integrable_norm_pow_of_six hν.memLp_six 1 (by decide)).const_mul _)).fun_add
      ((integrable_norm_pow_of_six hν.memLp_six 2 (by decide)).const_mul _)
  have hshift_c : Continuous (fun u : Euc d ↦ x + μ • u) :=
    continuous_const.add ((continuous_id : Continuous (id : Euc d → Euc d)).const_smul μ)
  refine hdom.mono' (hfc.comp hshift_c).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  have hg := (smooth_growth_bound hF hL x (x + μ • u)).1
  rw [show x + μ • u - x = μ • u by abel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hg
  rw [Real.norm_eq_abs]
  have htri : |f (x + μ • u)| ≤ |f x| + |f (x + μ • u) - f x| := by
    have := abs_add_le (f x) (f (x + μ • u) - f x); simpa using this
  rw [pow_one]; linarith

private lemma integrable_grad_shift {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {F : Euc d → Euc d} {L : NNReal} (hL : LipschitzWith L F) (μ : ℝ) (x : Euc d) :
    Integrable (fun u : Euc d ↦ F (x + μ • u)) ν := by
  have := hν.isProbability
  have hdom : Integrable (fun u : Euc d ↦ ‖F x‖ + ((L : ℝ) * |μ|) * ‖u‖ ^ 1) ν :=
    (integrable_const _).fun_add
      ((integrable_norm_pow_of_six hν.memLp_six 1 (by decide)).const_mul _)
  have hshift_c : Continuous (fun u : Euc d ↦ x + μ • u) :=
    continuous_const.add ((continuous_id : Continuous (id : Euc d → Euc d)).const_smul μ)
  refine hdom.mono' (hL.continuous.comp hshift_c).aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  have h := hL.norm_sub_le (x + μ • u) x
  rw [show x + μ • u - x = μ • u by abel, norm_smul, Real.norm_eq_abs] at h
  have htri : ‖F (x + μ • u)‖ ≤ ‖F x‖ + ‖F (x + μ • u) - F x‖ := by
    have := norm_add_le (F x) (F (x + μ • u) - F x); simpa using this
  rw [pow_one]; linarith

/-- **Exact gradient of the smoothed objective.** For any isotropic smoothing measure `ν` and
`L`-smooth `f` with gradient `F`, `f_μ` is Fréchet differentiable everywhere with gradient
`smoothedGrad ν F μ x = ∫ u, F (x + μ • u) ∂ν`. -/
@[nolint provenance taxonomy]
theorem hasFDerivAt_smoothedObj {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (μ : ℝ) (x : Euc d) :
    HasFDerivAt (smoothedObj ν f μ) (innerSL ℝ (smoothedGrad ν F μ x)) x := by
  have := hν.isProbability
  let bound : Euc d → ℝ := fun u ↦ ‖F x‖ + (L : ℝ) + ((L : ℝ) * |μ|) * ‖u‖ ^ 1
  have hbound_int : Integrable bound ν :=
    (integrable_const _).fun_add
      ((integrable_norm_pow_of_six hν.memLp_six 1 (by decide)).const_mul _)
  have hshift_c (z : Euc d) : Continuous (fun u : Euc d ↦ z + μ • u) :=
    continuous_const.add ((continuous_id : Continuous (id : Euc d → Euc d)).const_smul μ)
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z u ↦ f (z + μ • u))
    (F' := fun z u ↦ innerSL ℝ (F (z + μ • u))) (bound := bound)
    (Metric.ball_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun z ↦
      ((continuous_iff_continuousAt.mpr fun w ↦ (hF w).continuousAt).comp
        (hshift_c z)).aestronglyMeasurable)
    (integrable_obj_shift hν hF hL μ x)
    (((innerSL ℝ).continuous.comp (hL.continuous.comp (hshift_c x))).aestronglyMeasurable)
    (ae_of_all _ fun u z hz ↦ by
      rw [innerSL_apply_norm]
      have hzx : ‖z - x‖ ≤ 1 := by rw [Metric.mem_ball, dist_eq_norm] at hz; exact hz.le
      have h1 := hL.norm_sub_le (z + μ • u) x
      have h2 : ‖z + μ • u - x‖ ≤ 1 + |μ| * ‖u‖ := by
        calc ‖z + μ • u - x‖ = ‖(z - x) + μ • u‖ := by
              rw [show z + μ • u - x = (z - x) + μ • u by abel]
          _ ≤ ‖z - x‖ + ‖μ • u‖ := norm_add_le _ _
          _ = ‖z - x‖ + |μ| * ‖u‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ 1 + |μ| * ‖u‖ := by gcongr
      have htri : ‖F (z + μ • u)‖ ≤ ‖F x‖ + ‖F (z + μ • u) - F x‖ := by
        have := norm_add_le (F x) (F (z + μ • u) - F x); simpa using this
      dsimp only [bound]
      linarith [mul_le_mul_of_nonneg_left h2 L.coe_nonneg])
    hbound_int
    (ae_of_all _ fun u z _ ↦ by
      have hshift : HasFDerivAt (fun w : Euc d ↦ w + μ • u) (ContinuousLinearMap.id ℝ _) z :=
        (hasFDerivAt_id z).add_const (μ • u)
      exact ((hF (z + μ • u)).comp z hshift).congr_fderiv
        (ContinuousLinearMap.comp_id (innerSL ℝ (F (z + μ • u)))))
  rw [smoothedGrad, ← (innerSL ℝ).integral_comp_comm (integrable_grad_shift hν hL μ x)]
  exact hres

/-! ### 2. Gaussian Stein's lemma (unbiasedness for `∇ f_μ`) -/

private lemma zo_gaussian_stein_coord {d : ℕ} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing (stdGaussianVec d) M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (x : Euc d) (μ : ℝ) (i : Fin d) :
    ∫ u, f (x + μ • u) * u i ∂(stdGaussianVec d) =
      μ * ∫ u, (F (x + μ • u)) i ∂(stdGaussianVec d) := by
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  cases d with
  | zero => exact Fin.elim0 i
  | succ n =>
    let πn := Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
    let π := Measure.pi fun _ : Fin (n + 1) ↦ gaussianReal 0 1
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
    have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ gaussianReal 0 1) i
    have hshift_c : Continuous (fun u : Euc (n + 1) ↦ x + μ • u) :=
      continuous_const.add
        ((continuous_id : Continuous (id : Euc (n + 1) → Euc (n + 1))).const_smul μ)
    have hmeas_l : AEStronglyMeasurable
        (fun u : Euc (n + 1) ↦ f (x + μ • u) * u i) (stdGaussianVec (n + 1)) :=
      ((hfc.comp hshift_c).mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous).aestronglyMeasurable
    have hmeas_r : AEStronglyMeasurable
        (fun u : Euc (n + 1) ↦ (F (x + μ • u)) i) (stdGaussianVec (n + 1)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hL.continuous.comp hshift_c)).aestronglyMeasurable
    unfold stdGaussianVec
    rw [integral_map (measurable_toLp_euc (n + 1)).aemeasurable hmeas_l,
      integral_map (measurable_toLp_euc (n + 1)).aemeasurable hmeas_r]
    have h_int_l : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        f (x + μ • WithLp.toLp 2 (e.symm p)) * p.1) ((gaussianReal 0 1).prod πn) := by
      have hdom_euc : Integrable (fun u : Euc (n + 1) ↦
          |f x| * ‖u‖ ^ 1 + (‖F x‖ * |μ|) * ‖u‖ ^ 2 + ((L : ℝ) * μ ^ 2 / 2) * ‖u‖ ^ 3)
          (stdGaussianVec (n + 1)) :=
        (((integrable_norm_pow_of_six hν.memLp_six 1 (by decide)).const_mul _).fun_add
          ((integrable_norm_pow_of_six hν.memLp_six 2 (by decide)).const_mul _)).fun_add
          ((integrable_norm_pow_of_six hν.memLp_six 3 (by decide)).const_mul _)
      have hdom_c : Continuous (fun u : Euc (n + 1) ↦
          |f x| * ‖u‖ ^ 1 + (‖F x‖ * |μ|) * ‖u‖ ^ 2 + ((L : ℝ) * μ ^ 2 / 2) * ‖u‖ ^ 3) :=
        (((continuous_const.mul (continuous_norm.pow 1)).add
          (continuous_const.mul (continuous_norm.pow 2))).add
          (continuous_const.mul (continuous_norm.pow 3)))
      have hdom' : Integrable (fun u : Fin (n + 1) → ℝ ↦
          |f x| * ‖WithLp.toLp 2 u‖ ^ 1 + (‖F x‖ * |μ|) * ‖WithLp.toLp 2 u‖ ^ 2 +
            ((L : ℝ) * μ ^ 2 / 2) * ‖WithLp.toLp 2 u‖ ^ 3) π := by
        unfold stdGaussianVec at hdom_euc
        rwa [integrable_map_measure hdom_c.aestronglyMeasurable
          (measurable_toLp_euc (n + 1)).aemeasurable] at hdom_euc
      have hpi_c : Continuous (fun u : Fin (n + 1) → ℝ ↦
          f (x + μ • WithLp.toLp 2 u) * u i) :=
        (hfc.comp (hshift_c.comp (continuous_toLp_euc (n + 1)))).mul (continuous_apply i)
      have hpi_int : Integrable (fun u : Fin (n + 1) → ℝ ↦
          f (x + μ • WithLp.toLp 2 u) * u i) π :=
        hdom'.mono' hpi_c.aestronglyMeasurable (ae_of_all _ fun u ↦ by
          have hg := (smooth_growth_bound hF hL x (x + μ • WithLp.toLp 2 u)).1
          rw [show x + μ • WithLp.toLp 2 u - x = μ • WithLp.toLp 2 u by abel,
            norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hg
          have hui : |u i| ≤ ‖WithLp.toLp 2 u‖ := by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (WithLp.toLp 2 u) i
          have htri : |f (x + μ • WithLp.toLp 2 u)| ≤
              |f x| + |f (x + μ • WithLp.toLp 2 u) - f x| := by
            have := abs_add_le (f x) (f (x + μ • WithLp.toLp 2 u) - f x); simpa using this
          rw [Real.norm_eq_abs, abs_mul, pow_one]
          have hmul := mul_le_mul (by linarith : |f (x + μ • WithLp.toLp 2 u)| ≤
              |f x| + ‖F x‖ * (|μ| * ‖WithLp.toLp 2 u‖) +
                (L : ℝ) * (μ ^ 2 * ‖WithLp.toLp 2 u‖ ^ 2) / 2)
            hui (abs_nonneg _) (by positivity)
          linarith)
      have h1 := (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hpi_int
      exact h1.congr (ae_of_all _ fun p ↦ by simp [e])
    have h_int_r : Integrable (fun p : ℝ × (Fin n → ℝ) ↦
        (F (x + μ • WithLp.toLp 2 (e.symm p))) i) ((gaussianReal 0 1).prod πn) := by
      have hg : Integrable (fun u : Euc (n + 1) ↦ (F (x + μ • u)) i) (stdGaussianVec (n + 1)) :=
        (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (integrable_grad_shift hν hL μ x)
      have hpi_int : Integrable (fun u : Fin (n + 1) → ℝ ↦
          (F (x + μ • WithLp.toLp 2 u)) i) π := by
        unfold stdGaussianVec at hg
        rwa [integrable_map_measure hmeas_r (measurable_toLp_euc (n + 1)).aemeasurable] at hg
      exact (hmp.symm.integrable_comp_emb e.symm.measurableEmbedding).mpr hpi_int
    have hrew_l : ∫ u : Fin (n + 1) → ℝ, f (x + μ • WithLp.toLp 2 u) * u i ∂π =
        ∫ p : ℝ × (Fin n → ℝ), f (x + μ • WithLp.toLp 2 (e.symm p)) * p.1
          ∂((gaussianReal 0 1).prod πn) := by
      rw [← hmp.symm.integral_comp' (g := fun u ↦ f (x + μ • WithLp.toLp 2 u) * u i)]
      exact integral_congr_ae (ae_of_all _ fun p ↦ by simp [e])
    have hrew_r : ∫ u : Fin (n + 1) → ℝ, (F (x + μ • WithLp.toLp 2 u)) i ∂π =
        ∫ p : ℝ × (Fin n → ℝ), (F (x + μ • WithLp.toLp 2 (e.symm p))) i
          ∂((gaussianReal 0 1).prod πn) :=
      (hmp.symm.integral_comp' (g := fun u ↦ (F (x + μ • WithLp.toLp 2 u)) i)).symm
    rw [hrew_l, hrew_r, integral_prod_symm _ h_int_l, integral_prod_symm _ h_int_r,
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    let γ : ℝ → Euc (n + 1) := fun t ↦ x + μ • WithLp.toLp 2 (e.symm (t, y))
    let ei : Euc (n + 1) := EuclideanSpace.single i (1 : ℝ)
    have hγ_deriv (t : ℝ) : HasDerivAt γ (μ • ei) t := by
      have hlin (s : ℝ) : WithLp.toLp 2 (e.symm (s, y)) =
          WithLp.toLp 2 (e.symm (0, y)) + s • ei := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [e, ei, Fin.insertNth_apply_same]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [e, ei, Fin.insertNth_apply_succAbove, hji]
      have hf : γ = fun s ↦ (x + μ • WithLp.toLp 2 (e.symm (0, y))) + s • (μ • ei) :=
        funext fun s ↦ by simp only [γ, hlin s, smul_add, smul_smul]; rw [mul_comm]; abel
      rw [hf]
      simpa using ((hasDerivAt_id t).smul_const (μ • ei)).const_add
        (x + μ • WithLp.toLp 2 (e.symm (0, y)))
    have hg_deriv (t : ℝ) : HasDerivAt (fun s ↦ f (γ s)) (μ * (F (γ t)) i) t :=
      ((hF (γ t)).comp_hasDerivAt t (hγ_deriv t)).congr_deriv (by
        rw [innerSL_apply_apply, real_inner_smul_right, EuclideanSpace.inner_single_right,
          one_mul, conj_trivial])
    let C := |f (γ 0)| + ‖F (γ 0)‖ * |μ| + (L : ℝ) * μ ^ 2
    have hnorm_diff (t : ℝ) : ‖γ t - γ 0‖ = |μ| * |t| := by
      have h1 : γ t - γ 0 = (t * μ) • ei := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [γ, e, ei, Fin.insertNth_apply_same]; ring
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hji
          simp [γ, e, ei, Fin.insertNth_apply_succAbove, hji]
      rw [h1, norm_smul, Real.norm_eq_abs, abs_mul,
        show ‖ei‖ = 1 by simp [ei], mul_one, mul_comm]
    have hibp := gaussianReal_ibp_of_hasDerivAt (g := fun t ↦ f (γ t))
      (g' := fun t ↦ μ * (F (γ t)) i) (C := C) (p := 2) (by positivity) hg_deriv
      (continuous_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp
        (hL.continuous.comp (continuous_iff_continuousAt.mpr fun t ↦
          (hγ_deriv t).continuousAt))))
      (fun t ↦ by
        have hg := (smooth_growth_bound hF hL (γ 0) (γ t)).1
        rw [hnorm_diff t, mul_pow, sq_abs] at hg
        have htri : |f (γ t)| ≤ |f (γ 0)| + |f (γ t) - f (γ 0)| := by
          have := abs_add_le (f (γ 0)) (f (γ t) - f (γ 0)); simpa using this
        have ht1 : |t| ≤ 1 + |t| ^ 2 := by nlinarith [sq_nonneg (|t| - 1)]
        have h0 : |f (γ 0)| ≤ |f (γ 0)| * (1 + |t| ^ 2) := by
          nlinarith [abs_nonneg (f (γ 0)), sq_nonneg |t|]
        have h1 : ‖F (γ 0)‖ * (|μ| * |t|) ≤ ‖F (γ 0)‖ * |μ| * (1 + |t| ^ 2) := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left ht1 (mul_nonneg (norm_nonneg _) (abs_nonneg _))
        have h2 : (L : ℝ) * (μ ^ 2 * |t| ^ 2) / 2 ≤ (L : ℝ) * μ ^ 2 * (1 + |t| ^ 2) := by
          nlinarith [mul_nonneg L.coe_nonneg (sq_nonneg μ), sq_nonneg |t|]
        dsimp only [C]
        linarith only [htri, hg, h0, h1, h2])
      (fun t ↦ by
        have hg := (smooth_growth_bound hF hL (γ 0) (γ t)).2
        rw [hnorm_diff t] at hg
        have hcoord : |(F (γ t)) i| ≤ ‖F (γ t)‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (F (γ t)) i
        rw [abs_mul]
        have ht1 : |t| ≤ 1 + |t| ^ 2 := by nlinarith [sq_nonneg (|t| - 1)]
        have hmul := mul_le_mul_of_nonneg_left (hcoord.trans hg) (abs_nonneg μ)
        have hμsq : |μ| ^ 2 = μ ^ 2 := sq_abs μ
        have h0 : 0 ≤ |f (γ 0)| * (1 + |t| ^ 2) := by positivity
        have h1 : ‖F (γ 0)‖ * |μ| ≤ ‖F (γ 0)‖ * |μ| * (1 + |t| ^ 2) := by
          nlinarith [mul_nonneg (norm_nonneg (F (γ 0))) (abs_nonneg μ), sq_nonneg |t|]
        have h2 : (L : ℝ) * μ ^ 2 * |t| ≤ (L : ℝ) * μ ^ 2 * (1 + |t| ^ 2) :=
          mul_le_mul_of_nonneg_left ht1 (mul_nonneg L.coe_nonneg (sq_nonneg μ))
        have h3 : |μ| * (‖F (γ 0)‖ + (L : ℝ) * (|μ| * |t|)) =
            ‖F (γ 0)‖ * |μ| + (L : ℝ) * μ ^ 2 * |t| := by
          rw [← hμsq]; ring
        dsimp only [C]
        linarith only [hmul, h0, h1, h2, h3])
    dsimp only
    rw [← integral_const_mul]
    exact (integral_congr_ae (ae_of_all _ fun t ↦ mul_comm _ _)).trans hibp.symm

private lemma zo_gaussian_stein_forward {d : ℕ} {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μ : ℝ} (hμ : μ ≠ 0) (x : Euc d) :
    Integrable (fun u : Euc d ↦ zoForwardEst f μ x u) (stdGaussianVec d) ∧
    ∫ u, zoForwardEst f μ x u ∂(stdGaussianVec d) = smoothedGrad (stdGaussianVec d) F μ x := by
  have hν := isotropicSmoothing_stdGaussianVec d
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  have hstein_coord (i : Fin d) := zo_gaussian_stein_coord hν hF hL x μ i
  have hfwd_int : Integrable (fun u : Euc d ↦ zoForwardEst f μ x u) (stdGaussianVec d) := by
    have hdom : Integrable (fun u : Euc d ↦
        ‖F x‖ * ‖u‖ ^ 2 + ((L : ℝ) * |μ| / 2) * ‖u‖ ^ 3) (stdGaussianVec d) :=
      ((integrable_norm_pow_of_six hν.memLp_six 2 (by decide)).const_mul _).fun_add
        ((integrable_norm_pow_of_six hν.memLp_six 3 (by decide)).const_mul _)
    have hshift_c : Continuous (fun u : Euc d ↦ x + μ • u) :=
      continuous_const.add ((continuous_id : Continuous (id : Euc d → Euc d)).const_smul μ)
    have hfwd_c : Continuous (fun u : Euc d ↦ zoForwardEst f μ x u) :=
      (((hfc.comp hshift_c).sub continuous_const).div_const μ).smul continuous_id
    refine hdom.mono' hfwd_c.aestronglyMeasurable (ae_of_all _ fun u ↦ ?_)
    have hg := (smooth_growth_bound hF hL x (x + μ • u)).1
    rw [show x + μ • u - x = μ • u by abel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at hg
    rw [zoForwardEst, norm_smul, Real.norm_eq_abs, abs_div]
    have hdiv : |f (x + μ • u) - f x| / |μ| ≤ ‖F x‖ * ‖u‖ + (L : ℝ) * |μ| / 2 * ‖u‖ ^ 2 := by
      rw [div_le_iff₀ (abs_pos.mpr hμ)]
      have hμsq : μ ^ 2 = |μ| ^ 2 := (sq_abs μ).symm
      rw [hμsq] at hg
      nlinarith [L.coe_nonneg, abs_nonneg μ, norm_nonneg u]
    linarith [mul_le_mul_of_nonneg_right hdiv (norm_nonneg u)]
  refine ⟨hfwd_int, ext_inner_left ℝ fun y ↦ ?_⟩
  have h_l : ⟪y, ∫ u, zoForwardEst f μ x u ∂(stdGaussianVec d)⟫_ℝ =
      ∑ i : Fin d, y i * ∫ u, ((f (x + μ • u) - f x) / μ) * u i ∂(stdGaussianVec d) := by
    have hi_c (i : Fin d) :
        Integrable (fun u : Euc d ↦ y i * (((f (x + μ • u) - f x) / μ) * u i))
          (stdGaussianVec d) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hfwd_int).const_mul (y i)
    calc ⟪y, ∫ u, zoForwardEst f μ x u ∂(stdGaussianVec d)⟫_ℝ
        = ∫ u, innerSL ℝ y (zoForwardEst f μ x u) ∂(stdGaussianVec d) :=
            ((innerSL ℝ y).integral_comp_comm hfwd_int).symm
      _ = ∫ u, ∑ i : Fin d, y i * (((f (x + μ • u) - f x) / μ) * u i) ∂(stdGaussianVec d) :=
            integral_congr_ae (ae_of_all _ fun u ↦ by
              change ⟪y, zoForwardEst f μ x u⟫_ℝ = _
              rw [zoForwardEst, PiLp.inner_apply]
              exact sum_congr rfl fun i _ ↦ by
                simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul]; ring)
      _ = ∑ i : Fin d, y i * ∫ u, ((f (x + μ • u) - f x) / μ) * u i ∂(stdGaussianVec d) := by
            rw [integral_finsetSum univ fun i _ ↦ hi_c i]
            exact sum_congr rfl fun i _ ↦ integral_const_mul _ _
  have h_r : ⟪y, smoothedGrad (stdGaussianVec d) F μ x⟫_ℝ =
      ∑ i : Fin d, y i * ∫ u, (F (x + μ • u)) i ∂(stdGaussianVec d) := by
    have hg_int := integrable_grad_shift hν hL μ x
    have hi_g (i : Fin d) :
        Integrable (fun u : Euc d ↦ y i * (F (x + μ • u)) i) (stdGaussianVec d) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hg_int).const_mul (y i)
    calc ⟪y, ∫ u, F (x + μ • u) ∂(stdGaussianVec d)⟫_ℝ
        = ∫ u, innerSL ℝ y (F (x + μ • u)) ∂(stdGaussianVec d) :=
            ((innerSL ℝ y).integral_comp_comm hg_int).symm
      _ = ∫ u, ∑ i : Fin d, y i * (F (x + μ • u)) i ∂(stdGaussianVec d) :=
            integral_congr_ae (ae_of_all _ fun u ↦ by
              change ⟪y, F (x + μ • u)⟫_ℝ = _
              rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
              exact sum_congr rfl fun i _ ↦ by simp only [star_trivial]; ring)
      _ = ∑ i : Fin d, y i * ∫ u, (F (x + μ • u)) i ∂(stdGaussianVec d) := by
            rw [integral_finsetSum univ fun i _ ↦ hi_g i]
            exact sum_congr rfl fun i _ ↦ integral_const_mul _ _
  rw [h_l, h_r]
  refine sum_congr rfl fun i _ ↦ ?_
  congr 1
  have hu_int : Integrable (fun u : Euc d ↦ u) (stdGaussianVec d) :=
    (integrable_norm_pow_of_six hν.memLp_six 1 (by decide)).mono'
      continuous_id.aestronglyMeasurable (ae_of_all _ fun u ↦ by rw [pow_one])
  have hui_int : Integrable (fun u : Euc d ↦ u i) (stdGaussianVec d) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu_int
  have hfui : Integrable (fun u : Euc d ↦ f (x + μ • u) * u i) (stdGaussianVec d) := by
    have h1 : Integrable (fun u : Euc d ↦ ((f (x + μ • u) - f x) / μ) * u i)
        (stdGaussianVec d) := (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hfwd_int
    have heq : (fun u : Euc d ↦ f (x + μ • u) * u i) =
        fun u ↦ μ * (((f (x + μ • u) - f x) / μ) * u i) + f x * u i :=
      funext fun u ↦ by field_simp; ring
    rw [heq]; exact (h1.const_mul μ).fun_add (hui_int.const_mul (f x))
  have hui_zero : ∫ u, u i ∂(stdGaussianVec d) = 0 := by
    have hc := (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hu_int
    rw [integral_vec_eq_zero_of_symm hν.symm, map_zero] at hc
    exact hc
  have hsub : (fun u : Euc d ↦ ((f (x + μ • u) - f x) / μ) * u i) =
      fun u ↦ μ⁻¹ * (f (x + μ • u) * u i) - (f x / μ) * u i := funext fun u ↦ by ring
  rw [hsub, integral_sub (hfui.const_mul _) (hui_int.const_mul _),
    integral_const_mul, integral_const_mul, hui_zero, mul_zero, sub_zero, hstein_coord i,
    ← mul_assoc, inv_mul_cancel₀ hμ, one_mul]

/-- **Gaussian Stein's lemma (unbiasedness for the smoothed gradient).** For `f` with
`L`-Lipschitz gradient `F` and any `μ ≠ 0`, both the forward finite-difference estimator and
the central two-point estimator under `stdGaussianVec d` are exact unbiased estimators of
`∇ f_μ(x) = smoothedGrad (stdGaussianVec d) F μ x`. This differs from [nesterov2017],
Lemma 2, by covering both forward and central estimators for globally `L`-smooth objectives on
`EuclideanSpace ℝ (Fin d)`. -/
@[main_result, cite nesterov2017 "Lemma 2, Gaussian smoothing gradient identity"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "exact unbiasedness E[g_μ(x, u)] = ∇f_μ(x)")]
theorem zo_gaussian_stein_unbiased {d : ℕ} {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μ : ℝ} (hμ : μ ≠ 0) (x : Euc d) :
    (∫ u, zoForwardEst f μ x u ∂(stdGaussianVec d) = smoothedGrad (stdGaussianVec d) F μ x) ∧
    (∫ u, zoTwoPointEst f μ x u ∂(stdGaussianVec d) = smoothedGrad (stdGaussianVec d) F μ x) := by
  have hsymm : (stdGaussianVec d).map Neg.neg = stdGaussianVec d :=
    (isotropicSmoothing_stdGaussianVec d).symm
  obtain ⟨hfwd_int, hfwd⟩ := zo_gaussian_stein_forward hF hL hμ x
  refine ⟨hfwd, ?_⟩
  have hneg_meas : AEStronglyMeasurable (fun u : Euc d ↦ zoForwardEst f μ x u)
      ((stdGaussianVec d).map Neg.neg) := by rw [hsymm]; exact hfwd_int.aestronglyMeasurable
  have hneg_fwd : ∫ u, ((f (x - μ • u) - f x) / μ) • (-u) ∂(stdGaussianVec d) =
      smoothedGrad (stdGaussianVec d) F μ x := by
    calc ∫ u, ((f (x - μ • u) - f x) / μ) • (-u) ∂(stdGaussianVec d)
        = ∫ u, zoForwardEst f μ x (-u) ∂(stdGaussianVec d) :=
            integral_congr_ae (ae_of_all _ fun u ↦ by simp [zoForwardEst, sub_eq_add_neg])
      _ = ∫ u, zoForwardEst f μ x u ∂((stdGaussianVec d).map Neg.neg) :=
            (integral_map continuous_neg.measurable.aemeasurable hneg_meas).symm
      _ = smoothedGrad (stdGaussianVec d) F μ x := by rw [hsymm, hfwd]
  have hneg_int : Integrable (fun u : Euc d ↦ ((f (x - μ • u) - f x) / μ) • (-u))
      (stdGaussianVec d) := by
    have hm : Integrable (fun u : Euc d ↦ zoForwardEst f μ x u)
        ((stdGaussianVec d).map Neg.neg) := by rwa [hsymm]
    have h1 : Integrable (fun u : Euc d ↦ zoForwardEst f μ x (-u)) (stdGaussianVec d) :=
      (integrable_map_measure hneg_meas continuous_neg.measurable.aemeasurable).mp hm
    exact h1.congr (ae_of_all _ fun u ↦ by simp [zoForwardEst, sub_eq_add_neg])
  have h2pt : (fun u : Euc d ↦ zoTwoPointEst f μ x u) = fun u ↦
      (2 : ℝ)⁻¹ • (zoForwardEst f μ x u + ((f (x - μ • u) - f x) / μ) • (-u)) :=
    funext fun u ↦ by
      simp only [zoTwoPointEst, zoForwardEst, smul_neg, ← sub_eq_add_neg, ← sub_smul, smul_smul]
      congr 1; ring
  rw [h2pt, integral_smul, integral_add hfwd_int hneg_int, hfwd, hneg_fwd,
    ← two_smul ℝ, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]

/-! ### 3. Nesterov–Spokoiny approximation, bias, and second-moment bounds -/

/-- **Smoothing accuracy bound.** For any isotropic smoothing measure `ν` on `ℝ^d` and
`L`-smooth `f`, `|f_μ(x) - f(x)| ≤ μ² L d / 2`. This differs from [nesterov2017], Theorem 1,
by applying to any symmetric isotropic smoothing distribution on `EuclideanSpace ℝ (Fin d)`. -/
@[main_result, cite nesterov2017 "Theorem 1, smoothing approximation accuracy"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "|f_μ(x) - f(x)| ≤ μ² L d / 2")]
theorem zo_smoothed_approx_le {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (μ : ℝ) (x : Euc d) :
    |smoothedObj ν f μ x - f x| ≤ (μ ^ 2 * (L : ℝ) / 2) * (d : ℝ) := by
  have := hν.isProbability
  have hint_f := integrable_obj_shift hν hF hL μ x
  have hint_lin : Integrable (fun u : Euc d ↦ μ * ⟪F x, u⟫_ℝ) ν :=
    ((integrable_norm_pow_of_six hν.memLp_six 1 (by decide)).const_mul (|μ| * ‖F x‖)).mono'
      (continuous_const.mul (continuous_const.inner continuous_id)).aestronglyMeasurable
      (ae_of_all _ fun u ↦ by
        rw [Real.norm_eq_abs, abs_mul, pow_one, mul_assoc]
        exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (F x) u) (abs_nonneg μ))
  have hlin_zero : ∫ u, μ * ⟪F x, u⟫_ℝ ∂ν = 0 := by
    rw [integral_const_mul, integral_inner_eq_zero_of_symm hν.symm, mul_zero]
  have hrew : smoothedObj ν f μ x - f x =
      ∫ u, (f (x + μ • u) - f x - μ * ⟪F x, u⟫_ℝ) ∂ν := by
    rw [smoothedObj, integral_sub (hint_f.sub' (integrable_const _)) hint_lin,
      integral_sub hint_f (integrable_const _), integral_const, probReal_univ, one_smul,
      hlin_zero, sub_zero]
  rw [hrew]
  calc |∫ u, (f (x + μ • u) - f x - μ * ⟪F x, u⟫_ℝ) ∂ν|
      ≤ ∫ u, |f (x + μ • u) - f x - μ * ⟪F x, u⟫_ℝ| ∂ν := by
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u ↦ f (x + μ • u) - f x - μ * ⟪F x, u⟫_ℝ)
    _ ≤ ∫ u, (μ ^ 2 * (L : ℝ) / 2) * ‖u‖ ^ 2 ∂ν := by
          refine integral_mono (((hint_f.sub (integrable_const _)).sub hint_lin).abs)
            ((integrable_norm_pow_of_six hν.memLp_six 2 (by decide)).const_mul _) fun u ↦ ?_
          have h1 := descentLemma convex_univ (mem_univ x) (mem_univ (x + μ • u))
            (fun z _ ↦ hF z) hL.lipschitzOnWith
          have h2 := descentLemma convex_univ (mem_univ x) (mem_univ (x + μ • u))
            (f := -f) (F := fun z ↦ -F z)
            (fun z _ ↦ by rw [map_neg]; exact (hF z).neg) hL.neg.lipschitzOnWith
          rw [show x + μ • u - x = μ • u by abel, real_inner_smul_right, norm_smul,
            Real.norm_eq_abs, mul_pow, sq_abs] at h1
          have h2' : -f (x + μ • u) - -f x ≤ -μ * ⟪F x, u⟫_ℝ +
              (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
            have h2s : -f (x + μ • u) ≤ -f x + -(μ * ⟪F x, u⟫_ℝ) +
                (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
              simpa only [Pi.neg_apply, innerSL_apply_apply, show x + μ • u - x = μ • u by abel,
                inner_neg_left, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
                mul_pow, sq_abs] using h2
            linarith
          change |f (x + μ • u) - f x - μ * ⟪F x, u⟫_ℝ| ≤ _
          rw [abs_le]; constructor <;> linarith
    _ = (μ ^ 2 * (L : ℝ) / 2) * (d : ℝ) := by rw [integral_const_mul, hν.integral_norm_sq]

/-- Convexity is preserved by isotropic smoothing. -/
@[nolint provenance taxonomy]
theorem smoothedObj_convexOn {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    (hf : ConvexOn ℝ univ f) (μ : ℝ) :
    ConvexOn ℝ univ (smoothedObj ν f μ) := by
  have := hν.isProbability
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hpt (u : Euc d) : f ((a • x + b • y) + μ • u) ≤
      a * f (x + μ • u) + b * f (y + μ • u) := by
    have hcomb : (a • x + b • y) + μ • u = a • (x + μ • u) + b • (y + μ • u) := by
      rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
    rw [hcomb]
    have hcv := hf.2 (mem_univ (x + μ • u)) (mem_univ (y + μ • u)) ha hb hab
    simpa only [smul_eq_mul] using hcv
  have hix := (integrable_obj_shift hν hF hL μ x).const_mul a
  have hiy := (integrable_obj_shift hν hF hL μ y).const_mul b
  have hi := integral_mono (integrable_obj_shift hν hF hL μ (a • x + b • y)) (hix.fun_add hiy) hpt
  rw [integral_add hix hiy, integral_const_mul, integral_const_mul] at hi
  simpa [smoothedObj, smul_eq_mul] using hi

/-- The smoothed gradient `smoothedGrad ν F μ` inherits the Lipschitz constant `L` of `F`. -/
@[nolint provenance taxonomy]
theorem smoothedGrad_lipschitzWith {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {F : Euc d → Euc d} {L : NNReal} (hL : LipschitzWith L F) (μ : ℝ) :
    LipschitzWith L (smoothedGrad ν F μ) := by
  have := hν.isProbability
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, smoothedGrad, smoothedGrad,
    ← integral_sub (integrable_grad_shift hν hL μ x) (integrable_grad_shift hν hL μ y)]
  calc ‖∫ u, (F (x + μ • u) - F (y + μ • u)) ∂ν‖
      ≤ ∫ u, ‖F (x + μ • u) - F (y + μ • u)‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ ∫ _u, (L : ℝ) * ‖x - y‖ ∂ν := by
          refine integral_mono
            (((integrable_grad_shift hν hL μ x).sub (integrable_grad_shift hν hL μ y)).norm)
            (integrable_const _) fun u ↦ ?_
          simpa [add_sub_add_right_eq_sub] using hL.norm_sub_le (x + μ • u) (y + μ • u)
    _ = (L : ℝ) * ‖x - y‖ := by rw [integral_const, probReal_univ, one_smul]

/-- **Dimension-free directional smoothing bias.** Along any fixed unit direction `v` (`‖v‖ = 1`),
the central finite-difference directional derivative has bias at most `|μ| L / 2`, independent of
the ambient dimension `d`. Compare with `zo_two_point_bias_le`, where isotropic randomization
incurs the dimension factor `M₃` (`d √(d + 2)` for Gaussian, `d √d` for scaled sphere).
This differs from [nesterov2017], Lemma 3, by isolating the 1D directional bias bound from the
isotropic randomization factor. -/
@[main_result, cite nesterov2017 "Lemma 3, smoothing gradient bias comparison"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "dimension-free directional bias ≤ |μ| L / 2")]
theorem zo_directional_bias_le {d : ℕ} {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μ : ℝ} (hμ : μ ≠ 0) (x v : Euc d) (hv : ‖v‖ = 1) :
    |(f (x + μ • v) - f (x - μ • v)) / (2 * μ) - ⟪F x, v⟫_ℝ| ≤ |μ| * (L : ℝ) / 2 := by
  simpa [hv] using two_point_scalar_err hF hL hμ x v

/-- **Two-point and forward estimator bias under isotropic smoothing.** For any
`IsotropicSmoothing` measure `ν` with third-moment bound `M₃` and any `L`-smooth `f`,
`‖E[zoTwoPointEst f μ x u] - F x‖ ≤ |μ| L M₃ / 2`, and the same bound holds for
`zoForwardEst`. This differs from [nesterov2017], Lemma 3, by generalizing to arbitrary
isotropic smoothing distributions and establishing the bound for both estimators. -/
@[main_result, cite nesterov2017 "Lemma 3, randomized gradient bias bound"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "‖E[g_μ(x, u)] - ∇f(x)‖ ≤ |μ| L M₃ / 2")]
theorem zo_two_point_bias_le {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μ : ℝ} (hμ : μ ≠ 0) (x : Euc d) :
    (‖(∫ u, zoTwoPointEst f μ x u ∂ν) - F x‖ ≤ |μ| * (L : ℝ) / 2 * M₃) ∧
    (‖(∫ u, zoForwardEst f μ x u ∂ν) - F x‖ ≤ |μ| * (L : ℝ) / 2 * M₃) := by
  have := hν.isProbability
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  have hlin_int : Integrable (fun u : Euc d ↦ ⟪F x, u⟫_ℝ • u) ν := by
    refine ((integrable_norm_pow_of_six hν.memLp_six 2 (by decide)).const_mul ‖F x‖).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, pow_two]
    calc |⟪F x, u⟫_ℝ| * ‖u‖ ≤ (‖F x‖ * ‖u‖) * ‖u‖ :=
          mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (norm_nonneg u)
      _ = ‖F x‖ * (‖u‖ * ‖u‖) := by ring
  have hpt_2pt (u : Euc d) :
      ‖zoTwoPointEst f μ x u - ⟪F x, u⟫_ℝ • u‖ ≤ (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 3 := by
    rw [zoTwoPointEst, ← sub_smul, norm_smul, Real.norm_eq_abs, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (two_point_scalar_err hF hL hμ x u) (norm_nonneg u)
  have hpt_fwd (u : Euc d) :
      ‖zoForwardEst f μ x u - ⟪F x, u⟫_ℝ • u‖ ≤ (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 3 := by
    have h1 := descentLemma convex_univ (mem_univ x) (mem_univ (x + μ • u))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have h2 := descentLemma convex_univ (mem_univ x) (mem_univ (x + μ • u))
      (f := -f) (F := fun z ↦ -F z)
      (fun z _ ↦ by rw [map_neg]; exact (hF z).neg) hL.neg.lipschitzOnWith
    have hnp : ‖x + μ • u - x‖ ^ 2 = μ ^ 2 * ‖u‖ ^ 2 := by
      rw [show x + μ • u - x = μ • u by abel, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    rw [hnp, show x + μ • u - x = μ • u by abel, real_inner_smul_right] at h1
    have h2' : -f (x + μ • u) + f x ≤ -μ * ⟪F x, u⟫_ℝ + (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
      have h2s : -f (x + μ • u) ≤ -f x + -(μ * ⟪F x, u⟫_ℝ) + (L : ℝ) * (μ ^ 2 * ‖u‖ ^ 2) / 2 := by
        simpa only [Pi.neg_apply, innerSL_apply_apply, show x + μ • u - x = μ • u by abel,
          norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          inner_neg_left, real_inner_smul_right] using h2
      linarith
    have hsc : |(f (x + μ • u) - f x) / μ - ⟪F x, u⟫_ℝ| ≤
        (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 2 := by
      have hnum : |f (x + μ • u) - f x - μ * ⟪F x, u⟫_ℝ| ≤
          (L : ℝ) * μ ^ 2 * ‖u‖ ^ 2 / 2 := by rw [abs_le]; constructor <;> linarith
      have heq : (f (x + μ • u) - f x) / μ - ⟪F x, u⟫_ℝ =
          (f (x + μ • u) - f x - μ * ⟪F x, u⟫_ℝ) / μ := by field_simp
      rw [heq, abs_div]
      calc _ ≤ ((L : ℝ) * μ ^ 2 * ‖u‖ ^ 2 / 2) / |μ| :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 2 := by
            rw [show μ ^ 2 = |μ| ^ 2 from (sq_abs μ).symm]; field_simp
    rw [zoForwardEst, ← sub_smul, norm_smul, Real.norm_eq_abs, pow_succ, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hsc (norm_nonneg u)
  have hbound_int : Integrable (fun u : Euc d ↦ (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 3) ν :=
    (integrable_norm_pow_of_six hν.memLp_six 3 (by decide)).const_mul _
  have h_2pt_diff_int : Integrable (fun u : Euc d ↦ zoTwoPointEst f μ x u - ⟪F x, u⟫_ℝ • u) ν :=
    hbound_int.mono'
      (Continuous.aestronglyMeasurable (by unfold zoTwoPointEst; fun_prop))
      (ae_of_all _ hpt_2pt)
  have h_fwd_diff_int : Integrable (fun u : Euc d ↦ zoForwardEst f μ x u - ⟪F x, u⟫_ℝ • u) ν :=
    hbound_int.mono'
      (Continuous.aestronglyMeasurable (by unfold zoForwardEst; fun_prop))
      (ae_of_all _ hpt_fwd)
  have hfin (g : Euc d → Euc d) (hg_int : Integrable g ν)
      (hdiff_int : Integrable (fun u ↦ g u - ⟪F x, u⟫_ℝ • u) ν)
      (hpt : ∀ u, ‖g u - ⟪F x, u⟫_ℝ • u‖ ≤ (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 3) :
      ‖(∫ u, g u ∂ν) - F x‖ ≤ |μ| * (L : ℝ) / 2 * M₃ := by
    rw [← integral_inner_smul_eq hν (F x), ← integral_sub hg_int hlin_int]
    calc ‖∫ u, (g u - ⟪F x, u⟫_ℝ • u) ∂ν‖
        ≤ ∫ u, ‖g u - ⟪F x, u⟫_ℝ • u‖ ∂ν := norm_integral_le_integral_norm _
      _ ≤ ∫ u, (|μ| * (L : ℝ) / 2) * ‖u‖ ^ 3 ∂ν :=
            integral_mono hdiff_int.norm hbound_int hpt
      _ = (|μ| * (L : ℝ) / 2) * ∫ u, ‖u‖ ^ 3 ∂ν := integral_const_mul _ _
      _ ≤ (|μ| * (L : ℝ) / 2) * M₃ :=
            mul_le_mul_of_nonneg_left hν.integral_norm_cube_le (by positivity)
  exact ⟨hfin _ (by simpa using h_2pt_diff_int.fun_add hlin_int) h_2pt_diff_int hpt_2pt,
    hfin _ (by simpa using h_fwd_diff_int.fun_add hlin_int) h_fwd_diff_int hpt_fwd⟩

/-- **Second-moment bound for the two-point zeroth-order estimator.** For any
`IsotropicSmoothing` measure `ν` with weighted covariance bound `C₂` and sixth-moment bound `M₆`,
`E[‖zoTwoPointEst f μ x u‖²] ≤ 2 C₂ ‖F x‖² + L² μ² M₆ / 2`. This differs from [nesterov2017],
Theorem 4, by proving the bound for arbitrary symmetric isotropic distributions (giving `2 d` for
the scaled sphere and `2 (d + 2)` for the standard Gaussian). -/
@[main_result, cite nesterov2017 "Theorem 4, two-point estimator second moment"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "E[‖g_μ(x, u)‖²] ≤ 2 C₂ ‖∇f(x)‖² + L² μ² M₆ / 2")]
theorem zo_two_point_second_moment_le {d : ℕ} {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ}
    (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {μ : ℝ} (hμ : μ ≠ 0) (x : Euc d) :
    ∫ u, ‖zoTwoPointEst f μ x u‖ ^ 2 ∂ν ≤
      2 * C₂ * ‖F x‖ ^ 2 + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * M₆ := by
  have := hν.isProbability
  have hfc : Continuous f := continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
  have hpt (u : Euc d) : ‖zoTwoPointEst f μ x u‖ ^ 2 ≤
      2 * (⟪F x, u⟫_ℝ ^ 2 * ‖u‖ ^ 2) + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 6 := by
    set a := (f (x + μ • u) - f (x - μ • u)) / (2 * μ)
    set b := ⟪F x, u⟫_ℝ
    have hsc := two_point_scalar_err hF hL hμ x u
    have hdiff_sq : (a - b) ^ 2 ≤ ((L : ℝ) ^ 2 * μ ^ 2 / 4) * ‖u‖ ^ 4 := by
      have h1 := pow_le_pow_left₀ (abs_nonneg _) hsc 2
      rw [sq_abs] at h1
      have hμsq : (|μ| * (L : ℝ) / 2) ^ 2 = (L : ℝ) ^ 2 * μ ^ 2 / 4 := by
        rw [div_pow, mul_pow, sq_abs]; ring
      simpa [mul_pow, ← pow_mul, hμsq] using h1
    have hsq : a ^ 2 ≤ 2 * b ^ 2 + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 4 := by
      nlinarith [sq_nonneg (a - 2 * b)]
    rw [zoTwoPointEst, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_right hsq (sq_nonneg ‖u‖)
    nlinarith [pow_nonneg (norm_nonneg u) 6]
  have hi_w : Integrable (fun u : Euc d ↦ ⟪F x, u⟫_ℝ ^ 2 * ‖u‖ ^ 2) ν := by
    refine ((integrable_norm_pow_of_six hν.memLp_six 4 (by decide)).const_mul (‖F x‖ ^ 2)).mono'
      (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun u ↦ ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm (F x) u) 2
    rw [sq_abs, mul_pow] at h1
    calc ⟪F x, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 ≤ (‖F x‖ ^ 2 * ‖u‖ ^ 2) * ‖u‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
      _ = ‖F x‖ ^ 2 * ‖u‖ ^ 4 := by ring
  have hi_6 := integrable_norm_pow_of_six hν.memLp_six 6 (by decide)
  have hi_rhs : Integrable (fun u : Euc d ↦
      2 * (⟪F x, u⟫_ℝ ^ 2 * ‖u‖ ^ 2) + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 6) ν :=
    (hi_w.const_mul 2).add (hi_6.const_mul _)
  have hi_lhs : Integrable (fun u : Euc d ↦ ‖zoTwoPointEst f μ x u‖ ^ 2) ν :=
    hi_rhs.mono' (Continuous.aestronglyMeasurable (by unfold zoTwoPointEst; fun_prop))
      (ae_of_all _ fun u ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hpt u)
  calc ∫ u, ‖zoTwoPointEst f μ x u‖ ^ 2 ∂ν
      ≤ ∫ u, (2 * (⟪F x, u⟫_ℝ ^ 2 * ‖u‖ ^ 2) + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * ‖u‖ ^ 6) ∂ν :=
          integral_mono hi_lhs hi_rhs hpt
    _ = 2 * (∫ u, ⟪F x, u⟫_ℝ ^ 2 * ‖u‖ ^ 2 ∂ν) +
          ((L : ℝ) ^ 2 * μ ^ 2 / 2) * (∫ u, ‖u‖ ^ 6 ∂ν) := by
          rw [integral_add (hi_w.const_mul 2) (hi_6.const_mul _),
            integral_const_mul, integral_const_mul]
    _ ≤ 2 * (C₂ * ‖F x‖ ^ 2) + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * M₆ := by
          gcongr
          · exact hν.integral_inner_sq_norm_sq_le (F x)
          · exact hν.integral_norm_six_le
    _ = 2 * C₂ * ‖F x‖ ^ 2 + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * M₆ := by ring

/-! ### 4. Zeroth-order SGD convergence bounds (reusing `BiasedSGD`) -/

/-- **Smooth nonconvex zeroth-order SGD convergence (exact two-point oracle).**
For any `L`-smooth nonconvex objective `f` on `ℝ^d` bounded below by `fmin`, any
`IsotropicSmoothing` distribution `ν` with moments `(M₃, M₄, M₆, C₂)` (`1 / 4 ≤ C₂`), and
two-point gradient estimators decomposed into `ℱ n`-measurable smoothing bias `b n` and
conditionally centered noise `ξ n`, `robbinsMonro` with constant stepsize
`η0 = (4 * L * C₂)⁻¹` achieves:
`(1/T) ∑ E[‖F (x n)‖²] ≤ 16 L C₂ (f x₀ - fmin) / T + L² μ² (M₆ / (4 C₂) + M₃² / 2)`.
This differs from [nesterov2017], Section 7, by reusing
`biasedSgd_nonconvex_expected_gradient_sq_le` with filtered conditional variance bounds. -/
@[main_result, cite nesterov2017 "Section 7, nonconvex random gradient-free convergence"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(d L / T + d² L² μ²) expected squared gradient norm")]
theorem zo_nonconvex_expected_gradient_sq_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} [IsProbabilityMeasure μP] {ℱ : Filtration ℕ mΩ}
    {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ} (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal} (hLpos : 0 < (L : ℝ)) (hC₂ : 1 / 4 ≤ C₂)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    {μ : ℝ} (hμ : μ ≠ 0) {b ξ : ℕ → Ω → Euc d} {x₀ : Euc d}
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μP)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μP)
    (hmean : ∀ n, μP[ξ n | ℱ n] =ᵐ[μP] 0)
    (hb_eq : ∀ n, ∀ᵐ ω ∂μP,
      b n ω = (∫ u, zoTwoPointEst f μ
        (robbinsMonro F (fun _ ↦ (4 * (L : ℝ) * C₂)⁻¹) (fun k ω ↦ b k ω + ξ k ω)
          (fun _ ↦ x₀) n ω) u ∂ν) -
        F (robbinsMonro F (fun _ ↦ (4 * (L : ℝ) * C₂)⁻¹) (fun k ω ↦ b k ω + ξ k ω)
          (fun _ ↦ x₀) n ω))
    (hξ_var : ∀ n, μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun ω ↦
      ∫ u, ‖zoTwoPointEst f μ
        (robbinsMonro F (fun _ ↦ (4 * (L : ℝ) * C₂)⁻¹) (fun k ω ↦ b k ω + ξ k ω)
          (fun _ ↦ x₀) n ω) u‖ ^ 2 ∂ν)
    {T : ℕ} (hT : 0 < T) :
    let η0 := (4 * (L : ℝ) * C₂)⁻¹
    let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∑ n ∈ range T, ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μP) / (T : ℝ) ≤
      16 * (L : ℝ) * C₂ * (f x₀ - fmin) / (T : ℝ) +
        (L : ℝ) ^ 2 * μ ^ 2 * (M₆ / (4 * C₂) + M₃ ^ 2 / 2) := by
  let η0 := (4 * (L : ℝ) * C₂)⁻¹
  let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
  have hC₂pos : 0 < C₂ := by linarith
  have hη0_pos : 0 < η0 := by positivity
  have hstep1 : ∀ _ : ℕ, η0 * (L : ℝ) ≤ 1 := fun _ ↦ by
    dsimp only [η0]; rw [inv_mul_le_iff₀ (by positivity)]; nlinarith
  have hstep2 : ∀ _ : ℕ, 2 * (L : ℝ) * (2 * C₂) * η0 ≤ 1 - 0 := fun _ ↦ by
    dsimp only [η0]; field_simp; norm_num
  have hbias : ∀ n, ∀ᵐ ω ∂μP,
      ‖b n ω‖ ^ 2 ≤ 0 * ‖F (x n ω)‖ ^ 2 + (|μ| * (L : ℝ) / 2 * M₃) ^ 2 := fun n ↦ by
    filter_upwards [hb_eq n] with ω hω
    rw [hω, zero_mul, zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (zo_two_point_bias_le hν hF hL hμ (x n ω)).1 2
  have hvar : ∀ n, μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun ω ↦
      (2 * C₂) * ‖F (x n ω)‖ ^ 2 + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * M₆ := fun n ↦ by
    filter_upwards [hξ_var n] with ω hω
    exact hω.trans (zo_two_point_second_moment_le hν hF hL hμ (x n ω))
  have hsum_pos : 0 < ∑ _n ∈ range T, η0 := by
    rw [sum_const, card_range, nsmul_eq_mul]; positivity
  have hmain := biasedSgd_nonconvex_expected_gradient_sq_le (μ := μP) (ℱ := ℱ) (f := f) (F := F)
    (L := L) (η := fun _ ↦ η0) (b := b) (ξ := ξ) (x₀ := x₀)
    hF hL hlower (fun _ ↦ hη0_pos.le) (m := 0) (ζ := |μ| * (L : ℝ) / 2 * M₃)
    (B := 2 * C₂) (σ2 := (L : ℝ) ^ 2 * μ ^ 2 / 2 * M₆)
    le_rfl zero_lt_one (by positivity) hstep1 hstep2 hb_m hb2 hξm hξ2 hmean hbias hvar hsum_pos
  have hlhs : (∑ n ∈ range T, η0 * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μP) / (∑ _n ∈ range T, η0) =
      (∑ n ∈ range T, ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μP) / (T : ℝ) := by
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul,
      show (T : ℝ) * η0 = η0 * (T : ℝ) by ring, mul_div_mul_left _ _ hη0_pos.ne']
  dsimp only at hmain
  rw [hlhs] at hmain
  refine hmain.trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, sum_const, card_range, nsmul_eq_mul,
    sub_zero, one_mul]
  dsimp only [η0]
  have hμsq : |μ| ^ 2 = μ ^ 2 := sq_abs μ
  rw [mul_pow, div_pow, mul_pow, hμsq]
  field_simp; ring

/-- **Smooth nonconvex zeroth-order SGD convergence (noisy two-point oracle).**
With additive evaluation noise variance `σf2` entering the gradient estimator variance as
`d σf2 / (2 μ²)`, constant stepsize `0 < η0` satisfying `η0 * L ≤ 1` and `4 * L * C₂ * η0 ≤ 1`
yields the explicit Ghadimi–Lan-type stationarity bound. This differs from [ghadimi2013],
Theorem 3.2, by using a general symmetric isotropic smoothing distribution on
`EuclideanSpace ℝ (Fin d)` and filtered conditional variance via
`biasedSgd_nonconvex_expected_gradient_sq_le`. -/
@[main_result, cite ghadimi2013 "Theorem 3.2, noisy nonconvex zeroth-order SGD"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(1/(ηT) + L η d σ²/μ² + L² μ² M₃²) expected squared gradient norm")]
theorem zo_nonconvex_noisy_expected_gradient_sq_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} [IsProbabilityMeasure μP] {ℱ : Filtration ℕ mΩ}
    {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ} (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hlower : ∀ x, fmin ≤ f x)
    {η0 μ σf2 : ℝ} (hη0 : 0 < η0) (hμ : μ ≠ 0)
    (hstep1 : η0 * (L : ℝ) ≤ 1) (hstep2 : 4 * (L : ℝ) * C₂ * η0 ≤ 1)
    {b ξ : ℕ → Ω → Euc d} {x₀ : Euc d}
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μP)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μP)
    (hmean : ∀ n, μP[ξ n | ℱ n] =ᵐ[μP] 0)
    (hb_eq : ∀ n, ∀ᵐ ω ∂μP,
      b n ω = (∫ u, zoTwoPointEst f μ
        (robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω) u ∂ν) -
        F (robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω))
    (hξ_var : ∀ n, μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun ω ↦
      (∫ u, ‖zoTwoPointEst f μ
        (robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω) u‖ ^ 2 ∂ν) +
        (d : ℝ) * σf2 / (2 * μ ^ 2))
    {T : ℕ} (hT : 0 < T) :
    let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∑ n ∈ range T, ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μP) / (T : ℝ) ≤
      4 * (f x₀ - fmin) / (η0 * (T : ℝ)) +
        2 * (L : ℝ) * η0 * ((L : ℝ) ^ 2 * μ ^ 2 / 2 * M₆ + (d : ℝ) * σf2 / (2 * μ ^ 2)) +
        (L : ℝ) ^ 2 * μ ^ 2 * M₃ ^ 2 / 2 := by
  let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
  have hbias : ∀ n, ∀ᵐ ω ∂μP,
      ‖b n ω‖ ^ 2 ≤ 0 * ‖F (x n ω)‖ ^ 2 + (|μ| * (L : ℝ) / 2 * M₃) ^ 2 := fun n ↦ by
    filter_upwards [hb_eq n] with ω hω
    rw [hω, zero_mul, zero_add]
    exact pow_le_pow_left₀ (norm_nonneg _) (zo_two_point_bias_le hν hF hL hμ (x n ω)).1 2
  have hvar : ∀ n, μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun ω ↦
      (2 * C₂) * ‖F (x n ω)‖ ^ 2 +
        ((L : ℝ) ^ 2 * μ ^ 2 / 2 * M₆ + (d : ℝ) * σf2 / (2 * μ ^ 2)) := fun n ↦ by
    filter_upwards [hξ_var n] with ω hω
    linarith [zo_two_point_second_moment_le hν hF hL hμ (x n ω)]
  have hsum_pos : 0 < ∑ _n ∈ range T, η0 := by
    rw [sum_const, card_range, nsmul_eq_mul]; positivity
  have hmain := biasedSgd_nonconvex_expected_gradient_sq_le (μ := μP) (ℱ := ℱ) (f := f) (F := F)
    (L := L) (η := fun _ ↦ η0) (b := b) (ξ := ξ) (x₀ := x₀)
    hF hL hlower (fun _ ↦ hη0.le) (m := 0) (ζ := |μ| * (L : ℝ) / 2 * M₃)
    (B := 2 * C₂) (σ2 := (L : ℝ) ^ 2 * μ ^ 2 / 2 * M₆ + (d : ℝ) * σf2 / (2 * μ ^ 2))
    le_rfl zero_lt_one (by linarith [hν.hC₂]) (fun _ ↦ hstep1) (fun _ ↦ by linarith)
    hb_m hb2 hξm hξ2 hmean hbias hvar hsum_pos
  have hlhs : (∑ n ∈ range T, η0 * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μP) / (∑ _n ∈ range T, η0) =
      (∑ n ∈ range T, ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μP) / (T : ℝ) := by
    rw [← mul_sum, sum_const, card_range, nsmul_eq_mul,
      show (T : ℝ) * η0 = η0 * (T : ℝ) by ring, mul_div_mul_left _ _ hη0.ne']
  dsimp only at hmain
  rw [hlhs] at hmain
  refine hmain.trans_eq ?_
  rw [sum_const, card_range, nsmul_eq_mul, sum_const, card_range, nsmul_eq_mul,
    sub_zero, one_mul]
  have hμsq : |μ| ^ 2 = μ ^ 2 := sq_abs μ
  have hTne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  rw [mul_pow, div_pow, mul_pow, hμsq]
  field_simp

/-- **Smooth convex zeroth-order SGD ergodic rate `O(√(C₂ / T))`.**
For a smooth convex objective `f` on `ℝ^d` with minimizer `F xStar = 0`, bounded iterates
`‖x n - xStar‖ ≤ R` a.e., and two-point gradient estimator under `IsotropicSmoothing ν`,
constant stepsize `η0 = (L * √(2 * C₂ * T))⁻¹` yields an explicit `O(L R² √(C₂ / T))` ergodic
objective gap plus smoothing-bias terms (`O(√(d / T))` for Gaussian and scaled-sphere smoothing).
This differs from [nesterov2017], Theorem 5, by proving the ergodic gap bound via
`biasedSgd_convex_ergodic_expected_objective_gap_le` for general isotropic smoothing. -/
@[main_result, cite nesterov2017 "Theorem 5, convex random gradient-free convergence"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := ergodic)
    (rate := "O(L R² √(d / T)) expected ergodic objective gap")]
theorem zo_convex_ergodic_expected_objective_gap_le {d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μP : Measure Ω} [IsProbabilityMeasure μP] {ℱ : Filtration ℕ mΩ}
    {ν : Measure (Euc d)} {M₃ M₄ M₆ C₂ : ℝ} (hν : IsotropicSmoothing ν M₃ M₄ M₆ C₂)
    {f : Euc d → ℝ} {F : Euc d → Euc d} {L : NNReal} (hLpos : 0 < (L : ℝ)) (hC₂pos : 0 < C₂)
    (hf : ConvexOn ℝ univ f)
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {xStar : Euc d} (hmin : F xStar = 0)
    {R μ : ℝ} (hR : 0 ≤ R) (hμ : μ ≠ 0)
    {T : ℕ} (hT : 0 < T) (hT_large : 8 ≤ C₂ * (T : ℝ))
    {b ξ : ℕ → Ω → Euc d} {x₀ : Euc d}
    (hb_m : StronglyAdapted ℱ b) (hb2 : ∀ n, MemLp (b n) 2 μP)
    (hξm : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n)) (hξ2 : ∀ n, MemLp (ξ n) 2 μP)
    (hmean : ∀ n, μP[ξ n | ℱ n] =ᵐ[μP] 0)
    (hx_bound : ∀ n, ∀ᵐ ω ∂μP,
      ‖robbinsMonro F (fun _ ↦ ((L : ℝ) * Real.sqrt (2 * C₂ * (T : ℝ)))⁻¹)
        (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω - xStar‖ ≤ R)
    (hb_eq : ∀ n, ∀ᵐ ω ∂μP,
      b n ω = (∫ u, zoTwoPointEst f μ
        (robbinsMonro F (fun _ ↦ ((L : ℝ) * Real.sqrt (2 * C₂ * (T : ℝ)))⁻¹)
          (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω) u ∂ν) -
        F (robbinsMonro F (fun _ ↦ ((L : ℝ) * Real.sqrt (2 * C₂ * (T : ℝ)))⁻¹)
          (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω))
    (hξ_var : ∀ n, μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun ω ↦
      ∫ u, ‖zoTwoPointEst f μ
        (robbinsMonro F (fun _ ↦ ((L : ℝ) * Real.sqrt (2 * C₂ * (T : ℝ)))⁻¹)
          (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀) n ω) u‖ ^ 2 ∂ν) :
    let η0 := ((L : ℝ) * Real.sqrt (2 * C₂ * (T : ℝ)))⁻¹
    let β0 := |μ| * (L : ℝ) / 2 * M₃
    let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
    (∫ ω, f ((range T).centerMass (fun _ ↦ η0) (fun t ↦ x t ω)) - f xStar ∂μP) ≤
      (L : ℝ) * (‖x₀ - xStar‖ ^ 2 + R ^ 2) * Real.sqrt (2 * C₂ / (T : ℝ)) +
        2 * R * β0 + 2 * η0 * β0 ^ 2 +
        (L : ℝ) * μ ^ 2 * M₆ / (2 * Real.sqrt (2 * C₂ * (T : ℝ))) := by
  let η0 := ((L : ℝ) * Real.sqrt (2 * C₂ * (T : ℝ)))⁻¹
  let β0 := |μ| * (L : ℝ) / 2 * M₃
  let σ2 := 2 * C₂ * ((L : ℝ) * R) ^ 2 + ((L : ℝ) ^ 2 * μ ^ 2 / 2) * M₆
  let x := robbinsMonro F (fun _ ↦ η0) (fun k ω ↦ b k ω + ξ k ω) (fun _ ↦ x₀)
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr hT
  have hsqrt_pos : 0 < Real.sqrt (2 * C₂ * (T : ℝ)) := Real.sqrt_pos.mpr (by positivity)
  have hη0_pos : 0 < η0 := by positivity
  have hstep : ∀ _ : ℕ, 4 * η0 * (L : ℝ) ≤ 1 := fun _ ↦ by
    dsimp only [η0]
    have h4 : (4 : ℝ) ≤ Real.sqrt (2 * C₂ * (T : ℝ)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4)]; exact Real.sqrt_le_sqrt (by linarith)
    rw [show 4 * ((L : ℝ) * Real.sqrt (2 * C₂ * (T : ℝ)))⁻¹ * (L : ℝ) =
      4 / Real.sqrt (2 * C₂ * (T : ℝ)) by field_simp, div_le_one hsqrt_pos]
    exact h4
  have hbias : ∀ n, ∀ᵐ ω ∂μP, ‖b n ω‖ ≤ β0 := fun n ↦ by
    filter_upwards [hb_eq n] with ω hω
    rw [hω]; exact (zo_two_point_bias_le hν hF hL hμ (x n ω)).1
  have hvar : ∀ n, μP[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μP] fun _ ↦ σ2 := fun n ↦ by
    filter_upwards [hξ_var n, hx_bound n] with ω hω hxω
    have h2 := zo_two_point_second_moment_le hν hF hL hμ (x n ω)
    have hFn : ‖F (x n ω)‖ ≤ (L : ℝ) * R := by
      have hl := hL.norm_sub_le (x n ω) xStar
      rw [hmin, sub_zero] at hl
      exact hl.trans (mul_le_mul_of_nonneg_left hxω L.coe_nonneg)
    have hFn_sq := pow_le_pow_left₀ (norm_nonneg _) hFn 2
    dsimp only [σ2]; nlinarith [hν.hC₂]
  have hsum_pos : 0 < ∑ _n ∈ range T, η0 := by
    rw [sum_const, card_range, nsmul_eq_mul]; positivity
  have hmain := biasedSgd_convex_ergodic_expected_objective_gap_le (μ := μP) (ℱ := ℱ)
    (f := f) (F := F) (L := L) (η := fun _ ↦ η0) (b := b) (ξ := ξ) (x₀ := x₀)
    hf hF hL hmin (fun _ ↦ hη0_pos.le) hstep hR
    (by dsimp only [σ2]; have := hν.hM₆; positivity) (β := fun _ ↦ β0)
    (fun _ ↦ by dsimp only [β0]; have := hν.hM₃; positivity)
    hb_m hb2 hξm hξ2 hmean hx_bound hbias hvar hsum_pos
  refine hmain.trans_eq ?_
  have hs1 : ∑ _n ∈ range T, η0 = (T : ℝ) * η0 := by simp [sum_const, card_range]
  have hs2 : ∑ _n ∈ range T, η0 * β0 = (T : ℝ) * (η0 * β0) := by simp [sum_const, card_range]
  have hs3 : ∑ _n ∈ range T, η0 ^ 2 * β0 ^ 2 = (T : ℝ) * (η0 ^ 2 * β0 ^ 2) := by
    simp [sum_const, card_range]
  have hs4 : ∑ _n ∈ range T, η0 ^ 2 = (T : ℝ) * η0 ^ 2 := by simp [sum_const, card_range]
  rw [hs1, hs2, hs3, hs4]
  have hsqrt_div : Real.sqrt (2 * C₂ / (T : ℝ)) = Real.sqrt (2 * C₂ * (T : ℝ)) / (T : ℝ) := by
    rw [Real.sqrt_div (by positivity), ← mul_div_mul_right _ _ (Real.sqrt_pos.mpr hTpos).ne',
      ← Real.sqrt_mul (by positivity), Real.mul_self_sqrt hTpos.le]
  have hsqrt_sq : Real.sqrt (2 * C₂ * (T : ℝ)) ^ 2 = 2 * C₂ * (T : ℝ) :=
    Real.sq_sqrt (by positivity)
  rw [hsqrt_div]
  have h1 : (‖x₀ - xStar‖ ^ 2 + 2 * R * ((T : ℝ) * (η0 * β0)) +
      2 * ((T : ℝ) * (η0 ^ 2 * β0 ^ 2)) + σ2 * ((T : ℝ) * η0 ^ 2)) / ((T : ℝ) * η0) =
      ‖x₀ - xStar‖ ^ 2 / ((T : ℝ) * η0) + 2 * R * β0 + 2 * η0 * β0 ^ 2 + σ2 * η0 := by
    field_simp
  rw [h1]
  have h2 : ‖x₀ - xStar‖ ^ 2 / ((T : ℝ) * η0) + σ2 * η0 =
      (L : ℝ) * (‖x₀ - xStar‖ ^ 2 + R ^ 2) * (Real.sqrt (2 * C₂ * (T : ℝ)) / (T : ℝ)) +
        (L : ℝ) * μ ^ 2 * M₆ / (2 * Real.sqrt (2 * C₂ * (T : ℝ))) := by
    dsimp only [η0, σ2]
    field_simp
    rw [show (T : ℝ) * 2 * C₂ = 2 * C₂ * (T : ℝ) by ring, hsqrt_sq]
    ring
  dsimp only [β0, η0] at h2 ⊢
  linarith [h2]

end OptimizationDynamics.StochasticOptimization
