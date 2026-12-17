/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Probability.WienerLyapunov

/-! # A bounded Lyapunov function for multiplicative Wiener diffusions

For drift `-a*x` and diffusion `c*x`, the bounded function `x²/(1+x²)`
has a nonpositive generator when `c² ≤ 2a`. All derivative bounds and positive
levels are derived explicitly. The original coefficients construct the actual
solution and its uniform finite-horizon stability estimate.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- A bounded nonnegative Lyapunov function, with a unique zero at the origin. -/
noncomputable def boundedQuadraticLyapunov (x : ℝ) : ℝ := x ^ 2 / (1 + x ^ 2)

/-- The first derivative of the bounded quadratic Lyapunov function. -/
noncomputable def boundedQuadraticLyapunov' (x : ℝ) : ℝ := 2 * x / (1 + x ^ 2) ^ 2

/-- The second derivative of the bounded quadratic Lyapunov function. -/
noncomputable def boundedQuadraticLyapunov'' (x : ℝ) : ℝ :=
  (2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3

/-- The first derivative is computed from the original rational expression. -/
theorem boundedQuadraticLyapunov_hasDerivAt (x : ℝ) :
    HasDerivAt boundedQuadraticLyapunov (boundedQuadraticLyapunov' x) x := by
  change HasDerivAt (fun y : ℝ ↦ y ^ 2 / (1 + y ^ 2)) (2 * x / (1 + x ^ 2) ^ 2) x
  have hs : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x).fun_pow 2
  exact (hs.fun_div (hs.const_add 1) (by positivity)).congr_deriv (by
    field_simp
    ring)

/-- Differentiating the first derivative gives the displayed second derivative. -/
theorem boundedQuadraticLyapunov'_hasDerivAt (x : ℝ) :
    HasDerivAt boundedQuadraticLyapunov' (boundedQuadraticLyapunov'' x) x := by
  change HasDerivAt (fun y : ℝ ↦ 2 * y / (1 + y ^ 2) ^ 2)
    ((2 - 6 * x ^ 2) / (1 + x ^ 2) ^ 3) x
  have hs : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_id x).fun_pow 2
  have hn : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa only [id_eq, mul_one] using (hasDerivAt_id x).const_mul 2
  exact (hn.fun_div ((hs.const_add 1).fun_pow 2) (by positivity)).congr_deriv (by
    norm_num
    field_simp
    ring)

/-- The strictly positive denominator makes the second derivative continuous. -/
theorem boundedQuadraticLyapunov''_continuous : Continuous boundedQuadraticLyapunov'' := by
  unfold boundedQuadraticLyapunov''
  exact (continuous_const.sub (continuous_const.mul (continuous_id.pow 2))).div
    ((continuous_const.add (continuous_id.pow 2)).pow 3) (fun x ↦ by positivity)

/-- The original rational Lyapunov function is nonnegative on the whole state space. -/
theorem boundedQuadraticLyapunov_nonneg (x : ℝ) : 0 ≤ boundedQuadraticLyapunov x :=
  div_nonneg (sq_nonneg x) (by positivity)

/-- The first derivative has a uniform bound, including arbitrarily large states. -/
theorem boundedQuadraticLyapunov'_abs_le (x : ℝ) : |boundedQuadraticLyapunov' x| ≤ 1 := by
  have hd : 0 < (1 + x ^ 2) ^ 2 := by positivity
  rw [boundedQuadraticLyapunov', abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    abs_of_pos hd, div_le_one hd]
  nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg (x ^ 2)]

/-- A uniform second-derivative bound places the function within the proved Ito class. -/
theorem boundedQuadraticLyapunov''_abs_le (x : ℝ) : |boundedQuadraticLyapunov'' x| ≤ 6 := by
  have hd : 0 < (1 + x ^ 2) ^ 3 := by positivity
  rw [boundedQuadraticLyapunov'', abs_div, abs_of_pos hd, div_le_iff₀ hd]
  apply abs_le.mpr
  constructor <;> nlinarith [sq_nonneg x, sq_nonneg (x ^ 2), pow_nonneg (sq_nonneg x) 3]

/-- The positive lower level outside any ball is explicit, without a compactness
or coercivity certificate supplied by the caller. -/
theorem boundedQuadraticLyapunov_level {ε x : ℝ} (hε : 0 < ε) (hx : ε ≤ |x|) :
    ε ^ 2 / (1 + ε ^ 2) ≤ boundedQuadraticLyapunov x := by
  have hsq : ε ^ 2 ≤ x ^ 2 := by nlinarith [sq_abs x]
  unfold boundedQuadraticLyapunov
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The original scalar generator has an explicit nonpositive rational numerator
throughout the sufficient regime `c² ≤ 2a`. -/
theorem multiplicative_boundedQuadratic_generator_nonpos {a c : ℝ} (hac : c ^ 2 ≤ 2 * a)
    (x : ℝ) : scalarDiffusionGenerator (fun y ↦ -a * y) (fun y ↦ c * y)
      boundedQuadraticLyapunov' boundedQuadraticLyapunov'' x ≤ 0 := by
  have heq : scalarDiffusionGenerator (fun y ↦ -a * y) (fun y ↦ c * y)
      boundedQuadraticLyapunov' boundedQuadraticLyapunov'' x =
        x ^ 2 * ((c ^ 2 - 2 * a) - (2 * a + 3 * c ^ 2) * x ^ 2) / (1 + x ^ 2) ^ 3 := by
    dsimp [scalarDiffusionGenerator, boundedQuadraticLyapunov', boundedQuadraticLyapunov'']
    field_simp
    ring
  rw [heq]
  apply div_nonpos_of_nonpos_of_nonneg
  · apply mul_nonpos_of_nonneg_of_nonpos (sq_nonneg x)
    have ha : 0 ≤ a := by nlinarith [sq_nonneg c]
    exact sub_nonpos.mpr (le_trans (sub_nonpos.mpr hac)
      (mul_nonneg (by positivity) (sq_nonneg x)))
  · positivity

private theorem scalar_mul_lipschitz (d : ℝ) : LipschitzWith ‖d‖₊ (fun x : ℝ ↦ d * x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, show d * x - d * y = d * (x - y) by ring, abs_mul]
  simp only [coe_nnnorm, Real.norm_eq_abs, le_refl]

/-- **Constructed multiplicative-diffusion exit bound from the raw damping and noise.**
The classical sufficient condition `c² ≤ 2a` constructs the actual solution of
`dX = -a X dt + c X dW` and bounds its whole finite-horizon exit event. The
bounded Lyapunov function and its generator sign are proved here, rather than
supplied by the caller. The damping condition is sufficient and is not asserted
to be the sharp stability threshold.
-/
@[main_result, folklore]
theorem exists_wiener_multiplicative_exit_bound (T : ℝ≥0) {a c : ℝ}
    (hac : c ^ 2 ≤ 2 * a) (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsWienerSDESolution T (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X H ∧
        wienerMeasure.real {ω | ∃ t ≤ T, ε ≤ |X t ω|} ≤
          (x₀ ^ 2 / (1 + x₀ ^ 2)) / (ε ^ 2 / (1 + ε ^ 2)) := by
  obtain ⟨X, H, hX, _hcont, _hunique⟩ := exists_unique_wiener_lipschitz_sde T
    (scalar_mul_lipschitz (-a)) (scalar_mul_lipschitz c) x₀
  exact ⟨X, H, hX, hX.lyapunov_exit_probability_le (scalar_mul_lipschitz (-a))
    boundedQuadraticLyapunov_hasDerivAt boundedQuadraticLyapunov'_hasDerivAt
    boundedQuadraticLyapunov''_continuous boundedQuadraticLyapunov'_abs_le
    boundedQuadraticLyapunov''_abs_le boundedQuadraticLyapunov_nonneg
    (multiplicative_boundedQuadratic_generator_nonpos hac)
    (by positivity) (fun _ hx ↦ boundedQuadraticLyapunov_level hε hx)⟩

/-- The same raw coefficient condition gives one initial radius for every
finite horizon and every prescribed positive exit probability. -/
theorem exists_wiener_multiplicative_stable {a c : ℝ} (hac : c ^ 2 ≤ 2 * a)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| < δ → ∀ T : ℝ≥0,
      ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
        IsWienerSDESolution T (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X H ∧
          wienerMeasure.real {ω | ∃ t ≤ T, ε ≤ |X t ω|} ≤ η := by
  apply exists_wiener_lyapunov_stable (scalar_mul_lipschitz (-a)) (scalar_mul_lipschitz c)
    boundedQuadraticLyapunov_hasDerivAt boundedQuadraticLyapunov'_hasDerivAt
    boundedQuadraticLyapunov''_continuous boundedQuadraticLyapunov'_abs_le
    boundedQuadraticLyapunov''_abs_le boundedQuadraticLyapunov_nonneg
    (by norm_num [boundedQuadraticLyapunov])
    (multiplicative_boundedQuadratic_generator_nonpos hac) _ hε hη
  intro r hr
  exact ⟨r ^ 2 / (1 + r ^ 2), by positivity,
    fun _ hx ↦ boundedQuadraticLyapunov_level hr hx⟩

end OptimizationDynamics
