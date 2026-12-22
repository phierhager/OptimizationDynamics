/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GlobalWienerSDE
import OptimizationDynamics.Probability.WienerEulerConvergence
import OptimizationDynamics.Probability.WienerEulerMoments
import OptimizationDynamics.Foundations.MeasureTheory.Integral.MeanSquareLimits
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Exact original linear Wiener moments and global mean-square regimes -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics

/-- The exact linear Euler second-moment factor converges to the original
continuous exponent along refining finite meshes. -/
theorem tendsto_linear_euler_factor (a c : ℝ) (T : ℝ≥0) :
    Tendsto (fun N : ℕ ↦ ((1 - a * ((T / (N + 1 : ℕ) : ℝ≥0) : ℝ)) ^ 2 +
      c ^ 2 * ((T / (N + 1 : ℕ) : ℝ≥0) : ℝ)) ^ (N + 1))
      atTop (𝓝 (Real.exp ((c ^ 2 - 2 * a) * (T : ℝ)))) := by
  let g (n : ℕ) := (1 - a * (T : ℝ) / (n : ℝ)) ^ 2 + c ^ 2 * (T : ℝ) / (n : ℝ) - 1
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) * g n) atTop
      (𝓝 ((c ^ 2 - 2 * a) * (T : ℝ))) := by
    have ht : Tendsto (fun n : ℕ ↦ (c ^ 2 - 2 * a) * (T : ℝ) +
        (a * (T : ℝ)) ^ 2 / (n : ℝ)) atTop (𝓝 ((c ^ 2 - 2 * a) * (T : ℝ))) := by
      simpa only [add_zero] using tendsto_const_nhds.add
        (tendsto_const_div_atTop_nhds_zero_nat ((a * (T : ℝ)) ^ 2))
    apply ht.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
    dsimp [g]
    field_simp
    ring
  have hp := (Real.tendsto_one_add_pow_exp_of_tendsto hlim).comp (tendsto_add_atTop_nat 1)
  convert hp using 1
  funext N
  simp only [g, NNReal.coe_div, NNReal.coe_natCast]
  congr 1
  ring

/-- Actual Euler strong convergence and exact raw Euler amplification derive
the original linear strong solution's exact terminal second moment. -/
theorem IsWienerSDESolution.linear_second_moment {T : ℝ≥0} {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X H) :
    (∫ ω, X T ω ^ 2 ∂wienerMeasure) = x₀ ^ 2 * Real.exp ((c ^ 2 - 2 * a) * (T : ℝ)) := by
  have hmul (d : ℝ) : LipschitzWith ‖d‖₊ (fun x : ℝ ↦ d * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  have hb := hmul (-a)
  have hσ := hmul c
  obtain ⟨K, _hK, hmoment⟩ := hX.exists_uniform_second_moment hb
  let Y (N : ℕ) := wienerEulerState (fun x ↦ -a * x) (fun x ↦ c * x)
    (T / (N + 1 : ℕ)) x₀ (N + 1)
  have hY (N : ℕ) : MemLp (Y N) 2 wienerMeasure := wienerEulerState_memLp hb hσ _ _ _
  have herror : Tendsto (fun N ↦ ∫ ω, (Y N ω - X T ω) ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
    apply (hX.euler_mean_square_convergence hb hσ).congr'
    apply Eventually.of_forall
    intro N
    apply integral_congr_ae
    exact ae_of_all _ (fun ω ↦ by dsimp [Y]; ring)
  have hactual := integral_sq_tendsto_of_mean_square (hmoment T le_rfl).1 hY herror
  have hcomputed : Tendsto (fun N ↦ ∫ ω, Y N ω ^ 2 ∂wienerMeasure) atTop
      (𝓝 (x₀ ^ 2 * Real.exp ((c ^ 2 - 2 * a) * (T : ℝ)))) := by
    apply ((tendsto_linear_euler_factor a c T).const_mul (x₀ ^ 2)).congr'
    exact Eventually.of_forall (fun N ↦
      (wienerEulerState_linear_second_moment a c (T / (N + 1 : ℕ)) x₀ (N + 1)).symm)
  exact tendsto_nhds_unique hactual hcomputed

/-- Restriction retains the same actual solution, giving its exact second
moment at every original prefix time. -/
theorem IsWienerSDESolution.linear_second_moment_at {T : ℝ≥0} {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X H)
    (t : ℝ≥0) (ht : t ≤ T) :
    (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2 * Real.exp ((c ^ 2 - 2 * a) * (t : ℝ)) :=
  (hX.restrict_horizon ht).linear_second_moment

/-- One original global linear solution has the exact second moment at every time. -/
theorem IsGlobalWienerSDESolution.linear_second_moment {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X) (t : ℝ≥0) :
    (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2 * Real.exp ((c ^ 2 - 2 * a) * (t : ℝ)) :=
  (hX t).choose_spec.linear_second_moment

/-- Strict damping of the original second-moment exponent gives actual
whole-time mean-square decay of the same global solution. -/
theorem IsGlobalWienerSDESolution.linear_second_moment_tendsto_zero {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X)
    (hc : c ^ 2 < 2 * a) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
  have hk : c ^ 2 - 2 * a < 0 := by linarith
  have hco : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he := Real.tendsto_exp_atBot.comp (hco.const_mul_atTop_of_neg hk)
  simpa only [hX.linear_second_moment, mul_zero, Function.comp_def] using he.const_mul (x₀ ^ 2)

/-- At the original mean-square boundary, the actual second moment
is the initial squared value at every time. -/
theorem IsGlobalWienerSDESolution.linear_second_moment_boundary {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X)
    (hc : c ^ 2 = 2 * a) (t : ℝ≥0) :
    (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2 := by
  rw [hX.linear_second_moment, hc, sub_self, zero_mul, Real.exp_zero, mul_one]

/-- Above the original mean-square boundary, nonzero deterministic initial
data give unbounded actual second moments along the whole time axis. -/
theorem IsGlobalWienerSDESolution.linear_second_moment_tendsto_atTop {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X)
    (hc : 2 * a < c ^ 2) (hx₀ : x₀ ≠ 0) :
    Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop atTop := by
  have hk : 0 < c ^ 2 - 2 * a := by linarith
  have hco : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) atTop atTop := NNReal.tendsto_coe_atTop.mpr tendsto_id
  have he := Real.tendsto_exp_atTop.comp (hco.const_mul_atTop hk)
  simpa only [hX.linear_second_moment, Function.comp_def] using
    he.const_mul_atTop (sq_pos_of_ne_zero hx₀)

/-- Raw scalar damping, noise and deterministic initial value construct one
original global solution with genuine L2 slices, exact second moments and
the decay, boundary and growth regimes. -/
theorem exists_global_wiener_linear_second_moments (a c x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      (∀ t : ℝ≥0, MemLp (X t) 2 wienerMeasure ∧
        (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2 * Real.exp ((c ^ 2 - 2 * a) * (t : ℝ))) ∧
      (c ^ 2 < 2 * a → Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (𝓝 0)) ∧
      (c ^ 2 = 2 * a → ∀ t : ℝ≥0, (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2) ∧
      (2 * a < c ^ 2 → x₀ ≠ 0 →
        Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop atTop) := by
  have hmul (d : ℝ) : LipschitzWith ‖d‖₊ (fun x : ℝ ↦ d * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  obtain ⟨X, hX, hcont, _hunique⟩ :=
    exists_unique_global_wiener_lipschitz_sde (hmul (-a)) (hmul c) x₀
  refine ⟨X, hX, hcont, ?_, hX.linear_second_moment_tendsto_zero,
    hX.linear_second_moment_boundary, hX.linear_second_moment_tendsto_atTop⟩
  intro t
  obtain ⟨K, _hK, hm⟩ := (hX t).choose_spec.exists_uniform_second_moment (hmul (-a))
  exact ⟨(hm t le_rfl).1, hX.linear_second_moment t⟩

/-- Original Euler mean-square convergence and exact actual Euler means
derive the original linear strong solution's terminal expectation. -/
theorem IsWienerSDESolution.linear_integral {T : ℝ≥0} {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X H) :
    (∫ ω, X T ω ∂wienerMeasure) = x₀ * Real.exp (-a * (T : ℝ)) := by
  have hmul (d : ℝ) : LipschitzWith ‖d‖₊ (fun x : ℝ ↦ d * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  have hb := hmul (-a)
  have hσ := hmul c
  obtain ⟨K, _hK, hmoment⟩ := hX.exists_uniform_second_moment hb
  let Y (N : ℕ) := wienerEulerState (fun x ↦ -a * x) (fun x ↦ c * x)
    (T / (N + 1 : ℕ)) x₀ (N + 1)
  have hY (N : ℕ) : MemLp (Y N) 2 wienerMeasure := wienerEulerState_memLp hb hσ _ _ _
  have herror : Tendsto (fun N ↦ ∫ ω, (Y N ω - X T ω) ^ 2 ∂wienerMeasure) atTop (𝓝 0) := by
    apply (hX.euler_mean_square_convergence hb hσ).congr'
    apply Eventually.of_forall
    intro N
    apply integral_congr_ae
    exact ae_of_all _ (fun ω ↦ by dsimp [Y]; ring)
  have hactual := integral_tendsto_of_mean_square (hmoment T le_rfl).1 hY herror
  have hpow : Tendsto (fun N : ℕ ↦ (1 - a * ((T / (N + 1 : ℕ) : ℝ≥0) : ℝ)) ^ (N + 1))
      atTop (𝓝 (Real.exp (-a * (T : ℝ)))) := by
    have h := (Real.tendsto_one_add_div_pow_exp (-a * (T : ℝ))).comp (tendsto_add_atTop_nat 1)
    convert h using 1
    funext N
    simp only [NNReal.coe_div, NNReal.coe_natCast]
    congr 1
    ring
  have hcomputed : Tendsto (fun N ↦ ∫ ω, Y N ω ∂wienerMeasure) atTop
      (𝓝 (x₀ * Real.exp (-a * (T : ℝ)))) := by
    apply (hpow.const_mul x₀).congr'
    exact Eventually.of_forall (fun N ↦
      (wienerEulerState_linear_integral a c (T / (N + 1 : ℕ)) x₀ (N + 1)).symm)
  exact tendsto_nhds_unique hactual hcomputed

/-- The actual original linear solution's exact mean and second moment
give its original variance, with slice L2 membership derived. -/
theorem IsWienerSDESolution.linear_variance {T : ℝ≥0} {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} {H : PredictableL2 wienerMeasure wienerFiltration T}
    (hX : IsWienerSDESolution T (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X H) :
    variance (X T) wienerMeasure = x₀ ^ 2 *
      (Real.exp ((c ^ 2 - 2 * a) * (T : ℝ)) - Real.exp ((-2 * a) * (T : ℝ))) := by
  have hb : LipschitzWith ‖-a‖₊ (fun x : ℝ ↦ -a * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  obtain ⟨K, _hK, hm⟩ := hX.exists_uniform_second_moment hb
  rw [variance_eq_sub (hm T le_rfl).1]
  change (∫ ω, X T ω ^ 2 ∂wienerMeasure) - (∫ ω, X T ω ∂wienerMeasure) ^ 2 = _
  rw [hX.linear_second_moment, hX.linear_integral, mul_pow, ← Real.exp_nat_mul]
  have heq : ((2 : ℕ) : ℝ) * (-a * (T : ℝ)) = (-2 * a) * (T : ℝ) := by
    norm_num
    ring
  rw [heq]
  ring

/-- One original global linear solution has its exact expectation at every time. -/
theorem IsGlobalWienerSDESolution.linear_integral {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X) (t : ℝ≥0) :
    (∫ ω, X t ω ∂wienerMeasure) = x₀ * Real.exp (-a * (t : ℝ)) :=
  (hX t).choose_spec.linear_integral

/-- One original global linear solution has its exact original variance at every time. -/
theorem IsGlobalWienerSDESolution.linear_variance {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X) (t : ℝ≥0) :
    variance (X t) wienerMeasure = x₀ ^ 2 *
      (Real.exp ((c ^ 2 - 2 * a) * (t : ℝ)) - Real.exp ((-2 * a) * (t : ℝ))) :=
  (hX t).choose_spec.linear_variance

/-- **Constructed original linear Wiener moments and mean-square regimes.**
This differs from [mathfin2026calculus] by deriving the actual expectation,
second moment and variance of one original global linear solution from
proved Euler strong convergence and exact original Euler moments. The
solution has genuine L2 slices, exact whole-time mean-square decay,
boundary and growth clauses, and original global pathwise uniqueness.
No supplied lognormal law, moment ODE or moment formula is a hypothesis.
-/
@[main_result, cite mathfin2026calculus "Filtered.SDEGlobal and ItoIsometryAdapted"
  (relation := adapted)]
theorem exists_global_wiener_linear_moments (a c x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      (∀ t : ℝ≥0, MemLp (X t) 2 wienerMeasure ∧
        (∫ ω, X t ω ∂wienerMeasure) = x₀ * Real.exp (-a * (t : ℝ)) ∧
        (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2 * Real.exp ((c ^ 2 - 2 * a) * (t : ℝ)) ∧
        variance (X t) wienerMeasure = x₀ ^ 2 *
          (Real.exp ((c ^ 2 - 2 * a) * (t : ℝ)) - Real.exp ((-2 * a) * (t : ℝ)))) ∧
      (c ^ 2 < 2 * a → Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (𝓝 0)) ∧
      (c ^ 2 = 2 * a → ∀ t : ℝ≥0, (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2) ∧
      (2 * a < c ^ 2 → x₀ ≠ 0 →
        Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop atTop) ∧
      ∀ Y, IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ Y →
        ∀ᵐ ω ∂wienerMeasure, ∀ t, Y t ω = X t ω := by
  obtain ⟨X, hX, hcont, hsec, hdec, hbd, hgrow⟩ := exists_global_wiener_linear_second_moments a c x₀
  have hmul (d : ℝ) : LipschitzWith ‖d‖₊ (fun x : ℝ ↦ d * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  exact ⟨X, hX, hcont, (fun t ↦ ⟨(hsec t).1, hX.linear_integral t, (hsec t).2,
    hX.linear_variance t⟩), hdec, hbd, hgrow,
    fun Y hY ↦ hY.indistinguishable hX (hmul (-a)) (hmul c)⟩

end OptimizationDynamics
