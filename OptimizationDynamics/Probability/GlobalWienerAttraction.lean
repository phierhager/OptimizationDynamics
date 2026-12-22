/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Foundations.Probability.Martingale.ContinuousVilleInfinite
import OptimizationDynamics.Probability.WienerLyapunov
import OptimizationDynamics.Probability.WienerMoments
import OptimizationDynamics.Probability.MultiplicativeStability
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.NormNum.RealSqrt
public import OptimizationDynamics.Probability.GlobalWienerSDE
import OptimizationDynamics.Probability.WienerLinearMoments

/-! # Actual original global Lyapunov supermartingales and attraction

The same original global solution gives the whole-time native Lyapunov
supermartingale. For strict linear mean-square damping, its actual rational
Lyapunov mean tends to zero, giving full continuous-time almost-sure attraction.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory TopologicalSpace
open scoped Topology NNReal ENNReal

namespace OptimizationDynamics

/-- Original finite-horizon continuity glues on one full-measure set to
whole-time continuity of the same global solution. Only Lipschitz drift is needed. -/
theorem IsGlobalWienerSDESolution.continuous {b σ : ℝ → ℝ} {x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ} (hX : IsGlobalWienerSDESolution b σ x₀ X)
    {Lb : ℝ≥0} (hb : LipschitzWith Lb b) :
    ∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω) := by
  have hcts (n : ℕ) : ∀ᵐ ω ∂wienerMeasure,
      ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 ((n : ℝ≥0) + 1)) :=
    (hX ((n : ℝ≥0) + 1)).choose_spec.continuousOn hb
  filter_upwards [ae_all_iff.mpr hcts] with ω hω
  apply continuous_iff_continuousAt.mpr
  intro t
  let n := Nat.ceil t
  have htN : t < (n : ℝ≥0) + 1 :=
    (Nat.le_ceil t).trans_lt (lt_add_of_pos_right _ (show (0 : ℝ≥0) < 1 by norm_num))
  have hneigh : Set.Icc (0 : ℝ≥0) ((n : ℝ≥0) + 1) ∈ nhds t :=
    Filter.mem_of_superset (Iio_mem_nhds htN) (fun s hs ↦
      ⟨show (0 : ℝ≥0) ≤ s from zero_le, (show s < (n : ℝ≥0) + 1 from hs).le⟩)
  exact ((hω n) t ⟨zero_le, htN.le⟩).continuousAt hneigh

/-- The original bounded-derivative C2 generator criterion gives a native
Lyapunov supermartingale on the entire original time axis. -/
theorem IsGlobalWienerSDESolution.lyapunov_supermartingale
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0) :
    Supermartingale (fun (t : ℝ≥0) ω ↦ V (X t ω)) wienerFiltration wienerMeasure := by
  have hfin (T : ℝ≥0) : Supermartingale (fun (t : Set.Iic T) ω ↦ V (X t ω))
      (wienerHorizonFiltration T) wienerMeasure :=
    (hX T).choose_spec.lyapunov_supermartingale hb hV hV' hV'' hV1 hV2 hG
  refine ⟨?_, ?_, ?_⟩
  · intro t
    exact (hfin t).stronglyAdapted (⟨t, show t ≤ t from le_rfl⟩ : Set.Iic t)
  · intro i j hij
    exact (hfin j).condExp_ae_le (i := ⟨i, hij⟩) (j := ⟨j, show j ≤ j from le_rfl⟩) hij
  · intro t
    exact (hfin t).integrable (⟨t, show t ≤ t from le_rfl⟩ : Set.Iic t)

/-- Strict original mean-square damping gives almost-sure whole-time
attraction of the actual global linear Wiener solution. The bounded rational
Lyapunov generator and its vanishing mean are derived from the raw data. -/
theorem IsGlobalWienerSDESolution.linear_tendsto_zero_ae {a c x₀ : ℝ}
    {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X)
    (hc : c ^ 2 < 2 * a) :
    ∀ᵐ ω ∂wienerMeasure, Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (nhds 0) := by
  classical
  have hb : LipschitzWith ‖-a‖₊ (fun x : ℝ ↦ -a * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  have hSuper := hX.lyapunov_supermartingale hb
    boundedQuadraticLyapunov_hasDerivAt boundedQuadraticLyapunov'_hasDerivAt
    boundedQuadraticLyapunov''_continuous boundedQuadraticLyapunov'_abs_le
    boundedQuadraticLyapunov''_abs_le (multiplicative_boundedQuadratic_generator_nonpos hc.le)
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
      atTop (nhds 0) :=
    squeeze_zero (fun t ↦ integral_nonneg (fun ω ↦ boundedQuadraticLyapunov_nonneg (X t ω)))
      hbound (hX.linear_second_moment_tendsto_zero hc)
  have hAE := hSuper.continuous_attraction_of_mean_tendsto_zero
    (fun t ω ↦ boundedQuadraticLyapunov_nonneg (X t ω)) hcts hmean
  filter_upwards [hAE] with ω hV
  have habs : Tendsto (fun t : ℝ≥0 ↦ |X t ω|) atTop (nhds 0) := by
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

/-- **Constructed original linear Wiener almost-sure attraction.**
This differs from [mathfin2026calculus] by constructing one original global
linear solution and deriving its full-time almost-sure attraction from actual
second-moment decay, the original bounded rational Lyapunov generator and
continuous-time supermartingale tail bounds. The same solution has genuine
L2 slices, the exact second moment and mean-square convergence. No supplied
path-limit or vanishing-Lyapunov-mean certificate is a hypothesis.
-/
@[main_result, cite mathfin2026calculus "Filtered.SDEGlobal and ItoFormulaL2"
  (relation := adapted)]
theorem exists_global_wiener_linear_attracting {a c : ℝ} (hc : c ^ 2 < 2 * a) (x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      (∀ᵐ ω ∂wienerMeasure, Tendsto (fun t : ℝ≥0 ↦ X t ω) atTop (nhds 0)) ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (nhds 0) ∧
      (∀ t : ℝ≥0, MemLp (X t) 2 wienerMeasure ∧
        (∫ ω, X t ω ^ 2 ∂wienerMeasure) = x₀ ^ 2 * Real.exp ((c ^ 2 - 2 * a) * (t : ℝ))) := by
  obtain ⟨X, hX, hcont, hm, hdec, _hbd, _hgrow, _hu⟩ := exists_global_wiener_linear_moments a c x₀
  exact ⟨X, hX, hcont, hX.linear_tendsto_zero_ae hc, hdec hc,
    fun t ↦ ⟨(hm t).1, (hm t).2.2.1⟩⟩

end OptimizationDynamics
