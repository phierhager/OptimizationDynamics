/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GlobalWienerSDE
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Probability.MultiplicativeStability
import OptimizationDynamics.Probability.WienerLyapunov

/-! # Infinite-horizon Lyapunov stability of one original Wiener solution

A single global strong solution satisfies every original finite-horizon
generator estimate. Continuity from below bounds its full-time crossing event.
The raw globally Lipschitz coefficients and Lyapunov data then construct
stability in probability for an actual whole-half-line process.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- **The original generator bounds a single solution over the whole time axis.**
This differs from [mathfin2026calculus] by combining the derived generator
criterion with one assembled original Wiener solution and continuity from
below over its finite-horizon crossing events. The same actual process occurs
at every horizon. The closed-threshold event is controlled in outer probability.
-/
@[main_result, cite mathfin2026calculus "ItoFormulaL2 and SDEGlobal: whole-time Lyapunov bound"
  (relation := adapted)]
theorem IsGlobalWienerSDESolution.lyapunov_maximal_le
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hV0 : ∀ x, 0 ≤ V x) (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0)
    {a : ℝ} (ha : 0 < a) :
    wienerMeasure.real {ω | ∃ t, a ≤ V (X t ω)} ≤ V x₀ / a := by
  let E (N : ℕ) : Set C(ℝ≥0, ℝ) := {ω | ∃ t ≤ (N : ℝ≥0), a ≤ V (X t ω)}
  have hmono : Monotone E := by
    intro N M hNM ω hω
    obtain ⟨t, ht, hcross⟩ := hω
    exact ⟨t, ht.trans (by exact_mod_cast hNM), hcross⟩
  have hbound (N : ℕ) : wienerMeasure.real (E N) ≤ V x₀ / a := by
    obtain ⟨H, hXN⟩ := hX N
    exact hXN.lyapunov_maximal_le hb hV hV' hV'' hV1 hV2 hV0 hG ha
  have hlim := (ENNReal.tendsto_toReal (measure_ne_top wienerMeasure (⋃ N, E N))).comp
    (tendsto_measure_iUnion_atTop (μ := wienerMeasure) hmono)
  have hUnion : (⋃ N, E N) = {ω | ∃ t, a ≤ V (X t ω)} := by
    ext ω
    simp only [Set.mem_iUnion, E, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_N, t, _ht, hω⟩ ↦ ⟨t, hω⟩,
      fun ⟨t, hω⟩ ↦ ⟨⌈t⌉₊, t, Nat.le_ceil t, hω⟩⟩
  have h := le_of_tendsto hlim (Eventually.of_forall hbound)
  simpa only [Function.comp_def, hUnion, measureReal_def] using h

/-- A positive Lyapunov lower level outside a ball bounds the actual global exit event. -/
theorem IsGlobalWienerSDESolution.lyapunov_exit_probability_le
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) {Lb : ℝ≥0} (hb : LipschitzWith Lb b)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hV0 : ∀ x, 0 ≤ V x) (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0)
    {ε a : ℝ} (ha : 0 < a) (hlevel : ∀ x, ε ≤ |x| → a ≤ V x) :
    wienerMeasure.real {ω | ∃ t, ε ≤ |X t ω|} ≤ V x₀ / a := by
  refine (measureReal_mono ?_).trans
    (hX.lyapunov_maximal_le hb hV hV' hV'' hV1 hV2 hV0 hG ha)
  rintro ω ⟨t, ht⟩
  exact ⟨t, hlevel (X t ω) ht⟩

/-- **Infinite-horizon stability in probability of a constructed original solution.**
This differs from [mathfin2026calculus] by constructing one whole-time original
strong solution and deriving its full-time exit bound from the original
generator. The initial radius is chosen from the state and probability
tolerances. No horizon-indexed family or expected-bound certificate is supplied.
-/
@[main_result, cite mathfin2026calculus "ItoFormulaL2 and SDEGlobal: global Lyapunov stability"
  (relation := adapted)]
theorem exists_global_wiener_lyapunov_stable
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ)
    {V V' V'' : ℝ → ℝ} (hV : ∀ x, HasDerivAt V (V' x) x)
    (hV' : ∀ x, HasDerivAt V' (V'' x) x) (hV'' : Continuous V'')
    {C₁ C₂ : ℝ} (hV1 : ∀ x, |V' x| ≤ C₁) (hV2 : ∀ x, |V'' x| ≤ C₂)
    (hV0 : ∀ x, 0 ≤ V x) (hVz : V 0 = 0)
    (hG : ∀ x, scalarDiffusionGenerator b σ V' V'' x ≤ 0)
    (hlevel : ∀ ε > 0, ∃ a > 0, ∀ x, ε ≤ |x| → a ≤ V x)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| < δ →
      ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
        IsGlobalWienerSDESolution b σ x₀ X ∧
        (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
        wienerMeasure.real {ω | ∃ t, ε ≤ |X t ω|} ≤ η := by
  obtain ⟨a, ha, hlevela⟩ := hlevel ε hε
  have hVC : Continuous V := Differentiable.continuous fun x ↦ (hV x).differentiableAt
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp
    (hVC.continuousAt (x := 0)) (η * a) (mul_pos hη ha)
  refine ⟨δ, hδ, fun x₀ hx₀ ↦ ?_⟩
  obtain ⟨X, hX, hcont, _hunique⟩ := exists_unique_global_wiener_lipschitz_sde hb hσ x₀
  refine ⟨X, hX, hcont, (hX.lyapunov_exit_probability_le hb hV hV' hV'' hV1 hV2
    hV0 hG ha hlevela).trans ?_⟩
  have hvabs : |V x₀| < η * a := by
    simpa only [Real.dist_eq, hVz, sub_zero] using
      hball (by simpa only [Real.dist_eq, sub_zero] using hx₀)
  exact (div_le_iff₀ ha).mpr ((le_abs_self _).trans hvabs.le)

private theorem scalar_mul_lipschitz (d : ℝ) : LipschitzWith ‖d‖₊ (fun x : ℝ ↦ d * x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq, show d * x - d * y = d * (x - y) by ring, abs_mul]
  simp only [coe_nnnorm, Real.norm_eq_abs, le_refl]

/-- **A whole-time multiplicative-diffusion exit bound from raw damping and noise.**
The sufficient regime `c²≤2a` constructs one original global solution and bounds
its exit event over all nonnegative times using the proved bounded rational
Lyapunov function. No sharp stability threshold or asymptotic attraction is claimed.
-/
@[main_result, folklore]
theorem exists_global_wiener_multiplicative_exit_bound {a c : ℝ} (hac : c ^ 2 ≤ 2 * a)
    (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      wienerMeasure.real {ω | ∃ t, ε ≤ |X t ω|} ≤
        (x₀ ^ 2 / (1 + x₀ ^ 2)) / (ε ^ 2 / (1 + ε ^ 2)) := by
  obtain ⟨X, hX, hcont, _hunique⟩ := exists_unique_global_wiener_lipschitz_sde
    (scalar_mul_lipschitz (-a)) (scalar_mul_lipschitz c) x₀
  exact ⟨X, hX, hcont, hX.lyapunov_exit_probability_le (scalar_mul_lipschitz (-a))
    boundedQuadraticLyapunov_hasDerivAt boundedQuadraticLyapunov'_hasDerivAt
    boundedQuadraticLyapunov''_continuous boundedQuadraticLyapunov'_abs_le
    boundedQuadraticLyapunov''_abs_le boundedQuadraticLyapunov_nonneg
    (multiplicative_boundedQuadratic_generator_nonpos hac)
    (by positivity) (fun _ hx ↦ boundedQuadraticLyapunov_level hε hx)⟩

/-- Raw multiplicative damping and noise construct infinite-horizon stability
with one original global path process for each admissible initial state. -/
theorem exists_global_wiener_multiplicative_stable {a c : ℝ} (hac : c ^ 2 ≤ 2 * a)
    {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ δ > 0, ∀ x₀ : ℝ, |x₀| < δ →
      ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
        IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) x₀ X ∧
        (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
        wienerMeasure.real {ω | ∃ t, ε ≤ |X t ω|} ≤ η := by
  apply exists_global_wiener_lyapunov_stable
    (scalar_mul_lipschitz (-a)) (scalar_mul_lipschitz c)
    boundedQuadraticLyapunov_hasDerivAt boundedQuadraticLyapunov'_hasDerivAt
    boundedQuadraticLyapunov''_continuous boundedQuadraticLyapunov'_abs_le
    boundedQuadraticLyapunov''_abs_le boundedQuadraticLyapunov_nonneg
    (by norm_num [boundedQuadraticLyapunov])
    (multiplicative_boundedQuadratic_generator_nonpos hac) _ hε hη
  intro r hr
  exact ⟨r ^ 2 / (1 + r ^ 2), by positivity,
    fun _ hx ↦ boundedQuadraticLyapunov_level hr hx⟩

end OptimizationDynamics
