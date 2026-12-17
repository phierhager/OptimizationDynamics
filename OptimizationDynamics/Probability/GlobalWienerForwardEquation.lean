/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.GlobalWienerSDE
public import OptimizationDynamics.Probability.WienerForwardEquation
import OptimizationDynamics.Meta.Provenance

/-! # Original global diffusion laws and their local weak forward equation

One original global strong solution gives one family of actual pushforward
probabilities on the whole half-line. Every finite restriction satisfies the
proved integral weak forward equation with derived generator integrability.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- The same original marginal family satisfies the normalized weak forward
equation on every finite horizon, with all local integrability clauses retained. -/
theorem IsGlobalWienerSDESolution.forward_law
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (T : ℝ≥0) :
    IsScalarDiffusionForwardLaw T b σ x₀ (wienerProcessLaw X) :=
  (hX T).choose_spec.forward_law hb hσ

/-- Global pathwise uniqueness gives equality of the entire original marginal
families of the stated strong solutions. -/
theorem IsGlobalWienerSDESolution.law_eq
    {b σ : ℝ → ℝ} {x₀ : ℝ} {X Y : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ}
    (hX : IsGlobalWienerSDESolution b σ x₀ X) (hY : IsGlobalWienerSDESolution b σ x₀ Y)
    {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) :
    wienerProcessLaw X = wienerProcessLaw Y := by
  funext t
  exact Measure.map_congr ((hX.indistinguishable hY hb hσ).mono fun _ hω ↦ hω t)

/-- **One constructed global Wiener marginal family satisfies every local weak forward law.**
This differs from [mathfin2026calculus] by constructing one original global
solution and using its actual marginal probabilities at all times. The same
family has the Dirac initial value and the integral weak forward equation on
every finite horizon, including the proved generator and test integrability.
-/
@[main_result, cite mathfin2026calculus "SDEGlobal and ItoFormulaL2: global original marginal laws"
  (relation := adapted)]
theorem exists_global_wiener_lipschitz_forward_law
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution b σ x₀ X ∧
      (∀ᵐ ω ∂wienerMeasure, Continuous (fun t ↦ X t ω)) ∧
      ∀ T, IsScalarDiffusionForwardLaw T b σ x₀ (wienerProcessLaw X) := by
  obtain ⟨X, hX, hcont, _hunique⟩ := exists_unique_global_wiener_lipschitz_sde hb hσ x₀
  exact ⟨X, hX, hcont, hX.forward_law hb hσ⟩

end OptimizationDynamics
