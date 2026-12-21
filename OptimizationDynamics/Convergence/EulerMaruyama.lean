/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Probability.LipschitzSDE
public import OptimizationDynamics.Probability.WienerEuler
import OptimizationDynamics.Probability.WienerEulerConvergence

/-! # Constructed original Euler–Maruyama convergence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal

namespace OptimizationDynamics

/-- **Constructed original Euler–Maruyama mean-square convergence and uniform grid error.**
This differs from [higham2001sde] by constructing the actual original Wiener
solution and the raw original-coordinate Euler states, deriving their native
predictable coefficient classes and all moment estimates, and proving one
finite-horizon mean-square error bound for every admissible grid plus the
actual terminal refinement limit. No innovation, energy or error recurrence
certificate is supplied.
-/
@[main_result,
  convergence (problem := general) (algorithm := eulerMaruyama) (mode := inExpectation)
    (rate := "O(h) mean-square grid error; RMS order 1/2"),
  cite higham2001sde "strong convergence of the Euler–Maruyama method"
  (relation := adapted)]
theorem exists_wiener_euler_mean_square_convergence (T : ℝ≥0)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsWienerSDESolution T b σ x₀ X H ∧
      (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (N : ℕ), wienerEulerTime h N ≤ T →
        MemLp (fun ω ↦ X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω)
          2 wienerMeasure ∧
        (∫ ω, (X (wienerEulerTime h N) ω - wienerEulerState b σ h x₀ N ω) ^ 2
          ∂wienerMeasure) ≤ C * (h : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (X T ω -
        wienerEulerState b σ (T / (N + 1 : ℕ)) x₀ (N + 1) ω) ^ 2 ∂wienerMeasure)
        atTop (nhds 0) := by
  obtain ⟨X, H, hX, hcont, _hunique⟩ := exists_unique_wiener_lipschitz_sde T hb hσ x₀
  exact ⟨X, H, hX, hcont, hX.exists_euler_mean_square_error_le hb hσ,
    hX.euler_mean_square_convergence hb hσ⟩

end OptimizationDynamics
