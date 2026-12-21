/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEulerInterpolation
import OptimizationDynamics.Probability.WienerEulerUniform
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
/-! # Constructed original continuous Euler–Maruyama strong convergence -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics

/-- **Constructed original continuous Euler–Maruyama strong convergence.**
This differs from [higham2001sde] by constructing one actual original Wiener
solution and comparing it with explicit original-coordinate Euler paths. The
paths are continuous, predictable and equal to every raw grid state. Genuine
L2 membership of the actual path supremum and a single mean-square constant
before all full-grid quantifiers are derived, followed by the uniform-path
refinement limit. No innovation, maximal bound or error recurrence is supplied.
-/
@[main_result,
  convergence (problem := general) (algorithm := eulerMaruyama) (mode := inExpectation)
    (rate := "O(h) expected squared uniform path error; RMS order 1/2"),
  cite higham2001sde "strong convergence of the Euler–Maruyama method"
    (relation := adapted)]
theorem exists_wiener_euler_continuous_mean_square_convergence (T : ℝ≥0)
    {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0} (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (x₀ : ℝ) :
    ∃ (X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ) (H : PredictableL2 wienerMeasure wienerFiltration T),
      IsWienerSDESolution T b σ x₀ X H ∧
      (∀ᵐ ω ∂wienerMeasure, ContinuousOn (fun t ↦ X t ω) (Set.Icc 0 T)) ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ (h : ℝ≥0) (N : ℕ), wienerEulerTime h N = T →
        MemLp (fun ω ↦ ⨆ t : Set.Iic T,
          |X t ω - wienerEulerContinuousState b σ h x₀ N t ω|) 2 wienerMeasure ∧
        (∫ ω, (⨆ t : Set.Iic T,
          |X t ω - wienerEulerContinuousState b σ h x₀ N t ω|) ^ 2 ∂wienerMeasure)
            ≤ C * (h : ℝ)) ∧
      Tendsto (fun N : ℕ ↦ ∫ ω, (⨆ t : Set.Iic T,
        |X t ω - wienerEulerContinuousState b σ (T / (N + 1 : ℕ)) x₀ (N + 1) t ω|) ^ 2
          ∂wienerMeasure) atTop (nhds 0) := by
  obtain ⟨X, H, hX, hcont, _hunique⟩ := exists_unique_wiener_lipschitz_sde T hb hσ x₀
  exact ⟨X, H, hX, hcont, hX.exists_euler_continuous_mean_square_error_le hb hσ,
    hX.euler_continuous_mean_square_convergence hb hσ⟩

end OptimizationDynamics
