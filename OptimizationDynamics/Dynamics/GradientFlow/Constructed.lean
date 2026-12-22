/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.GradientFlow
public import OptimizationDynamics.Foundations.Analysis.ODE.Flow -- shake: keep
import Mathlib.Analysis.ODE.ExistUnique
import OptimizationDynamics.Meta.Provenance

/-! # Actual globally Lipschitz negative-field trajectories

The standard global flow constructs the entire trajectory. The existing
`IsGradientFlow` interface constrains only nonnegative times, so its uniqueness
statement compares curves only on the nonnegative time axis.
-/

@[expose] public section

open Set

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {F : H → H} {L : NNReal}

/-- The actual trajectory of the negative field from a prescribed initial point.
This differs from [paperlib2026ab] by using the shared standard global flow and
connecting it to the existing gradient-flow interface. For a gradient field it
is the ordinary gradient flow; the construction itself needs only global Lipschitz data. -/
@[cite paperlib2026ab (relation := adapted)]
noncomputable def gradientFlow (hLip : LipschitzWith L F) (x₀ : H) : ℝ → H :=
  fun t ↦ ODE.globalLipschitzFlow hLip.neg t x₀

/-- The actual trajectory starts at the prescribed point. -/
@[simp]
theorem gradientFlow_zero (hLip : LipschitzWith L F) (x₀ : H) :
    gradientFlow hLip x₀ 0 = x₀ :=
  (ODE.globalLipschitzFlow hLip.neg).map_zero_apply x₀

/-- The actual path is an entire integral curve of the negative field. -/
theorem gradientFlow_isIntegralCurve (hLip : LipschitzWith L F) (x₀ : H) :
    IsIntegralCurve (gradientFlow hLip x₀) (fun _ x ↦ -F x) :=
  ODE.globalLipschitzFlow_isIntegralCurve hLip.neg x₀

/-- Raw global Lipschitz data construct a path satisfying the existing forward
gradient-flow predicate. This differs from [paperlib2026ab] by deriving the
actual path and its initial-time right derivative through the shared interface. -/
@[main_result, cite paperlib2026ab (relation := adapted)]
theorem gradientFlow_isGradientFlow (hLip : LipschitzWith L F) (x₀ : H) :
    IsGradientFlow F (gradientFlow hLip x₀) := by
  intro t _
  exact (gradientFlow_isIntegralCurve hLip x₀ t).hasDerivWithinAt

/-- Restarting the actual autonomous path gives the ordinary group law. -/
theorem gradientFlow_add (hLip : LipschitzWith L F) (x₀ : H) (s t : ℝ) :
    gradientFlow hLip x₀ (s + t) = gradientFlow hLip (gradientFlow hLip x₀ t) s :=
  (ODE.globalLipschitzFlow hLip.neg).map_add s t x₀

/-- Every stationary point is fixed by the actual flow at every real time. -/
theorem gradientFlow_eq_of_zero (hLip : LipschitzWith L F) {p : H} (hp : F p = 0) (t : ℝ) :
    gradientFlow hLip p t = p :=
  ODE.globalLipschitzFlow_fixed_of_zero hLip.neg (by simp only [Pi.neg_apply, hp, neg_zero]) t

/-- Every forward gradient-flow solution with the same initial condition agrees
with the constructed path at every nonnegative time. Negative-time values are
outside the existing forward predicate's domain. -/
theorem IsGradientFlow.eq_gradientFlow {y : ℝ → H} (hy : IsGradientFlow F y)
    (hLip : LipschitzWith L F) {x₀ : H} (hy₀ : y 0 = x₀) :
    EqOn y (gradientFlow hLip x₀) (Ici 0) := by
  intro t ht
  have hycont : ContinuousOn y (Ici 0) := fun s hs ↦ (hy s hs).continuousWithinAt
  have heq : EqOn y (gradientFlow hLip x₀) (Icc 0 t) := by
    apply ODE_solution_unique (v := fun _ z ↦ -F z) (fun _ ↦ hLip.neg)
      (hycont.mono Icc_subset_Ici_self) _
      (gradientFlow_isIntegralCurve hLip x₀).continuous.continuousOn
      (fun s _ ↦ (gradientFlow_isIntegralCurve hLip x₀ s).hasDerivWithinAt)
      (by simpa only [gradientFlow_zero] using hy₀)
    intro s hs
    exact (hy s hs.1).mono (Ici_subset_Ici.mpr hs.1)
  exact heq ⟨ht, le_rfl⟩

end OptimizationDynamics
