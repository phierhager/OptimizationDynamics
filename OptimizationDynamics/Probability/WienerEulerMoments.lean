/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.WienerEuler
import OptimizationDynamics.Probability.WienerMoments
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.NormNum.RealSqrt

/-! # Derived original Euler drift means and exact linear expectations -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace OptimizationDynamics

/-- The actual original Euler mean evolves by its drift expectation.
Original Brownian increment centering removes the adapted noise term,
with every state and product integrability derived from the raw coefficients. -/
theorem wienerEulerState_integral_succ {b σ : ℝ → ℝ} {Lb Lσ : ℝ≥0}
    (hb : LipschitzWith Lb b) (hσ : LipschitzWith Lσ σ) (h : ℝ≥0) (x₀ : ℝ) (n : ℕ) :
    (∫ ω, wienerEulerState b σ h x₀ (n + 1) ω ∂wienerMeasure) =
      (∫ ω, wienerEulerState b σ h x₀ n ω ∂wienerMeasure) +
        (h : ℝ) * ∫ ω, b (wienerEulerState b σ h x₀ n ω) ∂wienerMeasure := by
  let Z := wienerEulerState b σ h x₀ n
  let A := fun ω ↦ Z ω + (h : ℝ) * b (Z ω)
  let N := fun ω ↦ σ (Z ω) *
    (ω (wienerEulerTime h (n + 1)) - ω (wienerEulerTime h n))
  have htime := wienerEulerTime_mono h (Nat.le_succ n)
  have hZm := wienerEulerState_measurable hb.continuous.measurable hσ.continuous.measurable
    h x₀ n
  have hZ := wienerEulerState_memLp hb hσ h x₀ n
  have hZsm : StronglyMeasurable Z := hZm.stronglyMeasurable.mono (wienerFiltration.le _)
  have hB := (wiener_lipschitz_comp_moments hb hZsm hZ).1
  have hS := (wiener_lipschitz_comp_moments hσ hZsm hZ).1
  have hA : MemLp A 2 wienerMeasure := hZ.add (hB.const_mul (h : ℝ))
  have hN : MemLp N 2 wienerMeasure :=
    MathFin.ItoIsometryAdapted.memLp_adapted_mul_increment
      isFilteredPreBrownian_wienerMeasure htime (hσ.continuous.measurable.comp hZm) hS
  have hN0 : (∫ ω, N ω ∂wienerMeasure) = 0 :=
    MathFin.ItoIsometryAdapted.integral_adapted_mul_increment
      isFilteredPreBrownian_wienerMeasure htime (hσ.continuous.measurable.comp hZm)
  change (∫ ω, A ω + N ω ∂wienerMeasure) = _
  rw [integral_add (hA.integrable (by norm_num)) (hN.integrable (by norm_num)), hN0, add_zero]
  rw [show A = fun ω ↦ Z ω + (h : ℝ) * b (Z ω) from rfl,
    integral_add (hZ.integrable (by norm_num)) ((hB.integrable (by norm_num)).const_mul _),
    integral_const_mul]

/-- **Exact original linear Euler expectations.**
This differs from [mathfin2026calculus] by deriving the actual raw Euler
mean from its original adapted increment identity, including every step
size, damping and noise value, with no supplied mean recurrence.
-/
@[main_result, cite mathfin2026calculus "ItoIsometryAdapted: centered original adapted increments"
  (relation := adapted)]
theorem wienerEulerState_linear_integral (a c : ℝ) (h : ℝ≥0) (x₀ : ℝ) (N : ℕ) :
    (∫ ω, wienerEulerState (fun x ↦ -a * x) (fun x ↦ c * x) h x₀ N ω ∂wienerMeasure) =
      x₀ * (1 - a * (h : ℝ)) ^ N := by
  have hmul (d : ℝ) : LipschitzWith ‖d‖₊ (fun x : ℝ ↦ d * x) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    simp only [Real.dist_eq, ← mul_sub, abs_mul, coe_nnnorm, Real.norm_eq_abs, le_refl]
  induction N with
  | zero => simp [wienerEulerState]
  | succ N ih =>
    rw [wienerEulerState_integral_succ (hmul (-a)) (hmul c), integral_const_mul, ih, pow_succ]
    ring

end OptimizationDynamics
