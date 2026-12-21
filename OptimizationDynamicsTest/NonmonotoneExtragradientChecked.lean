/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Extragradient.Nonmonotone
import OptimizationDynamics.Convergence.Extragradient.WeakMintySharp
import OptimizationDynamics.Convergence.Extragradient.StochasticOptimistic

/-!
# Checked tests for nonmonotone extragradient, weak-Minty sharpness, and stochastic Popov

Concrete non-vacuous witnesses for roadmap entries `7.18`, `7.19`, and `7.20`, together with
`#print axioms` checks on all 15 `@[main_result]` declarations.
-/

open Filter MeasureTheory Set Finset
open scoped InnerProductSpace NNReal ENNReal

namespace OptimizationDynamicsTest.NonmonotoneExtragradientChecked

/-! ### `7.18` & `7.19`: Nonmonotone 2D weak-Minty operator and constrained ball CEG+ -/

section WeakMintyWitness

private noncomputable def twm : ℂ → ℂ := OptimizationDynamics.weakMintyLinearOp 1 (1 / 4)

private theorem twm_props :
    LipschitzWith 1 twm ∧
      OptimizationDynamics.IsWeakMintySolution (2 * (1 / 4))
        (fun x ↦ innerSL ℝ (twm x)) univ (0 : ℂ) := by
  have hp := OptimizationDynamics.weakMintyLinearOp_lipschitz_and_weak_minty (L := 1) (ρ := 1 / 4)
    zero_lt_one (by norm_num) (by norm_num)
  exact ⟨LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one] using (show dist (twm x) (twm y) ≤ 1 * dist x y from
      hp.1.dist_le_mul x y), hp.2⟩

/-- Boundary `γ₁ * L = 1` EG+ best-iterate rate on a strictly nonmonotone 2D operator. -/
example {N : ℕ} (hN : 0 < N) :
    ∃ t < N,
      ‖twm (OptimizationDynamics.extragradientPlus 1 (1 / 4) twm 1 t -
        (1 : ℝ) • twm (OptimizationDynamics.extragradientPlus 1 (1 / 4) twm 1 t))‖ ^ 2 ≤
      ‖(1 : ℂ) - 0‖ ^ 2 / ((N : ℝ) * ((1 / 4 : ℝ) * (1 - 1 / 4 - 2 * (1 / 4)))) :=
  OptimizationDynamics.extragradient_plus_extrapolated_best_iterate_rate
    twm_props.1 zero_le_one (by simp) (by norm_num) (by norm_num) twm_props.2 1 hN

/-- Sharp `ρ < 1 / (2 L)` best-iterate extrapolated residual rate on `twm`. -/
example {N : ℕ} (hN : 0 < N) :
    let γ₁ := 1 / (1 : ℝ)
    let γ₂ := 1 / (2 * (1 : ℝ)) - 1 / 4
    ∃ t < N,
      ‖twm (OptimizationDynamics.extragradientPlus γ₁ γ₂ twm 1 t -
        γ₁ • twm (OptimizationDynamics.extragradientPlus γ₁ γ₂ twm 1 t))‖ ^ 2 ≤
      4 * (1 : ℝ) ^ 2 * ‖(1 : ℂ) - 0‖ ^ 2 / ((N : ℝ) * (1 - 2 * (1 : ℝ) * (1 / 4)) ^ 2) :=
  OptimizationDynamics.extragradient_plus_sharp_weak_minty_best_iterate_rate
    twm_props.1 zero_lt_one (by norm_num) twm_props.2 1 hN

/-- Sharp `ρ < 1 / (2 L)` actual-iterate residual rate on `twm`. -/
example {N : ℕ} (hN : 0 < N) :
    let γ₁ := (2 * (1 / 4 : ℝ) + 1 / 1) / 2
    let γ₂ := (1 / (1 : ℝ) - 2 * (1 / 4)) / 4
    ∃ t < N,
      ‖twm (OptimizationDynamics.extragradientPlus γ₁ γ₂ twm 1 t)‖ ^ 2 ≤
        32 * (1 : ℝ) ^ 2 * ‖(1 : ℂ) - 0‖ ^ 2 / (3 * (N : ℝ) * (1 - 2 * (1 : ℝ) * (1 / 4)) ^ 2) :=
  OptimizationDynamics.extragradient_plus_sharp_weak_minty_iterate_rate
    twm_props.1 zero_lt_one (by norm_num) (by norm_num) twm_props.2 1 hN

/-- Constrained `CEG+` normal-cone membership on the closed unit ball `closedBall 0 1 ⊆ ℂ`. -/
example (x y : ℂ) (hy : y ∈ Metric.closedBall (0 : ℂ) 1) :
    ⟪OptimizationDynamics.cegPlusSubgrad (Metric.closedBall (0 : ℂ) 1) 1 twm x,
      y - OptimizationDynamics.cegPlusPredictor (Metric.closedBall (0 : ℂ) 1) 1 twm x⟫_ℝ ≤ 0 :=
  OptimizationDynamics.cegPlusSubgrad_mem_normalCone
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ Metric.isClosed_closedBall
    (convex_closedBall 0 1) zero_lt_one twm x hy

/-- Nonmonotone optimistic gradient (`ρ = 1/100`, `γ = 1/3`) on a 2D weak-Minty operator. -/
example (N : ℕ) :
    let T := OptimizationDynamics.weakMintyLinearOp 1 (1 / 100)
    ∑ t ∈ range N, ‖T ((OptimizationDynamics.optimisticGradientStep (1 / 3) T)^[t] (1, 1)).1‖ ^ 2 ≤
      (‖(1 : ℂ) - 0‖ ^ 2 + (1 / 3 : ℝ) ^ 2 * ‖T 1‖ ^ 2) /
        ((1 / 3 : ℝ) * ((1 / 3 : ℝ) - 2 * (1 / 50) -
          4 * (1 : ℝ) ^ 2 * (1 / 3) ^ 2 * ((1 / 3) + 1 / 50))) := by
  have hp := OptimizationDynamics.weakMintyLinearOp_lipschitz_and_weak_minty (L := 1) (ρ := 1 / 100)
    zero_lt_one (by norm_num) (by norm_num)
  have hlip : LipschitzWith 1 (OptimizationDynamics.weakMintyLinearOp 1 (1 / 100)) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      have h := hp.1.dist_le_mul x y
      change dist _ _ ≤ (1 : ℝ) * dist x y at h
      simpa only [NNReal.coe_one] using h
  have hwm : OptimizationDynamics.IsWeakMintySolution (1 / 50)
      (fun x ↦ innerSL ℝ (OptimizationDynamics.weakMintyLinearOp 1 (1 / 100) x)) univ (0 : ℂ) :=
    (show (2 : ℝ) * (1 / 100) = 1 / 50 by norm_num) ▸ hp.2
  have h := OptimizationDynamics.optimistic_gradient_weak_minty_sum_sq_le
    hlip (γ := 1 / 3) (ρ := 1 / 50) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hwm 1 N
  simpa only [NNReal.coe_one] using h

/-- Exact divergence witnesses at the critical threshold `ρ = 1 / (2 L)`. -/
example :
    Tendsto (fun t : ℕ ↦
      ‖OptimizationDynamics.extragradientPlus 1 (1 / 2)
        (OptimizationDynamics.weakMintyCriticalOp 1) 1 t‖) atTop atTop :=
  OptimizationDynamics.extragradient_plus_critical_diverges_of_le_inv
    zero_lt_one zero_le_one (by norm_num) (by norm_num) one_ne_zero

example :
    Tendsto (fun t : ℕ ↦
      ‖OptimizationDynamics.extragradientPlus 2 (2 / 2)
        (OptimizationDynamics.weakMintyCriticalOp 1) 1 t‖) atTop atTop :=
  OptimizationDynamics.extragradient_plus_half_step_critical_diverges
    zero_lt_one (by norm_num) one_ne_zero

example :
    Tendsto (fun t : ℕ ↦
      ‖OptimizationDynamics.extragradientPlus 3 3
        (OptimizationDynamics.weakMintyCriticalOp 1) 1 t‖) atTop atTop :=
  OptimizationDynamics.extragradient_equal_step_critical_diverges
    zero_lt_one (by norm_num) one_ne_zero

/-- Near-threshold quadratic slowdown witness on `weakMintyLinearOp 1 (1/4)`. -/
example :
    let γ₁ := 1 / (1 : ℝ)
    let γ₂ := 1 / (2 * (1 : ℝ)) - 1 / 4
    let u : ℂ := (-((1 : ℝ) * (1 / 4)) : ℂ) +
      ((Real.sqrt (1 - ((1 : ℝ) * (1 / 4)) ^ 2) : ℝ) : ℂ) * Complex.I
    let m : ℂ := 1 - (γ₂ : ℂ) * ((1 : ℂ) * u) * (1 - (γ₁ : ℂ) * ((1 : ℂ) * u))
    1 - (3 / 2 : ℝ) * (1 - 2 * (1 : ℝ) * (1 / 4)) ^ 2 ≤ ‖m‖ ^ 2 :=
  by simpa only [Complex.ofReal_one, Complex.ofReal_div, Complex.ofReal_ofNat] using
    (OptimizationDynamics.extragradient_plus_weak_minty_near_threshold_lower_bound
      (L := 1) (ρ := 1 / 4) zero_lt_one (by norm_num) (by norm_num) (1 : ℂ)).2

end WeakMintyWitness

/-! ### `7.20`: Fair-coin stochastic Popov witness on `ℝ` -/

section StochasticPopovWitness

local instance : MeasurableSpace Bool := ⊤

private noncomputable def coinMeas : Measure Bool :=
  (2⁻¹ : ℝ≥0∞) • Measure.dirac true + (2⁻¹ : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure coinMeas := by
  refine ⟨?_⟩
  simp [coinMeas, ENNReal.inv_two_add_inv_two]

private def radNoise (_ : ℕ) (ω : Bool) : ℝ := if ω then 1 else -1

private theorem radNoise_sq (_ : ℕ) (ω : Bool) : ‖radNoise 0 ω‖ ^ 2 = 1 := by
  cases ω <;> simp [radNoise]

private theorem radNoise_integral_eq_zero : ∫ ω : Bool, radNoise 0 ω ∂coinMeas = 0 := by
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac true : Measure Bool)) := ⟨by simp⟩
  have : IsFiniteMeasure ((2⁻¹ : ℝ≥0∞) • (Measure.dirac false : Measure Bool)) := ⟨by simp⟩
  simp only [coinMeas]
  rw [integral_add_measure Integrable.of_finite Integrable.of_finite,
    integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num [radNoise]

/-- Non-vacuous instantiation of `IsProjectedStochasticPopov` on `ℝ` with `T = id` and
Rademacher noise. -/
example (η : ℝ) :
    ∃ x xbar g : ℕ → Bool → ℝ,
      OptimizationDynamics.IsProjectedStochasticPopov Set.univ (id : ℝ → ℝ) η radNoise
        x xbar g := by
  let x : ℕ → Bool → ℝ := fun t ω ↦
    Nat.rec (motive := fun _ ↦ ℝ × ℝ) (1, 1)
      (fun k p ↦
        let xb := p.1 - η * p.2
        let g' := xb + radNoise k ω
        (p.1 - η * g', g')) t |>.1
  let g : ℕ → Bool → ℝ := fun t ω ↦
    Nat.rec (motive := fun _ ↦ ℝ × ℝ) (1, 1)
      (fun k p ↦
        let xb := p.1 - η * p.2
        let g' := xb + radNoise k ω
        (p.1 - η * g', g')) t |>.2
  let xbar : ℕ → Bool → ℝ := fun t ω ↦ x t ω - η * g t ω
  have hproj : ∀ r : ℝ, OptimizationDynamics.metricProjection (Set.univ : Set ℝ) r = r := fun r ↦
    (OptimizationDynamics.isMetricProjection_metricProjection
      (Set.univ_nonempty (α := ℝ)) isClosed_univ.isComplete convex_univ).apply_of_mem (mem_univ r)
  refine ⟨x, xbar, g, ?_⟩
  refine ⟨fun _ ↦ mem_univ _, fun _ ↦ rfl, fun t ω ↦ ?_, fun _ _ ↦ rfl, fun t ω ↦ ?_⟩
  · change x t ω - η * g t ω = OptimizationDynamics.metricProjection Set.univ (x t ω - η • g t ω)
    rw [smul_eq_mul, hproj]
  · change x (t + 1) ω = OptimizationDynamics.metricProjection Set.univ (x t ω - η • g (t + 1) ω)
    rw [smul_eq_mul, hproj]

end StochasticPopovWitness

end OptimizationDynamicsTest.NonmonotoneExtragradientChecked

/-! ### Axiom checks for all 15 `@[main_result]` declarations -/

#print axioms OptimizationDynamics.extragradient_plus_extrapolated_residual_sum_sq_le
#print axioms OptimizationDynamics.extragradient_plus_extrapolated_best_iterate_rate
#print axioms OptimizationDynamics.ceg_plus_weak_minty_sum_sq_le
#print axioms OptimizationDynamics.popov_weak_minty_sum_sq_le
#print axioms OptimizationDynamics.optimistic_gradient_weak_minty_sum_sq_le
#print axioms OptimizationDynamics.extragradient_plus_sharp_weak_minty_sum_sq_le
#print axioms OptimizationDynamics.extragradient_plus_sharp_weak_minty_best_iterate_rate
#print axioms OptimizationDynamics.extragradient_plus_sharp_weak_minty_iterate_rate
#print axioms OptimizationDynamics.extragradient_plus_critical_diverges_of_le_inv
#print axioms OptimizationDynamics.extragradient_plus_half_step_critical_diverges
#print axioms OptimizationDynamics.extragradient_plus_weak_minty_near_threshold_lower_bound
#print axioms OptimizationDynamics.stochastic_popov_expected_minty_dissipation_rate
#print axioms OptimizationDynamics.stochastic_popov_expected_ergodic_gap_rate
#print axioms OptimizationDynamics.stochastic_popov_expected_residual_rate
#print axioms OptimizationDynamics.stochastic_extragradient_expected_minty_gap_rate
