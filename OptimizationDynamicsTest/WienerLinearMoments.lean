/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Probability.WienerLinearMoments
import OptimizationDynamics.Probability.WienerEuler
import Mathlib.Tactic.NormNum

/-! # Actual original linear Wiener moments and mean-square regimes -/

open MeasureTheory ProbabilityTheory OptimizationDynamics Filter
open scoped NNReal

namespace WienerLinearMomentsRegression

-- Nonzero multiplicative noise gives the actual original mean, second moment
-- and variance for one global solution at every time.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -1 * x) (fun x ↦ 1 * x) 2 X ∧
      ∀ t : ℝ≥0, MemLp (X t) 2 wienerMeasure ∧
        (∫ ω, X t ω ∂wienerMeasure) = 2 * Real.exp (-(t : ℝ)) ∧
        (∫ ω, X t ω ^ 2 ∂wienerMeasure) = 4 * Real.exp (-(t : ℝ)) ∧
        variance (X t) wienerMeasure =
          4 * (Real.exp (-(t : ℝ)) - Real.exp (-2 * (t : ℝ))) := by
  obtain ⟨X, hX, _hc, hm, _hdec, _hbd, _hgrow, _hu⟩ := exists_global_wiener_linear_moments 1 1 2
  refine ⟨X, hX, ?_⟩
  intro t
  have h := hm t
  norm_num at h
  simpa only [neg_mul] using h

-- At c²=2a the actual second moment is constant, including nonzero noise.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -(1 / 2) * x) (fun x ↦ 1 * x) 2 X ∧
      ∀ t : ℝ≥0, (∫ ω, X t ω ^ 2 ∂wienerMeasure) = 4 := by
  obtain ⟨X, hX, _hc, _hm, _hdec, hbd, _hgrow, _hu⟩ :=
    exists_global_wiener_linear_moments (1 / 2) 1 2
  refine ⟨X, hX, ?_⟩
  intro t
  have h := hbd (by norm_num) t
  norm_num at h
  exact h

-- The same raw damping/noise data give a mean-square decaying actual SDE,
-- while a coarse original Euler mesh has oscillating means and growing moments.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -1 * x) (fun x ↦ 1 * x) 1 X ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop (nhds 0) ∧
      ∀ n : ℕ,
        (∫ ω, wienerEulerState (fun x ↦ -1 * x) (fun x ↦ 1 * x) 2 1 n ω
          ∂wienerMeasure) = (-1 : ℝ) ^ n ∧
        (∫ ω, wienerEulerState (fun x ↦ -1 * x) (fun x ↦ 1 * x) 2 1 n ω ^ 2
          ∂wienerMeasure) = (3 : ℝ) ^ n := by
  obtain ⟨X, hX, _hc, _hm, hdec, _hbd, _hgrow, _hu⟩ := exists_global_wiener_linear_moments 1 1 1
  refine ⟨X, hX, hdec (by norm_num), ?_⟩
  intro n
  have hm := wienerEulerState_linear_integral 1 1 2 1 n
  have hs := wienerEulerState_linear_second_moment 1 1 2 1 n
  norm_num at hm hs
  constructor
  · simpa only [neg_mul, one_mul] using hm
  · simpa only [neg_mul, one_mul] using hs

-- Strong noise above the original boundary gives actual whole-time growth.
example :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -1 * x) (fun x ↦ 2 * x) 2 X ∧
      Tendsto (fun t : ℝ≥0 ↦ ∫ ω, X t ω ^ 2 ∂wienerMeasure) atTop atTop := by
  obtain ⟨X, hX, _hc, _hm, _hdec, _hbd, hgrow, _hu⟩ := exists_global_wiener_linear_moments 1 2 2
  exact ⟨X, hX, hgrow (by norm_num) (by norm_num)⟩

-- Removing the diffusion gives exactly zero actual variance at every time.
example (a x₀ : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ 0 * x) x₀ X ∧
      ∀ t : ℝ≥0, variance (X t) wienerMeasure = 0 := by
  obtain ⟨X, hX, _hc, hm, _hdec, _hbd, _hgrow, _hu⟩ := exists_global_wiener_linear_moments a 0 x₀
  refine ⟨X, hX, ?_⟩
  intro t
  have h := (hm t).2.2.2
  norm_num at h
  simpa only [neg_mul] using h

-- Zero initial state has zero actual moments even in the supercritical regime.
example (a c : ℝ) :
    ∃ X : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ,
      IsGlobalWienerSDESolution (fun x ↦ -a * x) (fun x ↦ c * x) 0 X ∧
      ∀ t : ℝ≥0, MemLp (X t) 2 wienerMeasure ∧
        (∫ ω, X t ω ∂wienerMeasure) = 0 ∧
        (∫ ω, X t ω ^ 2 ∂wienerMeasure) = 0 ∧ variance (X t) wienerMeasure = 0 := by
  obtain ⟨X, hX, _hc, hm, _hdec, _hbd, _hgrow, _hu⟩ := exists_global_wiener_linear_moments a c 0
  refine ⟨X, hX, ?_⟩
  intro t
  have h := hm t
  norm_num at h
  exact h

end WienerLinearMomentsRegression
