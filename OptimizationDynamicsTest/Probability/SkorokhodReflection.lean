/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SkorokhodReflection

/-! # Tests for Skorokhod Reflection & Harrison–Reiman Oblique Reflection

Instantiates:
1. `skRefl_sharp_constant_two`: `‖y₁ - y₂‖_∞ = 1` attaining `|skRefl y₁ 2 - skRefl y₂ 2| = 2`.
2. `half_normal_first_moment` & `half_normal_second_moment` at `t = 1`.
3. `hrMap2_nonunique_at_one`: distinct fixed points `(0, 0)` and `(3, 3)` at `q₁ = q₂ = 1`.
4. `hrMap2_two_step_contraction` at `q₁ = 1/2, q₂ = 1/2` (strict contraction factor `1/4`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SkorokhodReflection
open scoped NNReal

namespace OptimizationDynamicsTest.Probability.SkorokhodReflection

/-- Sharp Lipschitz constant `2` for the 1D Skorokhod reflection map. -/
theorem skorokhod_constant_two_sharp :
    let y₁ : ℝ≥0 → ℝ := fun t ↦ if (t : ℝ) ≤ 1 then -(t : ℝ) else min 1 (2 * (t : ℝ) - 3)
    let y₂ : ℝ≥0 → ℝ := fun _ ↦ 0
    Continuous y₁ ∧ (∀ t : ℝ≥0, |y₁ t - y₂ t| ≤ 1) ∧ |skRefl y₁ 2 - skRefl y₂ 2| = 2 :=
  skRefl_sharp_constant_two

/-- Exact reflected Brownian motion moments at `t = 1`: `E[|W_1|] = √(2/π)`, `E[|W_1|²] = 1`. -/
theorem reflected_bm_unit_moments :
    (∫ w : ℝ, |w| ∂(gaussianReal 0 1) = Real.sqrt (2 / Real.pi)) ∧
    (∫ w : ℝ, |w| ^ 2 ∂(gaussianReal 0 1) = 1) :=
  ⟨by simpa using half_normal_first_moment 1, by simpa using half_normal_second_moment 1⟩

/-- Non-uniqueness of 2D oblique reflection at `ρ(Q) = 1`: `(0, 0)` and `(3, 3)` are distinct
fixed points of `hrMap2 1 1 0 0`. -/
theorem oblique_nonunique_zero_three :
    hrMap2 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0, fun _ ↦ 0) = (fun _ ↦ 0, fun _ ↦ 0) ∧
    hrMap2 1 1 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 3, fun _ ↦ 3) = (fun _ ↦ 3, fun _ ↦ 3) :=
  ⟨hrMap2_nonunique_at_one le_rfl, hrMap2_nonunique_at_one (by norm_num)⟩

/-- Strict two-step contraction at `q₁ = q₂ = 1/2` (factor `1/4`). -/
theorem oblique_quarter_contraction {k k' : (ℝ≥0 → ℝ) × (ℝ≥0 → ℝ)}
    (hk₁ : Continuous k.1) (hk₂ : Continuous k.2)
    (hk'₁ : Continuous k'.1) (hk'₂ : Continuous k'.2)
    {T : ℝ≥0} {B : ℝ} (hB : 0 ≤ B)
    (h1 : ∀ s ∈ Set.Icc 0 T, |k.1 s - k'.1 s| ≤ B)
    (h2 : ∀ s ∈ Set.Icc 0 T, |k.2 s - k'.2 s| ≤ B)
    {t : ℝ≥0} (ht : t ∈ Set.Icc 0 T) :
    |(hrMap2 (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
        (hrMap2 (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) k)).1 t -
      (hrMap2 (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0)
        (hrMap2 (1 / 2) (1 / 2) (fun _ ↦ 0) (fun _ ↦ 0) k')).1 t| ≤ (1 / 4 : ℝ) * B := by
  have h := (hrMap2_two_step_contraction (q₁ := 1 / 2) (q₂ := 1 / 2)
    (y₁ := fun _ ↦ 0) (y₂ := fun _ ↦ 0)
    (by norm_num) (by norm_num) continuous_const continuous_const
    hk₁ hk₂ hk'₁ hk'₂ hB h1 h2 t ht).1
  linarith

end OptimizationDynamicsTest.Probability.SkorokhodReflection
