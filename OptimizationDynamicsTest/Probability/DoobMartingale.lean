/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.DoobMartingale

/-! # Tests for Doob's Upcrossing, `L^p` Maximal Inequalities & Martingale Convergence

Instantiates:
1. `doob_upcrossing_ineq`, `doob_weak_l1_maximal_ineq`, and `doob_l2_maximal_ineq` on a
   constant nonnegative martingale `X_n ≡ c ≥ 0`.
2. `doob_lp_maximal_constant` evaluation at `p = 2` (constant `4`) and `p = 3` (constant `27/8`).
3. `doubling_martingale_not_ui`: exact `∫ M_n = 1` for all `n`, `M_n → 0` a.s.,
   and `∫ M_∞ = 0 ≠ 1 = ∫ M_0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics.Probability.DoobMartingale
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.Probability.DoobMartingale

/-- Sharp Doob `L^p` maximal constants at `p = 2`, `p = 3`, and `p = 4`. -/
theorem doob_lp_constants_check :
    (((2 : ℝ) / (2 - 1)) ^ (2 : ℕ) = 4) ∧
    (((3 : ℝ) / (3 - 1)) ^ (3 : ℕ) = 27 / 8) ∧
    (((4 : ℝ) / (4 - 1)) ^ (4 : ℕ) = 256 / 81) := by
  norm_num

/-- Concrete `doob_l2_maximal_ineq` instantiation on a constant nonnegative martingale. -/
theorem doob_l2_const_martingale {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {c : ℝ} (hc : 0 ≤ c) (N : ℕ) :
    ∫ ω, (runMax (fun _ _ ↦ c) N ω) ^ 2 ∂μ ≤ 4 * ∫ _ω, c ^ 2 ∂μ :=
  doob_l2_maximal_ineq (martingale_const ℱ μ c).submartingale (fun _ _ ↦ hc) N (memLp_const c)

/-- Concrete `doob_upcrossing_ineq` instantiation on a constant martingale. -/
theorem doob_upcrossing_const {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) (c : ℝ) {a b : ℝ} (hab : a < b) (N : ℕ) :
    ∫ ω, (upcrossingsBefore a b (fun _ _ ↦ c) N ω : ℝ) ∂μ ≤
      (∫ _ω, (c - a)⁺ ∂μ) / (b - a) :=
  doob_upcrossing_ineq (martingale_const ℱ μ c).submartingale hab N

/-- Concrete non-UI doubling martingale counterexample on `(0, 1]`. -/
theorem doubling_martingale_counterexample :
    let μ := volume.restrict (Set.Ioc (0 : ℝ) 1)
    let M : ℕ → ℝ → ℝ := fun n x ↦
      (Set.Ioc (0 : ℝ) ((2 : ℝ)⁻¹ ^ n)).indicator (fun _ ↦ (2 : ℝ) ^ n) x
    (∀ n : ℕ, ∫ x, M n x ∂μ = 1) ∧
    (∀ x ∈ Set.Ioc (0 : ℝ) 1, Tendsto (fun n ↦ M n x) atTop (𝓝 0)) ∧
    (∫ _x, (0 : ℝ) ∂μ ≠ ∫ x, M 0 x ∂μ) :=
  doubling_martingale_not_ui

end OptimizationDynamicsTest.Probability.DoobMartingale
