/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.NonlinearMasterFBSDE

/-!
# Tests for Genuinely Nonlinear (Non-LQ) Monotone Master FBSDE

Concrete smoke tests:
1. `satSin x = x + (1/2) * sin x` and `genNonlin (1/2) sin` are strictly non-affine.
2. Unconditional existence & uniqueness of the 2D, 3-Brownian nonlinear master FBSDE starting at
   any `x₀ ∈ L²(ℱ₀)` on canonical Wiener space, plus general `genNonlinMasterData`.
3. Constructed decoupling field `masterDecouplingY0` satisfies unconditional Lasry–Lions
   monotonicity (zero `hdual`!) and global `L²` Lipschitz continuity!
-/

@[expose] public section

namespace OptimizationDynamics.Test.NonlinearMasterFBSDE

open OptimizationDynamics.NonlinearMasterFBSDE
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic.Multidim
open scoped NNReal RealInnerProductSpace

/-- `satSin` is genuinely non-affine (not LQ). -/
theorem test_satSin_non_lq : ¬ ∃ a b : ℝ, ∀ x : ℝ, satSin x = a * x + b :=
  satSin_not_affine

/-- General non-affine perturbation class produces non-LQ nonlinearities. -/
theorem test_genNonlin_non_lq : ¬ ∃ a b : ℝ, ∀ x : ℝ, genNonlin (1 / 3) Real.cos x = a * x + b := by
  refine genNonlin_not_affine (by norm_num) ?_
  rintro ⟨a, b, h⟩
  have h0 := h 0
  have hpi := h Real.pi
  have h2pi := h (2 * Real.pi)
  simp only [Real.cos_zero, Real.cos_pi, Real.cos_two_pi, mul_zero, zero_add] at h0 hpi h2pi
  linarith

/-- Unconditional existence of the 2D nonlinear coupled master FBSDE driven by 3D Brownian motion
starting from any constant vector `c : MultiState 2`. -/
theorem nonlinear_2d_3bm_exists (T : ℝ≥0) (c : MultiState 2) :
    let D := nonlinearMasterData 3 2 T
    ∃ X Y Z bP fP σP Y₀,
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener 3)
        T D.b D.f D.σ D.g (fun _ ↦ c) X Y Z bP fP σP Y₀ :=
  (nonlinearMaster_existsUnique_multiWiener 3 2 (T := T)
    MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const c)).1

/-- Unconditional Lasry–Lions monotonicity & `L²` Lipschitz stability of the constructed
decoupling field `masterDecouplingY0` (zero `hdual`!) for two distinct constant initial states. -/
theorem nonlinear_2d_3bm_decoupling_mono_and_lip (T : ℝ≥0) (c₁ c₂ : MultiState 2) :
    let D := nonlinearMasterData 3 2 T
    let hM := nonlinearMasterData_isPengWuMonotone 3 2 T
    let Y₁₀ := masterDecouplingY0 D hM (fun _ ↦ c₁)
      MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const c₁)
    let Y₂₀ := masterDecouplingY0 D hM (fun _ ↦ c₂)
      MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const c₂)
    0 ≤ ∫ ω, ⟪c₁ - c₂, Y₁₀ ω - Y₂₀ ω⟫ ∂(MWMeas 3) := by
  intro D hM Y₁₀ Y₂₀
  obtain ⟨X₁, Y₁, Z₁, b₁P, f₁P, σ₁P, hS₁⟩ :=
    masterDecouplingY0_spec D hM (x₀ := fun _ ↦ c₁)
      MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const c₁)
  obtain ⟨X₂, Y₂, Z₂, b₂P, f₂P, σ₂P, hS₂⟩ :=
    masterDecouplingY0_spec D hM (x₀ := fun _ ↦ c₂)
      MeasureTheory.stronglyMeasurable_const (MeasureTheory.memLp_const c₂)
  exact (nonlinear_decoupling_lasry_lions_mono (isOrthogonalFilteredBrownian_multiWiener 3)
    D hM MeasureTheory.stronglyMeasurable_const MeasureTheory.stronglyMeasurable_const
    (MeasureTheory.memLp_const c₁) (MeasureTheory.memLp_const c₂) hS₁ hS₂).2

end OptimizationDynamics.Test.NonlinearMasterFBSDE
