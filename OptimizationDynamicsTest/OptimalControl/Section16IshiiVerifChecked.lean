/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.Stochastic.MultidimAlexandrov
import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosityIshii
import OptimizationDynamics.OptimalControl.Stochastic.MultidimCrandallIshii
import OptimizationDynamics.OptimalControl.Stochastic.MultidimParabolicComparison
import OptimizationDynamics.OptimalControl.Stochastic.MultidimPerron
import OptimizationDynamics.OptimalControl.Stochastic.MultidimViscosityVerification

/-! # Regression Tests for Section 16 (`16.12`–`16.13` Checked)

Instantiates the Alexandrov–Jensen, Crandall–Ishii, comparison, Perron, and viscosity verification
theorems on `ℝ² = MultiState 2` and prints axioms for all 9 `@[main_result]` declarations plus
`jensen_lemma_pos_measure` and `alexandrov_twice_diff_ae`.
-/

open MeasureTheory Filter Set Topology Metric
open scoped NNReal InnerProductSpace Matrix
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.Probability.Multidim

namespace OptimizationDynamicsTest.Section16IshiiVerifChecked

/-- Concrete `ℝ²` Jensen lemma witness for `φ(x) = -‖x‖²`. -/
example : 0 < volume (upperContactSet (fun x : MultiState 2 ↦ -‖x‖ ^ 2) 0 1 (1 / 16)) := by
  have hsc : IsSemiconvexOn 2 (closedBall (0 : MultiState 2) 1) (fun x ↦ -‖x‖ ^ 2) := by
    have heq : (fun x : MultiState 2 ↦ -‖x‖ ^ 2 + (2 / 2 : ℝ) * ‖x‖ ^ 2) = fun _ ↦ 0 := by
      ext x; ring
    rw [IsSemiconvexOn, heq]
    exact convexOn_const 0 (convex_closedBall 0 1)
  have hcont : ContinuousOn (fun x : MultiState 2 ↦ -‖x‖ ^ 2) (closedBall 0 1) :=
    (continuous_norm.pow 2).neg.continuousOn
  have hmax : ∀ y ∈ closedBall (0 : MultiState 2) 1,
      -‖y‖ ^ 2 ≤ -‖(0 : MultiState 2)‖ ^ 2 - (1 : ℝ) * ‖y - 0‖ ^ 2 := fun y _ ↦ by
    simp
  exact jensen_lemma_pos_measure (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) hcont hsc hmax

/-- Concrete `ℝ²` unconditional Crandall–Ishii Theorem 3.2 witness on `u(x) = -‖x‖²`,
`v(y) = ‖y‖²`. -/
example : ∃ X Y : Matrix (Fin 2) (Fin 2) ℝ,
    IsMultiEllipticSuperjetClosure (closedBall (0 : MultiState 2) 1)
      (fun x ↦ -‖x‖ ^ 2) 0 0 X ∧
    IsMultiEllipticSubjetClosure (closedBall (0 : MultiState 2) 1)
      (fun y ↦ ‖y‖ ^ 2) 0 0 Y ∧
    IsCrandallIshiiMatrixIneq 1 X Y := by
  have hmax : ∀ x ∈ closedBall (0 : MultiState 2) 1, ∀ y ∈ closedBall (0 : MultiState 2) 1,
      -‖x‖ ^ 2 - ‖y‖ ^ 2 - (1 / 2 : ℝ) * ‖x - y‖ ^ 2 ≤
        -‖(0 : MultiState 2)‖ ^ 2 - ‖(0 : MultiState 2)‖ ^ 2 -
          (1 / 2 : ℝ) * ‖(0 : MultiState 2) - 0‖ ^ 2 := fun x _ y _ ↦ by
    simp only [norm_zero, sub_self, sq, mul_zero, sub_zero]
    nlinarith [sq_nonneg ‖x‖, sq_nonneg ‖y‖, sq_nonneg ‖x - y‖]
  obtain ⟨X, Y, h1, h2, h3, _, _⟩ := multi_elliptic_crandall_ishii_continuous
    (u := fun x : MultiState 2 ↦ -‖x‖ ^ 2) (v := fun y : MultiState 2 ↦ ‖y‖ ^ 2)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1)
    (continuous_norm.pow 2).neg.continuousOn (continuous_norm.pow 2).continuousOn hmax
  exact ⟨X, Y, by simpa using h1, by simpa using h2, h3⟩

/-- Concrete `ℝ²` elliptic comparison witness for the clamped second-order elliptic PDE
`u - clamp(Δu, -1, 1) = 0` on `closedBall 0 1`, comparing `u = -1` with `v = 1`. -/
example : ∀ x ∈ closedBall (0 : MultiState 2) 1, (-1 : ℝ) ≤ (1 : ℝ) := by
  let F : MultiState 2 → ℝ → MultiState 2 → Matrix (Fin 2) (Fin 2) ℝ → ℝ :=
    fun _ r _ X ↦ r - min (max (Matrix.trace X) (-1)) 1
  have h := multi_elliptic_viscosity_comparison (F := F) (γ := 1) one_pos
    (fun _ r s _ _ _ ↦ by simp only [F]; linarith)
    (ω := fun t ↦ 6 * t) (by simpa using (continuous_id.const_mul (6 : ℝ)).tendsto 0)
    (fun α _ x y _ X Y hci ↦ by
      simp only [F]
      have hdiag : ∀ i : Fin 2, X i i - Y i i ≤ 0 := fun i ↦ by
        have := hci (basisVec 2 i) (basisVec 2 i)
        rw [sub_self, norm_zero, sq, mul_zero] at this
        have he : matQuad X (basisVec 2 i) - matQuad Y (basisVec 2 i) = X i i - Y i i := by
          simp [matQuad, basisVec]
        linarith
      have htr : Matrix.trace X ≤ Matrix.trace Y := by
        simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
        linarith [hdiag 0, hdiag 1]
      have hcl : min (max (Matrix.trace X) (-1)) 1 ≤ min (max (Matrix.trace Y) (-1)) 1 :=
        min_le_min_right 1 (max_le_max_right (-1) htr)
      have hnn : 0 ≤ 6 * (α * ‖x - y‖ ^ 2 + ‖x - y‖) := by positivity
      linarith)
    (fun _ _ _ _ _ _ _ _ _ h2 _ h4 ↦ by
      simp only [F, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact h2.sub ((((h4 0 0).add (h4 1 1)).max tendsto_const_nhds).min tendsto_const_nhds))
    one_pos (continuousOn_const (c := (-1 : ℝ))) (continuousOn_const (c := (1 : ℝ)))
    (fun _ _ X _ _ ↦ by
      simp only [F]
      have h1 : (-1 : ℝ) ≤ min (max (Matrix.trace X) (-1)) 1 :=
        le_min (le_max_right _ _) (by norm_num)
      linarith)
    (fun _ _ X _ _ ↦ by
      simp only [F]
      have h1 : min (max (Matrix.trace X) (-1)) 1 ≤ 1 := min_le_right _ _
      linarith)
    (fun _ _ ↦ by norm_num)
  exact h

#print axioms jensen_lemma_pos_measure
#print axioms alexandrov_convex_lipschitz_ae
#print axioms alexandrov_twice_diff_ae
#print axioms multi_elliptic_crandall_ishii_continuous
#print axioms multi_elliptic_viscosity_comparison
#print axioms multi_parabolic_ishii_semiconvex_doubled
#print axioms multi_viscosity_comparison_semiconvex
#print axioms multi_perron_existence_unique
#print axioms multi_hjb_verification_supersolution
#print axioms multi_viscosity_approx_subsolution_lower_bound
#print axioms multi_viscosity_verification_optimality
#print axioms multi_dpp_is_viscosity_subsolution_const_ctrl

end OptimizationDynamicsTest.Section16IshiiVerifChecked
