/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Topology.FixedPoint.BrouwerDegree

/-!
# Tests for Analytic Brouwer Degree (Heinz 1959) & Unconditional Leray–Schauder Degree

Concrete checks:
1. 2D Piola cofactor divergence-free identity for the nonlinear map `f(x, y) = (x² - y², 2xy)`.
2. Exact normalization `deg(id, B₁, 0) = 1` and `deg(id, B₁, (2, 0, 0)) = 0` on `Fin 3 → ℝ`.
3. **Unconditional** Leray–Schauder continuation (`leraySchauderDegUncond_schaefer`) on ANY real
   Banach space `E` (no `BrouwerDegreeFamily` parameter!).
-/

@[expose] public section

open Filter Set Topology
open OptimizationDynamics.Foundations.Topology.BrouwerDegree
open OptimizationDynamics.Foundations.Topology.LeraySchauderDegree

namespace OptimizationDynamics.Test.Foundations.BrouwerDegree

/-- **2D Piola identity check** for the holomorphic square map `f(x, y) = (x² - y², 2xy)`. -/
theorem piola_2d_square_test (i : Fin 2) (x : Fin 2 → ℝ) :
    let f : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun z ↦
      ![z 0 ^ 2 - z 1 ^ 2, 2 * z 0 * z 1]
    ∑ j : Fin 2,
      fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x (Pi.single j 1) = 0 := by
  intro f
  refine piola_cofactor_div_zero ?_ i x
  refine contDiff_pi.mpr fun k ↦ Fin.cases ?_ (fun m ↦ Fin.cases ?_ (fun l ↦ Fin.elim0 l) m) k
  · exact ((contDiff_apply ℝ ℝ 0).pow 2).sub ((contDiff_apply ℝ ℝ 1).pow 2)
  · exact (contDiff_const.mul (contDiff_apply ℝ ℝ 0)).mul (contDiff_apply ℝ ℝ 1)

/-- **Exact Brouwer degree normalization on `(-1, 1)³`**:
`deg(id, (-1, 1)³, 0) = 1` and `deg(id, (-1, 1)³, (2, 0, 0)) = 0`. -/
theorem brouwerDegFin_cube_r3 :
    brouwerDegFin id (Metric.ball (0 : Fin 3 → ℝ) 1) 0 = 1 ∧
    brouwerDegFin id (Metric.ball (0 : Fin 3 → ℝ) 1) ![2, 0, 0] = 0 := by
  refine ⟨brouwerDegFin_normalization_mem Metric.isOpen_ball Metric.isBounded_ball
      (Metric.mem_ball_self zero_lt_one),
    brouwerDegFin_normalization_not_mem Metric.isOpen_ball Metric.isBounded_ball ?_⟩
  intro hmem
  have h1 : ‖(![2, 0, 0] : Fin 3 → ℝ)‖ ≤ 1 := by
    simpa [Metric.mem_closedBall, dist_zero_right] using Metric.closure_ball_subset_closedBall hmem
  have h2 : (2 : ℝ) ≤ ‖(![2, 0, 0] : Fin 3 → ℝ)‖ := by
    simpa using norm_le_pi_norm (![2, 0, 0] : Fin 3 → ℝ) 0
  linarith

/-- **Unconditional Leray–Schauder degree continuation on ANY real Banach space `E`**
(zero `BrouwerDegreeFamily` parameter!): any continuous compact map sending `frontier (ball 0 R)`
strictly inside `ball 0 R` satisfies `leraySchauderDegUncond (ball 0 R) K 0 = 1` and has a fixed
point in `ball 0 R`. -/
theorem leraySchauderDegUncond_ball_test {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 < R) {K : E → E}
    (hK_cont : ContinuousOn K (closure (Metric.ball (0 : E) R)))
    (hK_comp : IsCompact (closure (K '' closure (Metric.ball (0 : E) R))))
    (hK_in : ∀ x ∈ frontier (Metric.ball (0 : E) R), ‖K x‖ < R) :
    leraySchauderDegUncond (Metric.ball (0 : E) R) K 0 = 1 ∧
      ∃ x ∈ Metric.ball (0 : E) R, K x = x :=
  leraySchauderDegUncond_schaefer Metric.isOpen_ball Metric.isBounded_ball
    (Metric.mem_ball_self hR) hK_cont hK_comp fun t ht x hx heq ↦ by
      have hnx : ‖x‖ = R := by
        have h1 : ‖x‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            Metric.closure_ball_subset_closedBall (frontier_subset_closure hx)
        have h2 : R ≤ ‖x‖ := by
          have : x ∉ Metric.ball (0 : E) R := by
            have hx2 := hx.2; rwa [Metric.isOpen_ball.interior_eq] at hx2
          simpa [Metric.mem_ball, dist_zero_right] using this
        linarith
      have hlt : ‖t • K x‖ < R := by
        rw [norm_smul, Real.norm_of_nonneg ht.1]
        nlinarith [ht.2, hK_in x hx, norm_nonneg (K x)]
      rw [← heq, hnx] at hlt; linarith

end OptimizationDynamics.Test.Foundations.BrouwerDegree
