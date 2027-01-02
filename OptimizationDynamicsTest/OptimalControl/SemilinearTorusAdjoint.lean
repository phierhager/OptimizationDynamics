/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.SemilinearTorusAdjoint
import OptimizationDynamics.Meta.Provenance

/-! # Tests for 2nd derivative, Neumann invertibility, and adjoint on `𝕋^d` (`d ≤ 3`) -/

@[expose] public section

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusCubic
open OptimizationDynamics.OptimalControl.SemilinearTorusAdjoint

example (y : TorusHs 2 2) :
    HasFDerivAt (torusCubeFDeriv 2 (by norm_num)) (torusCubeFDeriv2 2 (by norm_num) y) y :=
  hasFDerivAt_torusCubeFDeriv 2 (by norm_num) y

example (y : TorusHs 3 2) :
    HasFDerivAt (torusCubeFDeriv 3 (by norm_num)) (torusCubeFDeriv2 3 (by norm_num) y) y :=
  hasFDerivAt_torusCubeFDeriv 3 (by norm_num) y

example :
    ∃ L_isom : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0,
      (L_isom : TorusHs 2 2 →L[ℝ] TorusHs 2 0) =
        torusEllipticOp 2 (fun _ ↦ 1) 1 0 + torusCubeFDeriv 2 (by norm_num) 0 :=
  torus_cubic_linearized_isom_2d zero_lt_one 0 (by simp)

example :
    ∃ L_isom : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
      (L_isom : TorusHs 3 2 →L[ℝ] TorusHs 3 0) =
        torusEllipticOp 3 (fun _ ↦ 1) 1 0 + torusCubeFDeriv 3 (by norm_num) 0 :=
  torus_cubic_linearized_isom_3d zero_lt_one 0 (by simp)

/-- Concrete 3D end-to-end test of `torus_cubic_reduced_gradient_uncond_3d` on `𝕋³`
with `c₀ = 1`, `α = 1`, `y_d = 0`, and explicit radius `R = (6 * (C³ + 1))⁻¹`. -/
theorem torus3d_cubic_reduced_gradient_test :
    let C := ‖torusH2ToL1 3 (by norm_num)‖
    let R := (6 * (C ^ 3 + 1))⁻¹
    let m := min (1 : ℝ) 1
    let ι : TorusHs 3 2 →L[ℝ] TorusHs 3 0 := torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2)
    ∃ S : TorusHs 3 0 → TorusHs 3 2,
      (∀ u ∈ Metric.closedBall (0 : TorusHs 3 0) (m * R / 2), ‖S u‖ ≤ R ∧
        torusEllipticOp 3 (fun _ ↦ 1) 1 0 (S u) + torusCube 3 (by norm_num) (S u) = u) ∧
      (∀ u ∈ Metric.closedBall (0 : TorusHs 3 0) (m * R / 2), ∀ y : TorusHs 3 2, ‖y‖ ≤ R →
        torusEllipticOp 3 (fun _ ↦ 1) 1 0 y + torusCube 3 (by norm_num) y = u → y = S u) ∧
      (∀ u₀ ∈ Metric.ball (0 : TorusHs 3 0) (m * R / 2),
        ∃ L_isom : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
          (L_isom : TorusHs 3 2 →L[ℝ] TorusHs 3 0) =
            torusEllipticOp 3 (fun _ ↦ 1) 1 0 + torusCubeFDeriv 3 (by norm_num) (S u₀) ∧
          ∃! p : TorusHs 3 0,
            (∀ h : TorusHs 3 2, inner ℝ p (L_isom h) = inner ℝ (ι (S u₀) - 0) (ι h)) ∧
            HasFDerivAt (fun u ↦ (1 / 2 : ℝ) * ‖ι (S u) - 0‖ ^ 2 + (1 / 2 : ℝ) * ‖u‖ ^ 2)
              (innerSL ℝ (p + (1 : ℝ) • u₀)) u₀) := by
  intro C R m ι
  have hC : 0 ≤ C ^ 3 := pow_nonneg (norm_nonneg _) 3
  have hden : 0 < 6 * (C ^ 3 + 1) := by linarith
  have hR_pos : 0 < R := inv_pos.mpr hden
  have hR_le1 : R ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsmall : 3 * C ^ 3 * R ^ 2 ≤ m / 2 := by
    dsimp [m]; rw [min_self]
    have hR2 : R ^ 2 ≤ R := by nlinarith
    calc 3 * C ^ 3 * R ^ 2 ≤ 3 * C ^ 3 * R :=
          mul_le_mul_of_nonneg_left hR2 (by linarith)
      _ = 3 * C ^ 3 / (6 * (C ^ 3 + 1)) := by dsimp [R]; ring
      _ ≤ 1 / 2 := (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  exact torus_cubic_reduced_gradient_uncond_3d (α := 1) zero_lt_one hR_pos hsmall 0
