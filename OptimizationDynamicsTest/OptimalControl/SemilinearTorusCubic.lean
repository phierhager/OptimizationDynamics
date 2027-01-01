/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.SemilinearTorusCubic
import OptimizationDynamics.Meta.Provenance

/-! # Tests for concrete cubic semilinear elliptic control on `𝕋^d` (`d ≤ 3`) -/

@[expose] public section

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusCubic

example (y : TorusHs 2 2) :
    HasFDerivAt (torusCube 2 (by norm_num)) (torusCubeFDeriv 2 (by norm_num) y) y :=
  hasFDerivAt_torusCube 2 (by norm_num) y

example (y : TorusHs 3 2) :
    HasFDerivAt (torusCube 3 (by norm_num)) (torusCubeFDeriv 3 (by norm_num) y) y :=
  hasFDerivAt_torusCube 3 (by norm_num) y

example (f g : TorusL1 3) :
    ‖torusConvL1 3 f g‖ ≤ ‖f‖ * ‖g‖ :=
  torusConvL1_norm_le f g

/-- Concrete 3D end-to-end test of `torus_cubic_control_to_state_exists_unique` on `𝕋³`
with `c₀ = 1` and explicit radius `R = (6 * (C³ + 1))⁻¹`. -/
theorem torus3d_cubic_control_to_state_test :
    let C := ‖torusH2ToL1 3 (by norm_num)‖
    let R := (6 * (C ^ 3 + 1))⁻¹
    let U := Metric.closedBall (0 : TorusHs 3 0) (min (1 : ℝ) 1 * R / 2)
    ∃ S : TorusHs 3 0 → TorusHs 3 2,
      (∀ u ∈ U, ‖S u‖ ≤ R ∧
        torusEllipticOp 3 (fun _ ↦ 1) 1 0 (S u) + torusCube 3 (by norm_num) (S u) = u) ∧
      (∀ u ∈ U, ∀ y : TorusHs 3 2, ‖y‖ ≤ R →
        torusEllipticOp 3 (fun _ ↦ 1) 1 0 y + torusCube 3 (by norm_num) y = u → y = S u) ∧
      (∀ u₁ ∈ U, ∀ u₂ ∈ U, ‖S u₁ - S u₂‖ ≤ (2 / min (1 : ℝ) 1) * ‖u₁ - u₂‖) := by
  intro C R U
  have hC : 0 ≤ C ^ 3 := pow_nonneg (norm_nonneg _) 3
  have hden : 0 < 6 * (C ^ 3 + 1) := by linarith
  have hR_pos : 0 < R := inv_pos.mpr hden
  have hR_le1 : R ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hsmall : 3 * C ^ 3 * R ^ 2 ≤ min (1 : ℝ) 1 / 2 := by
    rw [min_self]
    have hR2 : R ^ 2 ≤ R := by nlinarith
    calc 3 * C ^ 3 * R ^ 2 ≤ 3 * C ^ 3 * R :=
          mul_le_mul_of_nonneg_left hR2 (by linarith)
      _ = 3 * C ^ 3 / (6 * (C ^ 3 + 1)) := by dsimp [R]; ring
      _ ≤ 1 / 2 := (div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)).mpr (by linarith)
  exact torus_cubic_control_to_state_exists_unique 3 (by norm_num) zero_lt_one hR_pos hsmall
