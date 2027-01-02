/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.SemilinearTorusSSC
import OptimizationDynamics.Meta.Provenance

/-! # Tests for multidimensional `𝕋^d` semilinear elliptic control and critical-cone SSC -/

@[expose] public section

open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusSSC

example (u : TorusHs 2 2) :
    Summable (fun k : Fin 2 → ℤ ↦ ‖torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 2) u k‖) :=
  (torusH2_l1_embedding_2d u).1

example (u : TorusHs 3 2) :
    Summable (fun k : Fin 3 → ℤ ↦ ‖torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2) u k‖) :=
  (torusH2_l1_embedding_3d u).1

example :
    ∃ e : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0,
      (e : TorusHs 3 2 →L[ℝ] TorusHs 3 0) = torusEllipticOp 3 (fun _ ↦ 1) 2 0 ∧
      ‖(e.symm : TorusHs 3 0 →L[ℝ] TorusHs 3 2)‖ ≤ (min (2 : ℝ) 1)⁻¹ :=
  torus_h2_elliptic_isom 3 (by norm_num)

/-- Global existence, uniqueness, and Lipschitz stability for `(-Δ + 2) y + (1/2) y = u` on `𝕋³`. -/
theorem torus3d_semilinear_pde_test :
    let L := torusEllipticOp 3 (fun _ ↦ 1) 2 0
    let ι := torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2)
    let N : TorusHs 3 0 → TorusHs 3 0 := fun v ↦ (1 / 2 : ℝ) • v
    ∃ S : TorusHs 3 0 → TorusHs 3 2,
      (∀ u : TorusHs 3 0, L (S u) + N (ι (S u)) = u) ∧
      (∀ (u : TorusHs 3 0) (y : TorusHs 3 2), L y + N (ι y) = u → y = S u) ∧
      (∀ u₁ u₂ : TorusHs 3 0, ‖S u₁ - S u₂‖ ≤ (min (2 : ℝ) 1 - 1 / 2)⁻¹ * ‖u₁ - u₂‖) :=
  torus_semilinear_pde_exists_unique 3 (c₀ := 2) (L_N := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (fun v ↦ (1 / 2 : ℝ) • v)
    (fun v w ↦ by rw [← smul_sub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)])

/-- Small-data existence and uniqueness for the cubic elliptic PDE `(-Δ + 2) y + y³ = u` on `𝕋³`. -/
theorem torus3d_cubic_pde_test :
    let L := torusEllipticOp 3 (fun _ ↦ 1) 2 0
    let C₃ := Real.sqrt (∑' k : Fin 3 → ℤ, torusWeight 3 (-2) k ^ 2)
    let R : ℝ := Real.sqrt ((1 : ℝ) / (6 * (C₃ ^ 3 + 1)))
    ∀ u : TorusHs 3 0, ‖u‖ ≤ (1 : ℝ) * R / 2 →
      ∃! y : TorusHs 3 2, ‖y‖ ≤ R ∧ L y + torusCubicOp 3 (by norm_num) y = u := by
  intro L C₃ R u hu
  have hC3_nn : 0 ≤ C₃ := Real.sqrt_nonneg _
  have hden_pos : 0 < 6 * (C₃ ^ 3 + 1) := by positivity
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hsmall : 3 * C₃ ^ 3 * R ^ 2 ≤ min (2 : ℝ) 1 / 2 := by
    rw [show min (2 : ℝ) 1 = 1 by norm_num, Real.sq_sqrt (by positivity)]
    have h1 : 3 * C₃ ^ 3 * (1 / (6 * (C₃ ^ 3 + 1))) = C₃ ^ 3 / (2 * (C₃ ^ 3 + 1)) := by
      field_simp [hden_pos.ne']; ring
    rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [pow_nonneg hC3_nn 3]
  exact torus_cubic_pde_exists_unique 3 (by norm_num) (c₀ := 2) (by norm_num) R hR_pos hsmall u
    (by simpa [show min (2 : ℝ) 1 = 1 by norm_num] using hu)
