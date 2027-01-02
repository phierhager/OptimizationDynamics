/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.PorousMediumBarenblatt
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Tests for General Barenblatt–Pattle Solutions (`d = 1, 2, 3`, `m = 2`)

Concrete instantiation of the maximal-generality inner-product-space theory for the classical
quadratic porous medium equation **`u_t = Δ(u²)`**:
* `d = 1`: `α = β = 1/3`, `k = 1/12`
* `d = 2`: `α = 1/2`, `β = 1/4`, `k = 1/16`
* `d = 3`: `α = 3/5`, `β = 1/5`, `k = 1/20`
* Direct classical PDE `u_t = Δ(u²)` on `EuclideanSpace ℝ (Fin 3)` inside `Metric.ball 0 (√20)`
* Strict positivity and conservation of 3D Lebesgue mass for all `t > 0`
* Exact Darcy free-boundary speed `R'(1) = -∂_r v(1, R(1) • e) = (1/5) √20` for any unit `e`
-/

@[expose] public section

open MeasureTheory
open scoped RealInnerProductSpace

namespace OptimizationDynamics.Test.PDE.Parabolic.PorousMediumBarenblatt

open OptimizationDynamics.PDE.Parabolic.PorousMediumBarenblatt

/-- Exact Barenblatt–Pattle parameters for `u_t = Δ(u²)` in dimensions `d = 1, 2, 3`. -/
theorem pme_quadratic_exponents_123 :
    (bpAlpha 1 2 = 1 / 3 ∧ bpBeta 1 2 = 1 / 3 ∧ bpK 1 2 = 1 / 12) ∧
    (bpAlpha 2 2 = 1 / 2 ∧ bpBeta 2 2 = 1 / 4 ∧ bpK 2 2 = 1 / 16) ∧
    (bpAlpha 3 2 = 3 / 5 ∧ bpBeta 3 2 = 1 / 5 ∧ bpK 3 2 = 1 / 20) := by
  unfold bpAlpha bpBeta bpK; norm_num

/-- Exact 3D finite speed of propagation on `EuclideanSpace ℝ (Fin 3)`:
`u(1, x) > 0 ↔ ‖x‖ < √20`. -/
theorem pme_3d_support_radius (x : EuclideanSpace ℝ (Fin 3)) :
    0 < barenblatt 2 1 1 x ↔ ‖x‖ < Real.sqrt 20 := by
  have h := barenblatt_pos_iff (E := EuclideanSpace ℝ (Fin 3)) (m := 2) (C := 1) (t := 1) (x := x)
    (by norm_num) one_pos one_pos
  have hR : bpRadius (EuclideanSpace ℝ (Fin 3)) 2 1 1 = Real.sqrt 20 := by
    unfold bpRadius bpK bpBeta
    rw [finrank_euclideanSpace_fin]; norm_num
  rw [Metric.mem_ball, dist_zero_right, hR] at h
  exact h

/-- Direct classical PDE verification `u_t = Δ(u²)` on `EuclideanSpace ℝ (Fin 3)` for every
point in the open support `‖x‖ < √20`. -/
theorem pme_3d_solves_pde (x : EuclideanSpace ℝ (Fin 3)) (hx : ‖x‖ < Real.sqrt 20) :
    let b := EuclideanSpace.basisFun (Fin 3) ℝ
    HasDerivAt (fun s ↦ barenblatt 2 1 s x)
      (∑ i : Fin 3,
        fderiv ℝ (fun y ↦ fderiv ℝ (fun z ↦ barenblatt 2 1 1 z ^ (2 : ℝ)) y (b i)) x (b i))
      1 := by
  have hmem : x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3))
      (bpRadius (EuclideanSpace ℝ (Fin 3)) 2 1 1) := by
    rw [Metric.mem_ball, dist_zero_right]
    have hR : bpRadius (EuclideanSpace ℝ (Fin 3)) 2 1 1 = Real.sqrt 20 := by
      unfold bpRadius bpK bpBeta
      rw [finrank_euclideanSpace_fin]; norm_num
    rwa [hR]
  exact barenblatt_solves_pme (EuclideanSpace.basisFun (Fin 3) ℝ) (by norm_num) one_pos one_pos hmem

/-- Strict positivity and exact conservation of 3D Lebesgue mass for all `t > 0`. -/
theorem pme_3d_mass_pos_and_conserved {t : ℝ} (ht : 0 < t) :
    0 < (∫ x : EuclideanSpace ℝ (Fin 3), barenblatt 2 1 t x) ∧
    (∫ x : EuclideanSpace ℝ (Fin 3), barenblatt 2 1 t x) =
      ∫ y : EuclideanSpace ℝ (Fin 3), barenblatt 2 1 1 y :=
  ⟨barenblatt_mass_pos volume (by norm_num) one_pos ht,
   barenblatt_mass_conservation volume (by norm_num) ht⟩

/-- Exact 3D Darcy free-boundary speed `R'(1) = -∂_r v(1, R(1) • e) = √20 / 5` along any unit
direction `e ∈ EuclideanSpace ℝ (Fin 3)`. -/
theorem pme_3d_darcy_boundary (e : EuclideanSpace ℝ (Fin 3)) (he : ‖e‖ = 1) :
    HasDerivAt (bpRadius (EuclideanSpace ℝ (Fin 3)) 2 1) (Real.sqrt 20 / 5) 1 ∧
    HasDerivAt (fun r : ℝ ↦ bpPressure 2 1 1 (r • e)) (-(Real.sqrt 20 / 5)) (Real.sqrt 20) := by
  have ⟨h1, h2⟩ := bp_darcy_free_boundary_speed (E := EuclideanSpace ℝ (Fin 3)) (m := 2) (C := 1)
    one_pos
  have hβ : bpBeta (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) 2 = 1 / 5 := by
    unfold bpBeta; rw [finrank_euclideanSpace_fin]; norm_num
  have hR : bpRadius (EuclideanSpace ℝ (Fin 3)) 2 1 1 = Real.sqrt 20 := by
    unfold bpRadius bpK bpBeta; rw [finrank_euclideanSpace_fin]; norm_num
  have hval : bpBeta (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))) 2 *
      bpRadius (EuclideanSpace ℝ (Fin 3)) 2 1 1 / 1 = Real.sqrt 20 / 5 := by
    rw [hβ, hR]; ring
  rw [hval] at h1 h2
  rw [hR] at h2
  exact ⟨h1, h2 e he⟩

end OptimizationDynamics.Test.PDE.Parabolic.PorousMediumBarenblatt
