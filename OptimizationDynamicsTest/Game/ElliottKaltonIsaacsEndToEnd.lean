/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsEndToEnd

/-!
# Tests for End-to-End Evans–Souganidis Theorem 4.1

Concrete smoke tests:
1. Asymmetric simple motion on ANY real Hilbert space `H` with speeds `(v_u = 3, v_w = 1)`
   has exact nonlinear Isaacs Hamiltonian `H⁻(p) = H⁺(p) = 2 * ‖p‖`!
2. Constant-velocity Euler-ray error bound at `L_f = 1, M_f = 2`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Differential.ElliottKaltonIsaacsE2E

open OptimizationDynamics.Game.Differential.ElliottKaltonIsaacsE2E
open OptimizationDynamics.DifferentialGame

/-- Exact nonlinear Isaacs condition `H⁻(p) = H⁺(p) = 2 ‖p‖` on any real inner-product space `H`. -/
theorem simple_motion_3_1_isaacs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (x p : H) :
    forwardLowerIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : H) 3) (Metric.closedBall (0 : H) 1) x p = 2 * ‖p‖ ∧
    forwardUpperIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : H) 3) (Metric.closedBall (0 : H) 1) x p = 2 * ‖p‖ := by
  have h := simple_motion_isaacs_condition (H := H) (v_u := 3) (v_w := 1)
    (by norm_num) (by norm_num) x p
  norm_num at h; exact h

/-- Exact equality `H⁻ = H⁺` on `ℝ^3` with asymmetric speeds `(3, 1)`. -/
theorem simple_motion_r3_value_ham (p : EuclideanSpace ℝ (Fin 3)) :
    forwardLowerIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 p =
    forwardUpperIsaacs (fun _ u w ↦ u - w) (fun _ _ _ ↦ 0)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 3)
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) 0 p := by
  have h := simple_motion_3_1_isaacs (0 : EuclideanSpace ℝ (Fin 3)) p
  rw [h.1, h.2]

/-- End-to-end unconditional value existence `V⁻ = V⁺` for asymmetric simple motion on `ℝ³`
with speeds `(3, 1)` and nonlinear non-smooth terminal cost `g(x) = min 1 ‖x‖`! -/
theorem simple_motion_r3_value_exists
    [MeasurableSpace (EuclideanSpace ℝ (Fin 3))] [BorelSpace (EuclideanSpace ℝ (Fin 3))]
    {T : ℝ} (hT : 0 ≤ T) :
    let H := EuclideanSpace ℝ (Fin 3)
    let g : H → ℝ := fun x ↦ min 1 ‖x‖
    ∃ G : OptimizationDynamics.Game.Differential.ElliottKaltonDPP.ODEGameData H H H,
      G.uSet = Metric.closedBall (0 : H) 3 ∧
      G.wSet = Metric.closedBall (0 : H) 1 ∧
      G.f = (fun _ u w ↦ u - w) ∧
      G.L = (fun _ _ _ ↦ 0) ∧
      G.g = g ∧
      (∀ t ∈ Set.Icc 0 T, ∀ x : H, G.ekLowerVal t x = G.ekUpperVal t x) ∧
      OptimizationDynamics.PDE.Viscosity.Multidim.IsLocalSolutionOn
        (fun _ _ p ↦ (2 : ℝ) * ‖p‖) (Set.Icc 0 T ×ˢ Set.univ) (Set.Ioc 0 T) Set.univ
        G.ekLowerVal ∧
      ContinuousOn (Function.uncurry G.ekLowerVal) (Set.Icc 0 T ×ˢ Set.univ) ∧
      (∀ x : H, G.ekLowerVal 0 x = g x) := by
  intro H g
  have hmin_lip : ∀ a b : H, min 1 ‖a‖ - min 1 ‖b‖ ≤ ‖a - b‖ := fun a b ↦ by
    have hnn := norm_nonneg (a - b)
    have htri := (le_abs_self _).trans (abs_norm_sub_norm_le a b)
    by_cases ha : ‖a‖ ≤ 1
    · by_cases hb : ‖b‖ ≤ 1
      · rw [min_eq_right ha, min_eq_right hb]; exact htri
      · rw [min_eq_right ha, min_eq_left (le_of_not_ge hb)]; linarith
    · by_cases hb : ‖b‖ ≤ 1
      · rw [min_eq_left (le_of_not_ge ha), min_eq_right hb]; linarith
      · rw [min_eq_left (le_of_not_ge ha), min_eq_left (le_of_not_ge hb)]; linarith
  have h := simple_motion_value_eq (H := H) (v_u := 3) (v_w := 1) (M_g := 1) (L_g := 1) (T := T)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hT g
    (fun x ↦ abs_le.mpr ⟨by linarith [le_min (by norm_num : (0 : ℝ) ≤ 1) (norm_nonneg x)],
      min_le_left _ _⟩)
    (fun x y ↦ by
      rw [one_mul]
      exact abs_le.mpr ⟨by have := hmin_lip y x; rw [norm_sub_rev] at this; linarith,
        hmin_lip x y⟩)
  norm_num at h
  obtain ⟨G, h1, h2, h3, h4, h5, hval, hsol, hcont, hinit⟩ := h
  exact ⟨G, h1, h2, h3, h4, h5, fun t ht x ↦ hval t ht.1 ht.2 x, hsol, hcont, hinit⟩

end OptimizationDynamics.Test.Game.Differential.ElliottKaltonIsaacsE2E
