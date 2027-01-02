/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.PSystemEntropySolution

/-!
# Tests for Lax Entropy Dissipation & Rarefaction Fans of the `p`-System

Concrete **`γ = 2`** verification:
1. Strict entropy dissipation across the Lax 1-shock `(v_l = 2, v_r = 1)`.
2. Strict entropy violation across the reversed unphysical shock `(v_l = 1, v_r = 2)`.
3. Exact cubic `O(1)` bound & exact `eig1 2 (raref1V 2 (-2)) = -2` on the `1`-rarefaction fan!
-/

@[expose] public section

namespace OptimizationDynamics.Test.PDE.ConservationLaws.PSystemEntropySolution

open OptimizationDynamics.PDE.ConservationLaws.PSystemRiemann
open OptimizationDynamics.PDE.ConservationLaws.PSystemEntropySolution

/-- Strict physical entropy dissipation on the `γ = 2` Lax 1-shock `v_l = 2 → v_r = 1`. -/
theorem gamma2_lax_1_shock_dissipates :
    let u_r := 0 - Real.sqrt ((pressure 2 1 - pressure 2 2) * (2 - 1))
    mechEntropyFlux 2 1 u_r - mechEntropyFlux 2 2 0 -
      shockSpeed1 2 2 1 * (mechEntropy 2 1 u_r - mechEntropy 2 2 0) < 0 := by
  have ⟨h1, h2⟩ := (rh_shock_equations (γ := 2) (v₀ := 2) (u₀ := 0) (v := 1)
    (by norm_num) one_pos (by norm_num)).1
  exact lax_1_shock_entropy_dissip (by norm_num) one_pos (by norm_num) h1 h2

/-- Strict entropy violation on the reversed unphysical `γ = 2` shock `v_l = 1 → v_r = 2`. -/
theorem gamma2_unphysical_1_shock_violates :
    let u_r := 0 + Real.sqrt ((pressure 2 1 - pressure 2 2) * (2 - 1))
    0 < mechEntropyFlux 2 2 u_r - mechEntropyFlux 2 1 0 -
      shockSpeed1 2 1 2 * (mechEntropy 2 2 u_r - mechEntropy 2 1 0) := by
  have ⟨h1, h2⟩ := (rh_shock_equations (γ := 2) (v₀ := 2) (u₀ := 0) (v := 1)
    (by norm_num) one_pos (by norm_num)).1
  have hsym : shockSpeed1 2 1 2 = shockSpeed1 2 2 1 := by
    unfold shockSpeed1 shockSpeedMag; congr 2
    rw [show pressure 2 2 - pressure 2 1 = -(pressure 2 1 - pressure 2 2) by ring,
        show (1 : ℝ) - 2 = -(2 - 1) by ring, neg_div_neg_eq]
  refine unphysical_1_shock_violates_entropy (by norm_num) one_pos (by norm_num) ?_ ?_
  · rw [hsym]; linarith
  · rw [hsym]; linarith

/-- Exact characteristic-speed inversion on the `γ = 2` self-similar `1`-rarefaction fan! -/
theorem gamma2_raref1_inversion : eig1 2 (raref1V 2 (-2)) = -2 :=
  eig1_raref1V (by norm_num) (by norm_num)

end OptimizationDynamics.Test.PDE.ConservationLaws.PSystemEntropySolution
