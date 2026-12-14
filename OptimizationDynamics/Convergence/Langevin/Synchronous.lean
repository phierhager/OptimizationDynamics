/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Langevin
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence
public import OptimizationDynamics.Operator.Basic

/-!
# Synchronous stability of the unadjusted Langevin algorithm

The two trajectories use the same noise increments. The distance bound holds
pointwise, so no independence or distributional assumption on those increments
is needed for this estimate.
-/

public section

open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Synchronously coupled Langevin iterates satisfy a geometric squared-distance bound under
    strong monotonicity and a Lipschitz bound on the drift. This differs from [dalalyan2017] by
    isolating the pathwise Euler contraction and using a general strongly monotone field. -/
@[main_result, cite dalalyan2017 "Synchronous coupling and contraction" (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := langevin) (mode := lastIterate)
    (rate := "Squared distance factor (1 − 2 h μ + h² L²)ⁿ")]
theorem ula_synchronous_coupling_contraction {F : H → H} {h μ : ℝ} {L : NNReal} (hh : 0 ≤ h)
    (hF : IsStronglyMonotoneOn μ (fun x ↦ innerSL ℝ (F x)) Set.univ)
    (hL : LipschitzWith L F) (hq : 0 ≤ 1 - 2 * h * μ + h ^ 2 * (L : ℝ) ^ 2)
    (ξ : ℕ → H) (x y : H) (n : ℕ) :
    ‖langevinIterate h F ξ x n - langevinIterate h F ξ y n‖ ^ 2 ≤
      (1 - 2 * h * μ + h ^ 2 * (L : ℝ) ^ 2) ^ n * ‖x - y‖ ^ 2 := by
  apply le_pow_mul_of_le_mul
    (u := fun k ↦ ‖langevinIterate h F ξ x k - langevinIterate h F ξ y k‖ ^ 2) hq
  intro k
  let u := langevinIterate h F ξ x k
  let v := langevinIterate h F ξ y k
  change ‖langevinStep h F u (ξ k) - langevinStep h F v (ξ k)‖ ^ 2 ≤ _
  rw [langevinStep_sub_same_noise]
  have heq : gradientStep h F u - gradientStep h F v = (u - v) - h • (F u - F v) := by
    simp only [gradientStep, smul_sub]
    abel
  rw [heq, norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hh, real_inner_smul_right,
    real_inner_comm (F u - F v) (u - v), mul_pow]
  change _ ≤ (1 - 2 * h * μ + h ^ 2 * (L : ℝ) ^ 2) * ‖u - v‖ ^ 2
  have hm := isStronglyMonotoneOn_innerSL_iff.mp hF (Set.mem_univ u) (Set.mem_univ v)
  have hl := hL.dist_le_mul u v
  rw [dist_eq_norm, dist_eq_norm] at hl
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
  rw [mul_pow] at hsq
  nlinarith only [mul_le_mul_of_nonneg_left hm hh, mul_le_mul_of_nonneg_left hsq (sq_nonneg h)]

@[deprecated (since := "2026-12-13")]
alias langevinIterate_sub_sq_le := ula_synchronous_coupling_contraction

alias unadjustedLangevin_synchronousCoupling_contraction := ula_synchronous_coupling_contraction

@[deprecated (since := "2026-12-13")]
alias ula_synchronousCoupling_contraction :=
  OptimizationDynamics.ula_synchronous_coupling_contraction

end OptimizationDynamics
