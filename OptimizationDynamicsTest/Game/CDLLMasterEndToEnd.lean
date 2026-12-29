/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.CDLLMasterEndToEnd

/-!
# Tests for End-to-End CDLL `O(1/N)` Master-Equation Convergence

Concrete smoke tests:
1. Exact backward parabolic differential Grönwall rate at `T = 1, L = 1, C_res = 2`.
2. Arbitrary `(d, N)` multidimensional viscous common-noise LQ master equation fires
   unconditionally with explicit `Hμμ` trace bound.
-/

@[expose] public section

namespace OptimizationDynamics.Test.CDLLMasterEndToEnd

open Set ProbabilityTheory OptimizationDynamics.CDLLMasterEndToEnd
open OptimizationDynamics.ConsistentMasterEquation
open OptimizationDynamics.HilbertLions OptimizationDynamics.SecondOrderHilbertLions

/-- Concrete backward Grönwall bound at `T = 1, L = 1, C_res = 2`: `e 0 ≤ (2 / N) * (e - 1)`. -/
theorem backward_gronwall_unit {N : ℕ} [NeZero N] {e : ℝ → ℝ}
    (he_d : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt e (deriv e t) t)
    (he_term : e 1 = 0)
    (hdiff : ∀ t ∈ Icc (0 : ℝ) 1, -deriv e t ≤ 1 * e t + 2 / (N : ℝ)) :
    e 0 ≤ (2 / (N : ℝ)) * (Real.exp 1 - 1) := by
  have h := cdll_backward_diff_gronwall (N := N) (T := 1) (L := 1) (C_res := 2)
    one_pos he_d he_term hdiff 0 ⟨le_rfl, zero_le_one⟩
  simpa using h

/-- End-to-end instantiation of the 3D viscous common-noise LQ master equation (`N = 10`). -/
theorem lq_3d_n10_consistent :
    let E := EuclideanSpace ℝ (Fin 3)
    let Ham : ℝ → E → E → ℝ := fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let gradHam : ℝ → E → E → E := fun _ _ p ↦ p
    let F : ℝ → WassersteinTwoProbability (0 : E) → E → ℝ := fun _ _ _ ↦ 0
    let G : WassersteinTwoProbability (0 : E) → E → ℝ :=
      fun μ x ↦ (1 / 2 : ℝ) * ‖x - (1 / 2 : ℝ) • meanVec μ‖ ^ 2
    ∃ U gU DyG DxG Hμμ,
      IsConsistentMasterEquationSolution 1 1 1 (Ioc 0 1) Ham gradHam F G U gU DyG DxG Hμμ := by
  obtain ⟨U, gU, DyG, DxG, Hμμ, hM, _⟩ :=
    cdll_lq_common_noise_end_to_end (d := 3) (N := 10) (T := 1) (ν := 1) (ν₀ := 1)
      (c := 1) (α := 1 / 2) zero_le_one zero_le_one zero_le_one zero_le_one (by norm_num)
  exact ⟨U, gU, DyG, DxG, Hμμ, hM⟩

end OptimizationDynamics.Test.CDLLMasterEndToEnd
