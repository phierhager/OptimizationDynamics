/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.CDLLMasterEndToEnd
public import OptimizationDynamics.Game.MeanField.MultidimColeHopf

/-!
# Tests for End-to-End CDLL `O(1/N)` Master-Equation Convergence

Concrete smoke tests:
1. Exact backward parabolic differential Grönwall rate at `T = 1, L = 1, C_res = 2`.
2. Arbitrary `(d, N)` multidimensional viscous common-noise LQ master equation fires
   unconditionally with explicit `Hμμ` trace bound.
3. Exact `N`-player common-noise Nash HJB solution `flockingNPlayerValue` and explicit `O(1/N)`
   convergence to the master equation projection `masterProj U N i t x` at `d = 3, N = 10, T = 1`.
4. Non-LQ pairwise-interaction common-noise master equation end-to-end `O(1/N)` Nash residual
   for any `C^{2,1}` kernel `W` and bounded `C²` terminal `g` at `d = 2, N = 8`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.CDLLMasterEndToEnd

open Set ProbabilityTheory OptimizationDynamics.CDLLMasterEndToEnd
open OptimizationDynamics.CDLLMasterConvergence
open OptimizationDynamics.ConsistentMasterEquation
open OptimizationDynamics.MultidimColeHopf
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

/-- Concrete exact `N`-player common-noise Nash value convergence at `d = 3, N = 10, T = 1`. -/
theorem nplayer_flocking_3d_n10_conv (i : Fin 10) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1)
    (x : Fin 10 → EuclideanSpace ℝ (Fin 3)) :
    let U : ℝ → EuclideanSpace ℝ (Fin 3) →
        WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin 3)) → ℝ :=
      fun s y μ ↦
        (1 / (1 + 1 * (1 - s)) / 2) * ‖y - meanVec μ‖ ^ 2 +
          1 * (3 : ℝ) * Real.log (1 + 1 * (1 - s))
    |flockingNPlayerValue 10 1 1 1 i t x - masterProj U 10 i t x| ≤
      (1 / 200 : ℝ) * ‖x i - meanVec (empW2 10 x)‖ ^ 2 +
      (3 * (2 * Real.log 2 + 1)) / 10 := by
  intro U
  have h := (cdll_nplayer_flocking_nash_convergence (d := 3) (N := 10)
    (T := 1) (ν := 1) (ν₀ := 1) (c := 1) zero_le_one zero_le_one zero_le_one zero_le_one).2.2
    i t ht x
  refine h.trans_eq ?_
  norm_num

/-- Non-LQ pairwise-interaction end-to-end test: uniform `Hμμ` trace bound at `d = 2, N = 8`. -/
theorem nonlq_2d_n8_trace_bound (g : BoundedC2Test (EuclideanSpace ℝ (Fin 2)))
    {W : EuclideanSpace ℝ (Fin 2) → ℝ}
    {gradW : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {hessW : EuclideanSpace ℝ (Fin 2) →
      (EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))}
    {L₁ L₂ : NNReal}
    (hW : ∀ u, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW_lip : LipschitzWith L₁ gradW)
    (hgradW : ∀ u, HasFDerivAt gradW (hessW u) u)
    (hhessW_lip : LipschitzWith L₂ hessW) :
    ∀ (_t : ℝ) (_x : EuclideanSpace ℝ (Fin 2))
      (_μ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin 2)))
      (y z : EuclideanSpace ℝ (Fin 2)),
      |euclTrace (-(hessW (y - z) + hessW (z - y)))| ≤ 4 * (L₁ : ℝ) := by
  obtain ⟨_, _, _, _, htr, _⟩ :=
    cdll_nonlinear_potential_end_to_end (d := 2) (N := 8) (T := 1) (ν := 1) (ν₀ := 1)
      zero_le_one one_pos zero_le_one g hW hgradW_lip hgradW hhessW_lip
  intro t x μ y z
  have h := htr t x μ y z
  have hcoeff : 2 * ((2 : ℕ) : ℝ) * (L₁ : ℝ) = 4 * (L₁ : ℝ) := by norm_num
  rwa [hcoeff] at h

/-- Non-LQ, non-quadratic-`H`, zero-manufactured-`F` (`F ≡ 0`) 2D common-noise master equation
with a smooth bounded relativistic Hamiltonian `H₀(p) = √(1 + ‖p‖²) - 1`! -/
theorem nonlq_general_ham_fzero_2d (a₀ : EuclideanSpace ℝ (Fin 2))
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin 2))) :
    let E := EuclideanSpace ℝ (Fin 2)
    let H₀ : E → ℝ := fun p ↦ Real.sqrt (1 + ‖p‖ ^ 2) - 1
    let gH₀ : E → E := fun p ↦ (Real.sqrt (1 + ‖p‖ ^ 2))⁻¹ • p
    ∃ U gU DyG DxG Hμμ,
      IsConsistentMasterEquationSolution 1 1 1 (Ioo 0 1)
        (fun _ _ p ↦ H₀ p) (fun _ _ p ↦ gH₀ p) (fun _ _ _ ↦ 0)
        (fun μ x ↦ inner ℝ a₀ x + φ (meanVec μ)) U gU DyG DxG Hμμ ∧
      (∀ t x μ y, ‖gU t x μ y‖ ≤ φ.bound₁) ∧
      (∀ t x μ y z, ‖Hμμ t x μ y z‖ ≤ φ.bound₂) := by
  intro E H₀ gH₀
  obtain ⟨U, gU, DyG, DxG, Hμμ, hM, _, _, hg, hH, _, _⟩ :=
    consistent_general_ham_fzero_master_solution (d := 2) (T := 1) (ν := 1) (ν₀ := 1)
      zero_le_one zero_le_one one_pos H₀ gH₀ a₀ φ
  exact ⟨U, gU, DyG, DxG, Hμμ, hM, hg, hH⟩

/-- Global parabolic maximum principle on `[0, 1] × (ℝ^2)^3` applied to a constant `E ≡ 0`. -/
theorem parabolic_max_principle_zero (x : Fin 3 → EuclideanSpace ℝ (Fin 2)) :
    (0 : ℝ) ≤ (1 : ℝ) * ((Real.exp (1 * (1 - 0)) - 1) / 1) :=
  cdll_general_nplayer_parabolic_max_principle (d := 2) (N := 3)
    (T := 1) (ν := 1) (ν₀ := 1) (Λ := 1) (C_sq := 1) (L_p := 1) (M_E := 0)
    (E := fun _ _ ↦ 0) (α := fun _ _ _ ↦ 0)
    one_pos zero_le_one zero_le_one one_pos zero_le_one zero_le_one
    continuousOn_const
    (fun _ _ _ _ ↦ contDiff_const)
    (fun _ _ _ _ ↦ contDiffAt_const)
    (fun _ ↦ le_rfl)
    (fun _ _ _ ↦ le_rfl)
    (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ ↦ ⟨0, hasDerivAt_const _ _, by simp [commonNoiseLap]⟩)
    0 ⟨le_rfl, zero_le_one⟩ x

end OptimizationDynamics.Test.CDLLMasterEndToEnd

