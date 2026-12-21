/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.MeanField.CoupledHJBFokkerPlanck
import OptimizationDynamics.Game.MeanField.MultidimColeHopf
import OptimizationDynamics.Convergence.MeanField.GeneralMFRL
import OptimizationDynamics.Convergence.MeanField.ContinuousSoftMFRL
import OptimizationDynamics.Game.MeanField.GeneralMasterEquation
import OptimizationDynamics.Game.MeanField.GeneralCommonNoiseMFG

/-!
# Verification tests for `20.11`, `20.15`, `20.22`, and `20.23`

Concrete instantiations and axiom audits for all 17 `@[main_result]` theorems covering:
- multidimensional viscous coupled HJB–Fokker–Planck systems and Cole–Hopf (`20.11`),
- unconditional non-contractive finite, compact Polish, and Hilbert-space MFRL (`20.15`),
- multidimensional viscous and common-noise second-order master equations (`20.22`),
- multidimensional and Hilbert-space common-noise mean-field games (`20.23`).
-/

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal
open OptimizationDynamics.HilbertLions

namespace OptimizationDynamicsTest.MFGHJBMasterChecked

-- 1. Concrete `20.11`: 2D viscous LQ coupled HJB–Fokker–Planck (`ν = 1`, `c = 2`, `T = 1`)
example :
    ∃ (u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ)
      (m : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin 2))),
      OptimizationDynamics.CoupledHJBFokkerPlanck.IsCoupledHJBFokkerPlanck 1 1
        (fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (fun _ _ p ↦ p)
        (fun _ _ _ ↦ 0)
        (fun μ x ↦ (2 / 2 : ℝ) *
          ‖x - ∫ y : EuclideanSpace ℝ (Fin 2), y ∂(μ : Measure _)‖ ^ 2)
        (WassersteinTwoProbability.dirac (0 : EuclideanSpace ℝ (Fin 2)) 0).toProbabilityMeasure
        u m := by
  have h := OptimizationDynamics.CoupledHJBFokkerPlanck.multidim_viscous_lq_mfg_exists
    (d := 2) (c := 2) (T := 1) (ν := 1) (by norm_num) (by norm_num) (by norm_num)
    (WassersteinTwoProbability.dirac (0 : EuclideanSpace ℝ (Fin 2)) 0)
  exact ⟨_, _, h.1⟩

-- 2. Concrete `20.22` instantiation: 2D viscous + common-noise LQ master equation
-- Pure flocking (`α = 1`, `ν₀ = 3`): common-noise Hessian trace vanishes (`A - 2K + M = A`).
example :
    let E := EuclideanSpace ℝ (Fin 2)
    ∃ (U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ)
      (gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E)
      (divG : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ)
      (mixTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ)
      (hessTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → ℝ),
      OptimizationDynamics.GeneralMasterEquation.IsMasterEquationSolution 1 1 3 (Ioc 0 1)
        (fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (fun _ _ p ↦ p)
        (fun _ _ _ ↦ 0)
        (fun μ x ↦ (2 / 2 : ℝ) * ‖x - (1 : ℝ) • meanVec μ‖ ^ 2)
        U gU divG mixTr hessTr := by
  obtain ⟨U, gU, divG, mixTr, hessTr, hsol, _, _⟩ :=
    OptimizationDynamics.GeneralMasterEquation.multidim_viscous_common_noise_master_exists
      (d := 2) (T := 1) (ν := 1) (ν₀ := 3) (c := 2) (α := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨U, gU, divG, mixTr, hessTr, hsol⟩

-- Partial flocking (`α = 1/2`, `ν₀ = 2`): non-degenerate common-noise master equation in 3D.
example :
    let E := EuclideanSpace ℝ (Fin 3)
    ∃ (U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ)
      (gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E)
      (divG : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ)
      (mixTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ)
      (hessTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → ℝ),
      OptimizationDynamics.GeneralMasterEquation.IsMasterEquationSolution 1 1 2 (Ioc 0 1)
        (fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2) (fun _ _ p ↦ p)
        (fun _ _ _ ↦ 0)
        (fun μ x ↦ (1 / 2 : ℝ) * ‖x - (1 / 2 : ℝ) • meanVec μ‖ ^ 2)
        U gU divG mixTr hessTr := by
  obtain ⟨U, gU, divG, mixTr, hessTr, hsol, _, _⟩ :=
    OptimizationDynamics.GeneralMasterEquation.multidim_viscous_common_noise_master_exists
      (d := 3) (T := 1) (ν := 1) (ν₀ := 2) (c := 1) (α := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨U, gU, divG, mixTr, hessTr, hsol⟩

-- 3. Concrete `20.23` instantiation: 2D common-noise + idiosyncratic-noise LQ MFG
example :
    ∀ᵐ ω₀ ∂(OptimizationDynamics.GeneralCommonNoiseMFG.multiCommonWiener 2),
      OptimizationDynamics.GeneralCommonNoiseMFG.multidimCondPopulation 1 1 2 3
        (WassersteinTwoProbability.dirac (0 : EuclideanSpace ℝ (Fin 2)) 0) 0 ω₀ =
      WassersteinTwoProbability.dirac (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
  (OptimizationDynamics.GeneralCommonNoiseMFG.exists_multidim_common_noise_lq_mfg
    (d := 2) (c := 1) (σ₀ := 2) (σ := 3) (by norm_num) (1 : ℝ≥0)
    (WassersteinTwoProbability.dirac (0 : EuclideanSpace ℝ (Fin 2)) 0)).1

-- 4. Concrete `20.23` contraction example on `ℝ`: `Φ(x) = x / 2` has unique fixed point `0`.
example :
    ∃ xStar : ℝ, (fun x : ℝ ↦ x / 2) xStar = xStar ∧
      (∀ y : ℝ, (fun x : ℝ ↦ x / 2) y = y → y = xStar) := by
  have hlip : LipschitzWith (1 / 2 : ℝ≥0) (fun x : ℝ ↦ x / 2) := by
    intro x y
    simp only [edist_dist, Real.dist_eq]
    have h1 : |x / 2 - y / 2| = (1 / 2 : ℝ) * |x - y| := by
      rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring
    rw [h1, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    simp
  obtain ⟨xStar, hx, huniq, _⟩ :=
    OptimizationDynamics.GeneralCommonNoiseMFG.exists_nonlinear_common_noise_mfg_contraction
      (q := (1 / 2 : ℝ≥0)) (by norm_num) hlip (4 : ℝ)
  exact ⟨xStar, hx, huniq⟩

-- Axiom audit for all 17 `@[main_result]` theorems:
#print axioms OptimizationDynamics.CoupledHJBFokkerPlanck.coupled_hjb_fp_uniqueness
#print axioms OptimizationDynamics.CoupledHJBFokkerPlanck.multidim_viscous_lq_mfg_exists
#print axioms OptimizationDynamics.MultidimColeHopf.cole_hopf_nonlinear_viscous_hjb
#print axioms OptimizationDynamics.MultidimColeHopf.cole_hopf_heat_kernel_existence
#print axioms OptimizationDynamics.GeneralMFRL.exists_reg_mfe_unconditional
#print axioms OptimizationDynamics.GeneralMFRL.vanishing_reg_mfrl_converges_to_mfg
#print axioms OptimizationDynamics.GeneralMFRL.stochastic_linear_mfrl_convergence
#print axioms OptimizationDynamics.GeneralMFRL.exists_continuous_soft_bellman_mfg
#print axioms OptimizationDynamics.GeneralMFRL.vanishing_continuous_soft_bellman_converges
#print axioms OptimizationDynamics.GeneralMasterEquation.master_equation_induces_coupled_hjb_fp
#print axioms OptimizationDynamics.GeneralMasterEquation.master_equation_uniqueness_of_monotone
#print axioms OptimizationDynamics.GeneralMasterEquation.multidim_viscous_common_noise_master_exists
#print axioms OptimizationDynamics.GeneralMasterEquation.nonlinear_potential_master_solution
#print axioms OptimizationDynamics.GeneralCommonNoiseMFG.common_noise_mfg_unique_of_monotone
#print axioms OptimizationDynamics.GeneralCommonNoiseMFG.exists_multidim_common_noise_lq_mfg
#print axioms
  OptimizationDynamics.GeneralCommonNoiseMFG.exists_nonlinear_common_noise_mfg_contraction
#print axioms
  OptimizationDynamics.GeneralCommonNoiseMFG.common_noise_conditional_propagation_of_chaos

end OptimizationDynamicsTest.MFGHJBMasterChecked
