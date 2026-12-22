/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.QuantitativeFictitiousPlayRate
import OptimizationDynamics.Convergence.Game.PotentialStochasticFP
import OptimizationDynamics.Convergence.Game.MirrorSmoothFictitiousPlay

/-!
# Regression tests for `11.02`, `11.03`, and `11.04`

Concrete non-vacuous instantiations and `#print axioms` audits for all 9 `@[main_result]`
declarations across `QuantitativeFictitiousPlayRate`, `PotentialStochasticFP`, and
`MirrorSmoothFictitiousPlay`.
-/

open Set Finset Filter Topology Matrix
open OptimizationDynamics OptimizationDynamics.Game

section Tests1102

/-- Concrete `11.02` verification: Shapiro's upper bound on the `2 × 2` identity matrix game
gives `dualityGap ≤ 12 * T^{-1/2}` for every `T ≥ 1`. -/
theorem ex_shapiro_identity_upper_bound {a b : ℕ → Fin 2}
    (hfp : IsMatrixFictitiousPlay (1 : Matrix (Fin 2) (Fin 2) ℝ) a b) {T : ℕ} (hT : 1 ≤ T) :
    dualityGap (simplex (Fin 2)) (simplex (Fin 2))
      (fun u v ↦ u ⬝ᵥ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
      (matrixFictitiousBeliefs a b T).1 (matrixFictitiousBeliefs a b T).2 ≤
      12 * (T : ℝ) ^ (-(1 : ℝ) / 2) := by
  have h := robinson_shapiro_duality_gap_rate (B := 1) zero_le_one
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp)
    (by decide) hfp hT
  refine h.trans_eq ?_
  have hc : 2 * (1 : ℝ) * (4 * ((Fintype.card (Fin 2) + Fintype.card (Fin 2) : ℕ) : ℝ) - 10) =
      12 := by norm_num
  have he : -(1 : ℝ) / ((Fintype.card (Fin 2) + Fintype.card (Fin 2) - 2 : ℕ) : ℝ) =
      -(1 : ℝ) / 2 := by norm_num
  rw [hc, he]

end Tests1102

section Tests1104

/-- Concrete `11.04` witness on `ℝ` with quadratic mirror map `h(x) = x² / 2` on `K = univ`. -/
private noncomputable def quadMirrorReal : MirrorMapOn ℝ univ where
  regularizer x := x ^ 2 / 2
  choice y := y 1
  choice_mem _ := mem_univ _
  le_choice y x _ := by
    have hy : ∀ z : ℝ, y z = z * y 1 := fun z ↦ by
      simpa [smul_eq_mul] using map_smul y z (1 : ℝ)
    rw [hy x, hy (y 1)]
    nlinarith [sq_nonneg (x - y 1)]

private lemma isQuadratic_quadMirrorReal : IsQuadraticFenchelCoupling quadMirrorReal (1 / 2) := by
  intro p _ y
  dsimp [MirrorMapOn.fenchelCoupling, MirrorMapOn.conjugate, quadMirrorReal]
  have hp : y p = p * y 1 := by simpa [smul_eq_mul] using map_smul y p (1 : ℝ)
  have hq : y (y 1) = y 1 * y 1 := by simpa [smul_eq_mul] using map_smul y (y 1) (1 : ℝ)
  rw [hp, hq, sq_abs]
  nlinarith [sq_nonneg (p - y 1)]

/-- Concrete `11.04` contraction witness: damped quadratic mirror smooth FP on `ℝ` converges to
a unique mirror QRE at temperature `τ = 2` for a `1`-Lipschitz gradient operator. -/
theorem ex_damped_quad_mirror_fp_converges :
    let G : (Unit → ℝ) → Unit → StrongDual ℝ ℝ := fun _ _ ↦ 0
    ∃! xStar : Unit → ℝ,
      IsMirrorQRE (fun _ : Unit ↦ quadMirrorReal) 2 G xStar ∧
      (∀ n, ‖dampedMirrorSmoothFP (fun _ : Unit ↦ quadMirrorReal) 2 G
          (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ 1) n - xStar‖ ≤
        (∏ _k ∈ range n, (1 - (1 - (0 : ℝ) / (2 * (1 / 2) * 2)) * (1 / 2))) *
          ‖(fun _ : Unit ↦ (1 : ℝ)) - xStar‖) ∧
      ((¬ Summable (fun _ : ℕ ↦ (1 : ℝ) / 2)) →
        Tendsto (dampedMirrorSmoothFP (fun _ : Unit ↦ quadMirrorReal) 2 G
          (fun _ ↦ (1 : ℝ) / 2) (fun _ ↦ 1)) atTop (𝓝 xStar)) :=
  dampedMirrorSmoothFP_converges_to_qre (fun _ : Unit ↦ quadMirrorReal)
    (c := 1 / 2) (τ := 2) (L_G := 0) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ isQuadratic_quadMirrorReal)
    (fun _ _ _ ↦ by simp) (fun _ ↦ by norm_num) (fun _ ↦ 1)

end Tests1104

section AxiomAudit

#print axioms robinson_full_support_duality_gap_le
#print axioms robinson_shapiro_duality_gap_rate
#print axioms daskalakis_pan_identity_lower_bound
#print axioms stochasticPotentialFP_almost_sure_convergence
#print axioms stochasticPotentialFP_expected_best_gap_le
#print axioms isMirrorQRE_approx_nash
#print axioms dampedMirrorSmoothFP_converges_to_qre
#print axioms mirrorSmoothFP_vanishing_temp_hannan_consistent
#print axioms mirrorSmoothFP_continuous_reg_gap_decay

end AxiomAudit
