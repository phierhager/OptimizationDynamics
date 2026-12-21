/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Controllability
import OptimizationDynamics.OptimalControl.LQR
import OptimizationDynamics.OptimalControl.InfiniteHorizonLQR
import Mathlib.Tactic.NormNum

/-!
# Controllability, Stabilizability, Differential & Algebraic Riccati Tests (`13.23–13.28`)

Concrete non-vacuity and non-tautology witnesses for:
- `controllabilityGramian_pos_iff_kalman`, `controllability_minimum_energy_steering`,
  `observability_duality`, `lyapunov_stability_iff`, `kleinman_stabilizable_of_controllable`,
  `detectable_duality`, and `hautus_necessary_of_stabilizable` (`Controllability.lean`)
- `existsUnique_differentialRiccati` and `lqr_finiteHorizon_optimal_control` (`LQR.lean`)
- `existsUnique_algebraicRiccati_stabilizing`, `lqr_infiniteHorizon_optimal_control`, and
  `existsUnique_algebraicRiccati_of_coercive` (`InfiniteHorizonLQR.lean`)
-/

noncomputable section

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamicsTest.LinearQuadraticControl

private abbrev idOp : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
private abbrev zeroOp : ℝ →L[ℝ] ℝ := 0

private theorem isPSD_id : IsPSD idOp :=
  ⟨by rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y; simp [mul_comm],
    fun x ↦ by simp [sq_nonneg]⟩

private theorem isCoercive_id : IsCoerciveOp idOp :=
  ⟨1, zero_lt_one, fun u ↦ by simp [sq]⟩

private theorem idOp_adjoint : idOp.adjoint = idOp := by
  apply ContinuousLinearMap.ext; intro x
  apply ext_inner_right ℝ; intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  rfl

private theorem kalman_zero_id :
    ∀ y : ℝ, (∀ k < Module.finrank ℝ ℝ, idOp.adjoint ((zeroOp.adjoint ^ k) y) = 0) → y = 0 := by
  intro y hy
  have h0 := hy 0 (by simp [Module.finrank_self])
  simpa [pow_zero, idOp_adjoint] using h0

/-- Controllability Gramian positivity and minimum-energy steering for `x' = u` on `[0, 1]`. -/
example :
    (∀ y : ℝ, y ≠ 0 → 0 < ⟪y, controllabilityGramian zeroOp idOp 1 y⟫_ℝ) ∧
    ∃ u_star : ℝ → ℝ, Continuous u_star ∧ ltiTrajectory zeroOp idOp 0 u_star 1 = 1 := by
  have hpos := (controllabilityGramian_pos_iff_kalman zeroOp idOp zero_lt_one).mpr kalman_zero_id
  obtain ⟨u_star, hu_c, hsteer, _⟩ :=
    controllability_minimum_energy_steering zeroOp idOp zero_lt_one kalman_zero_id (0 : ℝ) (1 : ℝ)
  exact ⟨hpos, u_star, hu_c, hsteer⟩

/-- Observability duality & Kalman rank equivalence for `(0, id)` on `[0, 1]`. -/
example :
    observabilityGramian zeroOp idOp 1 = controllabilityGramian zeroOp.adjoint idOp.adjoint 1 ∧
    (∀ x₀ : ℝ, x₀ ≠ 0 → 0 < ⟪x₀, observabilityGramian zeroOp idOp 1 x₀⟫_ℝ) := by
  have hobs := observability_duality zeroOp idOp zero_lt_one
  refine ⟨hobs.1, hobs.2.2.mpr ?_⟩
  intro x₀ hx₀
  have h0 := hx₀ 0 (by simp [Module.finrank_self])
  simpa using h0

/-- Lyapunov stability equivalence witness: `-id` is Hurwitz with Lyapunov operator `(1/2) • id`. -/
private theorem isHurwitz_neg_id : IsHurwitz (-idOp) := by
  refine (lyapunov_stability_iff (-idOp)).mpr ?_
  refine ⟨(1 / 2 : ℝ) • idOp, ?_, ⟨1 / 2, by norm_num, fun x ↦ ?_⟩, ?_⟩
  · rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; simp; ring
  · simp [sq]; ring_nf; rfl
  · apply ContinuousLinearMap.ext; intro x
    have hadj : (-idOp).adjoint = -idOp := by rw [map_neg, idOp_adjoint]
    simp [hadj]
    ring

/-- Kleinman stabilization, detectability duality, and Hautus necessity for `(0, id)`. -/
example :
    IsStabilizable zeroOp idOp ∧ IsDetectable zeroOp idOp ∧
    (∀ μ : ℝ, 0 ≤ μ → ∀ y : ℝ, zeroOp.adjoint y = μ • y → idOp.adjoint y = 0 → y = 0) := by
  obtain ⟨K_klein, M, hM, hdecay⟩ :=
    kleinman_stabilizable_of_controllable zeroOp idOp zero_lt_one zero_lt_one kalman_zero_id
  have hstab : IsStabilizable zeroOp idOp := ⟨-idOp, by simpa using isHurwitz_neg_id⟩
  have hdet : IsDetectable zeroOp idOp :=
    (detectable_duality zeroOp idOp).mpr ⟨-idOp, by simpa using isHurwitz_neg_id⟩
  have hhaut := (hautus_necessary_of_stabilizable zeroOp idOp hstab).1
  exact ⟨hstab, hdet, hhaut⟩

/-- Finite-horizon Differential Riccati existence/uniqueness and optimal control for
`A = 0, B = id, Q = id, Q_f = id, R = id, T = 1` starting at `x₀ = 1`. -/
example :
    ∃ P : ℝ → ℝ →L[ℝ] ℝ,
      IsDifferentialRiccati zeroOp (idOp.comp (idOp.comp idOp.adjoint)) idOp idOp 1 P ∧
      (∃ u_star x_star : ℝ → ℝ,
        ContinuousOn x_star (Icc 0 1) ∧ ContinuousOn u_star (Icc 0 1) ∧
        lqrQuadraticCost idOp idOp idOp 1 0 x_star u_star = ⟪(1 : ℝ), (P 0) 1⟫_ℝ) := by
  have hR_inv : idOp.comp idOp = 1 := ContinuousLinearMap.comp_id idOp
  obtain ⟨P, hP_dre, _⟩ := existsUnique_differentialRiccati zeroOp idOp idOp idOp idOp idOp
    zero_le_one isPSD_id isPSD_id isPSD_id.1 isCoercive_id hR_inv
  obtain ⟨hx_c, hu_c, _, hval, _⟩ := lqr_finiteHorizon_optimal_control zeroOp idOp idOp idOp
    idOp idOp le_rfl zero_le_one (1 : ℝ) isPSD_id isPSD_id isPSD_id.1 isCoercive_id hR_inv hP_dre
  exact ⟨P, hP_dre, _, _, hx_c, hu_c, hval⟩

/-- Infinite-horizon Algebraic Riccati existence/uniqueness, closed-loop stability, and optimal
feedback synthesis for `A = 0, B = id, C = id, R = id` (`P = id` uniquely). -/
example :
    ∃ P : ℝ →L[ℝ] ℝ,
      IsPSD P ∧
      IsAlgebraicRiccati zeroOp (idOp.comp (idOp.comp idOp.adjoint))
        (idOp.adjoint.comp idOp) P ∧
      IsHurwitz (zeroOp - (idOp.comp (idOp.comp idOp.adjoint)).comp P) ∧
      P = idOp ∧
      (let x_star : ℝ → ℝ :=
        fun t ↦ NormedSpace.exp (t • (zeroOp - (idOp.comp (idOp.comp idOp.adjoint)).comp P)) 1
      let u_star : ℝ → ℝ := fun t ↦ -idOp (idOp.adjoint (P (x_star t)))
      lqrInfiniteCost (idOp.adjoint.comp idOp) idOp x_star u_star = ⟪(1 : ℝ), P 1⟫_ℝ) := by
  have hR_inv : idOp.comp idOp = 1 := ContinuousLinearMap.comp_id idOp
  have hstab : IsStabilizable zeroOp idOp := ⟨-idOp, by simpa using isHurwitz_neg_id⟩
  have hdet : IsDetectable zeroOp idOp :=
    (detectable_duality zeroOp idOp).mpr ⟨-idOp, by simpa using isHurwitz_neg_id⟩
  obtain ⟨P, hP_psd, hP_are, hHur, huniq⟩ := existsUnique_algebraicRiccati_stabilizing
    zeroOp idOp idOp idOp idOp isPSD_id.1 isCoercive_id hR_inv hstab hdet
  have hid_are : IsAlgebraicRiccati zeroOp (idOp.comp (idOp.comp idOp.adjoint))
      (idOp.adjoint.comp idOp) idOp := by
    dsimp [IsAlgebraicRiccati]
    ext
    simp [idOp_adjoint]
  have hP_eq : P = idOp := (huniq idOp isPSD_id hid_are).symm
  have hsyn := lqr_infiniteHorizon_optimal_control zeroOp idOp idOp idOp idOp
    isPSD_id.1 isCoercive_id hR_inv hstab hdet hP_psd hP_are (1 : ℝ)
  exact ⟨P, hP_psd, hP_are, hHur, hP_eq, hsyn.2.2.2.2.2.2.1⟩

/-- Coercive-`Q` Algebraic Riccati existence/uniqueness corollary witness. -/
example :
    ∃ P : ℝ →L[ℝ] ℝ, IsPSD P ∧
      IsAlgebraicRiccati zeroOp (idOp.comp (idOp.comp idOp.adjoint)) idOp P ∧
      IsHurwitz (zeroOp - (idOp.comp (idOp.comp idOp.adjoint)).comp P) := by
  have hR_inv : idOp.comp idOp = 1 := ContinuousLinearMap.comp_id idOp
  have hstab : IsStabilizable zeroOp idOp := ⟨-idOp, by simpa using isHurwitz_neg_id⟩
  obtain ⟨P, hP_psd, hP_are, hHur, _⟩ := existsUnique_algebraicRiccati_of_coercive
    zeroOp idOp idOp idOp idOp isPSD_id.1 isCoercive_id isPSD_id.1 isCoercive_id hR_inv hstab
  exact ⟨P, hP_psd, hP_are, hHur⟩

#print axioms controllabilityGramian_pos_iff_kalman
#print axioms controllability_minimum_energy_steering
#print axioms observability_duality
#print axioms lyapunov_stability_iff
#print axioms kleinman_stabilizable_of_controllable
#print axioms detectable_duality
#print axioms hautus_necessary_of_stabilizable
#print axioms existsUnique_differentialRiccati
#print axioms lqr_finiteHorizon_optimal_control
#print axioms existsUnique_algebraicRiccati_stabilizing
#print axioms lqr_infiniteHorizon_optimal_control
#print axioms existsUnique_algebraicRiccati_of_coercive

end OptimizationDynamicsTest.LinearQuadraticControl
