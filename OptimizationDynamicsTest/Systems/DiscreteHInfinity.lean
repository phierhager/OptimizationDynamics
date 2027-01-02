/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.DiscreteHInfinity
import OptimizationDynamics.Meta.Provenance

/-! # Tests for discrete-time `H∞` dynamic-game Riccati theory -/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamicsTest.Systems.DiscreteHInfinity

open OptimizationDynamics.Systems

/-- Scalar discrete-time `H∞` game `x_{k+1} = x_k + u_k + w_k` with `Q = 1`, `R = 1`, `γ = 2`. -/
def scalarHInfGame : DiscreteHInfGame ℝ ℝ ℝ where
  A := ContinuousLinearMap.id ℝ ℝ
  B := ContinuousLinearMap.id ℝ ℝ
  D := ContinuousLinearMap.id ℝ ℝ
  Q := ContinuousLinearMap.id ℝ ℝ
  R := ContinuousLinearMap.id ℝ ℝ
  γ := 2
  hγ := by norm_num
  hQ_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; rfl
  hQ_psd := fun x ↦ by
    change 0 ≤ ⟪x, x⟫_ℝ; rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _
  hR_sa := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
    intro x y; rfl
  hR_pd := ⟨1, one_pos, fun u ↦ by
    change 1 * ‖u‖ ^ 2 ≤ ⟪u, u⟫_ℝ; rw [real_inner_self_eq_norm_sq]; linarith⟩

/-- Verifies constructive Lax–Milgram existence of the `H∞` game Riccati step on `scalarHInfGame`
at `P = I` (`D† P D = I ≺ 4 I = γ² I`). -/
example :
    ∃ (P_next : ℝ →L[ℝ] ℝ) (K : ℝ →L[ℝ] ℝ) (L : ℝ →L[ℝ] ℝ),
      IsHInfRiccatiStep scalarHInfGame (ContinuousLinearMap.id ℝ ℝ) P_next K L := by
  refine hinf_riccati_exists_step_of_admissible scalarHInfGame
    (P := ContinuousLinearMap.id ℝ ℝ)
    (by
      rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
      intro x y; rfl)
    (fun x ↦ by
      change 0 ≤ ⟪x, x⟫_ℝ; rw [real_inner_self_eq_norm_sq]; exact sq_nonneg _)
    (εw := 3) (by norm_num) (fun w ↦ ?_)
  dsimp only [scalarHInfGame, ContinuousLinearMap.id_apply]
  rw [real_inner_self_eq_norm_sq]
  linarith

end OptimizationDynamicsTest.Systems.DiscreteHInfinity
