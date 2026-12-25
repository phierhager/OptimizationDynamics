/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.EconomicMPC
import OptimizationDynamics.Meta.Provenance

/-! # Tests for economic MPC, strict dissipativity, turnpike, and RTI -/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace OptimizationDynamicsTest.OptimalControl.EconomicMPC

open OptimizationDynamics.OptimalControl

/-- Scalar economic MPC example with nonzero steady-state cost `ℓ(x, u) = (x - 1)² + u² + 3`,
dynamics `x_+ = u`, steady state `(x*, u*) = (1, 1)` (cost `3`), and storage `lam x = 0`. -/
def scalarEMPC : DiscreteControlProblem ℝ ℝ where
  step _ u := u
  stageCost x u := (x - 1) ^ 2 + (u - 1) ^ 2 + 3
  terminalCost x := 2 * (x - 1) ^ 2
  stateSet := Set.univ
  inputSet _ := Set.univ
  terminalSet := Set.univ

theorem scalarEMPC_isSteadyState : IsSteadyState scalarEMPC 1 1 :=
  ⟨rfl, trivial, trivial⟩

theorem scalarEMPC_strictlyDissipative :
    IsStrictlyDissipative scalarEMPC 1 1 (fun _ ↦ 0) (fun r ↦ r ^ 2) := by
  intro x _ u _
  change (dist x 1) ^ 2 ≤ ((x - 1) ^ 2 + (u - 1) ^ 2 + 3 - ((1 - 1) ^ 2 + (1 - 1) ^ 2 + 3)) + 0 - 0
  rw [Real.dist_eq, sq_abs]
  nlinarith [sq_nonneg (u - 1)]

theorem scalarEMPC_hasRotatedTerminalCLF :
    HasRotatedTerminalCLF scalarEMPC 1 1 (fun _ ↦ 1) := by
  refine ⟨subset_univ _, fun _ _ ↦ trivial, fun _ _ ↦ trivial, fun x _ ↦ ?_⟩
  change 2 * (1 - 1) ^ 2 + ((x - 1) ^ 2 + (1 - 1) ^ 2 + 3) ≤
    2 * (x - 1) ^ 2 + ((1 - 1) ^ 2 + (1 - 1) ^ 2 + 3)
  nlinarith [sq_nonneg (x - 1)]

/-- Verifies exact rotated cost telescoping on the scalar economic MPC example. -/
example (N : ℕ) (x : ℝ) (u : ℕ → ℝ) :
    mpcCost (rotatedProblem scalarEMPC 1 1 (fun _ ↦ 0)) N x u =
      mpcCost scalarEMPC N x u - (N : ℝ) * 3 := by
  have h := rotated_mpcCost_eq scalarEMPC 1 1 (fun _ ↦ 0) N x u
  simpa [scalarEMPC] using h

/-- Verifies the uniform-in-`N` turnpike count bound on the scalar economic MPC example. -/
example (N : ℕ) (x₀ : ℝ) (u : ℕ → ℝ)
    (hsubopt : ∑ k ∈ range N, scalarEMPC.stageCost (mpcState scalarEMPC.step x₀ u k) (u k) ≤
      (N : ℝ) * 3 + 4) :
    (((range N).filter (fun k ↦ (1 : ℝ) ≤ dist (mpcState scalarEMPC.step x₀ u k) 1)).card : ℝ) ≤
      4 := by
  have hfeas : IsMPCFeasible scalarEMPC N x₀ u :=
    ⟨fun _ _ ↦ trivial, fun _ _ ↦ trivial, trivial⟩
  have h := (empc_turnpike_card_le scalarEMPC (Mlam := 0) (ε := 1) (δ := 1)
    scalarEMPC_strictlyDissipative (fun r _ ↦ sq_nonneg r) (fun _ _ ↦ by simp)
    (fun r hr ↦ by nlinarith) one_pos hfeas trivial (by simpa [scalarEMPC] using hsubopt)).2
  simpa using h

/-- Verifies the RTI contractive tracking bound with `q = 1/2`. -/
example (x : ℕ → ℝ) (z : ℕ → ℝ) (zStar : ℝ → ℝ)
    (hstep : ∀ k, ‖z (k + 1) - zStar (x (k + 1))‖ ≤ (1 / 2 : ℝ) * ‖z k - zStar (x k)‖ + 1)
    (k : ℕ) :
    ‖z k - zStar (x k)‖ ≤ (1 / 2 : ℝ) ^ k * ‖z 0 - zStar (x 0)‖ + 2 := by
  have h := rti_inexact_tracking_bound x z zStar (q := 1 / 2) (dMax := 1)
    (by norm_num) (by norm_num) (by norm_num) hstep k
  norm_num at h
  exact h

end OptimizationDynamicsTest.OptimalControl.EconomicMPC
