/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.GameDynamics

/-!
# An exact fictitious-play path in a two-action zero-sum game

In the zero-payoff game the row player can alternate between best responses while the column
player always chooses the first action. The matrix theorem applies to these pure plays.
-/

open Filter Matrix OptimizationDynamics OptimizationDynamics.Game
open scoped Topology

namespace OptimizationDynamicsExamples

private def alternateActions (n : ℕ) : Fin 2 := ⟨n % 2, Nat.mod_lt _ (by decide)⟩

example : (List.range 4).map (fun n ↦ (alternateActions n).val) = [0, 1, 0, 1] := rfl

private theorem zeroMatrixFictitiousPlay :
    IsMatrixFictitiousPlay (0 : Matrix (Fin 2) (Fin 2) ℝ) alternateActions (fun _ ↦ 0) := by
  intro n
  simp [IsMatrixFictitiousPlayUpdate, matrixGameLowerValue, matrixGameUpperValue,
    matrixRowLosses, matrixColumnLosses]

example : Tendsto (fun n ↦ dualityGap (simplex (Fin 2)) (simplex (Fin 2))
    (fun u v ↦ u ⬝ᵥ (0 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v)
    (matrixFictitiousBeliefs alternateActions (fun _ ↦ 0) n).1
    (matrixFictitiousBeliefs alternateActions (fun _ ↦ 0) n).2) atTop (𝓝 0) :=
  zeroMatrixFictitiousPlay.robinson_duality_gap_tendsto_zero

end OptimizationDynamicsExamples
