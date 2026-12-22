/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Game.TremblingHand

/-!
# Regression tests for trembling-hand perfect equilibria (`10.16`)
-/

open OptimizationDynamics OptimizationDynamics.Game

namespace OptimizationDynamicsTest.TremblingHandGames

/-- Asymmetric 2×2 game where for player `false`, action `false` weakly dominates `true`:
both give loss `0` when player `true` plays `false`, while against `true`, `false` gives `0`
and `true` gives `1`. -/
def weakDomLoss : Bool → (Bool → Bool) → ℝ
  | false, a => if a false && a true then 1 else 0
  | true, a => if a true then 1 else 0

private lemma weakDomLoss_weaklyDominated : IsWeaklyDominated weakDomLoss false true := by
  refine ⟨Pi.single false 1, OptimizationDynamics.single_mem_simplex false, fun s ↦ ?_, ?_⟩
  · simp only [weakDomLoss, Fintype.sum_bool, Pi.single_apply, ↓reduceIte,
      Bool.true_eq_false, one_mul, zero_mul, Game.deviate_same, Bool.false_and,
      Bool.false_eq_true, Bool.true_and]
    split_ifs <;> norm_num
  · refine ⟨fun _ ↦ true, ?_⟩
    simp [weakDomLoss]

example : ∃ x, IsTremblingHandPerfect weakDomLoss x :=
  exists_isTremblingHandPerfect weakDomLoss

example (x : Bool → Bool → ℝ) (hx : IsTremblingHandPerfect weakDomLoss x) :
    (Game.mixedExtension weakDomLoss).IsNashEquilibrium x ∧ x false true = 0 :=
  ⟨isTremblingHandPerfect_isNashEquilibrium hx,
    isTremblingHandPerfect_zero_of_weaklyDominated hx weakDomLoss_weaklyDominated⟩

end OptimizationDynamicsTest.TremblingHandGames
