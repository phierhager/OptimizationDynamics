/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.EvolutionaryFolkTheorem

/-!
# Tests for the Folk Theorem of Evolutionary Games and RPS Hamiltonian

Concrete smoke tests:
1. `(1/3, 1/3, 1/3)` is a symmetric Nash equilibrium and rest point of Rock–Paper–Scissors.
2. Strict AM–GM gap on the RPS simplex at `(1/2, 1/4, 1/4)`: product `1/32 < 1/27`.
3. Pure action `(1, 0)` is a strict Nash rest point of the coordination game `diag(2, 1)`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Learning.FolkTheorem

open OptimizationDynamics.Game.Learning.FolkTheorem

/-- `(1/3, 1/3, 1/3)` is a symmetric Nash equilibrium and replicator rest point of RPS. -/
theorem rps_center_is_nash_and_rest :
    IsSymNash rpsMatrix (fun _ ↦ 1 / 3) ∧
    ∀ i : Fin 3, repField rpsMatrix (fun _ ↦ 1 / 3) i = 0 := by
  have hne : IsSymNash rpsMatrix (fun _ ↦ 1 / 3) :=
    ⟨⟨fun _ ↦ by norm_num, by norm_num⟩,
      fun i ↦ by fin_cases i <;> simp [stratPayoff, rps_avgPayoff_eq_zero, rpsMatrix,
        Fin.sum_univ_three]⟩
  exact ⟨hne, nash_implies_rest_point rpsMatrix hne⟩

/-- Strict AM–GM gap on the 3-simplex at `(1/2, 1/4, 1/4)`: `1/32 < 1/27`. -/
theorem amgm_gap_rps : (1 / 2 : ℝ) * (1 / 4) * (1 / 4) < 1 / 27 := by
  have h := (amgm_fin3_strict (a := 1 / 2) (b := 1 / 4) (c := 1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  have hne : (1 / 2 : ℝ) * (1 / 4) * (1 / 4) ≠ 1 / 27 := by norm_num
  exact lt_of_le_of_ne h.1 hne

/-- Pure strategy `(1, 0)` is a rest point of the coordination game `diag(2, 1)`. -/
theorem coord_pure_rest :
    let A : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = j then (if i = 0 then 2 else 1) else 0
    ∀ i : Fin 2, repField A ![1, 0] i = 0 := by
  intro A
  exact nash_implies_rest_point A
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩,
      fun i ↦ by fin_cases i <;> simp [stratPayoff, avgPayoff, A, Fin.sum_univ_two]⟩

end OptimizationDynamics.Test.Game.Learning.FolkTheorem
