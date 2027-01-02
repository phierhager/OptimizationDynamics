/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.ShapleySnow

/-!
# Tests for Shapley–Snow (1950) Kernels and Lemke–Howson (1964)

Concrete examples:
1. `2 × 2` zero-sum game `A = [[3, 1], [1, 2]]` over `ℚ`: exact rational equilibrium
   `x = (1/3, 2/3)`, `y = (1/3, 2/3)`, and rational value `v = 5/3` (lifted to `ℝ`!).
2. `2 × 2` coordination game `A = [[2, 0], [0, 1]], B = [[1, 0], [0, 2]]`: all **3** Nash
   equilibria `(1,0),(1,0)`, `(0,1),(0,1)`, and `((2/3, 1/3), (1/3, 2/3))` verified!
3. Concrete 4-vertex path graph instantiating `lemkeHowson_odd_parity` (`|NE| = 1`, odd).
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.ShapleySnow

open Matrix OptimizationDynamics.Game.ShapleySnow

/-- `2 × 2` zero-sum game `[[3, 1], [1, 2]]` has exact rational value `5/3` and equilibrium
`x = y = (1/3, 2/3)`. -/
theorem zerosum_3112_rational :
    let A : Matrix (Fin 2) (Fin 2) ℚ := ![![3, 1], ![1, 2]]
    IsZeroSumEquilibrium A ![1 / 3, 2 / 3] ![1 / 3, 2 / 3] (5 / 3) ∧
    IsZeroSumEquilibrium (A.map (Rat.castHom ℝ))
      (fun i ↦ ((![(1 : ℚ) / 3, 2 / 3] i) : ℝ))
      (fun j ↦ ((![(1 : ℚ) / 3, 2 / 3] j) : ℝ)) (5 / 3 : ℚ) := by
  intro A
  have h := shapleySnow_2x2 (3 : ℚ) 1 1 2 (by norm_num)
  have hq : IsZeroSumEquilibrium A ![1 / 3, 2 / 3] ![1 / 3, 2 / 3] (5 / 3) := by
    refine ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num
    · fin_cases j <;> simp [A, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num
  exact ⟨hq, shapleySnow_rational_lift A _ _ _ hq⟩

/-- Coordination game `A = [[2, 0], [0, 1]], B = [[1, 0], [0, 2]]`: all 3 Nash equilibria! -/
theorem coordination_three_ne :
    let A : Matrix (Fin 2) (Fin 2) ℝ := ![![2, 0], ![0, 1]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := ![![1, 0], ![0, 2]]
    IsBimatrixNE A B ![1, 0] ![1, 0] ∧
    IsBimatrixNE A B ![0, 1] ![0, 1] ∧
    IsBimatrixNE A B ![2 / 3, 1 / 3] ![1 / 3, 2 / 3] := by
  intro A B
  refine ⟨⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩,
      ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩,
      fun i ↦ by fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩,
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]⟩,
      ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]⟩,
      fun i ↦ by fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two],
      fun j ↦ by fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_two]⟩,
    ⟨⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      ⟨fun j ↦ by fin_cases j <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩,
      fun i ↦ by
        fin_cases i <;> simp [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> norm_num,
      fun j ↦ by
        fin_cases j <;> simp [B, Matrix.vecMul, dotProduct, Fin.sum_univ_two] <;> norm_num⟩⟩

/-- Concrete 4-vertex path graph `0 - 1 - 2 - 3` instantiating `lemkeHowson_odd_parity`. -/
def path4Graph : SimpleGraph (Fin 4) where
  Adj u v := (u.val + 1 = v.val) ∨ (v.val + 1 = u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance : DecidableRel path4Graph.Adj := fun u v ↦ by
  dsimp [path4Graph]; infer_instance

theorem path4_degree_eq (v : Fin 4) :
    path4Graph.degree v = (Finset.univ.filter fun w : Fin 4 ↦ path4Graph.Adj v w).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]

theorem path4_odd_parity : Odd ({(3 : Fin 4)} : Finset (Fin 4)).card :=
  (lemkeHowson_odd_parity path4Graph 0 {3} (by decide)
    (by rw [path4_degree_eq]; decide)
    (fun v hv ↦ by
      simp only [Finset.mem_singleton] at hv; subst hv
      rw [path4_degree_eq]; decide)
    (fun v hv0 hv3 ↦ by
      rw [path4_degree_eq]
      fin_cases v
      · exact absurd rfl hv0
      · decide
      · decide
      · exact absurd (Finset.mem_singleton_self _) hv3)).1

end OptimizationDynamics.Test.Game.ShapleySnow
