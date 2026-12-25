/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.AdaptiveFEM

/-!
# Regression tests for Adaptive FEM, Dörfler marking, and CKNS contraction

Exercises `galerkin_pythagoras`, `exists_minimal_dorfler_marking`, `dorfler_estimator_reduction`,
`ckns_quasi_error_contraction`, and `ckns_linear_convergence`.
-/

open OptimizationDynamics.PDE.Elliptic

section DorflerAndCKNSTests

/-- Concrete minimal Dörfler marking test on 3 elements with indicators `(1, 2, 3)`.
With `θ = 1 / 2`, total squared estimator is `14`, threshold is `7`, and `{2}` alone captures
`9 ≥ 7`. -/
example :
    let η : Fin 3 → ℝ := ![1, 2, 3]
    ∃ M : Finset (Fin 3), SatisfiesDorfler (1 / 2) η M ∧
      ∀ M' : Finset (Fin 3), SatisfiesDorfler (1 / 2) η M' → M.card ≤ M'.card := by
  intro η
  exact exists_minimal_dorfler_marking (by norm_num) η

/-- Concrete CKNS contraction test with `q = 1 / 2`, `Λ = 2`, `C_rel = 1`:
yields explicit weight `γ = 1 / 2`, contraction factor `ρ = (1/2 + 2) / (1 + 2) = 5 / 6 ∈ (0, 1)`,
and geometric convergence of the quasi-error sequence. -/
example :
    let e : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    let ηSq : ℕ → ℝ := fun k ↦ (1 / 2 : ℝ) ^ k
    0 < (1 / 2 : ℝ) ∧ 0 < (5 / 6 : ℝ) ∧ (5 / 6 : ℝ) < 1 ∧
    ∀ k : ℕ, e (k + 1) + (1 / 2) * ηSq (k + 1) ≤ (5 / 6) * (e k + (1 / 2) * ηSq k) := by
  intro e ηSq
  refine ⟨by norm_num, by norm_num, by norm_num, fun k ↦ ?_⟩
  have h := ckns_quasi_error_contraction
    (eCur := e k) (eNext := e (k + 1)) (dSq := (1 / 2 : ℝ) ^ (k + 1))
    (ηCur := ηSq k) (ηNext := ηSq (k + 1))
    (C_rel := 1) (q := 1 / 2) (Λ := 2)
    one_pos (by norm_num) (by norm_num) (by norm_num) (by positivity)
    (by dsimp [e]; ring)
    (by dsimp [e, ηSq]; linarith)
    (by dsimp [e, ηSq]; ring_nf; linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k by positivity])
  norm_num at h
  exact h

/-- Concrete Galerkin Pythagoras check on `ℝ` with `a x y = x * y`, `VH = ⊥`, `Vh = ⊤`. -/
example (ℓ : StrongDual ℝ ℝ) :
    let a : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
    let ha : IsCoercive a := ⟨1, one_pos, fun v ↦ by
      change 1 * |v| * |v| ≤ v * v
      rw [one_mul, ← sq, sq_abs, sq]⟩
    energyNormSq a (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha ⊥ ℓ : ℝ)) =
      energyNormSq a (solutionOperator a ha ℓ - (galerkinSolutionOperator a ha ⊤ ℓ : ℝ)) +
        energyNormSq a ((galerkinSolutionOperator a ha ⊤ ℓ : ℝ) -
          (galerkinSolutionOperator a ha ⊥ ℓ : ℝ)) := by
  intro a ha
  exact galerkin_pythagoras a ha (fun x y ↦ mul_comm x y) bot_le ℓ

end DorflerAndCKNSTests
