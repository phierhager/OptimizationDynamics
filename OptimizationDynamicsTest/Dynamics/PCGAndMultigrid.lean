/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.PCGAndMultigrid

/-!
# Regression tests for PCG Chebyshev convergence and multigrid contraction

Exercises `chebyshevT_eq_half_pow_add_inv`, `shifted_chebyshev_bound`, `cg_chebyshev_convergence`,
and `hackbusch_wcycle_uniform_contraction`.
-/

open OptimizationDynamics.Dynamics.PCGMultigrid

section PCGAndMultigridTests

/-- Concrete condition number `κ = 9` gives CG contraction factor `(√9 - 1) / (√9 + 1) = 1 / 2`. -/
example (k : ℕ) :
    ∃ p : Polynomial ℝ,
      p.natDegree ≤ k ∧
      p.eval 0 = 1 ∧
      ∀ lam ∈ Set.Icc (1 : ℝ) 9, |p.eval lam| ≤ 2 * (1 / 2 : ℝ) ^ k := by
  have h := shifted_chebyshev_bound (lmin := 1) (lmax := 9) one_pos (by norm_num) k
  have hsq : √(9 / 1 : ℝ) = 3 := by
    rw [div_one, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  obtain ⟨p, hdeg, hp0, hbd⟩ := h
  refine ⟨p, hdeg, hp0, fun lam hlam ↦ ?_⟩
  have h1 := hbd lam hlam
  rw [hsq] at h1
  norm_num at h1 ⊢
  exact h1

/-- Concrete W-cycle (`γ = 2`) with `ρ_TG = 1 / 4` satisfies `ρ l ≤ 1 / 3 < 1` at all levels. -/
example (ρ : ℕ → ℝ) (h0 : ρ 0 = 0) (hnn : ∀ l, 0 ≤ ρ l)
    (hrec : ∀ l, ρ (l + 1) ≤ (1 / 4 : ℝ) + (3 / 4 : ℝ) * (ρ l) ^ 2) (l : ℕ) :
    ρ l ≤ 1 / 3 := by
  have h := (hackbusch_wcycle_uniform_contraction (γ := 2) (ρ_TG := 1 / 4) le_rfl
    (by norm_num) (by norm_num) h0 hnn
    (fun m ↦ by
      have hm := hrec m
      rw [show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num]
      exact hm) l).1
  norm_num at h
  exact h

end PCGAndMultigridTests
