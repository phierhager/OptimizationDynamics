/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.EntropicOTBiasAndBirkhoff

/-!
# Tests for Entropic OT Bias, Sinkhorn Divergence Debiasing, and Birkhoff–von Neumann

Concrete smoke tests:
1. Uniform marginal on `Fin 4` has maximum entropy `log 4` and `KL(P ‖ a ⊗ b) ≤ log 4`.
2. Sinkhorn divergence vanishes identically on the diagonal for any cost and any `ε`.
3. `2 × 2` doubly stochastic matrix `[[3/4, 1/4], [1/4, 3/4]]` decomposes cleanly as
   `(3/4) I + (1/4) swap`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Transport.EntropicOTBias

open OptimizationDynamics.Transport.EntropicOTBias

/-- Any coupling of `a, b ∈ Δ_4` has `KL(P ‖ a ⊗ b) ≤ log 4`. -/
theorem kl_le_log4 {a b : Fin 4 → ℝ} {P : Fin 4 → Fin 4 → ℝ}
    (ha : IsProb a) (hP : IsCoupling a b P) :
    klCoupling a b P ≤ Real.log 4 := by
  have h := (klCoupling_le_min_entropy hP).trans (min_le_left _ _)
  exact h.trans (by simpa using entropy_le_log_card (by norm_num : 1 ≤ 4) ha)

/-- Sinkhorn divergence vanishes on the diagonal for all `ε` and marginals. -/
theorem sinkhornDiv_diag_zero (ot : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (a : Fin 3 → ℝ) :
    sinkhornDiv ot a a = 0 :=
  sinkhornDiv_self ot a

/-- Exact `2 × 2` Birkhoff–von Neumann decomposition of `[[3/4, 1/4], [1/4, 3/4]]`. -/
theorem birkhoff_34_14 :
    let P : Fin 2 → Fin 2 → ℝ := ![![3 / 4, 1 / 4], ![1 / 4, 3 / 4]]
    ∀ i j : Fin 2, P i j =
      (3 / 4 : ℝ) * (if i = j then 1 else 0) + (1 / 4 : ℝ) * (if i ≠ j then 1 else 0) := by
  intro P
  have h := (birkhoff_2x2_exact P
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [P])
    (fun i ↦ by fin_cases i <;> simp [P, Fin.sum_univ_two] <;> norm_num)
    (fun j ↦ by fin_cases j <;> simp [P, Fin.sum_univ_two] <;> norm_num)).2.2
  intro i j; specialize h i j; fin_cases i <;> fin_cases j <;> norm_num [P] at h ⊢

end OptimizationDynamics.Test.Transport.EntropicOTBias
