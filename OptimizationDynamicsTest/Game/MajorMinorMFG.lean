/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.MajorMinorMFG

/-!
# Tests for Stationary Ergodic MFGs and Major–Minor Player MFGs

Smoke tests verifying:
1. Existence and uniqueness of a 2-state congestion ergodic MFG (`cost m s = m s`, `ε = 1`).
2. Unique coupled major–minor equilibrium for a concrete linear-coupling contraction on `ℝ × ℝ`.
3. Exact `O(1/√N)` empirical-distribution `ℓ¹` rate on a 2-state uniform distribution.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.MeanField.MajorMinor

open OptimizationDynamics.Game.MeanField.MajorMinor

/-- Two-state congestion ergodic MFG: `cost m s = m s` is strictly Lasry–Lions monotone. -/
noncomputable def congestionMFG : ErgodicMFG (Fin 2) where
  refKernel _ _ := 1 / 2
  cost m s := m s
  reg := 1
  reg_pos := one_pos
  refKernel_pos _ _ := by norm_num
  refKernel_sum_one _ := by simp

theorem congestionMFG_exists :
    ∃ (lam : ℝ) (u m : Fin 2 → ℝ) (π : Fin 2 → Fin 2 → ℝ),
      IsGeneralErgodicMFGEq congestionMFG lam u m π :=
  ergodicMFG_exists (q := fun _ : Fin 2 ↦ (1 / 2 : ℝ))
    ⟨fun _ ↦ by norm_num, by simp⟩ (fun _ ↦ by norm_num)
    (fun s ↦ continuous_apply s) one_pos

theorem congestionMFG_unique
    {lam₁ lam₂ : ℝ} {u₁ u₂ m₁ m₂ : Fin 2 → ℝ} {π₁ π₂ : Fin 2 → Fin 2 → ℝ}
    (h1 : IsGeneralErgodicMFGEq congestionMFG lam₁ u₁ m₁ π₁)
    (h2 : IsGeneralErgodicMFGEq congestionMFG lam₂ u₂ m₂ π₂) :
    m₁ = m₂ ∧ (∀ s, π₁ s = π₂ s) ∧ lam₁ = lam₂ :=
  generalErgodicMFG_unique_of_monotone congestionMFG
    (fun m₁ _ m₂ _ ↦ Finset.sum_nonneg fun s _ ↦ by
      change 0 ≤ (m₁ s - m₂ s) * (m₁ s - m₂ s); exact mul_self_nonneg _)
    (fun m₁ _ m₂ _ h0 ↦ by
      funext s
      have hs : (m₁ s - m₂ s) * (m₁ s - m₂ s) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp h0 s (Finset.mem_univ s)
      linarith [mul_self_eq_zero.mp hs])
    h1 h2

/-- Concrete weakly-coupled major–minor contraction on `ℝ × ℝ`:
`BR₀(x, m) = (1/4) m + 1`, `BRₘ(x, m) = (1/4) x`. -/
theorem linear_majorMinor_existsUnique :
    ∃! p : ℝ × ℝ, ((1 / 4 : ℝ) * p.2 + 1 = p.1) ∧ ((1 / 4 : ℝ) * p.1 = p.2) :=
  majorMinor_existsUnique_of_contraction
    (BR₀ := fun _ m ↦ (1 / 4 : ℝ) * m + 1)
    (BRₘ := fun x _ ↦ (1 / 4 : ℝ) * x)
    (L₀₀ := 0) (L₀ₘ := 1 / 4) (Lₘ₀ := 1 / 4) (Lₘₘ := 0)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ m m' ↦ by
      simp only [Real.dist_eq, zero_mul, zero_add]
      rw [show (1 / 4 * m + 1) - (1 / 4 * m' + 1) = (1 / 4 : ℝ) * (m - m') by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)])
    (fun x x' _ _ ↦ by
      simp only [Real.dist_eq, zero_mul, add_zero]
      rw [show (1 / 4 : ℝ) * x - (1 / 4 : ℝ) * x' = (1 / 4 : ℝ) * (x - x') by ring,
        abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)])
    (by norm_num) (by norm_num) (by norm_num)

/-- Concrete `N = 100` empirical-measure `ℓ¹` rate on a 2-state uniform distribution. -/
theorem uniform2_empDist_rate :
    ∑ X : Fin 100 → Fin 2, prodProb (fun _ ↦ (1 / 2 : ℝ)) X *
      (∑ s : Fin 2, |empDist X s - 1 / 2|) ≤ Real.sqrt (2 / 100) := by
  simpa using empDist_l1_expectation_le (S := Fin 2) (N := 100) (by norm_num)
    (m := fun _ ↦ (1 / 2 : ℝ)) ⟨fun _ ↦ by norm_num, by simp⟩

end OptimizationDynamics.Test.Game.MeanField.MajorMinor
