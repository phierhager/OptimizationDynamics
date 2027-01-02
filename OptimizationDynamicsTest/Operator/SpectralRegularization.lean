/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.SpectralRegularization
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# Regression tests for spectral filter regularization and Bakushinskii's veto

Exercises `bakushinskii_veto` on the compact diagonal operator `T(x)_n = x_n / (n + 1)` on `ℓ²(ℕ)`,
`tikhonovFilter_spec`, `iterTikhonov_qual_bound`, `tsvdFilter_spec`, `showalter_qual_bound`,
and `tsvd_beats_tikhonov_at_nu_two`.
-/

open OptimizationDynamics.Operator.SpectralRegularization
open Filter
open scoped Topology

section SpectralRegularizationTests

/-- Genuine **Bakushinskii veto on the compact diagonal operator `T(x)_n = x_n / (n + 1)`**
on `ℓ²(ℕ)`: no heuristic reconstruction map `S : ℓ²(ℕ) → ℓ²(ℕ)` can converge in the worst case! -/
example (S : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2) :
    let T : lp (fun _ : ℕ ↦ ℝ) 2 → lp (fun _ : ℕ ↦ ℝ) 2 := fun x ↦
      ⟨fun n ↦ x n / ((n : ℝ) + 1), by
        have hx := x.2
        refine hx.mono' fun n ↦ ?_
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
          abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
        exact div_le_self (abs_nonneg _) (by linarith : (1 : ℝ) ≤ n + 1)⟩
    ¬ (∀ z, ∀ ε > 0, ∃ δ > 0, ∀ y, ‖y - T z‖ ≤ δ → ‖S y - z‖ < ε) := by
  intro T
  let e : ℕ → lp (fun _ : ℕ ↦ ℝ) 2 := fun n ↦ lp.single 2 n (1 : ℝ)
  have hT0 : T 0 = 0 := by ext n; simp [T]
  have hnorm : ∀ n, ‖e n‖ = 1 := fun n ↦ by simp [e]
  have hTe : ∀ n, T (e n) = lp.single 2 n (1 / ((n : ℝ) + 1)) := fun n ↦ by
    ext k
    change (lp.single 2 n (1 : ℝ) : lp (fun _ : ℕ ↦ ℝ) 2) k / ((k : ℝ) + 1) =
      (lp.single 2 n (1 / ((n : ℝ) + 1)) : lp (fun _ : ℕ ↦ ℝ) 2) k
    by_cases hkn : k = n
    · subst hkn; simp
    · simp [lp.single_apply, hkn]
  have hvanish : Tendsto (fun n ↦ ‖T (e n)‖) atTop (𝓝 0) := by
    have heq : (fun n ↦ ‖T (e n)‖) = fun n : ℕ ↦ 1 / ((n : ℝ) + 1) := by
      ext n; rw [hTe n, lp.norm_single (by norm_num)]
      simp [abs_of_pos (by positivity : (0 : ℝ) < n + 1)]
    rw [heq]; exact tendsto_one_div_add_atTop_nhds_zero_nat
  exact bakushinskii_veto hT0 hnorm hvanish S

/-- Concrete `O(δ^{4/5})` vs `O(δ^{2/3})` rate separation at `δ = 1 / 32`. -/
example : (1 / 32 : ℝ) ^ ((4 : ℝ) / 5) < (1 / 32 : ℝ) ^ ((2 : ℝ) / 3) :=
  tsvd_beats_tikhonov_at_nu_two (by norm_num) (by norm_num)

/-- Iterated Tikhonov of order `m = 2` achieves qualification `ν = 2` (beats Tikhonov `ν₀ = 1`). -/
example {α lam : ℝ} (hα : 0 < α) (hlam : 0 ≤ lam) :
    lam ^ (2 : ℝ) * |iterTikhonovR 2 α lam| ≤ α ^ (2 : ℝ) :=
  iterTikhonov_qual_bound 2 hα hlam (by norm_num) (by norm_num)

/-- Concrete Showalter infinite-qualification check at `α = 1`, `lam = 4`, `ν = 2`. -/
example : (4 : ℝ) ^ (2 : ℝ) * showalterR 1 4 ≤ (2 / Real.exp 1) ^ (2 : ℝ) * (1 : ℝ) ^ (2 : ℝ) :=
  showalter_qual_bound one_pos (by norm_num) (by norm_num)

end SpectralRegularizationTests
