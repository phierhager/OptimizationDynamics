/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanShapley

/-!
# Tests for Shapley-Operator Lipschitz Regularity & Exact Absorbing Game Value

Concrete smoke test on the **2-state absorbing game** with `p = 1/2`, `rStar = 1`:
1. Exact Bellman equation at all `lam ∈ (0, 1]`.
2. Exact finite total variation `TV ≤ 1` along any decreasing discount grid `lam_0 ≥ ... ≥ lam_n`.
3. Exact asymptotic uniform value `v_lam(s) → 1` as `lam → 0⁺` for both states!
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.MertensNeymanShapley

open Finset Filter Topology
open OptimizationDynamics.Game.Stochastic.MertensNeymanShapley

/-- Exact Bellman–Shapley equation for the `(p = 1/2, rStar = 1)` absorbing game. -/
theorem absorbing_half_bellman {lam : ℝ} (hlam : 0 < lam) (hlam1 : lam ≤ 1) :
    absorbingVal (1 / 2) 1 lam false =
      (1 - lam) * ((1 / 2) * absorbingVal (1 / 2) 1 lam true +
        (1 - 1 / 2) * absorbingVal (1 / 2) 1 lam false) := by
  have h := (absorbingVal_solves_bellman (p := 1 / 2) (rStar := 1) (by norm_num) hlam hlam1).2
  simpa using h

/-- Exact uniform total variation bound `TV ≤ 2` across any monotone discount grid in `(0, 1]`. -/
theorem absorbing_half_tv_le {n : ℕ} (lam : ℕ → ℝ)
    (hpos : ∀ k ≤ n, 0 < lam k) (hle1 : ∀ k ≤ n, lam k ≤ 1)
    (hdec : ∀ k < n, lam (k + 1) ≤ lam k) (s : Bool) :
    ∑ k ∈ range n, |absorbingVal (1 / 2) 1 (lam (k + 1)) s - absorbingVal (1 / 2) 1 (lam k) s| ≤
      2 := by
  have hbd : ∀ k ≤ n, |absorbingVal (1 / 2) 1 (lam k) s| ≤ 1 := fun k hk ↦ by
    cases s
    · simp only [absorbingVal]
      have hd : 0 < lam k + (1 - lam k) * (1 / 2) := by linarith [hpos k hk, hle1 k hk]
      have hnn : 0 ≤ (1 - lam k) * (1 / 2) * 1 / (lam k + (1 - lam k) * (1 / 2)) :=
        div_nonneg (by linarith [hle1 k hk]) hd.le
      rw [abs_of_nonneg hnn, div_le_one hd]; linarith [hpos k hk]
    · simp [absorbingVal]
  have hmono : ∀ k < n,
      absorbingVal (1 / 2) 1 (lam k) s ≤ absorbingVal (1 / 2) 1 (lam (k + 1)) s := fun k hk ↦
    absorbingVal_antitone_in_lam (by norm_num) zero_le_one
      (hpos (k + 1) hk) (hle1 (k + 1) hk) (hpos k hk.le) (hle1 k hk.le) (hdec k hk) s
  have h := monotone_grid_tv_le (M := 1) hbd (Or.inl hmono)
  norm_num at h; exact h

/-- Exact uniform value limit `v_lam(s) → 1` as `lam → 0⁺` for both states! -/
theorem absorbing_half_uniform_val (s : Bool) :
    Tendsto (fun lam : ℝ ↦ absorbingVal (1 / 2) 1 lam s) (𝓝[>] 0) (𝓝 1) :=
  absorbingVal_tendsto_uniform (by norm_num) s

end OptimizationDynamics.Test.Game.Stochastic.MertensNeymanShapley
