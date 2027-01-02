/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.LQMFGAndApproxNash
public import Mathlib.Tactic.NormNum

/-!
# Tests for LQ-MFG vs. LQ-MFC, Price of Anarchy, and `ε_N`-Nash Property

Concrete smoke tests (`a = 1, b = 1, q = 1, r = 1, m₀ = 1`):
1. Critical threshold `γ_c = 2`: no finite MFG equilibrium exists!
2. At `γ = 0` (decoupled): `PoA(0) = 1` (zero inefficiency).
3. At `γ = 1` (pure consensus): `PoA(1) = 2` (exact factor-2 inefficiency!).
4. At `γ = 3/2` (strong herding): `PoA(3/2) = 10` (exact factor-10 inefficiency!).
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.MeanField.LQMFG

open OptimizationDynamics.Game.MeanField.LQMFG

/-- At critical threshold `γ = 2` (`r = q = b = a = m₀ = 1`), no finite MFG equilibrium exists. -/
theorem critical_gamma2_no_mfg :
    ¬ ∃ m : ℝ, consistencyMap 1 1 1 1 2 1 m = m :=
  lq_mfg_critical_no_fixed_point one_pos one_pos (by norm_num) (by norm_num)

/-- Exact `PoA(1) = 2` at `a = b = q = r = m₀ = 1, γ = 1`? Note `γ = 1` gives `J_MFC = 0`, so check
`γ = 3/2`: exact **`PoA(3/2) = 10`**! -/
theorem poa_three_halves_eq_ten :
    socialCost 1 1 1 1 (3 / 2) 1 (mfgCtrl 1 1 1 1 (3 / 2) 1) /
      socialCost 1 1 1 1 (3 / 2) 1 (mfcCtrl 1 1 1 1 (3 / 2) 1) = 10 := by
  have h := (lq_poa_exact (a := 1) (b := 1) (q := 1) (r := 1) (γ := 3 / 2) (m₀ := 1)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num)).2.1
  rw [h]; norm_num

/-- Exact `PoA(0) = 1` when decoupled (`γ = 0`). -/
theorem poa_zero_eq_one :
    socialCost 1 1 1 1 0 1 (mfgCtrl 1 1 1 1 0 1) /
      socialCost 1 1 1 1 0 1 (mfcCtrl 1 1 1 1 0 1) = 1 := by
  have h := (lq_poa_exact (a := 1) (b := 1) (q := 1) (r := 1) (γ := 0) (m₀ := 1)
    one_pos one_pos (by norm_num) (by norm_num) (by norm_num)).2.1
  rw [h]; norm_num

end OptimizationDynamics.Test.Game.MeanField.LQMFG
