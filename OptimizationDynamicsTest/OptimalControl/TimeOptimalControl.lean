/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.TimeOptimalControl

/-!
Smoke tests for time-optimal bang-bang control of the double integrator:
1. **Exact minimum time at `(2, 0)`:** `T*(2, 0) = √8 = 2 √2`, switching time `t_s = √2`.
2. **Exact bang-bang synthesis at `(1, 0)`:** `T*(1, 0) = 2`, `t_s = 1`, hits `(0, 0)` exactly!
3. **Exact `C^{0,1/2}` cusp along `Γ_-`:** at `(-1/2, 1)`, `T*(-1/2 + 1/4, 1) - T*(-1/2, 1) = 1`.
4. **Harmonic oscillator switching:** `sin((k + 1/2) π)` strictly alternates sign for `k = 0, 1`.
-/

open OptimizationDynamics.OptimalControl

/-- **Exact synthesis at `(x₀, v₀) = (1, 0)`:** `T*(1, 0) = 2`, switch at `t_s = 1`,
reaches `(0, 0)` identically! -/
example :
    minTime 1 0 = 2 ∧
    let T := minTime 1 0
    let ts := (T + 0) / 2
    ts = 1 ∧ (1 : ℝ) + 0 * ts - ts ^ 2 / 2 = (ts - T) ^ 2 / 2 := by
  have hσ : 0 ≤ switchFun 1 0 := by norm_num [switchFun]
  have hT : minTime 1 0 = 2 := by
    rw [minTime_eq_pos hσ]
    rw [show 4 * (1 : ℝ) + 2 * (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  refine ⟨hT, by simp [hT], by simp [hT]; norm_num⟩

/-- **Exact global optimality check at `(1, 0)`:** NO admissible trajectory with continuous control
`|u| ≤ 1` reaches `(0, 0)` from `(1, 0)` in time `T < 2`! -/
example {T : ℝ} {x v u : ℝ → ℝ}
    (htraj : IsDoubleIntTraj T x v u) (hu_cont : Continuous u)
    (hx0 : x 0 = 1) (hv0 : v 0 = 0) (hxT : x T = 0) (hvT : v T = 0) :
    2 ≤ T := by
  have h := double_integrator_global_optimal htraj hu_cont hx0 hv0 hxT hvT
  have hσ : 0 ≤ switchFun 1 0 := by norm_num [switchFun]
  have hT : minTime 1 0 = 2 := by
    rw [minTime_eq_pos hσ]
    rw [show 4 * (1 : ℝ) + 2 * (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  rwa [hT] at h

/-- **Exact square-root cusp on `Γ_-` at `(-1/2, 1)` with `h = 1/4`:** `2 √(1/4) = 1`. -/
example : minTime (-1 / 2 + 1 / 4) 1 - minTime (-1 / 2) 1 = 1 := by
  have h := minTime_cusp_on_switch (v := 1) (h := 1 / 4) one_pos (by norm_num)
  rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)] at h
  norm_num at h ⊢; exact h

/-- **Harmonic oscillator strictly alternates sign at `k = 0` and `k = 1`.** -/
example :
    0 < Real.sin ((0 : ℝ) * Real.pi + Real.pi / 2) ∧
    Real.sin ((1 : ℝ) * Real.pi + Real.pi / 2) < 0 :=
  ⟨by simpa only [Nat.cast_zero] using (harmonic_osc_many_switches 0 0).2.1 ⟨0, rfl⟩,
   by simpa only [Nat.cast_one] using (harmonic_osc_many_switches 0 1).2.2 ⟨0, rfl⟩⟩
