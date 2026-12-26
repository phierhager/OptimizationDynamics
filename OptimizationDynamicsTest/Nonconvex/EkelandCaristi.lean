/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.EkelandCaristi

/-!
Smoke tests for Ekeland's variational principle, Caristi–Clarke, Takahashi, and counterexamples:
1. **Ekeland approximate critical point on `f(x) = e^{-x}`** (no minimizer, yet `|f'(x*)| ≤ √ε`!).
2. **Banach contraction via Caristi** on `T(x) = x / 2` over `ℝ`.
3. **Sharp completeness counterexample** on `(0, 1]` and **l.s.c. counterexample** on `[0, 1]`.
-/

open OptimizationDynamics.Nonconvex

/-- **Ekeland approximate critical point on `f(x) = e^{-x}`** (no global minimizer!). -/
example :
    ∃ xstar : ℝ, Real.exp (-xstar) ≤ sInf (Set.range fun x : ℝ ↦ Real.exp (-x)) + 1 / 4 ∧
      ‖fderiv ℝ (fun x : ℝ ↦ Real.exp (-x)) xstar‖ ≤ 1 / 2 := by
  have h := ekeland_approx_critical_point (f := fun x : ℝ ↦ Real.exp (-x))
    (Real.differentiable_exp.comp differentiable_id.neg)
    ⟨0, by rintro _ ⟨x, rfl⟩; exact (Real.exp_pos _).le⟩
    (by norm_num : (0 : ℝ) < 1 / 4)
  have hsr : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rwa [hsr] at h

/-- **Banach fixed point via Caristi** for `T(x) = x / 2 + 1`. -/
example : ∃ xstar : ℝ, xstar / 2 + 1 = xstar :=
  banach_of_caristi (T := fun x : ℝ ↦ x / 2 + 1) (c := 1 / 2)
    (by norm_num) (by norm_num) fun x y ↦ by
      rw [Real.dist_eq, Real.dist_eq, show (x / 2 + 1) - (y / 2 + 1) = (x - y) / 2 by ring,
        abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith

/-- **Completeness counterexample** on `(0, 1]` for `c = 1/2`. -/
example : ∀ xstar ∈ Set.Ioc (0 : ℝ) 1,
    ∃ x ∈ Set.Ioc (0 : ℝ) 1, x ≠ xstar ∧ x < xstar - (1 / 2) * |x - xstar| :=
  ekeland_incomplete_counterexample (by norm_num)

/-- **Lower-semicontinuity counterexample** on compact `[0, 1]` for `c = 1/2`. -/
example : ∀ xstar ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ Set.Icc (0 : ℝ) 1, x ≠ xstar ∧
    (if x = 0 then (1 : ℝ) else x) < (if xstar = 0 then 1 else xstar) - (1 / 2) * |x - xstar| :=
  (ekeland_non_lsc_counterexample (c := 1 / 2) (by norm_num)).2
