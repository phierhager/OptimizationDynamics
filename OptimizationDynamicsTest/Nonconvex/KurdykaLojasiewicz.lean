/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Nonconvex.KurdykaLojasiewicz

/-!
Smoke tests for the Kurdyka–Łojasiewicz (KL) inequality and convergence rates:
1. **Attouch–Bolte–Svaiter finite-length telescoping bound** on geometric steps `d k = (1/2)^k`.
2. **Exact quartic KL identity** `|x³| = 4^{3/4} (x⁴ / 4)^{3/4}` at `x = 2` (`8 = 8`).
3. **Classic non-KL counterexample** `f(x) = e^{-1/x²}` fails KL at `θ = 1/2, c = 1`.
-/

open OptimizationDynamics.Nonconvex

/-- **Exact quartic KL identity at `x = 2`:** `|2³| = 4^{3/4} * (2⁴ / 4)^{3/4}`. -/
example : |(2 : ℝ) ^ 3| = (4 : ℝ) ^ (3 / 4 : ℝ) * ((2 : ℝ) ^ 4 / 4) ^ (3 / 4 : ℝ) :=
  quartic_kl_three_fourths 2

/-- **Non-KL counterexample at `θ = 1/2, c = 1`:** `e^{-1/x²}` violates the Łojasiewicz
inequality near `x = 0`. -/
example :
    ∃ x : ℝ, 0 < x ∧
      HasDerivAt (fun s : ℝ ↦ Real.exp (-(1 / s ^ 2)))
        ((2 / x ^ 3) * Real.exp (-(1 / x ^ 2))) x ∧
      (2 / x ^ 3) * Real.exp (-(1 / x ^ 2)) < 1 * Real.exp (-(1 / x ^ 2)) ^ (1 / 2 : ℝ) :=
  exp_neg_inv_sq_not_kl (by norm_num) one_pos

/-- **Attouch–Bolte–Svaiter finite-length telescope** for `d k = (1/2)^k` and `ψ k = (1/2)^k`. -/
example (N : ℕ) :
    (∑ k ∈ Finset.range N, (1 / 2 : ℝ) ^ (k + 1)) ≤ 1 + 1 * (1 - (1 / 2 : ℝ) ^ N) := by
  have h := abs_kl_finite_length (d := fun k ↦ (1 / 2 : ℝ) ^ k)
    (ψ := fun k ↦ (1 / 2 : ℝ) ^ k) (C := 1)
    (fun k ↦ by positivity)
    (fun k ↦ by
      have hp : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
      have h1 : (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2) ^ k := by ring
      linarith) N
  simpa using h

/-- **Exact exponential decay** for the PL ODE `r'(t) = -r(t)` at `c = 1, T = 2`. -/
example : Real.exp (-2) ≤ Real.exp 0 * Real.exp (-(2 / (1 : ℝ) ^ 2)) := by
  have h := kl_pl_linear_decay (r := fun t ↦ Real.exp (-t)) (r' := fun t ↦ -Real.exp (-t))
    (c := 1) (T := 2) one_pos (by norm_num)
    (fun t _ ↦ by
      have h := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg
      exact (by ring : Real.exp (-t) * -1 = -Real.exp (-t)) ▸ h)
    (fun t _ ↦ by norm_num)
  simp
