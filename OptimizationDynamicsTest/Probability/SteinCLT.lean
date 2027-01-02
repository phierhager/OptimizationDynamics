/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.SteinCLT

/-! # Tests for Stein's Method CLT and Stein–Chen Poisson Approximation

Instantiates:
1. `stein_lyapunov_iid_scaling` for Rademacher sums (`ρ = 1`): exact `1 / √n` rate.
2. `chenStein_poisson_char` on bounded oscillating test function `g(k) = cos(k)` at `λ = 2`.
3. `bernoulli_poisson_tv_exact` at `p = 1/2`: exact `(1 - e^{-1/2}) / 2 ≤ 1/4`.
4. `leCam_binomial_rate` at `λ = 2`: exact `4 / n → 0`.
5. `dependent_bernoulli_variance_exceeds_poisson` at `p = 1/2, n = 3`: `3/2 < 9/4`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics.Probability.SteinCLT
open scoped NNReal ENNReal

namespace OptimizationDynamicsTest.Probability.SteinCLT

/-- Exact Rademacher (`ρ = 1`) Lyapunov rate `∑_{i=1}^n E[|±1 / √n|³] = 1 / √n`. -/
theorem rademacher_lyapunov_rate {n : ℕ} (hn : 0 < n) :
    ∑ _i : Fin n, (1 : ℝ) / (Real.sqrt (n : ℝ)) ^ 3 = 1 / Real.sqrt (n : ℝ) :=
  stein_lyapunov_iid_scaling hn 1

/-- Concrete Chen–Stein Poisson characterization check on `g(k) = cos(k)` at `λ = 2`. -/
theorem chenStein_cos_rate_two :
    ∫ k : ℕ, chenSteinOp 2 (fun j ↦ Real.cos (j : ℝ)) k ∂(poissonMeasure 2) = 0 :=
  chenStein_poisson_char 2 (fun j ↦ Real.abs_cos_le_one (j : ℝ))

/-- Exact `Bern(1/2)` vs `Poisson(1/2)` total variation distance and Le Cam bound `1/4`. -/
theorem leCam_half_bernoulli :
    (1 / 2 : ℝ) * (|(1 - (1 / 2 : ℝ)) - Real.exp (-(1 / 2 : ℝ))| +
      |(1 / 2 : ℝ) - (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ))| +
      (1 - Real.exp (-(1 / 2 : ℝ)) - (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ)))) =
        (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2 : ℝ))) ∧
    (1 / 2 : ℝ) * (1 - Real.exp (-(1 / 2 : ℝ))) ≤ (1 / 4 : ℝ) := by
  have ⟨h1, h2⟩ := bernoulli_poisson_tv_exact (p := 1 / 2) (by norm_num) (by norm_num)
  exact ⟨h1, by linarith⟩

/-- Concrete `O(1/n)` Binomial-to-Poisson Le Cam rate at `λ = 2`. -/
theorem leCam_binomial_rate_two {n : ℕ} (hn : 0 < n) :
    ∑ _i : Fin n, ((2 : ℝ) / (n : ℝ)) ^ 2 = 4 / (n : ℝ) := by
  rw [leCam_binomial_rate hn 2]; norm_num

/-- Concrete dependent-Bernoulli counterexample (`p = 1/2, n = 3`): `Var(3 B) = 9/4 > 3/2`. -/
theorem dependent_bernoulli_three_half :
    (3 : ℝ) * (1 / 2 : ℝ) < (3 : ℝ) ^ 2 * ((1 / 2 : ℝ) * (1 - 1 / 2)) :=
  dependent_bernoulli_variance_exceeds_poisson (by norm_num) (by norm_num) (by norm_num)

end OptimizationDynamicsTest.Probability.SteinCLT
