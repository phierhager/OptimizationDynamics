/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanUniform

/-!
# Tests for Real-Algebraic Puiseux Regularity & Mertens–Neyman Uniform Value

Concrete checks:
1. Puiseux expansion `v(λ) = 1/2 + 2 √λ` (`M = 2, p = 1`) satisfies `|v(λ) - v(μ)| ≤ 2 |√λ - √μ|`.
2. Exact `1/2`-Puiseux step variation bound at `M = 2, L = 4`.
3. Nontrivial singular algebraic branch `v(l) = √l` satisfying `v^2 - l = 0`:
   `real_algebraic_puiseux_holder` proves existence of limit, `1/K`-Puiseux Hölder regularity,
   and finite total variation unconditionally!
4. Vigeral (2013) value has total variation `≥ 10` on `100` disjoint intervals in `(0, 1/100]`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.Stochastic.MertensNeyman

open Filter Topology Polynomial
open scoped Polynomial
open OptimizationDynamics.Game.Stochastic.MertensNeyman

/-- Concrete Puiseux Hölder verification for `v(λ) = 1/2 + 2 √λ`. -/
theorem sqrt_puiseux_holder {lam μ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |(1 / 2 + 2 * lam ^ ((1 : ℝ) / 2)) - (1 / 2 + 2 * μ ^ ((1 : ℝ) / 2))| ≤
      2 * |lam ^ ((1 : ℝ) / 2) - μ ^ ((1 : ℝ) / 2)| := by
  have h := puiseux_sum_holder (K := 1) (1 / 2) ![2] ![1] (M := 2) (by norm_num)
    hlam0 hlam1 hμ0 hμ1
  simpa using h

/-- Concrete step variation bound at `M = 2, L = 4`. -/
theorem step_var_m2_l4 {z₁ z₂ : ℝ} (hz₁ : 4 ≤ z₁) (hz₂ : 4 ≤ z₂) :
    |z₁ ^ (-(1 / 2 : ℝ)) - z₂ ^ (-(1 / 2 : ℝ))| ≤
      (1 / 2 : ℝ) * (4 : ℝ) ^ (-(1 + 1 / 2 : ℝ)) * |z₁ - z₂| :=
  puiseux_rpow_step_bound (M := 2) (L := 4) (by norm_num) (by norm_num) hz₁ hz₂

/-- Genuine singular real-algebraic branch check on `Y^2 - X = 0`, `v(l) = √l` on `(0, 1)`. -/
theorem sqrt_algebraic_branch_puiseux :
    ∃ (vStar : ℝ) (K : ℕ) (C δ : ℝ),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
      Tendsto Real.sqrt (𝓝[>] 0) (𝓝 vStar) ∧
      (∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
        |Real.sqrt l - Real.sqrt μ| ≤ C * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))|) := by
  let P : ℝ[X][X] := X ^ 2 - C Polynomial.X
  have hP_ne : P ≠ 0 := by
    intro h
    have := congrArg (fun R : ℝ[X][X] ↦ R.coeff 2) h
    simp [P] at this
  have hcont : ContinuousOn Real.sqrt (Set.Ioo 0 1) :=
    Real.continuous_sqrt.continuousOn
  have hbd : ∀ l ∈ Set.Ioo (0 : ℝ) 1, |Real.sqrt l| ≤ 1 := fun l hl ↦ by
    rw [abs_of_nonneg (Real.sqrt_nonneg l)]
    exact Real.sqrt_le_one.mpr hl.2.le
  have heq : ∀ l ∈ Set.Ioo (0 : ℝ) 1, bivEval P l (Real.sqrt l) = 0 := fun l hl ↦ by
    simp [P, Real.sq_sqrt hl.1.le]
  obtain ⟨vStar, K, C, δ, hK, hC, hδ, hδle, hvStar, hhold, _⟩ :=
    real_algebraic_puiseux_holder hP_ne zero_lt_one hcont hbd heq
  exact ⟨vStar, K, C, δ, hK, hC, hδ, hδle, hvStar, hhold⟩

/-- Vigeral (2013) has total variation `≥ 10` on `100` disjoint subintervals of `(0, 1/100]`. -/
theorem vigeral_tv_ge_ten :
    (10 : ℝ) ≤ ∑ k ∈ Finset.range 100,
      |vigeralVal (Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi))) -
       vigeralVal (Real.exp (-((2 * (k : ℝ) + 7 / 2) * Real.pi)))| := by
  have h := (vigeral_unbounded_variation 100).2
  norm_num at h; exact h

end OptimizationDynamics.Test.Game.Stochastic.MertensNeyman
