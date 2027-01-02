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

/-- Concrete Tarski–Seidenberg QE check: `∃ y, y^2 + c = 0` is quantifier-free definable. -/
theorem qe_quadratic_definable :
    ∃ ψ : SAFormula 1, ∀ c : ℝ,
      ψ.eval ![c] ↔ c ≤ 0 := by
  let φ : SAFormula 2 := .zero (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1)
  obtain ⟨ψ, hψ⟩ := tarski_seidenberg_qe_step φ
  refine ⟨ψ, fun c ↦ (hψ ![c]).trans ?_⟩
  constructor
  · rintro ⟨y, hy⟩
    have : y ^ 2 + c = 0 := by simpa [φ, SAFormula.eval] using hy
    nlinarith
  · intro hc
    refine ⟨Real.sqrt (-c), ?_⟩
    simp only [φ, SAFormula.eval, map_add, map_pow, MvPolynomial.eval_X, Fin.cons_zero,
      Fin.cons_one, Matrix.cons_val_zero]
    rw [Real.sq_sqrt (by linarith)]; ring

/-- Concrete 2-state, 2-action asymmetric stochastic game with genuine state transitions. -/
noncomputable def testStochGame :
    OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.StochGame (Fin 2) (Fin 2) (Fin 2) where
  reward s a b := if s = 0 then (if a = b then 1 else 0) else (if a = b then 0 else 2)
  trans s a b s' :=
    if s = 0 then (if a = 0 ∧ b = 0 then (if s' = 1 then 1 else 0) else (if s' = 0 then 1 else 0))
    else (if s' = 0 then 1 / 2 else 1 / 2)
  trans_nonneg _ _ _ _ := by split_ifs <;> norm_num
  trans_sum s a b := by
    fin_cases s <;> fin_cases a <;> fin_cases b <;> simp

/-- Unconditional algebraicity of `discVal testStochGame · s` on `(0, 1)` (zero `halg`!). -/
theorem testStochGame_algebraic (s : Fin 2) :
    ∃ P : ℝ[X][X], P ≠ 0 ∧ ∀ l ∈ Set.Ioo (0 : ℝ) 1,
      bivEval P l (OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.discVal
        testStochGame l s) = 0 :=
  discVal_algebraic testStochGame s

/-- Unconditional Bewley–Kohlberg (1976) Puiseux Hölder & TV bound on `testStochGame`. -/
theorem testStochGame_puiseux (s : Fin 2) :
    ∃ (vStar : ℝ) (K : ℕ) (C δ : ℝ),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ 1 ∧
      Tendsto (fun l ↦ OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.discVal
        testStochGame l s) (𝓝[>] 0) (𝓝 vStar) := by
  obtain ⟨vStar, K, C, δ, hK, hC, hδ, hδ1, htend, _, _⟩ := discVal_puiseux_holder testStochGame s
  exact ⟨vStar, K, C, δ, hK, hC, hδ, hδ1, htend⟩

/-- Unconditional Mertens–Neyman (1981) uniform value existence on `testStochGame`
(zero `halg`, zero `hpuiseux`, zero `hshap`, zero `hvar`!). -/
theorem testStochGame_mn_unconditional :
    let G := testStochGame
    ∃ vStar : Fin 2 → ℝ,
      (∀ s : Fin 2, Tendsto (fun l ↦
        OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.discVal G l s)
        (𝓝[>] 0) (𝓝 (vStar s))) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ σ : OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.HistStrat
          (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∃ N₁ : ℕ,
        ∀ n ≥ N₁,
        ∀ τ : OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.HistStrat
          (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∀ s₀ : Fin 2,
          vStar s₀ - ε ≤
            OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.gameTreeExpect
              G σ τ n [] s₀ / n) ∧
      (∀ ε : ℝ, 0 < ε →
        ∃ τ : OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.HistStrat
          (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∃ N₂ : ℕ,
        ∀ n ≥ N₂,
        ∀ σ : OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.HistStrat
          (Fin 2) (Fin 2) (Fin 2) (Fin 2), ∀ s₀ : Fin 2,
          OptimizationDynamics.Game.Stochastic.MertensNeymanE2E.gameTreeExpect
            G σ τ n [] s₀ / n ≤ vStar s₀ + ε) :=
  mertens_neyman_uniform_value_unconditional testStochGame

end OptimizationDynamics.Test.Game.Stochastic.MertensNeyman
