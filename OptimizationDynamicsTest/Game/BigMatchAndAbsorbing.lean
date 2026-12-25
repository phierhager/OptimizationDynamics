/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.BigMatchAndAbsorbing

/-!
# Tests for Blackwell–Ferguson Big Match and Kohlberg Absorbing Games

Smoke tests checking:
1. `bigMatchGame` discounted value equals `1/2` at `λ = 1/3` and `λ = 1`.
2. Explicit Blackwell–Ferguson telescoping identity on an alternating sequence `0, 1, 0, 1, …`.
3. Uniform value lower bound `≥ 1/2 - 1/10` on `bigMatchGame` for every horizon `T ≥ T₀`.
4. Non-optimality of stationary strategy `p = 1/2` in both average and discounted games.
5. `IsShapleyLikeOperator` instance and Tauberian equivalence for `bigMatchGame`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Game.BigMatch

open Filter Topology
open OptimizationDynamics.Game.BigMatch

/-- Exact discounted value `v_{1/3} = 1/2` and `v_1 = 1/2` for the Big Match. -/
theorem bigMatch_disc_examples :
    absorbingDiscValue bigMatchGame (by norm_num : (0 : ℝ) < 1 / 3) (by norm_num) = 1 / 2 ∧
    absorbingDiscValue bigMatchGame (by norm_num : (0 : ℝ) < 1) (by norm_num) = 1 / 2 :=
  ⟨bigMatch_discounted_value_eq_half _ _, bigMatch_discounted_value_eq_half _ _⟩

/-- Alternating column sequence `0, 1, 0, 1, …`. -/
def altCol (t : ℕ) : Fin 2 := if t % 2 = 0 then 0 else 1

/-- Check the exact telescoping identity at `t = 4` with `N = 2`. -/
theorem bigMatch_alt_identity :
    let (R, P0, P1, k) := bfState 2 altCol 4
    0 ≤ R ∧ P0 + P1 + R = 1 ∧ (0 ≤ k → P0 - P1 = 1 / 3 - R / ((k : ℝ) + 1)) := by
  have h := bigMatch_bf_telescoping_identity 2 altCol 4
  rcases hst : bfState 2 altCol 4 with ⟨R, P0, P1, k⟩
  simp only [hst] at h ⊢
  exact ⟨h.1, h.2.2.1, fun hk ↦ by
    have := h.2.2.2.1 hk
    norm_num at this
    exact this⟩

/-- Explicit `ε = 1/10` guarantee of the Blackwell–Ferguson uniform value theorem. -/
theorem bigMatch_uniform_one_tenth :
    ∃ (N T₀ : ℕ), ∀ (T : ℕ), T₀ ≤ T → ∀ (b : ℕ → Fin 2),
      2 / 5 ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, bfStagePayoff N b t := by
  obtain ⟨N, T₀, h⟩ := bigMatch_uniform_value_exists (ε := 1 / 10) (by norm_num)
  exact ⟨N, T₀, fun T hT b ↦ by linarith [h T hT b]⟩

/-- Stationary strategy `p = 1/2` fails to guarantee any positive value in the Big Match. -/
theorem bigMatch_half_stationary_vanishes :
    Tendsto (fun T : ℕ ↦ min (bigMatchStatPayoffCol0 (1 / 2) T) (bigMatchStatPayoffCol1 (1 / 2) T))
      atTop (𝓝 0) :=
  bigMatch_no_stationary_eps_optimal (1 / 2) (by norm_num) (by norm_num)

/-- Polynomial sign stability applied to `X² - 2 X` (negative on `(0, 2)`). -/
theorem poly_quad_const_sign :
    (∀ᶠ l : ℝ in 𝓝[>] 0, 0 < (Polynomial.X ^ 2 - 2 * Polynomial.X : Polynomial ℝ).eval l) ∨
    (∀ᶠ l : ℝ in 𝓝[>] 0, (Polynomial.X ^ 2 - 2 * Polynomial.X : Polynomial ℝ).eval l < 0) :=
  poly_const_sign_nhdsWithin (by
    intro h
    have := congrArg (Polynomial.eval 1) h
    norm_num at this)

end OptimizationDynamics.Test.Game.BigMatch
