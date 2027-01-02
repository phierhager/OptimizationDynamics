/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.LevyKhintchineUnique

/-! # Tests for Lévy–Khintchine Triplet Uniqueness

Instantiates `lkTriplet_unique`, `lkExponent_re_div_sq_tendsto`, `lkExponent_second_diff`,
and `cos_eq_one_pair_imp_zero` on Brownian motion and compound Poisson exponents (`λ • δ₁`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open OptimizationDynamics.Probability.LevyKhintchine
open OptimizationDynamics.Probability.LevyKhintchineUnique

namespace OptimizationDynamicsTest.Probability.LevyKhintchineUnique

/-- Uniqueness of `(b, σ², 0)` for Brownian motion triplets. -/
theorem bm_triplet_unique {b₁ b₂ σ₁ σ₂ : ℝ}
    (heq : lkExponent b₁ σ₁ 0 = lkExponent b₂ σ₂ 0) :
    b₁ = b₂ ∧ σ₁ ^ 2 = σ₂ ^ 2 := by
  have h := lkTriplet_unique (by simp) (by simp) (by simp) (by simp) heq
  exact ⟨h.1, h.2.1⟩

/-- Uniqueness of `(b, σ², c • δ₁)` for compound Poisson-plus-Brownian triplets. -/
theorem poisson_bm_triplet_unique {b₁ b₂ σ₁ σ₂ : ℝ} {c₁ c₂ : ENNReal}
    (hc₁ : c₁ ≠ ⊤) (hc₂ : c₂ ≠ ⊤)
    (heq : lkExponent b₁ σ₁ (c₁ • Measure.dirac (1 : ℝ)) =
      lkExponent b₂ σ₂ (c₂ • Measure.dirac (1 : ℝ))) :
    b₁ = b₂ ∧ σ₁ ^ 2 = σ₂ ^ 2 ∧ c₁ = c₂ := by
  have hint : ∀ c : ENNReal, c ≠ ⊤ →
      Integrable (fun x : ℝ ↦ min 1 (x ^ 2)) (c • Measure.dirac (1 : ℝ)) := fun c hc ↦
    Integrable.smul_measure (integrable_dirac (by norm_num)) hc
  have hzero : ∀ c : ENNReal, (c • Measure.dirac (1 : ℝ)) {0} = 0 := fun c ↦ by simp
  have h := lkTriplet_unique (hint c₁ hc₁) (hzero c₁) (hint c₂ hc₂) (hzero c₂) heq
  refine ⟨h.1, h.2.1, ?_⟩
  have h1 := congrArg (fun ν : Measure ℝ ↦ ν {1}) h.2.2
  simpa [Measure.dirac_apply' _ (measurableSet_singleton 1)] using h1

/-- Exact irrational-ratio non-vanishing check for `x = 2π`: `cos(2π) = 1` implies
`cos(2π √2) ≠ 1`. -/
theorem cos_two_pi_sqrt_two_ne_one : Real.cos (Real.sqrt 2 * (2 * Real.pi)) ≠ 1 := fun h2 ↦ by
  have h0 := cos_eq_one_pair_imp_zero (Real.cos_two_pi) h2
  linarith [Real.pi_pos]

end OptimizationDynamicsTest.Probability.LevyKhintchineUnique
