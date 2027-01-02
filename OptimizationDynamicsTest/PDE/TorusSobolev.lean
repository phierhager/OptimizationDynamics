/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.TorusSobolev

/-!
# Regression tests for torus Fourier Sobolev spaces and 2D Dirichlet sine-series regularity

Exercises `torusEmbed_comp`, `torusEllipticOp_eq_reaction_sub_div_grad`,
`torusElliptic_regularity`, `torusEmbed_compact`, and `torus_box_h2_dirichlet_sine`.
-/

open OptimizationDynamics.PDE.Elliptic

section TorusTests

/-- On the 2-torus `𝕋²`, the operator `-2 ∂₀² - 3 ∂₁² + 1` is an isomorphism
`H^2(𝕋²) ≃L[ℝ] L²(𝕋²)` with inverse operator norm at most `1`. -/
example :
    let κ : Fin 2 → ℝ := ![2, 3]
    ∃ e : TorusHs 2 (0 + 2) ≃L[ℝ] TorusHs 2 0,
      (e : TorusHs 2 (0 + 2) →L[ℝ] TorusHs 2 0) = torusEllipticOp 2 κ 1 0 ∧
      ‖(e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 (0 + 2))‖ ≤ 1 := by
  intro κ
  have hκ : ∀ i : Fin 2, (2 : ℝ) ≤ κ i := by
    intro i; fin_cases i <;> norm_num [κ]
  obtain ⟨e, he, hbd⟩ := torusElliptic_regularity 2 (by norm_num : (0 : ℝ) < 2) hκ
    (by norm_num : (0 : ℝ) < 1) 0
  refine ⟨e, he, hbd.trans ?_⟩
  norm_num

/-- Functoriality and compactness of `torusEmbed` on `𝕋³` from `H^2` into `H^1`. -/
example (R : ℝ) :
    IsCompact (closure (torusEmbed 3 (by norm_num : (1 : ℝ) ≤ 2) ''
      Metric.closedBall (0 : TorusHs 3 2) R)) :=
  torusEmbed_compact 3 (by norm_num : (1 : ℝ) < 2) R

/-- Exact algebraic decomposition `-Δ u + u = u - ∂₀² u - ∂₁² u` on `𝕋²`. -/
example (u : TorusHs 2 2) :
    torusEllipticOp 2 (fun _ ↦ 1) 1 0 u =
      (1 : ℝ) • torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 0 + 2) u -
        ∑ i : Fin 2, (1 : ℝ) • torusPartial 2 i 0 (torusPartial 2 i (0 + 1) u) :=
  torusEllipticOp_eq_reaction_sub_div_grad 2 (fun _ ↦ 1) 1 0 u

/-- Pure Poisson equation (`c₀ = 0`) on the unit square `(0, 1)²` enjoys `H²` sine-series
regularity via the positive Dirichlet Poincaré eigenvalue `λ₁ = 2π²`. -/
example :
    let a : Fin 2 → ℝ := fun _ ↦ 0
    let b : Fin 2 → ℝ := fun _ ↦ 1
    let lam1 : ℝ := ∑ j : Fin 2, (Real.pi / (b j - a j)) ^ 2
    ∃ e : SineHs2D a b (0 + 2) ≃L[ℝ] SineHs2D a b 0,
      (e : SineHs2D a b (0 + 2) →L[ℝ] SineHs2D a b 0) = sineEllipticOp2D a b (fun _ ↦ 1) 0 0 ∧
      ‖(e.symm : SineHs2D a b 0 →L[ℝ] SineHs2D a b (0 + 2))‖ ≤
        max (1 : ℝ)⁻¹ ((1 + lam1) / (0 + 1 * lam1)) := by
  intro a b lam1
  exact torus_box_h2_dirichlet_sine a b (fun _ ↦ zero_lt_one)
    one_pos (fun _ ↦ le_rfl) le_rfl 0

end TorusTests
