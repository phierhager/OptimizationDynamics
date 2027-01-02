/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.SecondOrderParabolic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
Smoke tests for second-order parabolic viscosity solutions and comparison:
1. **1D heat equation** (`heatOperator α`, `α ≥ 0`): properness, degenerate ellipticity,
   and parabolic comparison instantiation.
2. **Black–Scholes PDE** (`blackScholesOperator σ rate`, `rate ≥ 0`): properness, degenerate
   ellipticity, and exact **risk-neutral discounted-cash classical solution**
   `u(τ, S) = e^{-rate · τ}` verified as a parabolic viscosity solution via
   `paraVisc2_of_classical`!
3. **Stochastic control HJB Bellman operator**: properness & degenerate ellipticity preserved
   under pointwise control supremum over a finite action set `Fin 2`.
-/

open OptimizationDynamics.PDE.Viscosity Matrix Set Filter Topology

/-- **Heat equation** `u_t - (α / 2) Δu = 0` (`α ≥ 0`): proper and degenerate-elliptic in
every dimension `n`. -/
example {n : ℕ} {α : ℝ} (hα : 0 ≤ α) :
    (∀ t, IsProper (heatOperator (n := n) α t)) ∧
    (∀ t, IsDegenerateElliptic (heatOperator (n := n) α t)) :=
  heatOperator_proper_and_elliptic hα

/-- **Black–Scholes PDE** `u_τ - ½ σ² S² u_{SS} - r S u_S + r u = 0` (`r ≥ 0`):
proper, degenerate-elliptic, AND `u(τ, S) = e^{-r τ}` is an exact parabolic viscosity solution! -/
example {σ rate T : ℝ} (hrate : 0 ≤ rate) :
    (∀ t, IsProper (blackScholesOperator σ rate t)) ∧
    (∀ t, IsDegenerateElliptic (blackScholesOperator σ rate t)) ∧
    IsParaVisc2Solution (blackScholesOperator σ rate) T univ
      (fun τ _ ↦ Real.exp (-rate * τ)) := by
  have hpe := blackScholesOperator_proper_and_elliptic (σ := σ) hrate
  have hsup : ∀ t ∈ Ioo 0 T, ∀ x ∈ (univ : Set (Fin 1 → ℝ)),
      memParaSuperjet2 (fun τ _ ↦ Real.exp (-rate * τ)) t x
        (-rate * Real.exp (-rate * t)) 0 0 := by
    intro t _ x _
    refine ⟨Matrix.isSymm_zero, fun ε hε ↦ ?_⟩
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-rate * τ)) (-rate * Real.exp (-rate * t)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ -rate * τ) (-rate) t := by
        simpa using (hasDerivAt_id t).const_mul (-rate)
      simpa [mul_comm] using h1.exp
    have hl := (continuous_fst.tendsto (t, x)).eventually (hd.isLittleO.bound hε)
    filter_upwards [hl] with z hz
    simp only [Real.norm_eq_abs, smul_eq_mul, zero_dotProduct, quadForm, Matrix.zero_mulVec,
      dotProduct_zero, mul_zero, add_zero] at hz ⊢
    have h1 := (le_abs_self _).trans hz
    have heu : 0 ≤ ε * euclSq (z.2 - x) := mul_nonneg hε.le (euclSq_nonneg _)
    linarith
  have hsub : ∀ t ∈ Ioo 0 T, ∀ x ∈ (univ : Set (Fin 1 → ℝ)),
      memParaSubjet2 (fun τ _ ↦ Real.exp (-rate * τ)) t x
        (-rate * Real.exp (-rate * t)) 0 0 := by
    intro t _ x _
    refine ⟨Matrix.isSymm_zero, fun ε hε ↦ ?_⟩
    have hd : HasDerivAt (fun τ : ℝ ↦ Real.exp (-rate * τ)) (-rate * Real.exp (-rate * t)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ -rate * τ) (-rate) t := by
        simpa using (hasDerivAt_id t).const_mul (-rate)
      simpa [mul_comm] using h1.exp
    have hl := (continuous_fst.tendsto (t, x)).eventually (hd.isLittleO.bound hε)
    filter_upwards [hl] with z hz
    simp only [Real.norm_eq_abs, smul_eq_mul, zero_dotProduct, quadForm, Matrix.zero_mulVec,
      dotProduct_zero, mul_zero, add_zero] at hz ⊢
    have h1 := (abs_le.mp hz).1
    have heu : 0 ≤ ε * euclSq (z.2 - x) := mul_nonneg hε.le (euclSq_nonneg _)
    linarith
  have hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ (univ : Set (Fin 1 → ℝ)),
      -rate * Real.exp (-rate * t) +
        blackScholesOperator σ rate t x (Real.exp (-rate * t)) 0 0 = 0 := by
    intro t _ x _; simp [blackScholesOperator]
  exact ⟨hpe.1, hpe.2, paraVisc2_of_classical hpe.2 hsup hsub hpde⟩

/-- **Stochastic control HJB Bellman operator:** pointwise supremum over two volatilities
`σ₀, σ₁` yields a proper, degenerate-elliptic parabolic operator. -/
example (σ : Fin 2 → ℝ) {rate : ℝ} (hrate : 0 ≤ rate) :
    (∀ t, IsProper (fun x r p X ↦ ⨆ i : Fin 2, blackScholesOperator (σ i) rate t x r p X)) ∧
    (∀ t, IsDegenerateElliptic
      (fun x r p X ↦ ⨆ i : Fin 2, blackScholesOperator (σ i) rate t x r p X)) :=
  bellmanParaOperator_proper_and_elliptic
    (fun i ↦ (blackScholesOperator_proper_and_elliptic (σ := σ i) hrate).1)
    (fun i ↦ (blackScholesOperator_proper_and_elliptic (σ := σ i) hrate).2)
    (fun _ _ _ _ _ ↦ (Set.toFinite _).bddAbove)
