/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.OptimalControl.Stochastic.YamadaWatanabe
import OptimizationDynamics.Meta.Provenance

/-! # Tests for Yamada–Watanabe (1971) Theorem -/

noncomputable section

open MeasureTheory ProbabilityTheory
open OptimizationDynamics MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic.YamadaWatanabe
open scoped NNReal

/-- Exact `1/2`-Hölder CIR inequality on real numbers. -/
example (x y : ℝ) : abs (Real.sqrt |x| - Real.sqrt |y|) ≤ Real.sqrt |x - y| :=
  cir_sqrt_holder x y

/-- `ρ(u) = 2 √u` is a genuine Yamada–Watanabe modulus with an explicit `C²` sequence. -/
example :
    ∃ a : ℕ → ℝ, a 0 = 1 ∧ (∀ k, 0 < a k) ∧ (∀ k, a (k + 1) < a k) ∧
      (∀ k, a k ≤ (1 / 2 : ℝ) ^ k) ∧
      (∀ k, Nonempty (YWMollifier (fun u ↦ 2 * Real.sqrt u) k (a k) (a (k + 1)))) :=
  yamada_watanabe_exists_seq (isYamadaWatanabeModulus_sqrt (by norm_num))

/-- `ρ(u) = C u^(3/4)` is a Yamada–Watanabe modulus for any `C > 0`. -/
example {C : ℝ} (hC : 0 < C) : IsYamadaWatanabeModulus (fun u ↦ C * u ^ (3 / 4 : ℝ)) :=
  isYamadaWatanabeModulus_rpow hC (by norm_num) (by norm_num)

/-- Pathwise uniqueness for the CIR/Feller diffusion `dX = κ(θ - X) dt + ξ √|X| dW`. -/
example {T : ℝ≥0} (x₀ κ θ ξ : ℝ)
    (β₁ γ₁ β₂ γ₂ : PredictableL2 wienerMeasure wienerFiltration T)
    (hβ₁ : ⇑β₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ κ * (θ - wienerItoProcess T x₀ β₁ γ₁ z.1 z.2))
    (hβ₂ : ⇑β₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ κ * (θ - wienerItoProcess T x₀ β₂ γ₂ z.1 z.2))
    (hγ₁ : ⇑γ₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ ξ * Real.sqrt |wienerItoProcess T x₀ β₁ γ₁ z.1 z.2|)
    (hγ₂ : ⇑γ₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ ξ * Real.sqrt |wienerItoProcess T x₀ β₂ γ₂ z.1 z.2|) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoProcess T x₀ β₁ γ₁ t ω = wienerItoProcess T x₀ β₂ γ₂ t ω :=
  cir_pathwise_unique x₀ κ θ ξ β₁ γ₁ β₂ γ₂ hβ₁ hβ₂ hγ₁ hγ₂

/-- Yamada–Watanabe strong existence & uniqueness in law on `ℝ × ℝ` (unconditional). -/
example (π : Measure (ℝ × ℝ)) [IsProbabilityMeasure π]
    (hpu_self : ∀ᵐ p ∂couplingGlue π (π.map Prod.swap), p.1 = p.2.2) :
    (∃ F : ℝ → ℝ, Measurable F ∧ (∀ᵐ p ∂π, p.1 = F p.2) ∧
      π.fst = π.snd.map F) ∧
    (∀ (π₂ : Measure (ℝ × ℝ)) [IsProbabilityMeasure π₂],
      π.snd = π₂.fst →
      (∀ᵐ p ∂couplingGlue π π₂, p.1 = p.2.2) →
      π = π₂.map Prod.swap ∧ π.fst = π₂.snd) :=
  yamada_watanabe_strong_of_weak π hpu_self

/-- Yamada–Watanabe strong existence & uniqueness in law on `C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)`. -/
example [StandardBorelSpace C(ℝ≥0, ℝ)]
    (π : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) [IsProbabilityMeasure π]
    (hpu_self : ∀ᵐ p ∂couplingGlue π (π.map Prod.swap), p.1 = p.2.2) :
    (∃ F : C(ℝ≥0, ℝ) → C(ℝ≥0, ℝ), Measurable F ∧ (∀ᵐ p ∂π, p.1 = F p.2) ∧
      π.fst = π.snd.map F) ∧
    (∀ (π₂ : Measure (C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ))) [IsProbabilityMeasure π₂],
      π.snd = π₂.fst →
      (∀ᵐ p ∂couplingGlue π π₂, p.1 = p.2.2) →
      π = π₂.map Prod.swap ∧ π.fst = π₂.snd) :=
  yamada_watanabe_strong_of_weak π hpu_self
