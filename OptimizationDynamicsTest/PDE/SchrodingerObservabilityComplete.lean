/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityComplete
import OptimizationDynamics.Meta.Provenance

/-! # Tests for end-to-end `C²` `d`-D Schrödinger conservation laws and observability -/

open OptimizationDynamics.PDE.Hyperbolic.SchrodingerObservabilityComplete

-- Concrete 2D Dirichlet eigenmode `u(t, x) = e^{-i λ₁ t} φ(x)` with `λ₁ = 2 π²`.
example (t phi : ℝ) (dphi : Fin 2 → ℝ) :
    let lam := 2 * Real.pi ^ 2
    (Real.cos (lam * t) * phi) ^ 2 + (-Real.sin (lam * t) * phi) ^ 2 = phi ^ 2 ∧
      (∑ i : Fin 2, (Real.cos (lam * t) * dphi i) ^ 2) +
        (∑ i : Fin 2, (-Real.sin (lam * t) * dphi i) ^ 2) =
      ∑ i : Fin 2, dphi i ^ 2 :=
  schrodinger_eigenmode_conservation (2 * Real.pi ^ 2) t phi dphi

-- Concrete 3D Dirichlet eigenmode `u(t, x) = e^{-i λ₁ t} φ(x)` with `λ₁ = 3 π²`.
example (t phi : ℝ) (dphi : Fin 3 → ℝ) :
    let lam := 3 * Real.pi ^ 2
    (Real.cos (lam * t) * phi) ^ 2 + (-Real.sin (lam * t) * phi) ^ 2 = phi ^ 2 ∧
      (∑ i : Fin 3, (Real.cos (lam * t) * dphi i) ^ 2) +
        (∑ i : Fin 3, (-Real.sin (lam * t) * dphi i) ^ 2) =
      ∑ i : Fin 3, dphi i ^ 2 :=
  schrodinger_eigenmode_conservation (3 * Real.pi ^ 2) t phi dphi
