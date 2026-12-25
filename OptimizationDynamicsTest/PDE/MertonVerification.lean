/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.MertonVerification

/-!
Smoke tests for parabolic HJB verification and Merton (1969) CRRA portfolio–consumption:
1. Standard numerical instance (`r = 0.02`, `μ = 0.08`, `σ = 0.2`, `γ = 0.5`):
   - exact optimal portfolio fraction `π* = 3` (levered 3× risky share!),
   - exact Merton growth constant `ρ = 0.055`,
   - exact `IsParaVisc2Solution` certificate on `(0, T) × (0, ∞)` for `R = 3`!
2. Infinite-horizon Merton consumption-to-wealth ratio with `β = 0.1`:
   - exact `c* / x = (0.1 - 0.055) / 0.5 = 0.09` (9% consumption rate)!
3. Finite-horizon Merton portfolio–consumption HJB PDE verification.
4. Deterministic verification theorem equality on constant running reward.
-/

open OptimizationDynamics.PDE.Viscosity Set MeasureTheory

/-- **Numerical Merton (1969) portfolio instance** (`r = 0.02`, `μ = 0.08`, `σ = 0.2`, `γ = 0.5`):
exact `π* = 3`, exact `ρ = 0.055`, and full `IsParaVisc2Solution` certification for `R = 3`. -/
example (T : ℝ) :
    mertonFraction (1 / 50) (4 / 50) (1 / 5) (1 / 2) = 3 ∧
    mertonRate (1 / 50) (4 / 50) (1 / 5) (1 / 2) = 11 / 200 ∧
    IsParaVisc2Solution (mertonOperatorBdd 3 (1 / 50) (4 / 50) (1 / 5)) T
      {x : Fin 1 → ℝ | 0 < x 0}
      (fun τ x ↦ mertonValue (1 / 50) (4 / 50) (1 / 5) (1 / 2) τ (x 0)) := by
  have hpi : mertonFraction (1 / 50) (4 / 50) (1 / 5) (1 / 2) = 3 := by
    unfold mertonFraction; norm_num
  have hrho : mertonRate (1 / 50) (4 / 50) (1 / 5) (1 / 2) = 11 / 200 := by
    unfold mertonRate; norm_num
  have hR : |mertonFraction (1 / 50) (4 / 50) (1 / 5) (1 / 2)| ≤ 3 := by
    rw [hpi]; norm_num
  exact ⟨hpi, hrho, merton_solves_paraVisc2 (by norm_num) (by norm_num) (by norm_num) hR⟩

/-- **Infinite-horizon Merton consumption-to-wealth ratio** (`β = 0.1`):
`c* / x = 0.09`. -/
example :
    (1 / 10 - mertonRate (1 / 50) (4 / 50) (1 / 5) (1 / 2)) / (1 - 1 / 2) = 9 / 100 := by
  unfold mertonRate; norm_num

/-- **Combined finite-horizon Merton portfolio–consumption HJB instantiation.** -/
example :
    let ρ := mertonRate (1 / 50) (4 / 50) (1 / 5) (1 / 2)
    let κ := ρ / (1 - (1 / 2 : ℝ))
    let h : ℝ → ℝ := fun τ ↦ Real.exp (κ * τ) + (Real.exp (κ * τ) - 1) / κ
    h 0 = 1 ∧ (∀ τ ≥ 0, 0 < h τ) := by
  have hκ : mertonRate (1 / 50) (4 / 50) (1 / 5) (1 / 2) / (1 - (1 / 2 : ℝ)) ≠ 0 := by
    unfold mertonRate; norm_num
  have hm := merton_consumption_finite_horizon_pde (r := 1 / 50) (μ := 4 / 50) (σ := 1 / 5)
    (γ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hκ
  exact ⟨hm.1, hm.2.1⟩

/-- **HJB verification equality** for constant running reward `f ≡ c` and terminal `gT = 0`. -/
example (T c : ℝ) :
    (∫ _s in (0 : ℝ)..T, c) + 0 = c * T :=
  hjb_verification_optimal (u₀ := c * T) (uT := 0) (gT := 0) (Hu := fun _ ↦ -c) (f := fun _ ↦ c)
    intervalIntegrable_const intervalIntegrable_const
    (by simp [intervalIntegral.integral_const, mul_comm])
    (fun _ _ ↦ by ring) rfl
