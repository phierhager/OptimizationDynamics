/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.GubinelliRDE

/-!
Smoke tests for Gubinelli RDEs and non-commutative pure-area Lie-bracket drift:
1. **Heisenberg `3 × 3` nilpotent pure-area RDE** (`A₀ = E_{01}, A₁ = E_{12}`):
   - exact Lie bracket `[A₁, A₀] = -E_{02}` with `[A₁, A₀]² = 0`,
   - exact closed-form exponential solution `exp(t • c [A₁, A₀]) *ᵥ ![0, 0, 1] = ![-c * t, 0, 1]`,
   - **strictly nonzero drift** `-c ≠ 0` at `t = 1` for `c = 5` while `X ≡ 0`!
2. **Commuting matrices** (`A₀ = A₁`) see **zero** Lévy-area drift (`linRDEGerm = 0`).
3. **Uniqueness corollary** `gubinelli_rde_unique_of_contraction`.
-/

open OptimizationDynamics.Foundations.Analysis
open scoped Matrix

/-- **Exact Heisenberg pure-area drift at `c = 5, t = 1`:**
starting from `y₀ = ![0, 0, 1]`, the pure Lévy area drives the state to `![-5, 0, 1]`,
even though the level-1 trace path `X ≡ 0`! -/
example :
    let B : Matrix (Fin 3) (Fin 3) ℝ := (5 : ℝ) • matBracket (heisenbergA 1) (heisenbergA 0)
    (pureAreaRP 5).X = (pureAreaRP 0).X ∧
    NormedSpace.exp ((1 : ℝ) • B) *ᵥ ![0, 0, 1] = ![-5, 0, 1] := by
  intro B
  refine ⟨rfl, ?_⟩
  rw [heisenberg_pure_area_drift 5 1 ![0, 0, 1]]
  norm_num

/-- **Exact rough integral verification** on the Heisenberg pure-area RDE at coordinate `0`. -/
example (c : ℝ) (y₀ : Fin 3 → ℝ) :
    let B : Matrix (Fin 3) (Fin 3) ℝ := c • matBracket (heisenbergA 1) (heisenbergA 0)
    let Y : ℝ → Fin 3 → ℝ := fun r ↦ NormedSpace.exp (r • B) *ᵥ y₀
    sewingGerm (fun u v ↦ linRDEGerm heisenbergA (pureAreaRP c) Y u v 0) 0 1 =
      -(c * y₀ 2) := by
  intro B Y
  have h := pureArea_linear_rde_exact heisenbergA c y₀ 0 le_rfl (by norm_num) le_rfl
  rw [h]
  dsimp only
  rw [heisenberg_pure_area_drift c 1 y₀, heisenberg_pure_area_drift c 0 y₀]
  simp

/-- **Commuting matrices see zero pure-area drift.** -/
example (M : Matrix (Fin 3) (Fin 3) ℝ) (c : ℝ) (y₀ : Fin 3 → ℝ) (s t : ℝ) :
    linRDEGerm (fun _ ↦ M) (pureAreaRP c) (fun _ ↦ y₀) s t = 0 :=
  pureArea_linear_rde_commuting (fun _ ↦ M) c (by simp [matBracket]) y₀ s t

/-- **Uniqueness under `q = 1/2` contraction.** -/
example {a b y₀ D : ℝ} {Y Z : ℝ → ℝ} (hD_nn : 0 ≤ D)
    (hD : ∀ t, a ≤ t → t ≤ b → |Y t - Z t| ≤ D)
    (hcont : D ≤ (1 / 2) * D) :
    ∀ t, a ≤ t → t ≤ b → Y t = Z t :=
  gubinelli_rde_unique_of_contraction (y₀ := y₀) le_rfl hD_nn hD hcont
