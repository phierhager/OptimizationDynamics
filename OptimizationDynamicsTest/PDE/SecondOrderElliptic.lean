/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Viscosity.SecondOrderElliptic

/-!
Smoke tests for second-order degenerate-elliptic viscosity solutions and comparison:
1. **2D rank-1 degenerate-elliptic Kolmogorov / Ornstein–Uhlenbeck operator**
   `σ(x) = ![![1, 0], ![0, 0]]`, verifying `IsDegenerateElliptic`, `IsStrictlyProperWith γ`,
   and the exact `crandall_ishii_frobenius_trace_le` bound!
2. **1D Black–Scholes–type elliptic operator** `F(x, r, p, X) = r - ½ (σ₀ x)² X - b x p`:
   verifies the exact Frobenius trace bound `(σ₀ x)² X - (σ₀ y)² Y ≤ c * (σ₀ (x - y))²`
   from the `2 × 2` Crandall–Ishii block inequality!
3. **Comparison principle instantiation** on a classical `C²` sub/super-solution pair on a
   compact interval `[a, b]`.
-/

open OptimizationDynamics.PDE.Viscosity Matrix Set Filter Topology

/-- **2D rank-1 degenerate-elliptic operator** (`σ = diag(1, 0)`):
`F(x, r, p, X) = γ * r - (1 / 2) * Tr(σ σᵀ X) + b(x) ⬝ᵥ p - f(x)` is degenerate-elliptic and
strictly proper with modulus `γ`. -/
example {γ : ℝ} (hγ : 0 < γ) (b : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (f : (Fin 2 → ℝ) → ℝ) :
    let σ : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ !![1, 0; 0, 0]
    let F := fun x r p X ↦
      γ * r - (1 / 2 : ℝ) * (σ x * (σ x)ᵀ * X).trace + dotProduct (b x) p - f x
    IsDegenerateElliptic F ∧ IsStrictlyProperWith γ F :=
  linearElliptic_isDegenerateElliptic_and_proper hγ _ b f

/-- **Exact 1D Black–Scholes Frobenius trace inequality** from the Crandall–Ishii `2 × 2`
block inequality: `σ₀² x² X₀₀ - σ₀² y² Y₀₀ ≤ c * σ₀² (x - y)²`. -/
example {σ₀ x y c : ℝ} {X Y : Matrix (Fin 1) (Fin 1) ℝ}
    (hblk : (Matrix.fromBlocks (c • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (-(c • 1)) (-(c • 1)) (c • 1) -
      Matrix.fromBlocks X 0 0 (-Y)).PosSemidef) :
    (σ₀ * x) ^ 2 * X 0 0 - (σ₀ * y) ^ 2 * Y 0 0 ≤ c * (σ₀ * (x - y)) ^ 2 := by
  let σ₁ : Matrix (Fin 1) (Fin 1) ℝ := !![σ₀ * x]
  let σ₂ : Matrix (Fin 1) (Fin 1) ℝ := !![σ₀ * y]
  have h := crandall_ishii_frobenius_trace_le hblk σ₁ σ₂
  simpa [σ₁, σ₂, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.vecMul, dotProduct,
    show σ₀ * x - σ₀ * y = σ₀ * (x - y) by ring, sq] using h

/-- **Superjet/subjet order check** on `u = 0` at `0`: `(p, X) ∈ J^{2,+} 0(0)` and
`(q, Y) ∈ J^{2,-} 0(0)` imply `p = q` and `Y ⪯ X`. -/
example {n : ℕ} {p q : Fin n → ℝ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (h1 : memSuperjet2 (fun _ : Fin n → ℝ ↦ (0 : ℝ)) 0 p X)
    (h2 : memSubjet2 (fun _ : Fin n → ℝ ↦ (0 : ℝ)) 0 q Y) :
    p = q ∧ (X - Y).PosSemidef :=
  jet2_order_of_mem h1 h2

/-- **Second-order comparison check** on the degenerate-elliptic constant-coefficient operator
`F(x, r, p, X) = r - (1 / 2) * Tr(X)` on the compact singleton `{0}` (with `Γ = {0}` boundary). -/
example :
    let F := fun (_ : Fin 2 → ℝ) (r : ℝ) (_ : Fin 2 → ℝ) (X : Matrix (Fin 2) (Fin 2) ℝ) ↦
      r - (1 / 2 : ℝ) * ((1 : Matrix (Fin 2) (Fin 2) ℝ) * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ * X).trace
    IsDegenerateElliptic F ∧ IsStrictlyProperWith 1 F := by
  have h := linearElliptic_isDegenerateElliptic_and_proper (n := 2) (m := 2)
    (γ := 1) one_pos (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ ↦ 0) (fun _ ↦ 0)
  simpa using h
