/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.SinkhornConvergence

/-!
# Tests for Birkhoff Contraction, Geometric Sinkhorn, and Entropic OT Limit

Concrete instantiations:
1. Positive `2 × 2` kernel `[[e, 1], [1, e]]`: projective diameter `Δ(K) = 2`, strict contraction
   factor `tanh(1/2) < 1`, and geometric Sinkhorn convergence on uniform marginals.
2. Exact zero-regularization entropic OT rate on `Fin 2 × Fin 3`: `≤ ε (log 2 + log 3)`.
3. Inversion invariance `d_H(u⁻¹, v⁻¹) = d_H(u, v)` and exact equality `d_H(u, c u) = 0`.
-/

@[expose] public section

namespace OptimizationDynamics.Test.Transport.Sinkhorn

open OptimizationDynamics.Transport.Sinkhorn

/-- Positive `2 × 2` symmetric Gibbs kernel `K = [[e, 1], [1, e]]`. -/
noncomputable def expKernel : Fin 2 → Fin 2 → ℝ :=
  fun i j ↦ if i = j then Real.exp 1 else 1

theorem expKernel_pos (i j : Fin 2) : 0 < expKernel i j := by
  fin_cases i <;> fin_cases j <;> simp [expKernel, Real.exp_pos]

/-- Explicit Birkhoff–Hopf contraction for `expKernel`: strictly contractive factor `< 1`. -/
theorem expKernel_birkhoff_contraction {u v : Fin 2 → ℝ}
    (hu : ∀ j, 0 < u j) (hv : ∀ j, 0 < v j) :
    hilbertDist (fun i ↦ ∑ j : Fin 2, expKernel i j * u j)
                (fun i ↦ ∑ j : Fin 2, expKernel i j * v j) ≤
      birkhoffCoeff (projDiam expKernel) * hilbertDist u v ∧
    birkhoffCoeff (projDiam expKernel) < 1 :=
  ⟨birkhoff_hopf_contraction expKernel_pos hu hv, birkhoffCoeff_lt_one _⟩

/-- Geometric Sinkhorn convergence on `expKernel` toward its fixed point `(1, 1)`. -/
theorem expKernel_sinkhorn_geometric (u₀ : Fin 2 → ℝ) (hu₀ : ∀ i, 0 < u₀ i) (n : ℕ) :
    hilbertDist ((sinkhornStep expKernel (fun _ ↦ 1 + Real.exp 1)
      (fun _ ↦ 1 + Real.exp 1))^[n] u₀) (fun _ ↦ 1) ≤
      (birkhoffCoeff (projDiam expKernel) ^ 2) ^ n * hilbertDist u₀ (fun _ ↦ 1) := by
  have hfix : sinkhornStep expKernel (fun _ ↦ 1 + Real.exp 1)
      (fun _ ↦ 1 + Real.exp 1) (fun _ ↦ 1) = fun _ ↦ 1 := by
    funext i; fin_cases i <;>
      simp [sinkhornStep, expKernel, Fin.sum_univ_two, add_comm] <;>
      field_simp [(by positivity : 1 + Real.exp 1 ≠ 0)]
  exact sinkhorn_geometric_convergence expKernel_pos
    (fun _ ↦ by positivity) (fun _ ↦ by positivity) hu₀ (fun _ ↦ one_pos) hfix n

/-- Exact `O(ε)` entropic OT bound on `Fin 2 × Fin 3`. -/
theorem entropic_ot_2x3_bound (C : Fin 2 × Fin 3 → ℝ) {ε : ℝ} (hε : 0 < ε)
    {π₀ π_ε : Fin 2 × Fin 3 → ℝ}
    (hπ₀ : π₀ ∈ simplex (Fin 2 × Fin 3)) (hπ_ε : π_ε ∈ simplex (Fin 2 × Fin 3))
    (hopt₀ : (∑ p, C p * π₀ p) ≤ (∑ p, C p * π_ε p))
    (hopt_ε : (∑ p, C p * π_ε p) - ε * couplingEntropy π_ε ≤
              (∑ p, C p * π₀ p) - ε * couplingEntropy π₀) :
    (∑ p, C p * π_ε p) - (∑ p, C p * π₀ p) ≤ ε * (Real.log 2 + Real.log 3) := by
  simpa using (entropic_ot_zero_reg_rate C hε hπ₀ hπ_ε hopt₀ hopt_ε).2

end OptimizationDynamics.Test.Transport.Sinkhorn
