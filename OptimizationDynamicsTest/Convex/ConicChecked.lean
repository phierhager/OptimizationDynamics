/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.ConicBarriers
public import OptimizationDynamics.Convex.HilbertCones
public import OptimizationDynamics.Convex.InfiniteConicDuality
public import OptimizationDynamics.Convex.SimplexAlgorithm

/-!
# Verification tests for Section 5 conic, simplex, Hilbert-cone, and barrier theorems

Exercises concrete instantiations of the new `5.01`, `5.02`, `5.03`, `5.04`, and `5.06` theorems
and verifies `#print axioms` on every `@[main_result]` declaration across
`InfiniteConicDuality`, `SimplexAlgorithm`, `HilbertCones`, and `ConicBarriers`.
-/

@[expose] public section

open OptimizationDynamics OptimizationDynamics.ConvexAnalysis OptimizationDynamics.ConvexDuality
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.ConicChecked

/-! ### 1. Simplex finite termination (`5.01`) -/

/-- Concrete 1-row, 2-column LP `min { 2 x₀ + x₁ | x₀ + x₁ = 1, x ≥ 0 }` with initial basis
`{0}`. Bland's rule must terminate in finitely many steps. -/
example : ∃ k : ℕ,
    let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
    let b : Fin 1 → ℝ := fun _ ↦ 1
    let c : Fin 2 → ℝ := ![2, 1]
    let β₀ : SimplexBasis A b :=
      { rows := ⟨fun _ ↦ 0, fun i j _ ↦ Subsingleton.elim i j⟩
        hdet := by
          change IsUnit (A.submatrix id fun _ : Fin 1 ↦ (0 : Fin 2)).det
          have h1 : (A.submatrix id fun _ : Fin 1 ↦ (0 : Fin 2)) = 1 := by
            ext r s; fin_cases r; fin_cases s; simp [A]
          rw [h1, Matrix.det_one]; exact isUnit_one
        hfeas := fun i ↦ by
          change 0 ≤ ((A.submatrix id fun _ : Fin 1 ↦ (0 : Fin 2))⁻¹.mulVec b) i
          have h1 : (A.submatrix id fun _ : Fin 1 ↦ (0 : Fin 2)) = 1 := by
            ext r s; fin_cases r; fin_cases s; simp [A]
          rw [h1, inv_one, Matrix.one_mulVec]
          simp [b] }
    IsBlandTerminal A b c (blandSeq A b c β₀ k) :=
  simplex_bland_terminates _ _ _ _

/-! ### 2. Infinite-dimensional Banach conic & LP strong duality (`5.01`, `5.02`) -/

/-- Instantiation of `banach_conic_strong_duality_of_core` on `X = ℝ`, `K = Set.Ici 0`,
`A = id`, `b = 1`, `c = id`, giving dual multiplier `y` with `1 ≤ y 1`. -/
example : ∃ y : StrongDual ℝ ℝ,
    IsBanachConicDualFeasible (Set.Ici (0 : ℝ)) (ContinuousLinearMap.id ℝ ℝ)
      (ContinuousLinearMap.id ℝ ℝ) y ∧ 1 ≤ y 1 := by
  have hcore : IsAlgebraicInterior ((fun x : ℝ ↦ x - 1) '' Set.Ici (0 : ℝ)) 0 := by
    refine ⟨⟨1, by norm_num, by norm_num⟩, fun d ↦ ?_⟩
    refine ⟨(2 * (|d| + 1))⁻¹, by positivity, ?_⟩
    refine ⟨1 + (2 * (|d| + 1))⁻¹ * d, ?_, by ring⟩
    change 0 ≤ 1 + (2 * (|d| + 1))⁻¹ * d
    have hbd : |(2 * (|d| + 1))⁻¹ * d| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < (2 * (|d| + 1))⁻¹)]
      have h1 : |d| ≤ |d| + 1 := by linarith
      rw [inv_mul_le_iff₀ (by positivity : 0 < 2 * (|d| + 1))]
      linarith
    linarith [(abs_le.mp hbd).1]
  exact banach_conic_strong_duality_of_core isClosed_Ici (convex_Ici 0) (by norm_num)
    (fun x hx t ht ↦ mul_nonneg ht hx) (ContinuousLinearMap.id ℝ ℝ) 1
    (ContinuousLinearMap.id ℝ ℝ) ⟨(by norm_num : (1 : ℝ) ∈ Set.Ici 0), rfl⟩ hcore
    (fun x hx ↦ by rw [hx.2])

/-! ### 3. Complex Hermitian SDP & infinite-dimensional operator PSD cone (`5.03`) -/

example : IsSelfDualCone (hermPSDCone (Fin 2)) :=
  isSelfDualCone_hermPSDCone

example (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (SelfAdjointOp.one (H := H)) ∈ interior (operatorPSDCone H) :=
  mem_interior_operatorPSDCone_of_coercive one_pos fun x ↦ by
    change 1 * ‖x‖ ^ 2 ≤ ⟪x, x⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq]

/-! ### 4. Hilbert Lorentz cone Jordan algebra & spectral decomposition (`5.04`) -/

example (z w : WithLp 2 (ℝ × ℝ)) :
    socMul (socMul z z) (socMul z w) = socMul z (socMul (socMul z z) w) :=
  socMul_jordan z w

example (z : WithLp 2 (ℝ × ℝ)) :
    z ∈ secondOrderCone ℝ ↔ ∃ w : WithLp 2 (ℝ × ℝ), socMul w w = z :=
  mem_secondOrderCone_iff_exists_sq z

/-! ### 5. Self-concordant barriers (`5.06`) -/

example : IsSelfConcordantBarrier 2 (lorentzOpenCone ℝ)
    lorentzBarrier lorentzBarrierGrad lorentzBarrierHess lorentzBarrierD3 :=
  lorentzBarrier_isSelfConcordantBarrier

example : IsSelfConcordantBarrier (Fintype.card (Fin 2) : ℝ) (pdOpenCone (Fin 2))
    logDetBarrier logDetBarrierGrad logDetBarrierHess logDetBarrierD3 :=
  logDetBarrier_isSelfConcordantBarrier

/-! ### 6. Axiom checks for every `@[main_result]` -/

#print axioms OptimizationDynamics.ConvexDuality.banach_conic_weak_duality
#print axioms OptimizationDynamics.ConvexDuality.banach_conic_complementary_slackness
#print axioms OptimizationDynamics.ConvexDuality.banach_conic_strong_duality_of_core
#print axioms OptimizationDynamics.ConvexDuality.banach_conic_strong_duality_eq_of_core
#print axioms OptimizationDynamics.ConvexDuality.banach_lp_weak_duality
#print axioms OptimizationDynamics.ConvexDuality.banach_lp_complementary_slackness
#print axioms OptimizationDynamics.ConvexDuality.banach_lp_strong_duality_of_core
#print axioms OptimizationDynamics.ConvexDuality.banach_conic_ineq_strong_duality_of_core
#print axioms OptimizationDynamics.ConvexDuality.simplex_bland_terminates
#print axioms OptimizationDynamics.ConvexDuality.isSelfDualCone_hermPSDCone
#print axioms OptimizationDynamics.ConvexDuality.herm_psd_complementary_slackness
#print axioms OptimizationDynamics.ConvexDuality.mem_interior_hermPSDCone_iff
#print axioms OptimizationDynamics.ConvexDuality.herm_sdp_strong_duality_of_primalSlater
#print axioms OptimizationDynamics.ConvexDuality.operator_sdp_strong_duality_of_core
#print axioms OptimizationDynamics.ConvexDuality.hilbert_socp_strong_duality_of_core
#print axioms OptimizationDynamics.ConvexDuality.hilbert_socp_ineq_strong_duality_of_core
#print axioms OptimizationDynamics.ConvexDuality.soc_spectral_decomposition
#print axioms OptimizationDynamics.ConvexDuality.lorentzBarrier_isSelfConcordantBarrier
#print axioms OptimizationDynamics.ConvexDuality.logDetBarrier_isSelfConcordantBarrier

end OptimizationDynamicsTest.ConicChecked
