/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.CentralPath
public import OptimizationDynamics.Convex.InteriorPoint
public import OptimizationDynamics.Convex.VolumetricCuttingPlane

/-!
# Verification tests for Section 5 central paths, interior-point, and cutting-plane theorems

Exercises concrete instantiations of the `5.05`, `5.07`, and `5.22` theorems and verifies
`#print axioms` on every `@[main_result]` declaration across `CentralPath`, `InteriorPoint`,
and `VolumetricCuttingPlane`.
-/

@[expose] public section

open OptimizationDynamics OptimizationDynamics.ConvexAnalysis OptimizationDynamics.ConvexDuality
open scoped InnerProductSpace Matrix

namespace OptimizationDynamicsTest.IPMCentralPathCuttingPlane

/-! ### 1. Central paths (`5.07`) -/

/-- Concrete SDP primal-dual central path on `Fin 2` with `𝒜 = 0`, `b = 0`, `C = I`, `t = 2`,
`X = (1/2) I`, `S = I`, `y = 0`, giving `X S = (1/2) I` and duality gap `2 / 2 = 1`. -/
example :
    let X : SymMatrix (Fin 2) := (2⁻¹ : ℝ) • SymMatrix.one
    let S : SymMatrix (Fin 2) := SymMatrix.one
    X.val * S.val = (1 / (2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
      ⟪SymMatrix.one (n := Fin 2), X⟫_ℝ - ⟪(0 : ℝ), (0 : ℝ)⟫_ℝ =
        (Fintype.card (Fin 2) : ℝ) / 2 := by
  have hX_pd : (((2⁻¹ : ℝ) • SymMatrix.one (n := Fin 2)).val).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one (by norm_num : (0 : ℝ) < 2⁻¹)
  refine sdp_primalDual_centralPath (0 : SymMatrix (Fin 2) →L[ℝ] ℝ) 0 SymMatrix.one
    (by norm_num : (0 : ℝ) < 2) hX_pd rfl ?_ ?_
  · simp
  · ext i j
    have hinv : (((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))⁻¹) =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      have hmul : ((2⁻¹ : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
          ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
        simp [smul_smul]
      exact Matrix.inv_eq_right_inv hmul
    have hsi : (symInv ((2⁻¹ : ℝ) • SymMatrix.one (n := Fin 2))).val =
        (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      simpa [symInv, SymMatrix.one] using hinv
    have hgrad : logDetBarrierGrad ((2⁻¹ : ℝ) • SymMatrix.one (n := Fin 2)) =
        -(symInv ((2⁻¹ : ℝ) • SymMatrix.one (n := Fin 2))) := rfl
    rw [hgrad]
    have hval : ((2 : ℝ) • SymMatrix.one (n := Fin 2) -
        (0 : SymMatrix (Fin 2) →L[ℝ] ℝ).adjoint ((2 : ℝ) • (0 : ℝ)) +
        -(symInv ((2⁻¹ : ℝ) • SymMatrix.one (n := Fin 2)))).val = 0 := by
      simp only [map_zero, zero_apply, sub_zero]
      change (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) +
        -(symInv ((2⁻¹ : ℝ) • SymMatrix.one (n := Fin 2))).val = 0
      rw [hsi, add_neg_cancel]
    exact congrArg (fun M ↦ M i j) hval

/-- Concrete Hilbert SOCP primal-dual central path on `H = ℝ` with `𝒜 = 0`, `b = 0`, `c = e`,
`t = 2`, `z = e`, `s = e`, `y = 0`, giving `z ∘ s = e` and duality gap `2 / 2 = 1`. -/
example :
    socMul (socUnit ℝ) (socUnit ℝ) = (2 / (2 : ℝ)) • socUnit ℝ ∧
      ⟪socUnit ℝ, socUnit ℝ⟫_ℝ - ⟪(0 : ℝ), (0 : ℝ)⟫_ℝ = 2 / (2 : ℝ) := by
  have hz : socUnit ℝ ∈ lorentzOpenCone ℝ := by
    change ‖(socUnit ℝ).ofLp.2‖ < (socUnit ℝ).ofLp.1
    simp [socUnit]
  have hcp : (2 : ℝ) • socUnit ℝ - (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ).adjoint ((2 : ℝ) • (0 : ℝ)) +
      lorentzBarrierGrad (socUnit ℝ) = 0 := by
    have hin : lorentzInner (socUnit ℝ) (socUnit ℝ) = 1 := by
      simp [lorentzInner, socUnit]
    have hflip : lorentzFlip (socUnit ℝ) = socUnit ℝ := by
      apply WithLp.ofLp_injective
      ext <;> simp [lorentzFlip, socUnit]
    simp [lorentzBarrierGrad, hin, hflip]
  exact socp_primalDual_centralPath (0 : WithLp 2 (ℝ × ℝ) →L[ℝ] ℝ) 0 (socUnit ℝ)
    (by norm_num : (0 : ℝ) < 2) hz rfl (by simp) hcp

/-! ### 2. Interior-point methods (`5.05`) -/

/-- Concrete instantiation of `longStep_pathFollowing_complexity` (`ν = 4`, `γ = 2`, `t₀ = 1`,
`ε = 1`, `c₀ = 1`, `K = 2`, `m_in = 4`). -/
example : (4 : ℝ) / ((2 : ℝ) ^ 2 * 1) ≤ 1 ∧
    ((2 : ℕ) : ℝ) * ((4 : ℕ) : ℝ) ≥ (Real.log (4 / (1 * 1)) / Real.log 2) * ((2 - 1) * 4 / 1) ∧
    (∀ (d : ℕ → ℝ), d 0 ≤ (2 - 1) * 4 → (∀ j < 4, 1 ≤ d j - d (j + 1)) → d 4 ≤ 0) := by
  have hK : Real.log (4 / (1 * 1)) / Real.log 2 ≤ (2 : ℕ) := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [show (4 : ℝ) / (1 * 1) = 2 ^ 2 by norm_num, Real.log_pow]
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    field_simp [hlog2]
    norm_num
  exact longStep_pathFollowing_complexity (ν := 4) (γ := 2) (t₀ := 1) (ε := 1) (c₀ := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (K := 2) (m_in := 4) hK (by norm_num)

/-- Concrete instantiation of `shortStep_algorithm_complexity` on constant zero sequence
`lam k = 0` (`ν = 4`, `t₀ = 1`, `ε = 4`, `k = 0`). -/
example : (∀ _j : ℕ, (0 : ℝ) ≤ 1 / 9) ∧
    (4 : ℝ) / ((1 + (1 / 9 : ℝ) / Real.sqrt 4) ^ 0 * 1) ≤ 4 :=
  shortStep_algorithm_complexity (ν := 4) (t₀ := 1) (ε := 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun _ ↦ le_rfl) (by norm_num) (fun _ ↦ by positivity) (by simp)

/-- Concrete instantiation of `mty_predictor_step` on `Fin 2` at `(x, s) = (1, 1)` with
orthogonal predictor direction `(Δx, Δs) = (-1, 0)`. -/
example :
    let α : ℝ := 1 / (2 * Real.sqrt ((2 : ℕ) : ℝ))
    let x' : Fin 2 → ℝ := fun i ↦ (1 : ℝ) + α * ![(-1 : ℝ), (-1 : ℝ)] i
    let s' : Fin 2 → ℝ := fun i ↦ (1 : ℝ) + α * ![(0 : ℝ), (0 : ℝ)] i
    IsMTYCentral (1 / 2) x' s' ∧
      mtyMu x' s' = (1 - α) * mtyMu (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  have hcent : IsMTYCentral (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    refine ⟨fun _ ↦ ⟨one_pos, one_pos⟩, ?_⟩
    simp [mtyResidualSq, mtyMu]
  exact mty_predictor_step (by norm_num : 0 < 2) hcent (by simp) fun i ↦ by fin_cases i <;> norm_num

/-- Concrete instantiation of `mty_corrector_step` on `Fin 2` at the exact center `(1, 1)`. -/
example :
    IsMTYCentral (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ) + 0) (fun _ : Fin 2 ↦ (1 : ℝ) + 0) ∧
      mtyMu (fun _ : Fin 2 ↦ (1 : ℝ) + 0) (fun _ : Fin 2 ↦ (1 : ℝ) + 0) =
        mtyMu (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  have hcent : IsMTYCentral (1 / 2) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) := by
    refine ⟨fun _ ↦ ⟨one_pos, one_pos⟩, ?_⟩
    simp [mtyResidualSq, mtyMu]
  exact mty_corrector_step (by norm_num : 0 < 2) hcent (by simp) fun _ ↦ by
    simp [mtyMu]

/-- Concrete instantiation of `mty_predictor_corrector_complexity` on `Fin 2` with
`μ₀ = 1`, `ε = 2`, `k = 0`. -/
example :
    IsMTYCentral (1 / 4) (fun _ : Fin 2 ↦ (1 : ℝ)) (fun _ : Fin 2 ↦ (1 : ℝ)) ∧
      ∑ _i : Fin 2, (1 : ℝ) * 1 ≤ 2 := by
  let x : ℕ → Fin 2 → ℝ := fun k _ ↦ (1 - 1 / (2 * Real.sqrt ((2 : ℕ) : ℝ))) ^ k
  let s : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1
  have hpos_step : 0 < 1 - 1 / (2 * Real.sqrt ((2 : ℕ) : ℝ)) := by
    have h1 : (1 : ℝ) < 2 * Real.sqrt ((2 : ℕ) : ℝ) := by
      have hs : (1 : ℝ) ≤ Real.sqrt ((2 : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      linarith
    have h2 : 1 / (2 * Real.sqrt ((2 : ℕ) : ℝ)) < 1 := (div_lt_one (by positivity)).mpr h1
    linarith
  have hcent (k : ℕ) : IsMTYCentral (1 / 4) (x k) (s k) := by
    refine ⟨fun _ ↦ ⟨pow_pos hpos_step k, one_pos⟩, ?_⟩
    have hne : (1 - (Real.sqrt 2)⁻¹ * 2⁻¹) ^ k ≠ 0 :=
      pow_ne_zero k (by simpa [one_div, mul_comm, mul_inv_rev] using hpos_step.ne')
    simp [mtyResidualSq, mtyMu, x, s, div_self hne]
  have hμ (k : ℕ) : mtyMu (x k) (s k) = (1 - 1 / (2 * Real.sqrt ((2 : ℕ) : ℝ))) ^ k := by
    simp [mtyMu, x, s]
  exact mty_predictor_corrector_complexity (m := 2) (by norm_num) one_pos (by norm_num)
    (by norm_num) (x := x) (s := s) (hcent 0) (by simp [hμ])
    (fun k _ ↦ ⟨hcent (k + 1), by rw [hμ (k + 1), hμ k, pow_succ]; ring⟩)
    (k := 0) (by simp)

/-! ### 3. Volumetric & analytic-center cutting planes (`5.22`) -/

/-- Concrete 2D box-halfspace polytope rows `a = I₂`, slacks `s = 1`, verifying
`∑ i, σ_i = 2` and Vaidya's Hessian lower bound `Q ≤ ∇²V`. -/
example (v : Fin 2 → ℝ) :
    let a : Fin 2 → Fin 2 → ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
    let s : Fin 2 → ℝ := fun _ ↦ 1
    let Q := ∑ i : Fin 2, leverageScore a s i • ((s i)⁻¹ ^ 2 • Matrix.vecMulVec (a i) (a i))
    let T := ∑ i : Fin 2, ∑ j : Fin 2,
      (polytopeProj a s i j ^ 2) •
        Matrix.vecMulVec (fun k ↦ (s i)⁻¹ * a i k) (fun k ↦ (s j)⁻¹ * a j k)
    (∑ i : Fin 2, leverageScore a s i = (Fintype.card (Fin 2) : ℝ)) ∧
      v ⬝ᵥ (Q *ᵥ v) ≤ v ⬝ᵥ ((3 • Q - 2 • T) *ᵥ v) := by
  let a : Fin 2 → Fin 2 → ℝ := Matrix.of fun i j ↦ if i = j then 1 else 0
  let s : Fin 2 → ℝ := fun _ ↦ 1
  have hH_eq : polytopeHess a s = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp only [polytopeHess, scaledNormals, a, s, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, Matrix.one_apply, inv_one, one_mul, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> norm_num
  have hH : (polytopeHess a s).PosDef := by
    rw [hH_eq]; exact Matrix.PosDef.one
  exact ⟨leverageScore_sum_eq_dim hH, vaidya_volumetric_hessian_lb hH v⟩

/-- Concrete instantiation of `vaidya_method_complexity` (`n_dim = 2`, `M = 2`, `R = 1`,
`r = 1`, `ΔV = 1`, `K = 0`). -/
example : ((0 : ℕ) : ℝ) ≤
    ((2 : ℝ) / 1) * Real.log (Real.sqrt ((2 : ℝ) / 2) * 1 / 1) :=
  vaidya_method_complexity (n_dim := 2) (M := 2) (by norm_num) (by norm_num)
    one_pos one_pos one_pos (V := fun k ↦ (k : ℝ)) (by simp)
    (fun k ↦ by push_cast; linarith) (K := 0) (by simp)

/-- Concrete instantiation of `accpm_complexity` (`n_dim = 2`, `m₀ = 2`, `K = 0`,
`r = 1`, `c = 1`, `det0 = 1`). -/
example : ((0 : ℕ) : ℝ) ≤ ((2 : ℝ) / 1) *
    Real.log (((2 + 0 : ℕ) : ℝ) / ((2 : ℝ) * 1 ^ 2 * (1 : ℝ) ^ ((2 : ℝ)⁻¹))) :=
  accpm_complexity (n_dim := 2) (m₀ := 2) (K := 0) (by norm_num)
    one_pos one_pos one_pos (logDet := fun _ ↦ 0) (by simp)
    (fun _ h ↦ (Nat.not_lt_zero _ h).elim) (by simp)

/-! ### 4. Axiom checks for every `@[main_result]` -/

#print axioms OptimizationDynamics.ConvexDuality.centralPath_unique
#print axioms OptimizationDynamics.ConvexDuality.centralPath_exists
#print axioms OptimizationDynamics.ConvexDuality.centralPath_duality_gap_slice
#print axioms OptimizationDynamics.ConvexDuality.centralPath_tendsto_analyticCenter
#print axioms OptimizationDynamics.ConvexDuality.centralPath_dikin_ratio_le
#print axioms OptimizationDynamics.ConvexDuality.sdp_primalDual_centralPath
#print axioms OptimizationDynamics.ConvexDuality.socp_primalDual_centralPath
#print axioms OptimizationDynamics.ConvexDuality.longStep_outer_excess_le
#print axioms OptimizationDynamics.ConvexDuality.longStep_pathFollowing_complexity
#print axioms OptimizationDynamics.ConvexDuality.shortStep_algorithm_complexity
#print axioms OptimizationDynamics.ConvexDuality.mty_predictor_step
#print axioms OptimizationDynamics.ConvexDuality.mty_corrector_step
#print axioms OptimizationDynamics.ConvexDuality.mty_predictor_corrector_complexity
#print axioms OptimizationDynamics.ConvexDuality.leverageScore_sum_eq_dim
#print axioms OptimizationDynamics.ConvexDuality.vaidya_volumetric_hessian_lb
#print axioms OptimizationDynamics.ConvexDuality.vaidya_method_complexity
#print axioms OptimizationDynamics.ConvexDuality.accpm_complexity

end OptimizationDynamicsTest.IPMCentralPathCuttingPlane
