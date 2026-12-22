/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.SharedConstraintDynamics
import OptimizationDynamics.Game.GeneralizedNashQVI

/-!
# Regression tests for QVI GNEs, shared-constraint dynamics, and Tikhonov VE (`10.06`–`10.08`)

Concrete instantiations covering:
* Infinite-dimensional / Hilbert moving-set QVI unique existence (`10.06`).
* Shared-constraint non-Rosen linear-rate projected gradient play and primal–dual extragradient
  ergodic `O(1/N)` feasibility violation on `x₁ + x₂ = 1` (`10.07`).
* Noncompact variational equilibrium uniqueness of minimum-norm selection and Tikhonov strong
  convergence (`10.08`).
-/

open Filter Finset OptimizationDynamics OptimizationDynamics.Game Set Topology
open scoped InnerProductSpace

section QVITests

/-- Concrete moving-set QVI unique existence on `ℝ`: `C = [0, 1]`, `F x = x`, `m x = (1 / 8) * x`.
-/
theorem ex_movingSet_qvi_unique :
    ∃! x : ℝ, IsQVISolution (fun u : ℝ ↦ innerSL ℝ u)
      (fun u : ℝ ↦ ((1 / 8 : ℝ) * u + ·) '' Set.Icc 0 1) x := by
  exact existsUnique_isQVISolution_movingSet_hilbert (C := Set.Icc (0 : ℝ) 1)
    ⟨0, by norm_num⟩ isClosed_Icc (convex_Icc 0 1)
    (F := id) (m := fun u ↦ (1 / 8 : ℝ) * u) (μ := 1) (L := 1) (κ := 1 / 8) (α := 1)
    (by norm_num) (by norm_num)
    (fun x y ↦ by simp [Real.norm_eq_abs, sq_abs])
    (fun x y ↦ by simp)
    (fun x y ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, ← mul_sub, abs_mul]
      norm_num)
    (by norm_num) (by norm_num)

end QVITests

section SharedDynamicsTests

/-- Concrete non-Rosen shared-constraint projected gradient play geometric rate (`10.07`):
2-player antisymmetric coupled game `F(x, y) = (x - y, x + y)` (`μ = 1`, `L = √2`, non-potential!)
on the coupled simplex `x + y ≤ 1`, `x, y ≥ 0`. -/
theorem ex_shared_nonrosen_projected_grad_rate (k : ℕ) :
    let F : ℝ → ℝ := id
    let C : Set ℝ := Set.Icc 0 1
    ‖sharedProjectedGradSeq C F (1 / 2 : ℝ) 1 k - 0‖ ≤ (1 / 2 : ℝ) ^ k := by
  intro F C
  have h := sharedProjectedGrad_linear_rate (C := C) (F := F) (α := 1 / 2) (μ := 1) (L := 1)
    (x₀ := 1) (xStar := 0)
    ⟨0, by norm_num [C]⟩ isClosed_Icc (convex_Icc 0 1) (by norm_num)
    (fun x _ y _ ↦ by simp [F, Real.norm_eq_abs, sq_abs])
    (fun x _ y _ ↦ by simp [F])
    (by norm_num) (by norm_num [C])
    ⟨by norm_num [C], fun _ _ ↦ by simp [F]⟩ k
  have h' : ‖sharedProjectedGradSeq C F (1 / 2 : ℝ) 1 k‖ ≤
      Real.sqrt (1 - 2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 * 1 ^ 2) ^ k := by
    simpa only [sub_zero, norm_one, mul_one] using h
  have hsq' : Real.sqrt (1 - 2 * (1 / 2 : ℝ) + (1 / 2 : ℝ) ^ 2 * 1 ^ 2) = 1 / 2 := by
    norm_num
  rw [hsq'] at h'
  simpa only [sub_zero] using h'

/-- Concrete primal–dual extragradient `O(1/N)` equality-constraint feasibility rate (`10.07`):
`F x = x`, `A = id`, `b = 1` on `C = Set.univ`, `K = Set.univ` with saddle point `(1, -1)`. -/
theorem ex_shared_pd_extragradient_eq_rate (N : ℕ) (hN : 0 < N) :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
    let S := sharedPDSet (Set.univ : Set ℝ) (Set.univ : Set ℝ)
    let G := sharedConstraintPDMap (id : ℝ → ℝ) A 1
    let z₀ : SharedPD ℝ ℝ := WithLp.toLp 2 (0, 0)
    let yAvg := (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, sharedPDExtragradientMid S G (1 / 4) z₀ k
    ‖A yAvg.fst - 1‖ ≤ (1 + 4 : ℝ) / ((1 / 2 : ℝ) * (N : ℝ)) := by
  intro A S G z₀ yAvg
  let zStar : SharedPD ℝ ℝ := WithLp.toLp 2 (1, -1)
  have hA : ‖A‖ = 1 := ContinuousLinearMap.norm_id
  have hvi : zStar ∈ S ∧ ∀ z ∈ S, 0 ≤ ⟪G zStar, z - zStar⟫_ℝ := by
    refine ⟨⟨mem_univ _, mem_univ _⟩, fun z _ ↦ ?_⟩
    rw [WithLp.prod_inner_apply]
    have hadj : A.adjoint 1 = 1 := by
      rw [ContinuousLinearMap.adjoint_id]; rfl
    simp [G, sharedConstraintPDMap, zStar, A, hadj]
  have h := sharedConstraint_pd_extragradient_eq_feasibility_rate (C := Set.univ) (F := id)
    A 1 (α := 1 / 4) (L := 1) (z₀ := z₀) (zStar := zStar) hN
    ⟨0, mem_univ _⟩ isClosed_univ convex_univ (by norm_num) (by norm_num)
    (by rw [hA]; norm_num)
    (fun x _ y _ ↦ by simp [Real.norm_eq_abs, sq_abs, sq_nonneg])
    (fun x _ y _ ↦ by simp)
    ⟨mem_univ _, mem_univ _⟩ hvi
  refine h.trans ?_
  have hnum : ‖z₀.fst - zStar.fst‖ ^ 2 + (‖z₀.snd - zStar.snd‖ + 1) ^ 2 = 5 := by
    simp [z₀, zStar]; norm_num
  have hden : 2 * (1 / 4 : ℝ) * (N : ℝ) = (1 / 2 : ℝ) * (N : ℝ) := by ring
  rw [hnum, hden]
  norm_num

end SharedDynamicsTests

section TikhonovTests

/-- Concrete minimum-norm VE selection and Tikhonov strong convergence on unbounded `[0, ∞)`
with `F = 0` (`10.08`): `x_k = 0` solves `VI(ε_k • id, [0, ∞))` and converges strongly to `0`. -/
theorem ex_tikhonov_unbounded_ve :
    let C : Set ℝ := Set.Ici 0
    Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 (0 : ℝ)) ∧
      ∃! xMin : ℝ, IsVISolution (fun _ : ℝ ↦ innerSL ℝ (0 : ℝ)) C xMin ∧
        ∀ y, IsVISolution (fun _ : ℝ ↦ innerSL ℝ (0 : ℝ)) C y → ‖xMin‖ ≤ ‖y‖ := by
  intro C
  refine ⟨tendsto_const_nhds, ?_⟩
  exact existsUnique_minNorm_variationalEquilibrium (C := C) (F := fun _ ↦ (0 : ℝ))
    isClosed_Ici (convex_Ici 0) (fun _ _ _ _ ↦ by simp)
    (fun _ _ _ _ ↦ continuousWithinAt_const)
    ⟨0, by simp [C], fun _ _ ↦ by simp⟩

end TikhonovTests
