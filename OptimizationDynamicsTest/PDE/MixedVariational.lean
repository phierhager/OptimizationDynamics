/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.PDE.Elliptic.MixedVariational

/-!
# Regression tests for Babuška–Brezzi inf-sup stability and saddle-point well-posedness

Exercises `SatisfiesInfSup`, `bnb_well_posed_iff`, `bnbSolutionOperator`, `babuska_cea_error_le`,
`exists_lifting_of_infSup`, and `brezzi_saddle_point_of_coercive` on non-coercive concrete models.
-/

open OptimizationDynamics.PDE.Elliptic

section BNBTests

/-- Signed bilinear form `a x y = -x * y` on `ℝ`: fails coercivity, yet satisfies inf-sup with
`α = 1` and is well-posed by Banach–Nečas–Babuška. -/
example :
    let a : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := -(ContinuousLinearMap.mul ℝ ℝ)
    SatisfiesInfSup a 1 ∧ Function.Bijective a := by
  intro a
  have hinf : SatisfiesInfSup a 1 := by
    refine ⟨one_pos, fun u ↦ ?_⟩
    have hval : ‖a u‖ = ‖u‖ := by
      refine le_antisymm ?_ ?_
      · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun v ↦ ?_
        change |-(u * v)| ≤ ‖u‖ * ‖v‖
        simp [abs_mul]
      · have h := (a u).le_opNorm (1 : ℝ)
        rwa [show ‖a u 1‖ = ‖u‖ by simp [a], norm_one, mul_one] at h
    simp [hval]
  have hnd : ∀ v : ℝ, (∀ u : ℝ, a u v = 0) → v = 0 := by
    intro v hv
    have h := hv 1
    simpa [a] using h
  exact ⟨hinf, (bnb_well_posed_iff a).mpr ⟨⟨1, hinf⟩, hnd⟩⟩

end BNBTests

section BrezziTests

/-- Concrete non-coercive saddle-point system on the Hilbert space `V = EuclideanSpace ℝ (Fin 2)`,
`Q = ℝ`: `a (x, y) = x 0 * y 0` (NOT coercive on `V`!) and `b (x, q) = x 1 * q`.
On `ker b = {x | x 1 = 0}`, `a` is coercive with `α = 1`, and `b.flip` satisfies inf-sup with
`β = 1`, so Brezzi's theorem gives a unique solution `(u, p)` with explicit stability bounds. -/
example (f : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) (g : StrongDual ℝ ℝ) :
    let e0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (0 : Fin 2)
    let e1 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) := EuclideanSpace.proj (1 : Fin 2)
    let a : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
      ((ContinuousLinearMap.mul ℝ ℝ).comp e0).flip.comp e0
    let b : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ →L[ℝ] ℝ :=
      (ContinuousLinearMap.mul ℝ ℝ).comp e1
    ∃! up : EuclideanSpace ℝ (Fin 2) × ℝ,
      (∀ v : EuclideanSpace ℝ (Fin 2), a up.1 v + b v up.2 = f v) ∧
      (∀ q : ℝ, b up.1 q = g q) ∧
      ‖up.1‖ ≤ (1 / 1) * ‖f‖ + (1 / 1) * (1 + ‖a‖ / 1) * ‖g‖ ∧
      ‖up.2‖ ≤ (1 / 1) * (1 + ‖a‖ / 1) * ‖f‖ + (‖a‖ / 1 ^ 2) * (1 + ‖a‖ / 1) * ‖g‖ := by
  intro e0 e1 a b
  have hco : ∀ v : EuclideanSpace ℝ (Fin 2), v ∈ bilinKer b → (1 : ℝ) * ‖v‖ * ‖v‖ ≤ a v v := by
    intro v hv
    have hv1 : v 1 = 0 := by
      have h := (mem_bilinKer_iff b v).mp hv 1
      simpa [b, e1] using h
    have hnorm_sq : ‖v‖ ^ 2 = v 0 * v 0 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hv1]
      simp [sq]
    change 1 * ‖v‖ * ‖v‖ ≤ v 0 * v 0
    rw [one_mul, ← sq, hnorm_sq]
  have hb : SatisfiesInfSup b.flip 1 := by
    refine ⟨one_pos, fun q ↦ ?_⟩
    let v1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
    have h := (b.flip q).le_opNorm v1
    have hnorm1 : ‖v1‖ = 1 := by simp [v1]
    rw [hnorm1, mul_one] at h
    have hval : ‖b.flip q v1‖ = ‖q‖ := by
      change |1 * q| = |q|
      simp
    linarith [h, hval]
  exact brezzi_saddle_point_of_coercive a b one_pos hco hb f g

end BrezziTests
