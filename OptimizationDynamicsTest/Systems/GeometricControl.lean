/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Systems.GeometricControl

/-!
Smoke tests for geometric nonlinear control: the **3D Heisenberg group**
`X(x, y, z) = (1, 0, -y/2)`, `Y(x, y, z) = (0, 1, x/2)` on `ℝ × ℝ × ℝ`.
Proves `[X, Y] = (0, 0, 1)`, `SatisfiesLARC {X, Y}` at every point, and exact closed-form
commutator loop `Φ_Y(-t) ∘ Φ_X(-t) ∘ Φ_Y(t) ∘ Φ_X(t) (x, y, z) = (x, y, z + t²)`.
-/

open OptimizationDynamics.Systems VectorField

section Heisenberg

abbrev H3 := ℝ × ℝ × ℝ

/-- Left-invariant Heisenberg vector field `X(x, y, z) = (1, 0, -y / 2)`. -/
noncomputable def heisX (p : H3) : H3 := (1, 0, -p.2.1 / 2)

/-- Left-invariant Heisenberg vector field `Y(x, y, z) = (0, 1, x / 2)`. -/
noncomputable def heisY (p : H3) : H3 := (0, 1, p.1 / 2)

/-- Exact flow of `heisX`. -/
noncomputable def flowHeisX (t : ℝ) (p : H3) : H3 := (p.1 + t, p.2.1, p.2.2 - t * p.2.1 / 2)

/-- Exact flow of `heisY`. -/
noncomputable def flowHeisY (t : ℝ) (p : H3) : H3 := (p.1, p.2.1 + t, p.2.2 + t * p.1 / 2)

/-- **Exact Heisenberg commutator loop:** `commLoop flowHeisX flowHeisY t p = p + (0, 0, t²)`. -/
example (t : ℝ) (p : H3) :
    commLoop flowHeisX flowHeisY t p = (p.1, p.2.1, p.2.2 + t ^ 2) := by
  unfold commLoop flowHeisX flowHeisY
  ext <;> dsimp <;> ring

/-- **Exact Lie bracket `[heisX, heisY] = (0, 0, 1)`** everywhere on `ℝ³`. -/
theorem lieBracket_heisX_heisY (p : H3) : lieBracket ℝ heisX heisY p = (0, 0, 1) := by
  have hX : HasFDerivAt heisX
      ((0 : H3 →L[ℝ] ℝ).prod
        ((0 : H3 →L[ℝ] ℝ).prod ((-(1 / 2 : ℝ)) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))) p := by
    have h3 : HasFDerivAt (fun q : H3 ↦ -q.2.1 / 2)
        ((-(1 / 2 : ℝ)) •
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) p := by
      have hfst : HasFDerivAt (fun q : H3 ↦ q.2.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))) p :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))).hasFDerivAt
      refine (hfst.const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by ring)
    exact (hasFDerivAt_const (1 : ℝ) p).prodMk ((hasFDerivAt_const (0 : ℝ) p).prodMk h3)
  have hY : HasFDerivAt heisY
      ((0 : H3 →L[ℝ] ℝ).prod ((0 : H3 →L[ℝ] ℝ).prod
        ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)))) p := by
    have h3 : HasFDerivAt (fun q : H3 ↦ q.1 / 2)
        ((1 / 2 : ℝ) • ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p := by
      have hfst : HasFDerivAt (fun q : H3 ↦ q.1) (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) p :=
        (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt
      refine (hfst.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q ↦ by ring)
    exact (hasFDerivAt_const (0 : ℝ) p).prodMk ((hasFDerivAt_const (1 : ℝ) p).prodMk h3)
  rw [lieBracket_eq]
  dsimp only
  rw [hX.fderiv, hY.fderiv]
  ext
  · simp [heisX, heisY]
  · simp [heisX, heisY]
  · simp [heisX, heisY]; ring

/-- **Heisenberg system satisfies LARC at step `k = 1`** everywhere on `ℝ³`. -/
example (p : H3) : SatisfiesLARC ({heisX, heisY} : Set (H3 → H3)) p := by
  refine ⟨1, eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hX_mem : heisX p ∈ evalSpan (iteratedBrackets {heisX, heisY} 1) p :=
    Submodule.subset_span ⟨heisX, Or.inl (Or.inl rfl), rfl⟩
  have hY_mem : heisY p ∈ evalSpan (iteratedBrackets {heisX, heisY} 1) p :=
    Submodule.subset_span ⟨heisY, Or.inl (Or.inr rfl), rfl⟩
  have hZ_mem : ((0 : ℝ), (0 : ℝ), (1 : ℝ)) ∈ evalSpan (iteratedBrackets {heisX, heisY} 1) p := by
    rw [← lieBracket_heisX_heisY p]
    exact Submodule.subset_span ⟨lieBracket ℝ heisX heisY,
      Or.inr ⟨heisX, Or.inl rfl, heisY, Or.inr rfl, rfl⟩, rfl⟩
  have hcomb : v = v.1 • heisX p + v.2.1 • heisY p +
      (v.2.2 + v.1 * p.2.1 / 2 - v.2.1 * p.1 / 2) • ((0 : ℝ), (0 : ℝ), (1 : ℝ)) := by
    ext
    · simp [heisX, heisY]
    · simp [heisX, heisY]
    · simp [heisX, heisY]; ring
  rw [hcomb]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hX_mem) (Submodule.smul_mem _ _ hY_mem))
    (Submodule.smul_mem _ _ hZ_mem)

end Heisenberg
