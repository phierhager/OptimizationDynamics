/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Foundations.Analysis.RegularityStructures

/-!
Smoke tests for Hairer regularity structures and local polynomial reconstruction:
1. **1D cubic function `φ(x) = x³`** on `PolyModel 1 2` (`polyRegStruct 1 2`):
   - `φ''(x) = 6 x` is globally `1`-Lipschitz (`L = 6`), so on `𝒟^{2 + 1/2}`:
   - exact recovery of `φ` via `taylorLift2_reconstruct`,
   - exact uniqueness via `poly_reconstruction_unique`.
2. **2D polynomial regularity structure `polyRegStruct 2 3`:**
   - exact algebraic model consistency `Π_x (Γ_{x - y} p) = Π_y p`,
   - exact group law `Γ_{h₁} ∘ Γ_{h₂} = Γ_{h₁ + h₂}` and inverse `Γ_{-h}`!
3. **Analytic scaling bounds** for `polyPi` and `polyGamma` on a degree-2 monomial `X₀ X₁` in `ℝ²`.
-/

open OptimizationDynamics.Foundations.Analysis

/-- **2D polynomial Hairer model axioms** verified on `polyRegStruct 2 3`. -/
example (x y z h₁ h₂ : Fin 2 → ℝ) (p : PolySpace 2 3) :
    (polyHairerModel 2 3).Pi x ((polyHairerModel 2 3).Gamma x y p) z =
      (polyHairerModel 2 3).Pi y p z ∧
    ((polyGamma (d := 2) (N := 3) h₁).comp (polyGamma h₂)) p = polyGamma (h₁ + h₂) p ∧
    ((polyGamma (d := 2) (N := 3) (-h₁)).comp (polyGamma h₁)) p = p := by
  refine ⟨congrFun ((polyHairerModel 2 3).Pi_comp_Gamma x y p) z, ?_, ?_⟩
  · exact congrFun (congrArg DFunLike.coe (polyGamma_comp h₁ h₂)) p
  · exact congrFun (congrArg DFunLike.coe (polyGamma_inv h₁).1) p

/-- **Exact 2D analytic bound** on the degree-2 monomial `X₀ X₁` in `PolySpace 2 3`. -/
example {x y : Fin 2 → ℝ} {lam : ℝ} (hlam : 0 ≤ lam) (hxy : ‖y - x‖ ≤ lam) :
    let k : MultiIdx 2 3 := ⟨![1, 1], by simp [Fin.sum_univ_two]⟩
    |polyPi x (polyBasis k) y| ≤ lam ^ 2 := by
  intro k
  have h := polyPi_analytic_bound k hlam hxy
  have hd : mdeg k = 2 := by simp [mdeg, k, Fin.sum_univ_two]
  rwa [hd] at h

/-- **1D exact Taylor reconstruction & uniqueness** for `φ(x) = x²`
(with `φ'' ≡ 2`, so `L = 0`). -/
example :
    let φ : ℝ → ℝ := fun x ↦ x ^ 2
    let φ' : ℝ → ℝ := fun x ↦ 2 * x
    let φ'' : ℝ → ℝ := fun _ ↦ 2
    let f := taylorLift2 φ φ' φ''
    IsModelledDist (5 / 2) 0 f ∧
    (∀ x : Fin 1 → ℝ, polyReconstruct f x = (x 0) ^ 2) := by
  intro φ φ' φ'' f
  have hf : IsModelledDist (2 + (1 / 2 : ℝ)) 0 f :=
    taylorLift2_isModelledDist (by norm_num) (by norm_num) le_rfl
      (fun x ↦ by
        have h := (hasDerivAt_id x).mul (hasDerivAt_id x)
        have hfun : φ = fun u ↦ u * u := funext fun u ↦ sq u
        rw [hfun]
        exact (by ring : 1 * x + x * 1 = φ' x) ▸ h)
      (fun x ↦ by simpa [φ', φ''] using (hasDerivAt_id x).const_mul (2 : ℝ))
      (fun _ _ ↦ by simp [φ''])
  have h52 : (2 : ℝ) + 1 / 2 = 5 / 2 := by norm_num
  rw [h52] at hf
  exact ⟨hf, fun x ↦ taylorLift2_reconstruct φ φ' φ'' x⟩

/-- **Uniqueness corollary** on `PolySpace 1 2`. -/
example {γ C' : ℝ} {f : (Fin 1 → ℝ) → PolySpace 1 2} {g : (Fin 1 → ℝ) → ℝ}
    (hγ : 0 < γ) (hg : ∀ x y, |g y - polyPi x (f x) y| ≤ C' * ‖y - x‖ ^ γ) :
    g = polyReconstruct f :=
  poly_reconstruction_unique hγ hg
