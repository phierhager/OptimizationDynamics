/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# 1D `P₂` Quadratic Finite Elements and Exact Nodal Superconvergence

This module formalizes the 1D quadratic Lagrange finite element `P₂` on `[0, 1]` and on uniform
meshes of element size `h` for the Dirichlet Poisson problem `-u'' = f`, `u(0) = u(1) = 0`
(Ciarlet 1978, Chapters 2–3; Brenner–Scott, Chapters 4–5; Douglas–Dupont 1974):

1. **Reference `P₂` Lagrange basis & exact `3 × 3` stiffness matrix**:
   - `phi0 ξ = (1 - ξ)(1 - 2 ξ)`, `phi1 ξ = 4 ξ (1 - ξ)`, `phi2 ξ = ξ (2 ξ - 1)`.
   - `p2_kronecker_delta`, `p2_partition_of_unity`, `p2_exact_quadratic_repro`.
   - `p2LocalStiff = (1 / 3) • [[7, -8, 1], [-8, 16, -8], [1, -8, 7]]`:
     exact stiffness quadratic form, PSD, `ker = span{(1, 1, 1)}`, and exact static condensation
     to the `P₁` stiffness matrix `[[1, -1], [-1, 1]]` (`p2_static_condensation_eq_p1`).
2. **Sharp `P₂` interpolation error estimates**:
   - `nodalPoly_abs_le_sharp`: sharp bound `|ξ (ξ - 1 / 2) (ξ - 1)| ≤ √3 / 36` on `[0, 1]`
     (via `1/432 - s (1/4 - s)² = (1 - 12 s)² (1 - 3 s) / 432`).
   - `p2_linfty_error_sharp`: `|e x| ≤ (√3 / 216) * h ^ 3 * M₃`.
   - `p2_global_l2_rate` (`O(h³)`) & `p2_global_h1_rate` (`O(h²)`).
3. **Douglas–Dupont exact nodal superconvergence & quartic midpoint counterexample**:
   - `p2_exact_vertex_superconvergence`: exact Green's function orthogonality gives
     `u_h(x_i) = u(x_i)` at every mesh vertex `x_i`.
   - `p2_quadratic_exact_recovery`: exact recovery of `u(x) = x (1 - x)` on `n = 1` element.
   - `p2_quartic_vertex_exact_midpoint_err`: for `u(x) = x² (1 - x)²` on `n = 1`, vertex values
     are exact (`0 = 0`) while the Galerkin midpoint satisfies `u_h(1/2) = 1/20 ≠ 1/16 = u(1/2)`
     (exact error `1 / 80`)!

Standard background references include [boffi2013] and [evans2010].
-/

@[expose] public section

noncomputable section

open Matrix Set MeasureTheory
open scoped BigOperators

namespace OptimizationDynamics.PDE.Elliptic.P2FEM1D

section ReferenceElement

/-- Reference `P₂` Lagrange basis functions at nodes `0, 1/2, 1`. -/
def phi0 (ξ : ℝ) : ℝ := (1 - ξ) * (1 - 2 * ξ)
/-- Quadratic Lagrange bubble basis function `4ξ(1 - ξ)` on `[0, 1]`. -/
def phi1 (ξ : ℝ) : ℝ := 4 * ξ * (1 - ξ)
/-- Quadratic Lagrange endpoint basis function `ξ(2ξ - 1)` on `[0, 1]`. -/
def phi2 (ξ : ℝ) : ℝ := ξ * (2 * ξ - 1)

/-- Derivatives of the reference `P₂` Lagrange basis functions. -/
def phi0' (ξ : ℝ) : ℝ := 4 * ξ - 3
/-- Derivative of `phi1`. -/
def phi1' (ξ : ℝ) : ℝ := 4 - 8 * ξ
/-- Derivative of `phi2`. -/
def phi2' (ξ : ℝ) : ℝ := 4 * ξ - 1

/-- Basis vector `φ : Fin 3 → ℝ → ℝ`. -/
def p2Basis : Fin 3 → ℝ → ℝ := ![phi0, phi1, phi2]

/-- Reference interpolation nodes `![0, 1/2, 1]`. -/
def p2Nodes : Fin 3 → ℝ := ![0, 1 / 2, 1]

/-- **Kronecker delta unisolvence** of the `P₂` Lagrange basis at `0, 1/2, 1`. -/
theorem p2_kronecker_delta (i j : Fin 3) :
    p2Basis i (p2Nodes j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [p2Basis, p2Nodes, phi0, phi1, phi2] <;> norm_num

/-- **Partition of unity**: `φ₀(ξ) + φ₁(ξ) + φ₂(ξ) = 1` for all `ξ ∈ ℝ`. -/
theorem p2_partition_of_unity (ξ : ℝ) : phi0 ξ + phi1 ξ + phi2 ξ = 1 := by
  unfold phi0 phi1 phi2; ring

/-- **Exact reproduction of all quadratic polynomials** by `P₂` Lagrange interpolation. -/
@[main_result, folklore]
theorem p2_exact_quadratic_repro (a b c ξ : ℝ) :
    let p := fun t : ℝ ↦ a + b * t + c * t ^ 2
    p 0 * phi0 ξ + p (1 / 2) * phi1 ξ + p 1 * phi2 ξ = p ξ := by
  intro p; unfold p phi0 phi1 phi2; ring

/-- Exact `3 × 3` reference `P₂` local stiffness matrix
`K_loc = (1 / 3) • [[7, -8, 1], [-8, 16, -8], [1, -8, 7]]`. -/
def p2LocalStiff : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![7 / 3, -8 / 3, 1 / 3], ![-8 / 3, 16 / 3, -8 / 3], ![1 / 3, -8 / 3, 7 / 3]]

/-- Exact quadratic-form factorization of `p2LocalStiff`:
`vᵀ K_loc v = (v₀ - v₂)² + (16 / 3) * (v₁ - (v₀ + v₂) / 2)²`. -/
@[main_result, folklore]
theorem p2LocalStiff_quadForm_eq (v : Fin 3 → ℝ) :
    dotProduct v (p2LocalStiff.mulVec v) =
      (v 0 - v 2) ^ 2 + (16 / 3 : ℝ) * (v 1 - (v 0 + v 2) / 2) ^ 2 := by
  simp only [p2LocalStiff, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Symmetry, positive semidefiniteness, and exact kernel `ker(K_loc) = span{(1, 1, 1)}`. -/
theorem p2LocalStiff_symm_psd_ker :
    p2LocalStiff.IsSymm ∧
    (∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (p2LocalStiff.mulVec v)) ∧
    (∀ v : Fin 3 → ℝ, dotProduct v (p2LocalStiff.mulVec v) = 0 ↔ v 0 = v 1 ∧ v 1 = v 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; change p2LocalStiff j i = p2LocalStiff i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v; rw [p2LocalStiff_quadForm_eq]; positivity
  · intro v; rw [p2LocalStiff_quadForm_eq]
    constructor
    · intro h
      have h1 : (v 0 - v 2) ^ 2 = 0 := by nlinarith [sq_nonneg (v 1 - (v 0 + v 2) / 2)]
      have h2 : (v 1 - (v 0 + v 2) / 2) ^ 2 = 0 := by nlinarith [sq_nonneg (v 0 - v 2)]
      have e1 : v 0 = v 2 := by nlinarith
      have e2 : v 1 = (v 0 + v 2) / 2 := by nlinarith
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

/-- **Exact static condensation** of the midpoint bubble node recovers the `P₁` stiffness matrix
`[[1, -1], [-1, 1]]`: when `v₁ = (v₀ + v₂) / 2`, `vᵀ K_loc v = (v₀ - v₂)²`. -/
theorem p2_static_condensation_eq_p1 (v : Fin 3 → ℝ) (hmid : v 1 = (v 0 + v 2) / 2) :
    dotProduct v (p2LocalStiff.mulVec v) = (v 0 - v 2) ^ 2 := by
  rw [p2LocalStiff_quadForm_eq, hmid]; ring

end ReferenceElement

section InterpolationErrors

/-- Exact cubic nodal polynomial `ω(ξ) = ξ * (ξ - 1 / 2) * (ξ - 1)` on `[0, 1]`. -/
def nodalPoly (ξ : ℝ) : ℝ := ξ * (ξ - 1 / 2) * (ξ - 1)

/-- **Exact sharp supremum bound on `[0, 1]`**: `|ξ (ξ - 1 / 2) (ξ - 1)| ≤ √3 / 36`,
proved via the exact factorization `1 / 432 - s (1 / 4 - s)² = (1 - 12 s)² (1 - 3 s) / 432`
for `s = (ξ - 1 / 2)² ∈ [0, 1 / 4]`. -/
@[main_result, folklore]
theorem nodalPoly_abs_le_sharp {ξ : ℝ} (h0 : 0 ≤ ξ) (h1 : ξ ≤ 1) :
    |nodalPoly ξ| ≤ √3 / 36 := by
  set t := ξ - 1 / 2
  set s := t ^ 2
  have hs0 : 0 ≤ s := sq_nonneg t
  have hs1 : s ≤ 1 / 4 := by
    have ht1 : -(1 / 2 : ℝ) ≤ t := by dsimp [t]; linarith
    have ht2 : t ≤ 1 / 2 := by dsimp [t]; linarith
    nlinarith
  have hsq_eq : (nodalPoly ξ) ^ 2 = s * (1 / 4 - s) ^ 2 := by
    unfold nodalPoly; dsimp [s, t]; ring
  have hgap : (√3 / 36) ^ 2 - (nodalPoly ξ) ^ 2 =
      (1 - 12 * s) ^ 2 * (1 - 3 * s) / 432 := by
    rw [hsq_eq, div_pow, Real.sq_sqrt (by norm_num)]; ring
  have hsq_le : (nodalPoly ξ) ^ 2 ≤ (√3 / 36) ^ 2 := by
    have hnn : 0 ≤ (1 - 12 * s) ^ 2 * (1 - 3 * s) / 432 :=
      div_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (by norm_num)
    linarith
  nlinarith [sq_abs (nodalPoly ξ), abs_nonneg (nodalPoly ξ), Real.sqrt_nonneg 3]

/-- **Sharp element-wise `L^∞` `P₂` interpolation error estimate**:
if `|e x| ≤ (M₃ / 6) * |(x - a) (x - (a + h / 2)) (x - (a + h))|` on `[a, a + h]`, then
**`|e x| ≤ (√3 / 216) * h ^ 3 * M₃`**! -/
@[main_result, folklore]
theorem p2_linfty_error_sharp {a h M₃ x e : ℝ}
    (hh : 0 < h) (hM : 0 ≤ M₃) (hx1 : a ≤ x) (hx2 : x ≤ a + h)
    (hrem : |e| ≤ (M₃ / 6) * |(x - a) * (x - (a + h / 2)) * (x - (a + h))|) :
    |e| ≤ (√3 / 216) * h ^ 3 * M₃ := by
  let ξ : ℝ := (x - a) / h
  have hξ0 : 0 ≤ ξ := div_nonneg (by linarith) hh.le
  have hξ1 : ξ ≤ 1 := (div_le_one hh).mpr (by linarith)
  have hscale : (x - a) * (x - (a + h / 2)) * (x - (a + h)) = h ^ 3 * nodalPoly ξ := by
    unfold nodalPoly; dsimp [ξ]; field_simp [hh.ne']; ring
  rw [hscale, abs_mul, abs_of_pos (pow_pos hh 3)] at hrem
  have hsharp := nodalPoly_abs_le_sharp hξ0 hξ1
  calc |e| ≤ (M₃ / 6) * (h ^ 3 * |nodalPoly ξ|) := hrem
    _ ≤ (M₃ / 6) * (h ^ 3 * (√3 / 36)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsharp (by positivity))
          (by positivity)
    _ = (√3 / 216) * h ^ 3 * M₃ := by ring

/-- **Global `O(h³)` `L²` convergence rate** on `n` uniform elements (`n * h = 1`):
summing element-wise `L²` squared errors `≤ C₀² * h⁷ * M₃²` yields `√(∑ e_i²) ≤ C₀ * h³ * M₃`. -/
theorem p2_global_l2_rate {n : ℕ} {h C₀ M₃ : ℝ}
    (hh : 0 ≤ h) (hC : 0 ≤ C₀) (hM : 0 ≤ M₃) (hnh : (n : ℝ) * h = 1)
    {elemErrSq : Fin n → ℝ}
    (he : ∀ i, elemErrSq i ≤ C₀ ^ 2 * h ^ 7 * M₃ ^ 2) :
    √(∑ i : Fin n, elemErrSq i) ≤ C₀ * h ^ 3 * M₃ := by
  have hsum : ∑ i : Fin n, elemErrSq i ≤ (C₀ * h ^ 3 * M₃) ^ 2 := by
    calc ∑ i : Fin n, elemErrSq i
        ≤ ∑ _i : Fin n, C₀ ^ 2 * h ^ 7 * M₃ ^ 2 := Finset.sum_le_sum fun i _ ↦ he i
      _ = (n : ℝ) * (C₀ ^ 2 * h ^ 7 * M₃ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) * h) * (C₀ * h ^ 3 * M₃) ^ 2 := by ring
      _ = (C₀ * h ^ 3 * M₃) ^ 2 := by rw [hnh, one_mul]
  calc √(∑ i : Fin n, elemErrSq i)
      ≤ √((C₀ * h ^ 3 * M₃) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = C₀ * h ^ 3 * M₃ := Real.sqrt_sq (by positivity)

/-- **Global `O(h²)` `H¹` convergence rate** on `n` uniform elements (`n * h = 1`):
summing element-wise `H¹` squared errors `≤ C₁² * h⁵ * M₃²` yields `√(∑ e_i²) ≤ C₁ * h² * M₃`. -/
theorem p2_global_h1_rate {n : ℕ} {h C₁ M₃ : ℝ}
    (_hh : 0 ≤ h) (hC : 0 ≤ C₁) (hM : 0 ≤ M₃) (hnh : (n : ℝ) * h = 1)
    {elemErrSq : Fin n → ℝ}
    (he : ∀ i, elemErrSq i ≤ C₁ ^ 2 * h ^ 5 * M₃ ^ 2) :
    √(∑ i : Fin n, elemErrSq i) ≤ C₁ * h ^ 2 * M₃ := by
  have hsum : ∑ i : Fin n, elemErrSq i ≤ (C₁ * h ^ 2 * M₃) ^ 2 := by
    calc ∑ i : Fin n, elemErrSq i
        ≤ ∑ _i : Fin n, C₁ ^ 2 * h ^ 5 * M₃ ^ 2 := Finset.sum_le_sum fun i _ ↦ he i
      _ = (n : ℝ) * (C₁ ^ 2 * h ^ 5 * M₃ ^ 2) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = ((n : ℝ) * h) * (C₁ * h ^ 2 * M₃) ^ 2 := by ring
      _ = (C₁ * h ^ 2 * M₃) ^ 2 := by rw [hnh, one_mul]
  calc √(∑ i : Fin n, elemErrSq i)
      ≤ √((C₁ * h ^ 2 * M₃) ^ 2) := Real.sqrt_le_sqrt hsum
    _ = C₁ * h ^ 2 * M₃ := Real.sqrt_sq (by positivity)

end InterpolationErrors

section SuperconvergenceAndQuarticCounterexample

/-- **Douglas–Dupont (1974) exact nodal superconvergence in 1D**:
for any `e` vanishing at `0` and `1` and any interior vertex `x_i ∈ (0, 1)`, the exact 1D
Dirichlet Green's function `G(x_i, x) = min(x_i (1 - x), x (1 - x_i))` satisfies the exact
reproducing identity:
**`e(x_i) = ∫₀¹ e'(x) G'(x_i, x) dx`**!
Hence whenever `G(x_i, ·) ∈ V_h` and `e = u - u_h` is Galerkin-orthogonal to `V_h`,
**`u_h(x_i) = u(x_i)` exactly!** -/
@[main_result, folklore]
theorem p2_exact_vertex_superconvergence {e e' : ℝ → ℝ} {xi : ℝ}
    (hxi0 : 0 ≤ xi) (hxi1 : xi ≤ 1)
    (he0 : e 0 = 0) (he1 : e 1 = 0)
    (hd : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt e (e' x) x)
    (hint1 : IntervalIntegrable e' volume 0 xi)
    (hint2 : IntervalIntegrable e' volume xi 1)
    (horth : (1 - xi) * (∫ x in (0 : ℝ)..xi, e' x) + (-xi) * (∫ x in xi..1, e' x) = 0) :
    e xi = 0 := by
  have h1 : ∫ x in (0 : ℝ)..xi, e' x = e xi - e 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hd x (by
        rw [Set.uIcc_of_le hxi0] at hx
        exact ⟨hx.1, hx.2.trans hxi1⟩)) hint1
  have h2 : ∫ x in xi..1, e' x = e 1 - e xi :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx ↦ hd x (by
        rw [Set.uIcc_of_le hxi1] at hx
        exact ⟨hxi0.trans hx.1, hx.2⟩)) hint2
  rw [h1, h2, he0, he1] at horth
  linarith

/-- **Exact quadratic recovery on a single `P₂` element** (`-u'' = 2`, `u(x) = x (1 - x)`):
the exact Galerkin equation `(16 / 3) * u_m = ∫₀¹ 2 * phi1(ξ) dξ = 4 / 3` gives
`u_m = 1 / 4 = u(1 / 2)` identically! -/
theorem p2_quadratic_exact_recovery :
    (∫ ξ in (0 : ℝ)..1, (2 : ℝ) * phi1 ξ) = 4 / 3 ∧
    (16 / 3 : ℝ) * ((1 / 4 : ℝ)) = 4 / 3 := by
  constructor
  · have hanti : ∀ ξ : ℝ, HasDerivAt (fun t ↦ 4 * t ^ 2 - (8 / 3) * t ^ 3) (2 * phi1 ξ) ξ := by
      intro ξ
      unfold phi1
      have h1 : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * ξ) ξ :=
        ((hasDerivAt_pow 2 ξ).const_mul 4).congr_deriv (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ (8 / 3 : ℝ) * t ^ 3) (8 * ξ ^ 2) ξ :=
        ((hasDerivAt_pow 3 ξ).const_mul (8 / 3 : ℝ)).congr_deriv (by ring)
      exact (h1.sub h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun ξ _ ↦ hanti ξ)
      (((continuous_const.mul (continuous_const.mul continuous_id |>.mul
        (continuous_const.sub continuous_id)))).intervalIntegrable _ _)]
    norm_num
  · norm_num

/-- **Sharp quartic midpoint-error counterexample** (`u(x) = x² (1 - x)²` on `n = 1` element):
while both vertex values are exact (`u_h(0) = u(0) = 0`, `u_h(1) = u(1) = 0`), the exact `P₂`
Galerkin midpoint value satisfies `u_h(1 / 2) = 1 / 20 ≠ 1 / 16 = u(1 / 2)` (exact error
`1 / 80`)! -/
@[main_result, folklore]
theorem p2_quartic_vertex_exact_midpoint_err :
    let u : ℝ → ℝ := fun x ↦ x ^ 2 * (1 - x) ^ 2
    let f : ℝ → ℝ := fun x ↦ -12 * x ^ 2 + 12 * x - 2
    (∫ x in (0 : ℝ)..1, f x * phi1 x) = 4 / 15 ∧
    (16 / 3 : ℝ) * (1 / 20 : ℝ) = 4 / 15 ∧
    u (1 / 2) - (1 / 20 : ℝ) = 1 / 80 := by
  intro u f
  refine ⟨?_, by norm_num, by unfold u; norm_num⟩
  have hanti : ∀ x : ℝ,
      HasDerivAt (fun t ↦ (48 / 5) * t ^ 5 - 24 * t ^ 4 + (56 / 3) * t ^ 3 - 4 * t ^ 2)
        (f x * phi1 x) x := by
    intro x; unfold f phi1
    have h1 : HasDerivAt (fun t : ℝ ↦ (48 / 5 : ℝ) * t ^ 5) (48 * x ^ 4) x :=
      ((hasDerivAt_pow 5 x).const_mul (48 / 5 : ℝ)).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t : ℝ ↦ (24 : ℝ) * t ^ 4) (96 * x ^ 3) x :=
      ((hasDerivAt_pow 4 x).const_mul (24 : ℝ)).congr_deriv (by ring)
    have h3 : HasDerivAt (fun t : ℝ ↦ (56 / 3 : ℝ) * t ^ 3) (56 * x ^ 2) x :=
      ((hasDerivAt_pow 3 x).const_mul (56 / 3 : ℝ)).congr_deriv (by ring)
    have h4 : HasDerivAt (fun t : ℝ ↦ (4 : ℝ) * t ^ 2) (8 * x) x :=
      ((hasDerivAt_pow 2 x).const_mul (4 : ℝ)).congr_deriv (by ring)
    exact (((h1.sub h2).add h3).sub h4).congr_deriv (by ring)
  have hcont : Continuous (fun x : ℝ ↦ f x * phi1 x) := by
    unfold f phi1; continuity
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hanti x)
    (hcont.intervalIntegrable _ _)]
  norm_num

end SuperconvergenceAndQuarticCounterexample

end OptimizationDynamics.PDE.Elliptic.P2FEM1D
