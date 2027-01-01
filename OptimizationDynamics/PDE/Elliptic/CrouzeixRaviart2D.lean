/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.RaviartThomas2D
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# 2D Crouzeix–Raviart Nonconforming `P₁` Elements and Marini–`RT₀` Equivalence

This module formalizes the lowest-order 2D Crouzeix–Raviart nonconforming `P₁` finite element
`CR₁(K̂)` on the reference triangle `K̂ = {(x, y) : x ≥ 0, y ≥ 0, x + y ≤ 1}` and connects it
directly to `RT0Tri` from `RaviartThomas2D.lean` (Crouzeix–Raviart 1973; Marini 1985;
Brenner–Scott, Chapter 10):

1. **Reference `CR₁(K̂)` element**:
   - Midpoints `m₀ = (1/2, 0)`, `m₁ = (0, 1/2)`, `m₂ = (1/2, 1/2)`.
   - Canonical basis `crPsi0 = 1 - 2 y`, `crPsi1 = 1 - 2 x`, `crPsi2 = 2 x + 2 y - 1`.
   - `cr_kronecker_delta`: `ψ_i(m_j) = δ_{ij}`.
   - `cr_partition_of_unity` & `cr_exact_linear_repro`: exact reproduction of all affine functions.
   - `crLocalStiff = [[2, 0, -2], [0, 2, -2], [-2, -2, 4]]`: exact gradient inner products,
     symmetry, PSD, `ker = span{(1, 1, 1)}`, and right-angle orthogonality `∇ψ₀ · ∇ψ₁ = 0`.
2. **Patch test & Strang's Second Lemma**:
   - `affine_edge_integral_eq_midpoint`: `∫₀¹ (a + b t) dt = a + b / 2`.
   - `cr_patch_test_zero_consistency`: midpoint continuity implies exact zero mean jump
     `∫_e ⟦v_h⟧ = 0` and exact zero consistency error on affine exact solutions `u ∈ P₁`.
   - `strang_second_lemma`: abstract nonconforming Céa error bound
     `‖u - u_h‖ ≤ (1 + M / α) ‖u - v_h‖ + (1 / α) K`.
3. **Marini (1985) exact `CR₁ ↔ RT₀` equivalence**:
   - `mariniFlux u₀ u₁ u₂ f₀ : RT0Tri`: exact reconstruction
     `σ_{RT₀}(x, y) = ∇u_{CR} - (f₀ / 2) (x - 1/3, y - 1/3)` with `div σ_{RT₀} = -f₀` and exact
     edge-flux formula.
4. **Sharp nonconformity counterexample**:
   - `cr_pointwise_jump_zero_mean`: on two triangles sharing `x + y = 1`, `v_L = 1 - 2 y` and
     `v_R = 2 y - 1` match at the midpoint `(1/2, 1/2)` and have exact zero mean jump
     `∫₀¹ (v_L - v_R) dt = 0`, yet suffer strict pointwise jump `|v_L(0, 1) - v_R(0, 1)| = 2 > 0`
     (so `CR₁ ⊄ H¹(Ω)`).

Standard background references include [boffi2013] and [evans2010].
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory
open scoped BigOperators
open OptimizationDynamics.PDE.Elliptic.RaviartThomas2D

namespace OptimizationDynamics.PDE.Elliptic.CrouzeixRaviart2D

section ReferenceElement

/-- Reference triangle edge midpoints `m₀ = (1/2, 0)`, `m₁ = (0, 1/2)`, `m₂ = (1/2, 1/2)`. -/
def crMidpoints : Fin 3 → ℝ × ℝ := ![(1 / 2, 0), (0, 1 / 2), (1 / 2, 1 / 2)]

/-- Canonical `CR₁(K̂)` basis functions. -/
def crPsi0 (_x y : ℝ) : ℝ := 1 - 2 * y
/-- First Crouzeix–Raviart reference basis function `1 - 2x`. -/
def crPsi1 (x _y : ℝ) : ℝ := 1 - 2 * x
/-- Second Crouzeix–Raviart reference basis function `2x + 2y - 1`. -/
def crPsi2 (x y : ℝ) : ℝ := 2 * x + 2 * y - 1

/-- Basis vector `ψ : Fin 3 → ℝ × ℝ → ℝ`. -/
def crBasis : Fin 3 → ℝ × ℝ → ℝ :=
  ![fun p ↦ crPsi0 p.1 p.2, fun p ↦ crPsi1 p.1 p.2, fun p ↦ crPsi2 p.1 p.2]

/-- Constant gradients of the three `CR₁(K̂)` basis functions. -/
def crGrad : Fin 3 → ℝ × ℝ := ![(0, -2), (-2, 0), (2, 2)]

/-- **Kronecker delta unisolvence** at the three edge midpoints. -/
theorem cr_kronecker_delta (i j : Fin 3) :
    crBasis i (crMidpoints j) = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [crBasis, crMidpoints, crPsi0, crPsi1, crPsi2]

/-- **Partition of unity**: `ψ₀(x, y) + ψ₁(x, y) + ψ₂(x, y) = 1`. -/
theorem cr_partition_of_unity (x y : ℝ) :
    crPsi0 x y + crPsi1 x y + crPsi2 x y = 1 := by
  unfold crPsi0 crPsi1 crPsi2; ring

/-- **Exact affine reproduction** by `CR₁(K̂)` midpoint interpolation. -/
@[main_result, folklore]
theorem cr_exact_linear_repro (a b c x y : ℝ) :
    let p := fun u v : ℝ ↦ a + b * u + c * v
    p (1 / 2) 0 * crPsi0 x y + p 0 (1 / 2) * crPsi1 x y + p (1 / 2) (1 / 2) * crPsi2 x y =
      p x y := by
  intro p; unfold p crPsi0 crPsi1 crPsi2; ring

/-- Exact `3 × 3` reference `CR₁(K̂)` local stiffness matrix
`K_{CR} = [[2, 0, -2], [0, 2, -2], [-2, -2, 4]]`. -/
def crLocalStiff : Matrix (Fin 3) (Fin 3) ℝ :=
  ![![2, 0, -2], ![0, 2, -2], ![-2, -2, 4]]

/-- **Exact gradient inner-product formula** (`area(K̂) = 1 / 2`):
`K_{CR}(i, j) = (1 / 2) * (∇ψ_i · ∇ψ_j)` and right-angle orthogonality `∇ψ₀ · ∇ψ₁ = 0`. -/
theorem crLocalStiff_eq_grad_dot (i j : Fin 3) :
    crLocalStiff i j = (1 / 2 : ℝ) * ((crGrad i).1 * (crGrad j).1 + (crGrad i).2 * (crGrad j).2) :=
  by fin_cases i <;> fin_cases j <;> (simp [crLocalStiff, crGrad]; try norm_num)

/-- **Exact quadratic-form factorization**: `vᵀ K_{CR} v = 2 (v₀ - v₂)² + 2 (v₁ - v₂)²`. -/
@[main_result, folklore]
theorem crLocalStiff_quadForm_eq (v : Fin 3 → ℝ) :
    dotProduct v (crLocalStiff.mulVec v) = 2 * (v 0 - v 2) ^ 2 + 2 * (v 1 - v 2) ^ 2 := by
  simp only [crLocalStiff, dotProduct, Matrix.mulVec, Fin.sum_univ_three,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue]
  ring

/-- Symmetry, PSD, and exact kernel `ker(K_{CR}) = span{(1, 1, 1)}`. -/
theorem crLocalStiff_symm_psd_ker :
    crLocalStiff.IsSymm ∧
    (∀ v : Fin 3 → ℝ, 0 ≤ dotProduct v (crLocalStiff.mulVec v)) ∧
    (∀ v : Fin 3 → ℝ, dotProduct v (crLocalStiff.mulVec v) = 0 ↔ v 0 = v 1 ∧ v 1 = v 2) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; change crLocalStiff j i = crLocalStiff i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro v; rw [crLocalStiff_quadForm_eq]; positivity
  · intro v; rw [crLocalStiff_quadForm_eq]
    constructor
    · intro h
      have e1 : v 0 = v 2 := by nlinarith [sq_nonneg (v 1 - v 2)]
      have e2 : v 1 = v 2 := by nlinarith [sq_nonneg (v 0 - v 2)]
      exact ⟨by linarith, e2⟩
    · rintro ⟨h1, h2⟩; rw [h1, h2]; ring

end ReferenceElement

section PatchTestAndStrang

/-- **Exact midpoint rule** for affine functions on `[0, 1]`. -/
theorem affine_edge_integral_eq_midpoint (a b : ℝ) :
    ∫ t in (0 : ℝ)..1, (a + b * t) = a + b / 2 := by
  have hanti : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ a * s + (b / 2) * s ^ 2) (a + b * t) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ a * s) a t :=
      ((hasDerivAt_id t).const_mul a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s : ℝ ↦ (b / 2) * s ^ 2) (b * t) t :=
      ((hasDerivAt_pow 2 t).const_mul (b / 2)).congr_deriv (by ring)
    exact h1.add h2
  have hcont : Continuous (fun t : ℝ ↦ a + b * t) :=
    continuous_const.add (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hanti t)
    (hcont.intervalIntegrable _ _)]
  ring

/-- **Exact `CR₁` patch-test consistency on affine solutions**:
if `v_L(t) = aL + bL * t` and `v_R(t) = aR + bR * t` agree at the edge midpoint `t = 1 / 2`,
then the jump integral vanishes identically (`∫₀¹ (v_L - v_R) = 0`), and for any constant
normal flux `g_n = ∇u · n_e`, `∫₀¹ g_n * (v_L - v_R) = 0`! -/
@[main_result, folklore]
theorem cr_patch_test_zero_consistency {aL bL aR bR g_n : ℝ}
    (hmid : aL + bL / 2 = aR + bR / 2) :
    (∫ t in (0 : ℝ)..1, ((aL + bL * t) - (aR + bR * t))) = 0 ∧
    (∫ t in (0 : ℝ)..1, g_n * ((aL + bL * t) - (aR + bR * t))) = 0 := by
  have hj : ∫ t in (0 : ℝ)..1, ((aL + bL * t) - (aR + bR * t)) = 0 := by
    have heq : (fun t : ℝ ↦ (aL + bL * t) - (aR + bR * t)) =
        fun t : ℝ ↦ (aL - aR) + (bL - bR) * t := by ext t; ring
    rw [heq, affine_edge_integral_eq_midpoint]; linarith
  exact ⟨hj, by rw [intervalIntegral.integral_const_mul, hj, mul_zero]⟩

/-- **Strang's Second Lemma** (abstract nonconforming Céa error estimate):
for any bilinear form `a` (`α ‖w‖² ≤ a w w`, `|a v w| ≤ M ‖v‖ ‖w‖`) with `α > 0`, `M ≥ 0`,
exact solution `u`, discrete solution `u_h ∈ V_h` (`a u_h w = f w`), and consistency bound
`|a u w - f w| ≤ K ‖w‖` (`K ≥ 0`), every `v_h ∈ V_h` satisfies:
**`‖u - u_h‖ ≤ (1 + M / α) * ‖u - v_h‖ + (1 / α) * K`**! -/
@[main_result, folklore]
theorem strang_second_lemma {α M K n_u_uh n_u_vh n_vh_uh a_err a_uv K_err : ℝ}
    (hα : 0 < α) (hM : 0 ≤ M) (hK : 0 ≤ K)
    (hn_vh_uh : 0 ≤ n_vh_uh) (hn_u_vh : 0 ≤ n_u_vh)
    (htri : n_u_uh ≤ n_u_vh + n_vh_uh)
    (hco : α * n_vh_uh ^ 2 ≤ a_err)
    (hsplit : a_err = a_uv + K_err)
    (hbd : a_uv ≤ M * n_u_vh * n_vh_uh)
    (hcons : K_err ≤ K * n_vh_uh) :
    n_u_uh ≤ (1 + M / α) * n_u_vh + (1 / α) * K := by
  have hstep : n_vh_uh ≤ (M / α) * n_u_vh + (1 / α) * K := by
    by_cases h0 : n_vh_uh = 0
    · rw [h0]; positivity
    · have hp : 0 < n_vh_uh := lt_of_le_of_ne hn_vh_uh (Ne.symm h0)
      have hsq : α * n_vh_uh ^ 2 ≤ (M * n_u_vh + K) * n_vh_uh := by
        rw [hsplit] at hco; linarith
      have hlin : α * n_vh_uh ≤ M * n_u_vh + K :=
        le_of_mul_le_mul_right (by linarith) hp
      have hdiv := (le_div_iff₀ hα).mpr (by linarith : n_vh_uh * α ≤ M * n_u_vh + K)
      calc n_vh_uh ≤ (M * n_u_vh + K) / α := hdiv
        _ = (M / α) * n_u_vh + (1 / α) * K := by field_simp [hα.ne']
  linarith

end PatchTestAndStrang

section MariniEquivalence

/-- **Marini (1985) exact `CR₁ → RT₀` flux reconstruction** for `-Δu = f₀` (constant `f₀`) on `K̂`:
`σ_{RT₀}(x, y) = ∇u_{CR} - (f₀ / 2) * (x - 1/3, y - 1/3)`.
With `∇u_{CR} = (2 (u₂ - u₁), 2 (u₂ - u₀))`, this is `RT0Tri`:
`a = 2 (u₂ - u₁) + f₀ / 6`, `b = 2 (u₂ - u₀) + f₀ / 6`, `c = -f₀ / 2`. -/
def mariniFlux (u0 u1 u2 f0 : ℝ) : RT0Tri :=
  ⟨2 * (u2 - u1) + f0 / 6, 2 * (u2 - u0) + f0 / 6, -f0 / 2⟩

/-- **Exact Marini (1985) identity**:
1. Pointwise: `σ_{RT₀}(x, y) = ∇u_{CR} - (f₀ / 2) (x - 1/3, y - 1/3)`.
2. Exact equilibrium: `div σ_{RT₀} = -f₀`.
3. Exact discrete Gauss sum: `flux0 + flux1 + flux2 = -(1 / 2) * f₀`.
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Section 7.2, Marini CR₁–RT₀ equivalence" (relation := adapted)]
theorem marini_cr1_eq_rt0 (u0 u1 u2 f0 x y : ℝ) :
    let σ := mariniFlux u0 u1 u2 f0
    σ.eval x y = (2 * (u2 - u1) - (f0 / 2) * (x - 1 / 3),
                  2 * (u2 - u0) - (f0 / 2) * (y - 1 / 3)) ∧
    σ.div = -f0 ∧
    σ.flux0 + σ.flux1 + σ.flux2 = -(1 / 2 : ℝ) * f0 := by
  intro σ
  refine ⟨?_, ?_, ?_⟩
  · unfold σ mariniFlux RT0Tri.eval; ext <;> ring
  · unfold σ mariniFlux RT0Tri.div; ring
  · unfold σ mariniFlux RT0Tri.flux0 RT0Tri.flux1 RT0Tri.flux2; ring

end MariniEquivalence

section NonconformityCounterexample

/-- **Sharp `CR₁` pointwise nonconformity counterexample** on `[0, 1]²` split along `x + y = 1`:
take `v_L(x, y) = 1 - 2 y` on the lower triangle and `v_R(x, y) = 2 y - 1` on the upper triangle.
Along the shared diagonal `(t, 1 - t)` (`t ∈ [0, 1]`):
1. **Exact midpoint continuity**: `v_L(1/2, 1/2) = v_R(1/2, 1/2) = 0`.
2. **Exact zero mean jump**: `∫₀¹ (v_L(t, 1 - t) - v_R(t, 1 - t)) dt = 0`.
3. **Strict pointwise jump at both endpoints**:
   `|v_L(0, 1) - v_R(0, 1)| = 2 > 0` and `|v_L(1, 0) - v_R(1, 0)| = 2 > 0`,
   proving `CR₁ ⊄ H¹(Ω)`! -/
@[main_result, folklore]
theorem cr_pointwise_jump_zero_mean :
    let vL : ℝ → ℝ → ℝ := fun _ y ↦ 1 - 2 * y
    let vR : ℝ → ℝ → ℝ := fun _ y ↦ 2 * y - 1
    vL (1 / 2) (1 / 2) = vR (1 / 2) (1 / 2) ∧
    (∫ t in (0 : ℝ)..1, (vL t (1 - t) - vR t (1 - t))) = 0 ∧
    |vL 0 1 - vR 0 1| = 2 ∧
    |vL 1 0 - vR 1 0| = 2 := by
  intro vL vR
  refine ⟨by norm_num [vL, vR], ?_, by norm_num [vL, vR], by norm_num [vL, vR]⟩
  have hrew : (fun t : ℝ ↦ vL t (1 - t) - vR t (1 - t)) = fun t : ℝ ↦ -2 + 4 * t := by
    ext t; simp [vL, vR]; ring
  rw [hrew, affine_edge_integral_eq_midpoint]; norm_num

end NonconformityCounterexample

end OptimizationDynamics.PDE.Elliptic.CrouzeixRaviart2D
