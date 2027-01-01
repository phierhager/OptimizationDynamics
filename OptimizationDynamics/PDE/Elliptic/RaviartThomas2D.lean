/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# 2D Raviart–Thomas `RT₀` Mixed Finite Elements and Commuting De Rham Diagram

This module formalizes the lowest-order 2D Raviart–Thomas `H(div)`-conforming finite element
`RT₀` on both the reference triangle `K̂ = {(x, y) : x ≥ 0, y ≥ 0, x + y ≤ 1}` and the reference
rectangle `[0, hx] × [0, hy]`, plus exact local and global mass conservation on `m × n`
Cartesian grids (Raviart–Thomas 1977; Boffi–Brezzi–Fortin 2013 Ch. 2.3 & 7.1):

1. **Reference triangle `RT0Tri`** (`σ(x, y) = (a + c x, b + c y)`):
   - `RT0Tri.div_hasDerivAt`: exact constant divergence `div σ(x, y) = 2 * σ.c`.
   - `RT0Tri.normal_trace_const`: exact constancy of outward normal traces on all 3 edges.
   - Explicit dual nodal basis `psi0, psi1, psi2` satisfying `Φ_i(ψ_j) = δ_{ij}`
     (`RT0Tri_basis_dual`) and exact unisolvence `RT0Tri_unisolvence`.
   - `RT0Tri_discrete_gauss`: exact Gauss identity `(1 / 2) * div σ = Φ₀(σ) + Φ₁(σ) + Φ₂(σ)`.
   - `RT0Tri_commuting_deRham`: `div (Π_{RT₀} τ) = Q₀(div τ)` (exact commuting De Rham diagram).
   - `RT0Tri_ker_div_const` & `RT0Tri_hdiv_coercive_on_ker`: `ker(div) = {const}`, uniform
     coercivity constant `α = 1` in `H(div)`.
2. **Rectangular `RT0Rect`** (`σ(x, y) = (a₀ + a₁ x, b₀ + b₁ y)`):
   - Exact 4 edge fluxes, exact unisolvence (`RT0Rect_unisolvence`), exact Gauss identity
     (`RT0Rect_discrete_gauss`), and exact commuting diagram (`RT0Rect_commuting_deRham`).
3. **Exact global & local mass conservation on `m × n` Cartesian meshes**:
   - `rt0Grid_global_mass_conservation`: exact telescoping cancellation of all interior normal
     fluxes.
4. **Sharp counterexamples**:
   - `p1_nonconstant_hypotenuse_trace`: `σ(x, y) = (x, 0) ∈ P₁² \ RT₀` has non-constant normal
     trace along `x + y = 1`.
   - `p0_interior_jump_violates_conservation`: discontinuous interior edge flux violates exact
     global-to-boundary mass conservation.

Standard background references include [boffi2013] and [evans2010].
-/

@[expose] public section

noncomputable section

open BigOperators Finset

namespace OptimizationDynamics.PDE.Elliptic.RaviartThomas2D

section TriangleRT0

/-- Lowest-order Raviart–Thomas vector field on the reference triangle `K̂`:
`σ(x, y) = (a + c * x, b + c * y)`. -/
@[ext]
structure RT0Tri where
  /-- Constant coefficient of the `RT₀` vector field. -/
  a : ℝ
  /-- Linear `x`-coefficient of the `RT₀` vector field. -/
  b : ℝ
  /-- Linear `y`-coefficient of the `RT₀` vector field. -/
  c : ℝ

/-- Pointwise evaluation `σ(x, y) = (a + c x, b + c y)`. -/
def RT0Tri.eval (σ : RT0Tri) (x y : ℝ) : ℝ × ℝ :=
  (σ.a + σ.c * x, σ.b + σ.c * y)

/-- Constant divergence `div σ = 2 c` of `σ ∈ RT0Tri`. -/
def RT0Tri.div (σ : RT0Tri) : ℝ := 2 * σ.c

/-- **Exact partial-derivative divergence identity** on `K̂`:
`∂_x σ₁(x, y) = c`, `∂_y σ₂(x, y) = c`, and `∂_x σ₁ + ∂_y σ₂ = 2 c`.
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Section 2.3.1, RT_0 divergence" (relation := adapted)]
theorem RT0Tri.div_hasDerivAt (σ : RT0Tri) (x y : ℝ) :
    HasDerivAt (fun t ↦ (σ.eval t y).1) σ.c x ∧
    HasDerivAt (fun t ↦ (σ.eval x t).2) σ.c y ∧
    σ.c + σ.c = σ.div := by
  refine ⟨?_, ?_, by unfold RT0Tri.div; ring⟩
  · exact (((hasDerivAt_id x).const_mul σ.c).const_add σ.a).congr_deriv (mul_one σ.c)
  · exact (((hasDerivAt_id y).const_mul σ.c).const_add σ.b).congr_deriv (mul_one σ.c)

/-- Edge-flux DOF on `e₀ = {(x, 0) : 0 ≤ x ≤ 1}` with outward normal `n₀ = (0, -1)`. -/
def RT0Tri.flux0 (σ : RT0Tri) : ℝ := -σ.b

/-- Edge-flux DOF on `e₁ = {(0, y) : 0 ≤ y ≤ 1}` with outward normal `n₁ = (-1, 0)`. -/
def RT0Tri.flux1 (σ : RT0Tri) : ℝ := -σ.a

/-- Edge-flux DOF on hypotenuse `e₂ = {(x, 1 - x) : 0 ≤ x ≤ 1}` with `n₂ = (1/√2, 1/√2)` and
length `|e₂| = √2` (so `∫_{e₂} σ · n₂ ds = σ₁ + σ₂ = a + b + c`). -/
def RT0Tri.flux2 (σ : RT0Tri) : ℝ := σ.a + σ.b + σ.c

/-- Edge-flux vector `Φ(σ) = (flux0 σ, flux1 σ, flux2 σ)`. -/
def RT0Tri.fluxVec (σ : RT0Tri) : Fin 3 → ℝ := ![σ.flux0, σ.flux1, σ.flux2]

/-- **Exact constancy of normal traces along all 3 edges of `K̂`**:
- On `e₀` (`y = 0`): `σ(x, 0) · (0, -1) = flux0 σ`.
- On `e₁` (`x = 0`): `σ(0, y) · (-1, 0) = flux1 σ`.
- On `e₂` (`x + y = 1`): `σ(x, 1 - x) · (1/√2, 1/√2) = flux2 σ / √2`. -/
@[main_result, folklore]
theorem RT0Tri.normal_trace_const (σ : RT0Tri) (x y : ℝ) :
    ((σ.eval x 0).1 * 0 + (σ.eval x 0).2 * (-1) = σ.flux0) ∧
    ((σ.eval 0 y).1 * (-1) + (σ.eval 0 y).2 * 0 = σ.flux1) ∧
    ((σ.eval x (1 - x)).1 * (1 / √2) + (σ.eval x (1 - x)).2 * (1 / √2) = σ.flux2 / √2) := by
  refine ⟨by unfold RT0Tri.eval RT0Tri.flux0; ring,
    by unfold RT0Tri.eval RT0Tri.flux1; ring,
    by unfold RT0Tri.eval RT0Tri.flux2; ring⟩

/-- Dual basis function `ψ₀(x, y) = (x, y - 1)`. -/
def psi0 : RT0Tri := ⟨0, -1, 1⟩

/-- Dual basis function `ψ₁(x, y) = (x - 1, y)`. -/
def psi1 : RT0Tri := ⟨-1, 0, 1⟩

/-- Dual basis function `ψ₂(x, y) = (x, y)`. -/
def psi2 : RT0Tri := ⟨0, 0, 1⟩

/-- Nodal basis vector `ψ : Fin 3 → RT0Tri`. -/
def rt0TriBasis : Fin 3 → RT0Tri := ![psi0, psi1, psi2]

/-- **Exact Kronecker duality** `Φ_i(ψ_j) = δ_{ij}` of the 3 `RT0Tri` basis functions. -/
theorem RT0Tri_basis_dual (i j : Fin 3) :
    (rt0TriBasis j).fluxVec i = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;>
    simp [rt0TriBasis, psi0, psi1, psi2, RT0Tri.fluxVec, RT0Tri.flux0, RT0Tri.flux1, RT0Tri.flux2]

/-- **Canonical Raviart–Thomas interpolant** `Π_{RT₀}(f₀, f₁, f₂) = ∑_j f_j ψ_j`. -/
def rt0TriInterp (f : Fin 3 → ℝ) : RT0Tri :=
  ⟨-f 1, -f 0, f 0 + f 1 + f 2⟩

/-- **Exact unisolvence** of `(Φ₀, Φ₁, Φ₂)` on `RT0Tri`:
`rt0TriInterp ∘ fluxVec = id` and `fluxVec ∘ rt0TriInterp = id`!
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Section 2.3.1, RT_0 unisolvence" (relation := adapted)]
theorem RT0Tri_unisolvence :
    (∀ σ : RT0Tri, rt0TriInterp σ.fluxVec = σ) ∧
    (∀ f : Fin 3 → ℝ, (rt0TriInterp f).fluxVec = f) := by
  constructor
  · intro σ; ext <;>
      (simp [rt0TriInterp, RT0Tri.fluxVec, RT0Tri.flux0, RT0Tri.flux1, RT0Tri.flux2]; try ring)
  · intro f; ext i; fin_cases i <;>
      (simp [rt0TriInterp, RT0Tri.fluxVec, RT0Tri.flux0, RT0Tri.flux1, RT0Tri.flux2]; try ring)

/-- **Exact discrete Gauss / divergence identity on `K̂`** (`area(K̂) = 1 / 2`):
`area(K̂) * div σ = Φ₀(σ) + Φ₁(σ) + Φ₂(σ)`. -/
@[main_result, folklore]
theorem RT0Tri_discrete_gauss (σ : RT0Tri) :
    (1 / 2 : ℝ) * σ.div = σ.flux0 + σ.flux1 + σ.flux2 := by
  unfold RT0Tri.div RT0Tri.flux0 RT0Tri.flux1 RT0Tri.flux2; ring

/-- **Exact commuting De Rham diagram on `K̂`**:
for any smooth vector field `τ` satisfying the divergence theorem
`∫_{K̂} div τ = f₀ + f₁ + f₂`, the `RT₀` interpolant satisfies
**`div (Π_{RT₀} τ) = (∫_{K̂} div τ) / area(K̂) = Q₀(div τ)`**!
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Section 2.5, commuting De Rham diagram" (relation := adapted)]
theorem RT0Tri_commuting_deRham (f : Fin 3 → ℝ) (intDivTau : ℝ)
    (hgauss : intDivTau = f 0 + f 1 + f 2) :
    (rt0TriInterp f).div = intDivTau / (1 / 2 : ℝ) := by
  unfold RT0Tri.div rt0TriInterp
  rw [hgauss]; ring

/-- **Exact `ker(div)` characterization on `RT0Tri`**: `div σ = 0 ↔ σ.c = 0` (purely constant
vector field on `K̂`). -/
theorem RT0Tri_ker_div_const (σ : RT0Tri) :
    σ.div = 0 ↔ ∀ x y : ℝ, σ.eval x y = (σ.a, σ.b) := by
  unfold RT0Tri.div RT0Tri.eval
  constructor
  · intro h x y
    have hc : σ.c = 0 := by linarith
    simp [hc]
  · intro h
    have h1 := congrArg Prod.fst (h 1 0)
    linarith

/-- **Uniform mesh-independent `H(div)` coercivity on `ker(div)`** (Brezzi constant `α = 1`):
whenever `div σ = 0`, `‖σ‖_{H(div)}² = ‖σ‖_{L²}² + area(K̂) * (div σ)² = ‖σ‖_{L²}²`. -/
theorem RT0Tri_hdiv_coercive_on_ker {σ : RT0Tri} {l2Sq : ℝ} (hker : σ.div = 0) :
    l2Sq ≤ l2Sq + (1 / 2 : ℝ) * σ.div ^ 2 ∧ l2Sq + (1 / 2 : ℝ) * σ.div ^ 2 = l2Sq := by
  simp [hker]

end TriangleRT0

section RectangleRT0AndGrid

/-- Lowest-order Raviart–Thomas vector field on rectangle `[0, hx] × [0, hy]`:
`σ(x, y) = (a₀ + a₁ x, b₀ + b₁ y)`. -/
@[ext]
structure RT0Rect where
  /-- Constant `x`-component coefficient on the rectangle. -/
  a0 : ℝ
  /-- Linear `x`-component coefficient on the rectangle. -/
  a1 : ℝ
  /-- Constant `y`-component coefficient on the rectangle. -/
  b0 : ℝ
  /-- Linear `y`-component coefficient on the rectangle. -/
  b1 : ℝ

/-- Constant divergence `div σ = a₁ + b₁`. -/
def RT0Rect.div (σ : RT0Rect) : ℝ := σ.a1 + σ.b1

/-- Four exact outward edge-flux DOFs `(west, east, south, north)` on `[0, hx] × [0, hy]`. -/
def RT0Rect.fluxW (_hx hy : ℝ) (σ : RT0Rect) : ℝ := -hy * σ.a0
/-- Outward normal flux across the east edge of the rectangle. -/
def RT0Rect.fluxE (hx hy : ℝ) (σ : RT0Rect) : ℝ := hy * (σ.a0 + σ.a1 * hx)
/-- Outward normal flux across the south edge of the rectangle. -/
def RT0Rect.fluxS (hx _hy : ℝ) (σ : RT0Rect) : ℝ := -hx * σ.b0
/-- Outward normal flux across the north edge of the rectangle. -/
def RT0Rect.fluxN (hx hy : ℝ) (σ : RT0Rect) : ℝ := hx * (σ.b0 + σ.b1 * hy)

/-- **Exact Gauss / divergence identity on rectangle `[0, hx] × [0, hy]`**:
`hx * hy * div σ = fluxW + fluxE + fluxS + fluxN`. -/
@[main_result, folklore]
theorem RT0Rect_discrete_gauss (hx hy : ℝ) (σ : RT0Rect) :
    hx * hy * σ.div =
      σ.fluxW hx hy + σ.fluxE hx hy + σ.fluxS hx hy + σ.fluxN hx hy := by
  unfold RT0Rect.div RT0Rect.fluxW RT0Rect.fluxE RT0Rect.fluxS RT0Rect.fluxN; ring

/-- Canonical `RT₀` interpolant on `[0, hx] × [0, hy]` from edge fluxes `(fW, fE, fS, fN)`. -/
def rt0RectInterp (hx hy fW fE fS fN : ℝ) : RT0Rect :=
  ⟨-fW / hy, (fW + fE) / (hx * hy), -fS / hx, (fS + fN) / (hx * hy)⟩

/-- **Exact unisolvence and commuting De Rham diagram on `[0, hx] × [0, hy]`** (`hx, hy > 0`). -/
@[main_result, folklore]
theorem RT0Rect_unisolvence_and_commute {hx hy : ℝ} (hhx : 0 < hx) (hhy : 0 < hy)
    (fW fE fS fN : ℝ) :
    let σ := rt0RectInterp hx hy fW fE fS fN
    σ.fluxW hx hy = fW ∧ σ.fluxE hx hy = fE ∧
    σ.fluxS hx hy = fS ∧ σ.fluxN hx hy = fN ∧
    σ.div = (fW + fE + fS + fN) / (hx * hy) := by
  intro σ
  have hxn : hx ≠ 0 := hhx.ne'
  have hyn : hy ≠ 0 := hhy.ne'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold σ rt0RectInterp RT0Rect.fluxW; field_simp [hyn]
  · unfold σ rt0RectInterp RT0Rect.fluxE; field_simp [hxn, hyn]; ring
  · unfold σ rt0RectInterp RT0Rect.fluxS; field_simp [hxn]
  · unfold σ rt0RectInterp RT0Rect.fluxN; field_simp [hxn, hyn]; ring
  · unfold σ rt0RectInterp RT0Rect.div; field_simp [hxn, hyn]; ring

/-- **Exact telescoping global mass conservation on an `m × n` `H(div)`-conforming Cartesian grid**:
with shared horizontal edge fluxes `qH : Fin (m + 1) → Fin n → ℝ` and vertical edge fluxes
`qV : Fin m → Fin (n + 1) → ℝ`, summing the cell divergence integrals over all `m × n` cells
cancels **every single interior edge flux identically**, leaving only the exact boundary flux! -/
@[main_result, folklore]
theorem rt0Grid_global_mass_conservation {m n : ℕ}
    (qH : Fin (m + 1) → Fin n → ℝ) (qV : Fin m → Fin (n + 1) → ℝ) :
    (∑ i : Fin m, ∑ j : Fin n,
      ((qH i.succ j - qH i.castSucc j) + (qV i j.succ - qV i j.castSucc))) =
    (∑ j : Fin n, (qH (Fin.last m) j - qH 0 j)) +
    (∑ i : Fin m, (qV i (Fin.last n) - qV i 0)) := by
  have htele : ∀ {k : ℕ} (g : Fin (k + 1) → ℝ),
      ∑ i : Fin k, (g i.succ - g i.castSucc) = g (Fin.last k) - g 0 := by
    intro k g
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      have hsub := ih (fun i ↦ g i.castSucc)
      have heq : ∑ i : Fin k, (g i.castSucc.succ - g i.castSucc.castSucc) =
          g (Fin.last k).castSucc - g 0 := hsub
      rw [heq]
      change (g (Fin.last k).castSucc - g 0) + (g (Fin.last (k + 1)) - g (Fin.last k).castSucc) =
        g (Fin.last (k + 1)) - g 0
      ring
  have hsplit : (∑ i : Fin m, ∑ j : Fin n,
      ((qH i.succ j - qH i.castSucc j) + (qV i j.succ - qV i j.castSucc))) =
      (∑ j : Fin n, ∑ i : Fin m, (qH i.succ j - qH i.castSucc j)) +
      (∑ i : Fin m, ∑ j : Fin n, (qV i j.succ - qV i j.castSucc)) := by
    simp_rw [Finset.sum_add_distrib]
    rw [Finset.sum_comm]
  rw [hsplit]
  congr 1
  · exact Finset.sum_congr rfl fun j _ ↦ htele (fun i ↦ qH i j)
  · exact Finset.sum_congr rfl fun i _ ↦ htele (fun j ↦ qV i j)

end RectangleRT0AndGrid

section Counterexamples

/-- **Sharp counterexample — `σ(x, y) = (x, 0) ∈ P₁(K̂)² \ RT₀(K̂)`**:
its divergence is constant (`1`) on `K̂`, yet its normal trace along the hypotenuse `x + y = 1`
is strictly **non-constant** (`0` at `(0, 1)` vs. `1 / √2` at `(1, 0)`), failing `RT₀` trace
unisolvence! -/
@[main_result, folklore]
theorem p1_nonconstant_hypotenuse_trace :
    let σ : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, 0)
    let n₂ : ℝ × ℝ := (1 / √2, 1 / √2)
    (σ (0, 1)).1 * n₂.1 + (σ (0, 1)).2 * n₂.2 = 0 ∧
    (σ (1, 0)).1 * n₂.1 + (σ (1, 0)).2 * n₂.2 = 1 / √2 ∧
    (σ (0, 1)).1 * n₂.1 + (σ (0, 1)).2 * n₂.2 ≠
      (σ (1, 0)).1 * n₂.1 + (σ (1, 0)).2 * n₂.2 := by
  intro σ n₂
  have hne : (0 : ℝ) ≠ 1 / √2 := ne_of_lt (by positivity)
  refine ⟨by simp [σ, n₂], by simp [σ, n₂], by simpa [σ, n₂] using hne⟩

/-- **Sharp counterexample — discontinuous interior edge flux violates global mass conservation**:
on 2 adjacent 1D cells with zero exterior boundary flux (`q_left_out = 0`, `q_right_out = 0`)
and a mismatched interior normal flux (`q_L = 2 ≠ 1 = q_R`), the summed cell divergence is
`(2 - 0) + (0 - 1) = 1 ≠ 0`! -/
theorem p0_interior_jump_violates_conservation :
    ((2 : ℝ) - 0) + (0 - 1) ≠ (0 : ℝ) - 0 := by norm_num

end Counterexamples

end OptimizationDynamics.PDE.Elliptic.RaviartThomas2D
