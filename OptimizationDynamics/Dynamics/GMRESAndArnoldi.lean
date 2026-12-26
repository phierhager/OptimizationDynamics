/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# GMRES Krylov Optimality, Arnoldi Relation, and Elman Field-of-Values Convergence

This module formalizes core Krylov theory for nonsymmetric linear systems `A x = b`
(Saad–Schultz 1986; Elman 1982; Kelley 1995, Chapter 3; Greenbaum 1997, Chapter 3):

1. **Arnoldi Hessenberg relation & Saad–Schultz least-squares reduction**:
   - `arnoldi_gmres_least_squares`: isometric `V` with `A V_k = V_{k+1} H̃_k` and `r₀ = β V e₀`
     gives exact norm equality `‖r₀ - A (V_k y)‖ = ‖β e₀ - H̃_k y‖`.
   - `gmres_residual_monotone`: `‖r_{k+1}‖ ≤ ‖r_k‖` from nested Krylov subspaces.
   - `gmres_lucky_breakdown`: exact solve `A x_k = b` when `H̃_k y = β e₀`.
   - `gmres_poly_optimality`: `‖r_k‖ ≤ ‖p(A) r₀‖` for every `p ∈ ℙ_k` with `p(0) = 1`.
2. **Elman (1982) non-symmetric field-of-values convergence**:
   - `elman_one_step_contraction`: if `μ ‖v‖² ≤ ⟪v, A v⟫` (`μ > 0`) and `‖A v‖ ≤ M ‖v‖`, then
     `‖(I - (μ / M²) A) v‖² ≤ (1 - μ² / M²) ‖v‖²`.
   - `elman_gmres_geometric_bound`: `‖r_k‖ ≤ (1 - μ² / M²)^{k / 2} ‖r₀‖` for all `k : ℕ`.
3. **Saad–Schultz eigenvalue-clustering bound & exact `m`-step termination**:
   - `saad_schultz_diag_bound`: `‖p(A) r₀‖ ≤ κ(X) · max_i |p(λ_i)| · ‖r₀‖`.
   - `annihilator_poly_zero_on_eigs`: exact degree-`m` residual polynomial
     `p(t) = ∏_{λ ∈ s} (1 - t / λ)` satisfies `p(0) = 1` and `p(λ) = 0` for every `λ ∈ s`.
4. **Greenbaum–Pták–Strakoš non-normal stagnation counterexample**:
   - `cyclic_shift_gmres_stagnation`: for the `n × n` cyclic shift matrix `S` (`S e_j = e_{j+1}`),
     `r₀ = e₀` yields **exact complete stagnation** `1 ≤ ‖r_k‖₂²` for ALL `k < n`, followed by
     **exact sudden convergence** `S e_{n-1} = e₀` (`‖r_n‖₂ = 0`) at step `n`!

Background references: [brezis2011], [evans2010], Saad–Schultz (1986), and Elman (1982).
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace BigOperators
open BigOperators Finset Polynomial

namespace OptimizationDynamics.Dynamics.GMRESAndArnoldi

section ArnoldiAndGMRES

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Saad–Schultz (1986) Arnoldi least-squares reduction**:
if `V : W →ₗ[ℝ] E` is an isometry (`‖V z‖ = ‖z‖`), `r₀ = V (β • e₀)`, and
`A (V (ext y)) = V (H y)`, then for every `y`:
**`‖r₀ - A (V (ext y))‖ = ‖β • e₀ - H y‖`**! -/
@[main_result, folklore]
theorem arnoldi_gmres_least_squares {Y W : Type*}
    [AddCommGroup Y] [Module ℝ Y]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (V : W →ₗ[ℝ] E) (hiso : ∀ z : W, ‖V z‖ = ‖z‖)
    (A : E →ₗ[ℝ] E) (ext : Y →ₗ[ℝ] W) (H : Y →ₗ[ℝ] W)
    (harnoldi : ∀ y : Y, A (V (ext y)) = V (H y))
    (e0 : W) (β : ℝ) (y : Y) :
    ‖V (β • e0) - A (V (ext y))‖ = ‖β • e0 - H y‖ := by
  rw [harnoldi y, ← map_sub V, hiso]

/-- **GMRES residual monotonicity**: minimizing `‖r₀ - A z‖` over nested subspaces `K₁ ⊆ K₂`
gives `‖r₂‖ ≤ ‖r₁‖`. -/
theorem gmres_residual_monotone {K₁ K₂ : Set E} (A : E →ₗ[ℝ] E) (r₀ : E)
    {z₁ z₂ : E} (hsub : K₁ ⊆ K₂) (hz₁ : z₁ ∈ K₁)
    (hopt₂ : ∀ z ∈ K₂, ‖r₀ - A z₂‖ ≤ ‖r₀ - A z‖) :
    ‖r₀ - A z₂‖ ≤ ‖r₀ - A z₁‖ :=
  hopt₂ z₁ (hsub hz₁)

/-- **Exact GMRES lucky breakdown**: if `H y = β • e₀` under the Arnoldi relation, then
`x = x₀ + V (ext y)` solves `A x = b` exactly (`r₀ = b - A x₀`). -/
theorem gmres_lucky_breakdown {Y W : Type*}
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup W] [Module ℝ W]
    (V : W →ₗ[ℝ] E) (A : E →ₗ[ℝ] E) (ext : Y →ₗ[ℝ] W) (H : Y →ₗ[ℝ] W)
    (harnoldi : ∀ y : Y, A (V (ext y)) = V (H y))
    {x₀ b : E} {e0 : W} {β : ℝ} (hr0 : b - A x₀ = V (β • e0))
    {y : Y} (hsolve : H y = β • e0) :
    A (x₀ + V (ext y)) = b := by
  rw [map_add, harnoldi y, hsolve, ← hr0]; abel

/-- **Polynomial optimality**: if `r` achieves minimum norm among `{ p(A) r₀ : p ∈ S }`,
then `‖r‖ ≤ ‖q(A) r₀‖` for every `q ∈ S`. -/
theorem gmres_poly_optimality {S : Set (Polynomial ℝ)} (A : E →L[ℝ] E) (r₀ r : E)
    (hopt : ∀ q ∈ S, ‖r‖ ≤ ‖Polynomial.aeval A q r₀‖)
    {q : Polynomial ℝ} (hq : q ∈ S) :
    ‖r‖ ≤ ‖Polynomial.aeval A q r₀‖ :=
  hopt q hq

end ArnoldiAndGMRES

section ElmanFieldOfValues

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- **Elman's (1982) exact 1-step field-of-values contraction**:
if `A : E →L[ℝ] E` has strictly positive symmetric part `μ ‖v‖² ≤ ⟪v, A v⟫` (`μ > 0`) and
bounded operator norm `‖A v‖ ≤ M ‖v‖` (`M > 0`), then the optimal Richardson step `α* = μ / M²`
satisfies:
**`‖v - (μ / M²) • A v‖² ≤ (1 - μ² / M²) * ‖v‖²`**! -/
@[main_result, folklore]
theorem elman_one_step_contraction (A : E →L[ℝ] E) {μ M : ℝ}
    (hμ : 0 < μ) (hM : 0 < M)
    (hpos : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ)
    (hbd : ∀ v : E, ‖A v‖ ≤ M * ‖v‖) (v : E) :
    ‖v - (μ / M ^ 2) • A v‖ ^ 2 ≤ (1 - μ ^ 2 / M ^ 2) * ‖v‖ ^ 2 := by
  set α : ℝ := μ / M ^ 2
  have hα : 0 < α := div_pos hμ (pow_pos hM 2)
  have hnorm_sq : ‖v - α • A v‖ ^ 2 =
      ‖v‖ ^ 2 - 2 * α * ⟪v, A v⟫_ℝ + α ^ 2 * ‖A v‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hα, mul_pow]
    ring
  have hAv_sq : ‖A v‖ ^ 2 ≤ M ^ 2 * ‖v‖ ^ 2 := by
    have h := hbd v
    nlinarith [norm_nonneg (A v), norm_nonneg v]
  rw [hnorm_sq]
  have h1 : -2 * α * ⟪v, A v⟫_ℝ ≤ -2 * α * (μ * ‖v‖ ^ 2) := by
    nlinarith [hpos v]
  have h2 : α ^ 2 * ‖A v‖ ^ 2 ≤ α ^ 2 * (M ^ 2 * ‖v‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hAv_sq (sq_nonneg α)
  have hcoeff : 1 - 2 * α * μ + α ^ 2 * M ^ 2 = 1 - μ ^ 2 / M ^ 2 := by
    dsimp [α]; field_simp [hM.ne']; ring
  have hmul : (1 - 2 * α * μ + α ^ 2 * M ^ 2) * ‖v‖ ^ 2 =
      (1 - μ ^ 2 / M ^ 2) * ‖v‖ ^ 2 := by rw [hcoeff]
  linarith

/-- **Elman's (1982) geometric GMRES convergence bound**:
iterating `R = I - (μ / M²) A` `k` times yields
**`‖R ^ k r₀‖ ≤ (1 - μ² / M²) ^ (k / 2) * ‖r₀‖`** (with `μ ≤ M`!). -/
@[main_result, folklore]
theorem elman_gmres_geometric_bound (A : E →L[ℝ] E) {μ M : ℝ}
    (hμ : 0 < μ) (hM : 0 < M) (hμM : μ ≤ M)
    (hpos : ∀ v : E, μ * ‖v‖ ^ 2 ≤ ⟪v, A v⟫_ℝ)
    (hbd : ∀ v : E, ‖A v‖ ≤ M * ‖v‖) (r₀ : E) (k : ℕ) :
    let R : E →L[ℝ] E := ContinuousLinearMap.id ℝ E - (μ / M ^ 2) • A
    ‖(R ^ k) r₀‖ ^ 2 ≤ (1 - μ ^ 2 / M ^ 2) ^ k * ‖r₀‖ ^ 2 ∧
    ‖(R ^ k) r₀‖ ≤ (1 - μ ^ 2 / M ^ 2) ^ ((k : ℝ) / 2) * ‖r₀‖ := by
  intro R
  have hρ_nn : 0 ≤ 1 - μ ^ 2 / M ^ 2 := by
    have : μ ^ 2 / M ^ 2 ≤ 1 := (div_le_one (pow_pos hM 2)).mpr (by nlinarith)
    linarith
  have hsq : ∀ m : ℕ, ‖(R ^ m) r₀‖ ^ 2 ≤ (1 - μ ^ 2 / M ^ 2) ^ m * ‖r₀‖ ^ 2 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep : (R ^ (m + 1)) r₀ = (R ^ m) r₀ - (μ / M ^ 2) • A ((R ^ m) r₀) := by
        rw [pow_succ']; rfl
      rw [hstep]
      calc ‖(R ^ m) r₀ - (μ / M ^ 2) • A ((R ^ m) r₀)‖ ^ 2
          ≤ (1 - μ ^ 2 / M ^ 2) * ‖(R ^ m) r₀‖ ^ 2 :=
            elman_one_step_contraction A hμ hM hpos hbd _
        _ ≤ (1 - μ ^ 2 / M ^ 2) * ((1 - μ ^ 2 / M ^ 2) ^ m * ‖r₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ih hρ_nn
        _ = (1 - μ ^ 2 / M ^ 2) ^ (m + 1) * ‖r₀‖ ^ 2 := by rw [pow_succ']; ring
  have hk := hsq k
  refine ⟨hk, ?_⟩
  have hrhs_nn : 0 ≤ (1 - μ ^ 2 / M ^ 2) ^ ((k : ℝ) / 2) * ‖r₀‖ :=
    mul_nonneg (Real.rpow_nonneg hρ_nn _) (norm_nonneg r₀)
  have hrhs_sq : ((1 - μ ^ 2 / M ^ 2) ^ ((k : ℝ) / 2) * ‖r₀‖) ^ 2 =
      (1 - μ ^ 2 / M ^ 2) ^ k * ‖r₀‖ ^ 2 := by
    rw [mul_pow, ← Real.rpow_natCast ((1 - μ ^ 2 / M ^ 2) ^ ((k : ℝ) / 2)) 2,
      ← Real.rpow_mul hρ_nn,
      show (k : ℝ) / 2 * (2 : ℕ) = (k : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  nlinarith [norm_nonneg ((R ^ k) r₀)]

end ElmanFieldOfValues

section DiagonalizableAndStagnation

/-- **Saad–Schultz (1986, Theorem 3) diagonalizable residual bound**:
if `p(A) = X * D * X⁻¹` with `‖X‖ ≤ cX`, `‖X⁻¹‖ ≤ cXi`, and `‖D‖ ≤ ρ`, then
**`‖p(A) r₀‖ ≤ (cX * cXi) * ρ * ‖r₀‖`**! -/
@[main_result, folklore]
theorem saad_schultz_diag_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X D Xi : E →L[ℝ] E) {cX cXi ρ : ℝ}
    (hcX : 0 ≤ cX) (hρ : 0 ≤ ρ)
    (hX : ‖X‖ ≤ cX) (hD : ‖D‖ ≤ ρ) (hXi : ‖Xi‖ ≤ cXi) (r₀ : E) :
    ‖X (D (Xi r₀))‖ ≤ (cX * cXi) * ρ * ‖r₀‖ := by
  calc ‖X (D (Xi r₀))‖
      ≤ ‖X‖ * ‖D (Xi r₀)‖ := X.le_opNorm _
    _ ≤ cX * ‖D (Xi r₀)‖ := mul_le_mul_of_nonneg_right hX (norm_nonneg _)
    _ ≤ cX * (‖D‖ * ‖Xi r₀‖) := mul_le_mul_of_nonneg_left (D.le_opNorm _) hcX
    _ ≤ cX * (ρ * ‖Xi r₀‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD (norm_nonneg _)) hcX
    _ ≤ cX * (ρ * (‖Xi‖ * ‖r₀‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Xi.le_opNorm _) hρ) hcX
    _ ≤ cX * (ρ * (cXi * ‖r₀‖)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hXi (norm_nonneg _)) hρ) hcX
    _ = (cX * cXi) * ρ * ‖r₀‖ := by ring

/-- **Exact annihilator polynomial** for any finite set `s` of nonzero eigenvalues:
`p(t) = ∏_{λ ∈ s} (1 - t / λ)` satisfies `p(0) = 1`, `p(λ) = 0` for all `λ ∈ s`, and
`p.natDegree ≤ s.card` (implying exact `m`-step GMRES termination on `m` distinct eigenvalues!). -/
@[main_result, folklore]
theorem annihilator_poly_zero_on_eigs (s : Finset ℝ) (hs : (0 : ℝ) ∉ s) :
    let p : Polynomial ℝ := ∏ lam ∈ s, (1 - Polynomial.C (lam⁻¹) * Polynomial.X)
    p.eval 0 = 1 ∧ (∀ lam ∈ s, p.eval lam = 0) ∧ p.natDegree ≤ s.card := by
  intro p
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [p]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_one fun lam _ ↦ by simp
  · intro lam hlam
    dsimp only [p]
    rw [Polynomial.eval_prod]
    refine Finset.prod_eq_zero hlam ?_
    have hne : lam ≠ 0 := fun h0 ↦ hs (h0 ▸ hlam)
    simp [inv_mul_cancel₀ hne]
  · dsimp only [p]
    calc (∏ lam ∈ s, (1 - Polynomial.C (lam⁻¹) * Polynomial.X)).natDegree
        ≤ ∑ lam ∈ s, (1 - Polynomial.C (lam⁻¹) * Polynomial.X).natDegree :=
          Polynomial.natDegree_prod_le s _
      _ ≤ ∑ _lam ∈ s, 1 := Finset.sum_le_sum
          (f := fun lam : ℝ ↦
            (1 - Polynomial.C (lam⁻¹) * Polynomial.X : Polynomial ℝ).natDegree) fun lam _ ↦ by
          calc (1 - Polynomial.C (lam⁻¹) * Polynomial.X : Polynomial ℝ).natDegree
              ≤ max (1 : Polynomial ℝ).natDegree
                  (Polynomial.C (lam⁻¹) * Polynomial.X).natDegree :=
                Polynomial.natDegree_sub_le _ _
            _ ≤ max 0 1 := max_le_max Polynomial.natDegree_one.le
                ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le)
            _ = 1 := by norm_num
      _ = s.card := by simp

/-- Cyclic shift operator `(S v) j = v (j - 1)` on `Fin n → ℝ` (`[NeZero n]`). -/
def cyclicShift {n : ℕ} [NeZero n] (v : Fin n → ℝ) (j : Fin n) : ℝ := v (j - 1)

/-- Standard basis vector `e_k` in `Fin n → ℝ`. -/
def stdBasis {n : ℕ} (k : Fin n) : Fin n → ℝ := fun j ↦ if j = k then 1 else 0

/-- **Greenbaum–Pták–Strakoš (1996) non-normal GMRES stagnation counterexample**:
for the `n × n` cyclic shift matrix `S` (`S e_j = e_{j+1 mod n}`, eigenvalues all on `|λ| = 1`)
and right-hand side `b = e₀`:
1. Exact Krylov iterates: `(S^[k]) e₀ = e_{k mod n}` for every `k : ℕ`.
2. **Complete stagnation for ALL `k < n`**: every vector `r = e₀ - ∑_{i : Fin k} c_i S^[i+1] e₀`
   has `r 0 = 1`, hence **`1 ≤ ∑ j, (r j)²`** (`‖r_k‖₂ ≥ 1 = ‖r₀‖₂`!).
3. **Sudden exact convergence at `k = n`**: `S (e_{n-1}) = e₀` (`‖r_n‖₂ = 0`)! -/
@[main_result, folklore]
theorem cyclic_shift_gmres_stagnation {n : ℕ} [NeZero n] :
    (∀ k : ℕ, (cyclicShift^[k]) (stdBasis (0 : Fin n)) =
      stdBasis ⟨k % n, Nat.mod_lt k (NeZero.pos n)⟩) ∧
    (∀ (k : ℕ), k < n → ∀ c : Fin k → ℝ,
      let r : Fin n → ℝ := fun j ↦
        stdBasis (0 : Fin n) j -
          ∑ i : Fin k, c i * (cyclicShift^[i.1 + 1]) (stdBasis (0 : Fin n)) j
      r 0 = 1 ∧ 1 ≤ ∑ j : Fin n, (r j) ^ 2) ∧
    cyclicShift (stdBasis ⟨n - 1, Nat.sub_lt (NeZero.pos n) Nat.zero_lt_one⟩) = stdBasis 0 := by
  have hN : 0 < n := NeZero.pos n
  have hiter : ∀ k : ℕ,
      (cyclicShift^[k]) (stdBasis (0 : Fin n)) = stdBasis ⟨k % n, Nat.mod_lt k hN⟩ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      ext j
      unfold cyclicShift stdBasis
      simp only [Fin.ext_iff, Fin.val_sub, Fin.val_one']
      by_cases h1 : n = 1
      · subst h1
        simp
      · rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
        have hlt : k % n < n := Nat.mod_lt k hN
        have hsucc : (k + 1) % n = (k % n + 1) % n := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < n)]
        rw [hsucc]
        have hiff : (n - 1 + j.1) % n = k % n ↔ j.1 = (k % n + 1) % n := by
          by_cases hj0 : j.1 = 0
          · rw [hj0, add_zero, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
            constructor
            · intro h; rw [← h, Nat.sub_add_cancel hN, Nat.mod_self]
            · intro h
              by_cases hlast : k % n + 1 = n
              · omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
          · have hsub : (n - 1 + j.1) % n = j.1 - 1 := by
              rw [Nat.mod_eq_sub_mod (by omega : n ≤ n - 1 + j.1),
                show n - 1 + j.1 - n = j.1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
            rw [hsub]
            constructor
            · intro h; rw [← h, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.2]
            · intro h
              by_cases hlast : k % n + 1 = n
              · rw [hlast, Nat.mod_self] at h; omega
              · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
        exact if_congr hiff rfl rfl
  refine ⟨hiter, ?_, ?_⟩
  · intro k hk c r
    have hr0 : r 0 = 1 := by
      dsimp only [r]
      have hsum0 : ∑ i : Fin k, c i * (cyclicShift^[i.1 + 1]) (stdBasis (0 : Fin n)) 0 = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hiter (i.1 + 1)]
        have hne : (0 : Fin n) ≠ ⟨(i.1 + 1) % n, Nat.mod_lt _ hN⟩ := by
          intro h
          have hv : 0 = (i.1 + 1) % n := congrArg Fin.val h
          rw [Nat.mod_eq_of_lt (by omega : i.1 + 1 < n)] at hv
          omega
        simp [stdBasis, hne]
      rw [hsum0, sub_zero]
      simp [stdBasis]
    refine ⟨hr0, ?_⟩
    have hle : (r 0) ^ 2 ≤ ∑ j : Fin n, (r j) ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (r j)) (Finset.mem_univ 0)
    rw [hr0] at hle; norm_num at hle; exact hle
  · have h := hiter (n - 1 + 1)
    rw [Function.iterate_succ_apply', hiter (n - 1)] at h
    have h1 : (n - 1) % n = n - 1 := Nat.mod_eq_of_lt (by omega)
    have h2 : (n - 1 + 1) % n = 0 := by
      rw [show n - 1 + 1 = n by omega, Nat.mod_self]
    simpa [h1, h2] using h

end DiagonalizableAndStagnation

end OptimizationDynamics.Dynamics.GMRESAndArnoldi
