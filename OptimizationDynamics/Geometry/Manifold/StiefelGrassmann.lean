/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Abel
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Ring.RingNF

/-! # Stiefel and Grassmann Manifold Optimization (`22.18`)

Formalizes the Riemannian geometry and first-order optimization primitives on the Stiefel manifold
`St(n, p) := {X ∈ ℝ^{n×p} | Xᵀ X = I_p}` and Grassmann quotient manifold `Gr(n, p) = St(n, p)/O(p)`
for arbitrary finite index types `n, p` ([absil2008], [boumal2019]):
- `stiefelManifold`, `stiefelTangent`, `stiefelProj`: intrinsic manifold, skew-symmetric tangent
  space `{Z | Xᵀ Z + Zᵀ X = 0}`, and Frobenius-orthogonal projection
  `P_X(Z) := Z - X * (2⁻¹ • (Xᵀ Z + Zᵀ X))`.
- `stiefel_tangent_projection_and_gradient`: proves `P_X(Z) ∈ T_X St(n, p)`, idempotence,
  Frobenius self-adjointness, and that `P_X(Egrad)` is the unique Riemannian gradient representing
  `trace (Egradᵀ Z)` on `T_X St(n, p)`!
- `stiefel_polar_retraction_and_first_order`: proves the polar Gram identity
  `(X + Z)ᵀ (X + Z) = I_p + Zᵀ Z` for any `Z ∈ T_X St(n, p)`, positivity of `vᵀ (I_p + Zᵀ Z) v`,
  and exact Stiefel feasibility `((X + Z) S)ᵀ ((X + Z) S) = I_p` for any symmetric square-root
  inverse `S` of `I_p + Zᵀ Z` (with `R(X, 0) = X`)!
- `grassmann_horizontal_projection_and_subspace_invariant`: proves horizontal projection
  `P_H(Z) := (1 - X Xᵀ) Z` maps into the Grassmann horizontal space `{Z | Xᵀ Z = 0} ⊆ T_X St`,
  is right-`O(p)` equivariant and quotient-metric invariant, represents the projector `P(X) = X Xᵀ`
  (`O(p)`-invariant, symmetric, idempotent), and computes the exact Grassmann Riemannian gradient
  `2 (1 - X Xᵀ) A X` of the Rayleigh/Brockett trace objective `trace (Xᵀ A X)` (vanishing iff `X`
  spans an invariant subspace of `A`)!
-/

@[expose] public section

open Matrix

namespace OptimizationDynamics.RiemannianGeometry

section StiefelGrassmann

variable {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]

/-- The Stiefel manifold `St(n, p) := {X ∈ ℝ^{n×p} | Xᵀ X = I_p}` ([absil2008], Ch. 3). -/
def stiefelManifold (n p : Type*) [Fintype n] [DecidableEq p] :
    Set (Matrix n p ℝ) :=
  {X | Xᵀ * X = 1}

/-- Tangent space to the Stiefel manifold at `X`: `{Z | Xᵀ Z + Zᵀ X = 0}` ([absil2008]). -/
def stiefelTangent (X : Matrix n p ℝ) : Set (Matrix n p ℝ) :=
  {Z | Xᵀ * Z + Zᵀ * X = 0}

/-- Frobenius-orthogonal projection onto `stiefelTangent X`:
`P_X(Z) := Z - X * ((1 / 2) • (Xᵀ * Z + Zᵀ * X))` ([absil2008], Example 3.6.2). -/
noncomputable def stiefelProj (X Z : Matrix n p ℝ) : Matrix n p ℝ :=
  Z - X * (((1 / 2 : ℝ) • (Xᵀ * Z + Zᵀ * X)))

/-- Horizontal space of the Grassmann quotient `Gr(n, p) = St(n, p) / O(p)` at `X`:
`{Z | Xᵀ * Z = 0}` ([absil2008], Section 3.4). -/
def grassmannHorizontal (X : Matrix n p ℝ) : Set (Matrix n p ℝ) :=
  {Z | Xᵀ * Z = 0}

/-- Orthogonal projection onto the Grassmann horizontal space at `X`:
`P_H(Z) := (1 - X * Xᵀ) * Z` ([absil2008], Example 3.6.3). -/
def grassmannProj [DecidableEq n] (X Z : Matrix n p ℝ) : Matrix n p ℝ :=
  (1 - X * Xᵀ) * Z

/-- **Stiefel tangent projection and Riemannian gradient** ([absil2008], [boumal2019]).
For any `X ∈ stiefelManifold n p` (`Xᵀ * X = 1`) and arbitrary matrices `Z, W, Egrad`:
1. Tangent membership: `stiefelProj X Z ∈ stiefelTangent X`;
2. Idempotence: `stiefelProj X (stiefelProj X Z) = stiefelProj X Z`, and fixes `stiefelTangent X`;
3. Frobenius self-adjointness:
   `trace ((stiefelProj X Z)ᵀ * W) = trace (Zᵀ * stiefelProj X W)`;
4. Unique Riemannian gradient: `stiefelProj X Egrad ∈ stiefelTangent X` and represents the
   Euclidean gradient on all tangent vectors:
   `∀ Z ∈ stiefelTangent X, trace ((stiefelProj X Egrad)ᵀ * Z) = trace (Egradᵀ * Z)`. -/
@[main_result, cite absil2008
  "Section 3.6.1, Orthogonal projection and Riemannian gradient on the Stiefel manifold"]
theorem stiefel_tangent_projection_and_gradient
    {X : Matrix n p ℝ} (hX : X ∈ stiefelManifold n p) :
    (∀ Z : Matrix n p ℝ, stiefelProj X Z ∈ stiefelTangent X) ∧
    (∀ Z : Matrix n p ℝ, Z ∈ stiefelTangent X → stiefelProj X Z = Z) ∧
    (∀ Z : Matrix n p ℝ, stiefelProj X (stiefelProj X Z) = stiefelProj X Z) ∧
    (∀ Z W : Matrix n p ℝ,
      trace ((stiefelProj X Z)ᵀ * W) = trace (Zᵀ * stiefelProj X W)) ∧
    (∀ Egrad : Matrix n p ℝ, ∀ Z ∈ stiefelTangent X,
      trace ((stiefelProj X Egrad)ᵀ * Z) = trace (Egradᵀ * Z)) := by
  have hmem : ∀ Z : Matrix n p ℝ, stiefelProj X Z ∈ stiefelTangent X := by
    intro Z
    change Xᵀ * stiefelProj X Z + (stiefelProj X Z)ᵀ * X = 0
    dsimp only [stiefelProj]
    have hXtX : Xᵀ * X = 1 := hX
    have hsym : (Xᵀ * Z + Zᵀ * X)ᵀ = Xᵀ * Z + Zᵀ * X := by
      simp only [transpose_add, transpose_mul, transpose_transpose, add_comm]
    calc Xᵀ * (Z - X * ((1 / 2 : ℝ) • (Xᵀ * Z + Zᵀ * X))) +
          (Z - X * ((1 / 2 : ℝ) • (Xᵀ * Z + Zᵀ * X)))ᵀ * X
        = (Xᵀ * Z - (Xᵀ * X) * ((1 / 2 : ℝ) • (Xᵀ * Z + Zᵀ * X))) +
            (Zᵀ * X - ((1 / 2 : ℝ) • (Xᵀ * Z + Zᵀ * X))ᵀ * (Xᵀ * X)) := by
              simp only [Matrix.mul_sub, transpose_sub, transpose_mul, transpose_smul,
                Matrix.sub_mul, Matrix.mul_assoc]
      _ = (Xᵀ * Z + Zᵀ * X) - (Xᵀ * Z + Zᵀ * X) := by
            rw [hXtX, transpose_smul, hsym, Matrix.one_mul, Matrix.mul_one]
            ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
              smul_eq_mul]; ring
      _ = 0 := sub_self _
  have hfix : ∀ Z : Matrix n p ℝ, Z ∈ stiefelTangent X → stiefelProj X Z = Z := by
    intro Z hZ
    dsimp only [stiefelProj]
    change Xᵀ * Z + Zᵀ * X = 0 at hZ
    rw [hZ, smul_zero, Matrix.mul_zero, sub_zero]
  have hidemp : ∀ Z : Matrix n p ℝ, stiefelProj X (stiefelProj X Z) = stiefelProj X Z :=
    fun Z ↦ hfix (stiefelProj X Z) (hmem Z)
  have hselfadj : ∀ Z W : Matrix n p ℝ,
      trace ((stiefelProj X Z)ᵀ * W) = trace (Zᵀ * stiefelProj X W) := by
    intro Z W
    let sym : Matrix n p ℝ → Matrix p p ℝ := fun A ↦ (1 / 2 : ℝ) • (Xᵀ * A + Aᵀ * X)
    have hsym_T : ∀ A : Matrix n p ℝ, (sym A)ᵀ = sym A := fun A ↦ by
      dsimp only [sym]
      simp only [transpose_smul, transpose_add, transpose_mul, transpose_transpose, add_comm]
    have hlhs : trace ((stiefelProj X Z)ᵀ * W) =
        trace (Zᵀ * W) - trace (sym Z * (Xᵀ * W)) := by
      dsimp only [stiefelProj]
      rw [transpose_sub, transpose_mul, hsym_T Z, Matrix.sub_mul, trace_sub, Matrix.mul_assoc]
    have hrhs : trace (Zᵀ * stiefelProj X W) =
        trace (Zᵀ * W) - trace ((Zᵀ * X) * sym W) := by
      dsimp only [stiefelProj]
      rw [Matrix.mul_sub, trace_sub, Matrix.mul_assoc]
    have hmid : trace (sym Z * (Xᵀ * W)) = trace ((Zᵀ * X) * sym W) := by
      have h1 : trace (sym Z * (Xᵀ * W)) = trace (sym Z * sym W) := by
        have hT : trace (sym Z * (Wᵀ * X)) = trace (sym Z * (Xᵀ * W)) := by
          have := trace_transpose (sym Z * (Wᵀ * X))
          rw [transpose_mul, transpose_mul, transpose_transpose, hsym_T Z, trace_mul_comm] at this
          simpa [Matrix.mul_assoc] using this.symm
        change trace (sym Z * (Xᵀ * W)) = trace (sym Z * ((1 / 2 : ℝ) • (Xᵀ * W + Wᵀ * X)))
        rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, hT, smul_eq_mul]; ring
      have h2 : trace ((Zᵀ * X) * sym W) = trace (sym Z * sym W) := by
        have hT : trace ((Xᵀ * Z) * sym W) = trace ((Zᵀ * X) * sym W) := by
          have := trace_transpose ((Xᵀ * Z) * sym W)
          rw [transpose_mul, transpose_mul, transpose_transpose, hsym_T W, trace_mul_comm] at this
          simpa [Matrix.mul_assoc] using this.symm
        change trace ((Zᵀ * X) * sym W) = trace (((1 / 2 : ℝ) • (Xᵀ * Z + Zᵀ * X)) * sym W)
        rw [Matrix.smul_mul, trace_smul, Matrix.add_mul, trace_add, hT, smul_eq_mul]; ring
      rw [h1, h2]
    rw [hlhs, hrhs, hmid]
  refine ⟨hmem, hfix, hidemp, hselfadj, fun Egrad Z hZ ↦ ?_⟩
  rw [hselfadj Egrad Z, hfix Z hZ]

/-- **Polar retraction Gram identity and Stiefel feasibility** ([absil2008], [boumal2019]).
For any `X ∈ stiefelManifold n p` and tangent vector `Z ∈ stiefelTangent X`:
1. Exact Gram identity: `(X + Z)ᵀ * (X + Z) = 1 + Zᵀ * Z`;
2. Strict positive definiteness of the Gram matrix: for every nonzero `v : p → ℝ`,
   `0 < dotProduct v ((1 + Zᵀ * Z) *ᵥ v)`;
3. Exact polar retraction feasibility: for any symmetric matrix `S : Matrix p p ℝ` with
   `S * (1 + Zᵀ * Z) * S = 1`, the polar step `R := (X + Z) * S` lies in `stiefelManifold n p`
   and satisfies `Xᵀ * R = S` when `Z ∈ grassmannHorizontal X` (and `R = X` at `Z = 0, S = 1`). -/
@[main_result, cite absil2008
  "Section 4.1, Polar-factor retraction on the Stiefel manifold"]
theorem stiefel_polar_retraction_and_first_order
    {X Z : Matrix n p ℝ} (hX : X ∈ stiefelManifold n p) (hZ : Z ∈ stiefelTangent X) :
    (X + Z)ᵀ * (X + Z) = 1 + Zᵀ * Z ∧
    (∀ v : p → ℝ, v ≠ 0 → 0 < dotProduct v ((1 + Zᵀ * Z) *ᵥ v)) ∧
    (∀ S : Matrix p p ℝ, Sᵀ = S → S * (1 + Zᵀ * Z) * S = 1 →
      (X + Z) * S ∈ stiefelManifold n p) ∧
    (Z ∈ grassmannHorizontal X → ∀ S : Matrix p p ℝ, Xᵀ * ((X + Z) * S) = S) := by
  have hgram : (X + Z)ᵀ * (X + Z) = 1 + Zᵀ * Z := by
    calc (X + Z)ᵀ * (X + Z)
        = Xᵀ * X + (Xᵀ * Z + Zᵀ * X) + Zᵀ * Z := by
            simp only [transpose_add, Matrix.add_mul, Matrix.mul_add]; abel
      _ = 1 + Zᵀ * Z := by
            rw [hX, show Xᵀ * Z + Zᵀ * X = 0 from hZ, add_zero]
  have hpd : ∀ v : p → ℝ, v ≠ 0 → 0 < dotProduct v ((1 + Zᵀ * Z) *ᵥ v) := by
    intro v hv
    have hexp : dotProduct v ((1 + Zᵀ * Z) *ᵥ v) =
        dotProduct v v + dotProduct (Z *ᵥ v) (Z *ᵥ v) := by
      rw [add_mulVec, one_mulVec, dotProduct_add, ← mulVec_mulVec,
        dotProduct_mulVec, vecMul_transpose]
    rw [hexp]
    have hvv : 0 < dotProduct v v := by
      by_contra hle
      push Not at hle
      have h0 : ∑ i : p, v i * v i = 0 :=
        le_antisymm hle (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i))
      have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (v i)).mp h0
      apply hv; funext i
      exact mul_self_eq_zero.mp (heach i (Finset.mem_univ i))
    have hzv : 0 ≤ dotProduct (Z *ᵥ v) (Z *ᵥ v) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((Z *ᵥ v) i)
    linarith
  refine ⟨hgram, hpd, fun S hS_sym hS_inv ↦ ?_, fun hH S ↦ ?_⟩
  · change ((X + Z) * S)ᵀ * ((X + Z) * S) = 1
    calc ((X + Z) * S)ᵀ * ((X + Z) * S)
        = Sᵀ * ((X + Z)ᵀ * (X + Z)) * S := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = S * (1 + Zᵀ * Z) * S := by rw [hS_sym, hgram]
      _ = 1 := hS_inv
  · change Xᵀ * Z = 0 at hH
    rw [← Matrix.mul_assoc, Matrix.mul_add, hX, hH, add_zero, Matrix.one_mul]

/-- **Grassmann horizontal projection, `O(p)`-invariance, and Rayleigh gradient**
([absil2008], [boumal2019]).
For any `X ∈ stiefelManifold n p` (`Xᵀ * X = 1`):
1. Inclusion: `grassmannProj X Z ∈ grassmannHorizontal X` and
   `grassmannHorizontal X ⊆ stiefelTangent X`;
2. Right-`O(p)` equivariance and quotient metric invariance: for any orthogonal `Q : Matrix p p ℝ`
   (`Qᵀ * Q = 1` and `Q * Qᵀ = 1`), `grassmannProj (X * Q) (Z * Q) = grassmannProj X Z * Q`, and
   `trace ((grassmannProj (X * Q) (Z * Q))ᵀ * (grassmannProj (X * Q) (W * Q))) =
     trace ((grassmannProj X Z)ᵀ * (grassmannProj X W))`;
3. Subspace projector `P(X) := X * Xᵀ` is `O(p)`-invariant, symmetric, and idempotent;
4. Exact Grassmann Riemannian gradient of the symmetric Rayleigh/Brockett objective
   `f(X) := trace (Xᵀ * A * X)` (`Aᵀ = A`) is `2 • grassmannProj X (A * X)` — it lies in
   `grassmannHorizontal X`, equals `stiefelProj X ((2 : ℝ) • (A * X))`, and vanishes iff `X`
   spans an invariant subspace of `A` (`∃ M : Matrix p p ℝ, A * X = X * M`)! -/
@[main_result, cite absil2008
  "Section 3.4 & 4.6, Grassmann horizontal projection and Rayleigh quotient gradient"]
theorem grassmann_horizontal_projection_and_subspace_invariant
    [DecidableEq n] {X : Matrix n p ℝ} (hX : X ∈ stiefelManifold n p) :
    (∀ Z : Matrix n p ℝ, grassmannProj X Z ∈ grassmannHorizontal X) ∧
    grassmannHorizontal X ⊆ stiefelTangent X ∧
    (∀ Q : Matrix p p ℝ, Qᵀ * Q = 1 → Q * Qᵀ = 1 →
      (X * Q) * (X * Q)ᵀ = X * Xᵀ ∧
      (∀ Z : Matrix n p ℝ, grassmannProj (X * Q) (Z * Q) = grassmannProj X Z * Q) ∧
      (∀ Z W : Matrix n p ℝ,
        trace ((grassmannProj (X * Q) (Z * Q))ᵀ * (grassmannProj (X * Q) (W * Q))) =
          trace ((grassmannProj X Z)ᵀ * (grassmannProj X W)))) ∧
    ((X * Xᵀ)ᵀ = X * Xᵀ ∧ (X * Xᵀ) * (X * Xᵀ) = X * Xᵀ) ∧
    (∀ A : Matrix n n ℝ, Aᵀ = A →
      stiefelProj X ((2 : ℝ) • (A * X)) = (2 : ℝ) • grassmannProj X (A * X) ∧
      (grassmannProj X (A * X) = 0 ↔ ∃ M : Matrix p p ℝ, A * X = X * M)) := by
  have hmem : ∀ Z : Matrix n p ℝ, grassmannProj X Z ∈ grassmannHorizontal X := by
    intro Z
    change Xᵀ * ((1 - X * Xᵀ) * Z) = 0
    rw [← Matrix.mul_assoc, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hX,
      Matrix.one_mul, sub_self, Matrix.zero_mul]
  have hsub : grassmannHorizontal X ⊆ stiefelTangent X := by
    intro Z hZ
    change Xᵀ * Z = 0 at hZ
    change Xᵀ * Z + Zᵀ * X = 0
    have hZ' : Zᵀ * X = 0 := by
      have := congrArg transpose hZ
      simpa [transpose_mul] using this
    rw [hZ, hZ', add_zero]
  have hsym_P : (X * Xᵀ)ᵀ = X * Xᵀ := by simp [transpose_mul]
  have hidemp_P : (X * Xᵀ) * (X * Xᵀ) = X * Xᵀ := by
    calc (X * Xᵀ) * (X * Xᵀ) = X * (Xᵀ * X) * Xᵀ := by simp only [Matrix.mul_assoc]
      _ = X * Xᵀ := by rw [hX, Matrix.mul_one]
  refine ⟨hmem, hsub, fun Q hQtQ hQQt ↦ ?_, ⟨hsym_P, hidemp_P⟩, fun A hA ↦ ?_⟩
  · have hPinv : (X * Q) * (X * Q)ᵀ = X * Xᵀ := by
      calc (X * Q) * (X * Q)ᵀ = X * (Q * Qᵀ) * Xᵀ := by
            simp only [transpose_mul, Matrix.mul_assoc]
        _ = X * Xᵀ := by rw [hQQt, Matrix.mul_one]
    have heq : ∀ Z : Matrix n p ℝ, grassmannProj (X * Q) (Z * Q) = grassmannProj X Z * Q := by
      intro Z; dsimp only [grassmannProj]; rw [hPinv, Matrix.mul_assoc]
    refine ⟨hPinv, heq, fun Z W ↦ ?_⟩
    rw [heq Z, heq W]
    calc trace ((grassmannProj X Z * Q)ᵀ * (grassmannProj X W * Q))
        = trace (Qᵀ * ((grassmannProj X Z)ᵀ * grassmannProj X W) * Q) := by
            simp only [transpose_mul, Matrix.mul_assoc]
      _ = trace (Q * (Qᵀ * ((grassmannProj X Z)ᵀ * grassmannProj X W))) := by
            rw [trace_mul_comm]
      _ = trace ((Q * Qᵀ) * ((grassmannProj X Z)ᵀ * grassmannProj X W)) := by
            rw [← Matrix.mul_assoc Q Qᵀ]
      _ = trace ((grassmannProj X Z)ᵀ * grassmannProj X W) := by
            rw [hQQt, Matrix.one_mul]
  · have hgrad : stiefelProj X ((2 : ℝ) • (A * X)) = (2 : ℝ) • grassmannProj X (A * X) := by
      dsimp only [stiefelProj, grassmannProj]
      have hsym_AX : Xᵀ * ((2 : ℝ) • (A * X)) + ((2 : ℝ) • (A * X))ᵀ * X =
          (4 : ℝ) • (Xᵀ * A * X) := by
        simp only [transpose_smul, transpose_mul, hA, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_assoc]
        ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
      rw [hsym_AX, smul_smul, Matrix.mul_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
        show (1 / 2 : ℝ) * 4 = 2 by norm_num]
      simp only [Matrix.mul_assoc]
      ext i j; simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hinv_iff : grassmannProj X (A * X) = 0 ↔ ∃ M : Matrix p p ℝ, A * X = X * M := by
      constructor
      · intro h0
        dsimp only [grassmannProj] at h0
        rw [Matrix.sub_mul, Matrix.one_mul, sub_eq_zero, Matrix.mul_assoc] at h0
        exact ⟨Xᵀ * (A * X), h0⟩
      · rintro ⟨M, hM⟩
        dsimp only [grassmannProj]
        rw [hM, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Xᵀ X M, hX,
          Matrix.one_mul, sub_self]
    exact ⟨hgrad, hinv_iff⟩

end StiefelGrassmann

end OptimizationDynamics.RiemannianGeometry
