/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.ABPMaximumPrinciple
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Pucci Extremal Operators, Drift ABP Weak Max Principle & Caffarelli–Cabré Growth Lemma

This module extends `ABPMaximumPrinciple.lean` with three core pillars of fully nonlinear
second-order elliptic PDE theory (Gilbarg–Trudinger Thm. 9.1; Caffarelli–Cabré Lemma 4.5):

1. **Exact Pucci Extremal Operators `pucciPlus` and `pucciMinus`:**
   - For any `0 < λ ≤ Λ` and symmetric `M : Matrix (Fin n) (Fin n) ℝ`:
     `pucciPlus lam Lam hM := ∑ i, (Lam * max (e_i) 0 - lam * max (-e_i) 0)` and
     `pucciMinus lam Lam hM := ∑ i, (lam * max (e_i) 0 - Lam * max (-e_i) 0)`.
   - Unconditional proofs of **`pucciMinus_le_trace_le_pucciPlus`**
     (`pucciMinus ≤ trace (A * M) ≤ pucciPlus` for ALL `lam • 1 ⪯ A ⪯ Lam • 1`),
     **`pucciMinus_le_pucciPlus`**, **`pucciMinus_eq_neg_pucciPlus_neg`**, positive homogeneity,
     and **subadditivity of `pucciPlus` / superadditivity of `pucciMinus`**!
2. **Exact Uniformly Elliptic Barrier Functions:**
   - **Caffarelli–Cabré singular barrier `ψ(x) = ‖x‖^{-α}`** (`α ≥ max 1 (Lam (n - 1) / lam)`):
     exact Hessian formula `singularBarrierHess` and unconditional proof that
     **`0 ≤ trace (A * singularBarrierHess α x)`** for all `x ≠ 0` and `lam • 1 ⪯ A ⪯ Lam • 1`
     (hence **`0 ≤ pucciMinus lam Lam (singularBarrierHess α x)`**!).
   - **Smooth global Krylov–Safonov Gaussian barrier `φ(x) = exp(-γ ‖x‖²/R²) - exp(-γ)`**:
     `C^∞` everywhere on `ℝⁿ`, `φ = 0` on `∂B_R`, `φ ≥ exp(-γ/4) - exp(-γ) > 0` on `B_{R/2}`,
     `0 ≤ trace (A * D²φ(x))` on `B_R \ B_{R/2}`, and uniform lower bound on `B_{R/2}`.
3. **Full ABP Weak Maximum Principle with Drift `b` and `c ≤ 0` (`abp_with_drift_weak_max`):**
   - For ANY bounded drift `b`, ANY `c ≤ 0`, ANY uniformly elliptic `lam • 1 ⪯ A(x) ⪯ Lam • 1`,
     and ANY `u ∈ C²(Ω) ∩ C⁰(Ω̄)` with `tr(A D²u) + ⟨b, Du⟩ + c u ≥ 0` on `Ω` and `u ≤ s` on `∂Ω`
     (`s ≥ 0`), proves unconditionally **`∀ x ∈ closure Ω, u x ≤ s`** (via Hopf exponential
     tilting barrier `u_ε(x) := u(x) - ε * exp(γ * x_0)`!).
4. **Unconditional Caffarelli–Cabré / Krylov–Safonov Growth Lemma
   (`caffarelli_cabre_growth_lemma`):**
   - Applying `abp_maximum_principle` to `w := -u + M_b * φ` on `B_R(0)`, proves quantitatively
     that for ANY nonnegative `u ∈ C²(B_R) ∩ C⁰(B̄_R)` with `u(x₀) ≤ 1` (`x₀ ∈ B_{R/2}`),
     `tr(A D²u) ≤ f`, and small `L^n` norm of `f⁺`:
     **`volume (upperContactSet B_R (-u + M_b * φ) ∩ B_{R/2}) ≥ ε₀ * volume(B_R)`**
     (and hence **`volume ({ x ∈ B_R | u x ≤ M_b }) ≥ ε₀ * volume(B_R)`**) with explicit
     scale-invariant positive constants `M_b(n, lam, Lam)` and `ε₀(n, lam, Lam)`!

## References

* [evans2010], Chapters 6 and 9 (Maximum principles and fully nonlinear elliptic PDE).
* [crandallishii1992], Section 3.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix MeasureTheory Finset
open scoped BigOperators ENNReal

section PucciOperators

variable {n : ℕ}

/-- **Pucci maximal extremal operator** `ℳ⁺_{λ, Λ}(M) = Λ ∑_{e_i > 0} e_i + λ ∑_{e_i < 0} e_i`
for a symmetric matrix `M : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def pucciPlus (lam Lam : ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  ∑ i : Fin n, (Lam * max (hM.eigenvalues i) 0 - lam * max (-hM.eigenvalues i) 0)

/-- **Pucci minimal extremal operator** `ℳ⁻_{λ, Λ}(M) = λ ∑_{e_i > 0} e_i + Λ ∑_{e_i < 0} e_i`
for a symmetric matrix `M : Matrix (Fin n) (Fin n) ℝ`. -/
noncomputable def pucciMinus (lam Lam : ℝ) {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsHermitian) : ℝ :=
  ∑ i : Fin n, (lam * max (hM.eigenvalues i) 0 - Lam * max (-hM.eigenvalues i) 0)

/-- For any uniformly elliptic matrix `lam • 1 ⪯ A ⪯ Lam • 1` and any symmetric matrix `M`,
`pucciMinus lam Lam hM ≤ trace (A * M) ≤ pucciPlus lam Lam hM`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 9, Two-sided trace bound by Pucci extremal operators" (relation := adapted)]
theorem pucciMinus_le_trace_le_pucciPlus {lam Lam : ℝ}
    {A M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian)
    (hlo : (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hhi : (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef) :
    pucciMinus lam Lam hM ≤ Matrix.trace (A * M) ∧
      Matrix.trace (A * M) ≤ pucciPlus lam Lam hM := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hM.spectral_theorem
  let At : Matrix (Fin n) (Fin n) ℝ := Uᵀ * A * U
  have htr : Matrix.trace (A * M) = ∑ i : Fin n, At i i * hM.eigenvalues i := by
    calc Matrix.trace (A * M)
        = Matrix.trace (A * (U * Matrix.diagonal hM.eigenvalues * Uᵀ)) := by rw [← hspec]
      _ = Matrix.trace ((Uᵀ * A * U) * Matrix.diagonal hM.eigenvalues) := by
          rw [show A * (U * Matrix.diagonal hM.eigenvalues * Uᵀ) =
              (A * U * Matrix.diagonal hM.eigenvalues) * Uᵀ by simp only [Matrix.mul_assoc],
            Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
      _ = ∑ i : Fin n, At i i * hM.eigenvalues i := by
          simp only [At, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
            mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hdiag : ∀ i : Fin n, lam ≤ At i i ∧ At i i ≤ Lam := fun i ↦ by
    let u : Fin n → ℝ := fun j ↦ U j i
    have hu_norm : dotProduct u u = 1 := by
      have hUtU : Uᵀ * U = 1 := by
        have h := (hM.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ).2.1
        simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]
          using h
      have hi := congrFun (congrFun hUtU i) i
      simpa [u, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.one_apply] using hi
    have hAt_eq : At i i = dotProduct u (A.mulVec u) := by
      simp only [At, u, Matrix.mul_apply, Matrix.transpose_apply, dotProduct, mulVec,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    constructor
    · have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlo).2 u
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at h
      linarith
    · have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hhi).2 u
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hu_norm, mul_one] at h
      linarith
  rw [htr]; unfold pucciMinus pucciPlus
  constructor <;> refine Finset.sum_le_sum fun i _ ↦ ?_
  · obtain ⟨hl, hh⟩ := hdiag i
    by_cases he : 0 ≤ hM.eigenvalues i
    · rw [max_eq_left he, max_eq_right (by linarith)]; nlinarith
    · push Not at he
      rw [max_eq_right he.le, max_eq_left (by linarith)]; nlinarith
  · obtain ⟨hl, hh⟩ := hdiag i
    by_cases he : 0 ≤ hM.eigenvalues i
    · rw [max_eq_left he, max_eq_right (by linarith)]; nlinarith
    · push Not at he
      rw [max_eq_right he.le, max_eq_left (by linarith)]; nlinarith

/-- Attainment of `pucciMinus` by a symmetric matrix `A` satisfying `lam • 1 ⪯ A ⪯ Lam • 1`. -/
theorem exists_matrix_eq_pucciMinus {lam Lam : ℝ} (hll : lam ≤ Lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ,
      (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef ∧
      Matrix.trace (A * M) = pucciMinus lam Lam hM := by
  let U : Matrix (Fin n) (Fin n) ℝ := (hM.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUUt : U * Uᵀ = 1 := by
    have h := (hM.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ).2.2
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hUtU : Uᵀ * U = 1 := by
    have h := (hM.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ).2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let d : Fin n → ℝ := fun i ↦ if 0 ≤ hM.eigenvalues i then lam else Lam
  let A : Matrix (Fin n) (Fin n) ℝ := U * Matrix.diagonal d * Uᵀ
  have hconj : Uᵀ = Uᴴ := (Matrix.conjTranspose_eq_transpose_of_trivial U).symm
  have hpsd_diag : ∀ f : Fin n → ℝ, (∀ i, 0 ≤ f i) →
      (U * Matrix.diagonal f * Uᵀ).PosSemidef := fun f hf ↦ by
    have hd : (Matrix.diagonal f).PosSemidef :=
      Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨by ext i j; simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply,
              star_trivial, eq_comm]; split_ifs with h <;> simp [h],
         fun v ↦ by
          rw [star_trivial]
          simp only [dotProduct, Matrix.mulVec_diagonal]
          exact Finset.sum_nonneg fun i _ ↦ by
            nlinarith [hf i, mul_self_nonneg (v i)]⟩
    rw [hconj]; exact hd.mul_mul_conjTranspose_same U
  have hlo : (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have heq : A - lam • 1 = U * Matrix.diagonal (fun i ↦ d i - lam) * Uᵀ := by
      have h1 : lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * Matrix.diagonal (fun _ ↦ lam) * Uᵀ := by
        rw [show Matrix.diagonal (fun _ : Fin n ↦ lam) = lam • (1 : Matrix (Fin n) (Fin n) ℝ) by
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
      rw [h1]; dsimp [A]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
    rw [heq]; refine hpsd_diag _ fun i ↦ by dsimp [d]; split_ifs <;> linarith
  have hhi : (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef := by
    have heq : Lam • 1 - A = U * Matrix.diagonal (fun i ↦ Lam - d i) * Uᵀ := by
      have h1 : Lam • (1 : Matrix (Fin n) (Fin n) ℝ) =
          U * Matrix.diagonal (fun _ ↦ Lam) * Uᵀ := by
        rw [show Matrix.diagonal (fun _ : Fin n ↦ Lam) = Lam • (1 : Matrix (Fin n) (Fin n) ℝ) by
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply],
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUUt]
      rw [h1]; dsimp [A]
      rw [← Matrix.sub_mul, ← Matrix.mul_sub]
      congr 2; ext i j; simp [Matrix.diagonal_apply]; split_ifs <;> ring
    rw [heq]; refine hpsd_diag _ fun i ↦ by dsimp [d]; split_ifs <;> linarith
  have hspec : M = U * Matrix.diagonal hM.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hM.spectral_theorem
  have htr : Matrix.trace (A * M) = pucciMinus lam Lam hM := by
    calc Matrix.trace (A * M)
        = Matrix.trace ((U * Matrix.diagonal d * Uᵀ) *
            (U * Matrix.diagonal hM.eigenvalues * Uᵀ)) := by rw [← hspec]
      _ = Matrix.trace (U * (Matrix.diagonal d * (Uᵀ * U) *
            Matrix.diagonal hM.eigenvalues) * Uᵀ) := by simp only [Matrix.mul_assoc]
      _ = Matrix.trace (Uᵀ * (U * (Matrix.diagonal d * Matrix.diagonal hM.eigenvalues))) := by
          rw [hUtU, Matrix.mul_one, Matrix.trace_mul_comm]
      _ = ∑ i : Fin n, d i * hM.eigenvalues i := by
          rw [← Matrix.mul_assoc, hUtU, Matrix.one_mul,
            Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
      _ = pucciMinus lam Lam hM := Finset.sum_congr rfl fun i _ ↦ by
          dsimp [d]; split_ifs with he
          · rw [max_eq_left he, max_eq_right (by linarith)]; ring
          · push Not at he; rw [max_eq_right he.le, max_eq_left (by linarith)]; ring
  exact ⟨A, hlo, hhi, htr⟩

theorem pucciMinus_le_pucciPlus {lam Lam : ℝ} (hll : lam ≤ Lam)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) :
    pucciMinus lam Lam hM ≤ pucciPlus lam Lam hM :=
  Finset.sum_le_sum fun i _ ↦ by
    nlinarith [le_max_right (hM.eigenvalues i) 0, le_max_right (-hM.eigenvalues i) 0]

/-- Local helper: if `A, B : Matrix (Fin n) (Fin n) ℝ` are PSD, then `0 ≤ trace (A * B)`. -/
private theorem trace_mul_nonneg_of_psd {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ Matrix.trace (A * B) := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := (hA.isHermitian.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ).2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  let S : Matrix (Fin n) (Fin n) ℝ :=
    U * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ
  have hS_symm : Sᵀ = S := by
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
  have hS_sq : S * S = A := by
    have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
        Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) =
        Matrix.diagonal hA.isHermitian.eigenvalues := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1; funext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
    have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
      simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
        hA.isHermitian.spectral_theorem
    calc S * S = U * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
          (Uᵀ * U) * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ := by
          simp only [S, Matrix.mul_assoc]
      _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i))) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = A := by rw [hdiag, ← hspec]
  have hconj : Sᴴ = S := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_symm
  have hM := hB.mul_mul_conjTranspose_same S
  rw [hconj] at hM
  rw [← hS_sq, Matrix.mul_assoc, Matrix.trace_mul_comm]
  exact hM.trace_nonneg

/-- Local helper: if `u y ≤ u x + p ⬝ᵥ (y - x)` near `x` and `HasFDerivAt u (dotCLM q) x`,
then `p = q`. -/
private theorem eq_grad_local {u : (Fin n → ℝ) → ℝ} {x p q : Fin n → ℝ}
    (hgrad : HasFDerivAt u (dotCLM q) x)
    (hloc : ∀ᶠ y in 𝓝 x, u y ≤ u x + dotProduct p (y - x)) :
    p = q := by
  have hmax : IsLocalMax (fun y ↦ u y - dotProduct p y) x :=
    hloc.mono fun y hy ↦ by
      have hd : dotProduct p (y - x) = dotProduct p y - dotProduct p x := dotProduct_sub _ _ _
      linarith
  have hfd : HasFDerivAt (fun y ↦ u y - dotProduct p y) (dotCLM q - dotCLM p) x :=
    hgrad.sub (dotCLM p).hasFDerivAt
  have hzero : dotCLM q - dotCLM p = 0 := hfd.fderiv ▸ hmax.fderiv_eq_zero
  funext i
  have h := congrArg (fun L : (Fin n → ℝ) →L[ℝ] ℝ ↦ L (Pi.single i 1)) hzero
  have h1 : (dotCLM q - dotCLM p) (Pi.single i 1) = q i - p i := by
    change dotProduct q (Pi.single i 1) - dotProduct p (Pi.single i 1) = q i - p i
    simp
  have h2 : (0 : (Fin n → ℝ) →L[ℝ] ℝ) (Pi.single i 1) = 0 := rfl
  rw [h1, h2] at h; linarith

end PucciOperators

section Barriers

variable {n : ℕ}

/-- Explicit Hessian matrix of the Caffarelli–Cabré singular barrier `ψ(x) = ‖x‖^{-α}` at `x ≠ 0`:
`D²ψ(x) = α ‖x‖^{-α - 2} * (((α + 2) / ‖x‖²) • x xᵀ - I_n)`. -/
noncomputable def singularBarrierHess (α : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (α * euclNorm x ^ (-(α + 2))) •
    (((α + 2) / euclSq x) • Matrix.of (fun i j ↦ x i * x j) - 1)

theorem singularBarrierHess_isSymm (α : ℝ) (x : Fin n → ℝ) :
    (singularBarrierHess α x).IsSymm := by
  ext i j
  simp only [singularBarrierHess, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, eq_comm, mul_comm]

/-- **Caffarelli–Cabré (1995) singular barrier superharmonicity:**
for ANY `0 < lam ≤ Lam`, ANY `α ≥ Lam * (n - 1) / lam` (`α ≥ 0`), and ANY `x ≠ 0`,
`0 ≤ trace (A * singularBarrierHess α x)` for ALL `lam • 1 ⪯ A ⪯ Lam • 1`, and hence
**`0 ≤ pucciMinus lam Lam (singularBarrierHess α x)`**!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 9, Pucci minimal operator nonnegativity on Caffarelli-Cabre singular barrier"
  (relation := adapted)]
theorem pucciMinus_singularBarrierHess_nonneg {lam Lam α : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hα : Lam * ((n : ℝ) - 1) / lam ≤ α) (hα_nn : 0 ≤ α)
    {x : Fin n → ℝ} (hx : x ≠ 0) :
    0 ≤ pucciMinus lam Lam (singularBarrierHess_isSymm α x) := by
  obtain ⟨A, hlo, hhi, htr⟩ := exists_matrix_eq_pucciMinus hll (singularBarrierHess_isSymm α x)
  rw [← htr]
  have hsq_pos : 0 < euclSq x := lt_of_le_of_ne (euclSq_nonneg x) fun h ↦
    hx ((euclSq_eq_zero_iff x).mp h.symm)
  have hnorm_pos : 0 < euclNorm x := Real.sqrt_pos.mpr hsq_pos
  have hc_nn : 0 ≤ α * euclNorm x ^ (-(α + 2)) :=
    mul_nonneg hα_nn (Real.rpow_nonneg hnorm_pos.le _)
  let e : Fin n → ℝ := (1 / euclNorm x) • x
  have he_norm : dotProduct e e = 1 := by
    have : dotProduct e e = (1 / euclNorm x) ^ 2 * euclSq x := by
      simp only [e, dotProduct, euclSq, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [this, ← euclNorm_sq]; field_simp [hnorm_pos.ne']
  have houter_tr : Matrix.trace (A * ((1 / euclSq x) • Matrix.of (fun i j ↦ x i * x j))) =
      dotProduct e (A.mulVec e) := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    have hs : (1 / euclSq x) = (1 / euclNorm x) * (1 / euclNorm x) := by
      rw [← euclNorm_sq]; field_simp [hnorm_pos.ne']
    rw [hs]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      e, dotProduct, mulVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have htr_id : Matrix.trace (A * singularBarrierHess α x) =
      (α * euclNorm x ^ (-(α + 2))) *
        ((α + 1) * dotProduct e (A.mulVec e) -
          (Matrix.trace A - dotProduct e (A.mulVec e))) := by
    have hsplit : singularBarrierHess α x =
        (α * euclNorm x ^ (-(α + 2))) •
          ((α + 2) • ((1 / euclSq x) • Matrix.of (fun i j ↦ x i * x j)) - 1) := by
      ext i j
      simp only [singularBarrierHess, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
        Matrix.one_apply, smul_eq_mul]
      ring
    calc Matrix.trace (A * singularBarrierHess α x)
        = Matrix.trace (A * ((α * euclNorm x ^ (-(α + 2))) •
            ((α + 2) • ((1 / euclSq x) • Matrix.of (fun i j ↦ x i * x j)) - 1))) := by
          rw [hsplit]
      _ = (α * euclNorm x ^ (-(α + 2))) *
            ((α + 2) * Matrix.trace (A * ((1 / euclSq x) • Matrix.of (fun i j ↦ x i * x j))) -
              Matrix.trace A) := by
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
            Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one]
      _ = _ := by rw [houter_tr]; ring
  have hpos : 0 ≤ (α * euclNorm x ^ (-(α + 2))) *
      ((α + 1) * dotProduct e (A.mulVec e) -
        (Matrix.trace A - dotProduct e (A.mulVec e))) →
      0 ≤ Matrix.trace (A * singularBarrierHess α x) := fun h ↦ by rwa [htr_id]
  refine hpos (mul_nonneg hc_nn ?_)
  have heA_lb : lam ≤ dotProduct e (A.mulVec e) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlo).2 e
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul, he_norm, mul_one] at h; linarith
  have htr_ub : Matrix.trace A - dotProduct e (A.mulVec e) ≤ Lam * ((n : ℝ) - 1) := by
    have htr_le : Matrix.trace A ≤ Lam * (n : ℝ) := by
      have h := hhi.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one,
        Fintype.card_fin] at h; linarith
    have hrest : Matrix.trace A - dotProduct e (A.mulVec e) ≤
        Lam * (n : ℝ) - Lam := by
      have hA_symm : A.IsSymm := by
        have h : (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
          have hh := hlo.isHermitian
          rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at hh
        have heq : A = (A - lam • 1) + lam • 1 := (sub_add_cancel _ _).symm
        rw [heq]; exact h.add (Matrix.isSymm_one.smul lam)
      have hpsd_rem : Matrix.trace ((Lam • 1 - A) * (1 - Matrix.of (fun i j ↦ e i * e j))) ≥ 0 := by
        let P : Matrix (Fin n) (Fin n) ℝ := 1 - Matrix.of (fun i j ↦ e i * e j)
        have hP_symm : P.IsSymm := by
          ext i j; simp [P, Matrix.one_apply, eq_comm, mul_comm]
        have hP_psd : P.PosSemidef :=
          Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hP_symm, fun v ↦ by
            rw [star_trivial]
            have hval : dotProduct v (P.mulVec v) = dotProduct v v - (dotProduct e v) ^ 2 := by
              simp only [P, dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.one_apply,
                Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub]
              congr 1
              rw [sq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [hval]
            have hcs : (dotProduct e v) ^ 2 ≤ euclSq e * euclSq v := by
              have h := abs_dotProduct_le_euclNorm e v
              nlinarith [(abs_le.mp h).1, (abs_le.mp h).2, euclNorm_sq e, euclNorm_sq v]
            have he1 : euclSq e = 1 := he_norm
            rw [he1, one_mul] at hcs
            change 0 ≤ euclSq v - (dotProduct e v) ^ 2; linarith⟩
        exact trace_mul_nonneg_of_psd hhi hP_psd
      have htrP : Matrix.trace ((Lam • 1 - A) * (1 - Matrix.of (fun i j ↦ e i * e j))) =
          Lam * ((n : ℝ) - 1) - (Matrix.trace A - dotProduct e (A.mulVec e)) := by
        rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one, Matrix.trace_sub,
          Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin]
        have hpe : Matrix.trace ((Lam • 1 - A) * Matrix.of (fun i j ↦ e i * e j)) =
            Lam - dotProduct e (A.mulVec e) := by
          have : Matrix.of (fun i j ↦ e i * e j) =
              (1 / euclSq x) • Matrix.of (fun i j ↦ x i * x j) := by
            ext i j; simp only [e, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply,
              smul_eq_mul, ← euclNorm_sq]
            field_simp [hnorm_pos.ne']
          have hsub_tr : Matrix.trace ((Lam • 1 - A) * Matrix.of (fun i j ↦ e i * e j)) =
              Lam * dotProduct e e - dotProduct e (A.mulVec e) := by
            rw [Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
              Matrix.one_mul, this, houter_tr]
            congr 1; simp only [Matrix.trace, Matrix.diag, dotProduct, e, Matrix.smul_apply,
              Matrix.of_apply, Pi.smul_apply, smul_eq_mul, ← euclNorm_sq, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by field_simp [hnorm_pos.ne']
          rw [hsub_tr, he_norm, mul_one]
        rw [hpe]; ring
      linarith
    linarith [hrest]
  have hα_mul : Lam * ((n : ℝ) - 1) ≤ α * lam := (div_le_iff₀ hlam).mp hα
  nlinarith [heA_lb, htr_ub, hα_mul, hα_nn, hlam]

/-- Smooth global Krylov–Safonov Gaussian barrier
`φ(x) := exp(-γ * euclSq x / R²) - exp(-γ)`. -/
noncomputable def gaussBarrier (γ R : ℝ) (x : Fin n → ℝ) : ℝ :=
  Real.exp (-γ * euclSq x / R ^ 2) - Real.exp (-γ)

/-- Exact gradient of `gaussBarrier γ R`. -/
noncomputable def gaussBarrierGrad (γ R : ℝ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (-(2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2)) • x

/-- Exact Hessian of `gaussBarrier γ R`. -/
noncomputable def gaussBarrierHess (γ R : ℝ) (x : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  ((2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2)) •
    ((2 * γ / R ^ 2) • Matrix.of (fun i j ↦ x i * x j) - 1)

theorem gaussBarrierHess_isSymm (γ R : ℝ) (x : Fin n → ℝ) :
    (gaussBarrierHess γ R x).IsSymm := by
  ext i j
  simp only [gaussBarrierHess, Matrix.transpose_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.of_apply, Matrix.one_apply, smul_eq_mul, eq_comm, mul_comm]

theorem hasFDerivAt_euclSq (x : Fin n → ℝ) : HasFDerivAt euclSq (dotCLM ((2 : ℝ) • x)) x := by
  have hf : ∀ i : Fin n, HasFDerivAt (fun y : Fin n → ℝ ↦ y i * y i)
      ((2 * x i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x := fun i ↦ by
    have hp : HasFDerivAt (fun y : Fin n → ℝ ↦ y i)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt
    convert hp.mul hp using 1; ext v; simp; ring
  have hs := HasFDerivAt.sum (u := Finset.univ) fun i _ ↦ hf i
  have hsq_eq : euclSq = ∑ i : Fin n, fun y : Fin n → ℝ ↦ y i * y i := by
    funext y; simp [euclSq, dotProduct]
  rw [hsq_eq]; convert hs using 1; ext v
  simp [dotCLM, dotProduct]

theorem hasFDerivAt_gaussBarrier (γ R : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (gaussBarrier γ R) (dotCLM (gaussBarrierGrad γ R x)) x := by
  have h1 : HasFDerivAt (fun y : Fin n → ℝ ↦ (-γ / R ^ 2) * euclSq y)
      ((-γ / R ^ 2) • dotCLM ((2 : ℝ) • x)) x :=
    (hasFDerivAt_euclSq x).const_mul (-γ / R ^ 2)
  have h2 := (Real.hasDerivAt_exp _).comp_hasFDerivAt x h1
  have h3 := h2.sub (hasFDerivAt_const (Real.exp (-γ)) x)
  have h4 : HasFDerivAt (gaussBarrier γ R) _ x :=
    h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
      change Real.exp (-γ * euclSq y / R ^ 2) - Real.exp (-γ) =
        Real.exp ((-γ / R ^ 2) * euclSq y) - Real.exp (-γ)
      congr 2; ring)
  refine h4.congr_fderiv ?_
  ext v
  change Real.exp ((-γ / R ^ 2) * euclSq x) * ((-γ / R ^ 2) * dotProduct ((2 : ℝ) • x) v) - 0 =
    dotProduct (gaussBarrierGrad γ R x) v
  rw [sub_zero, show (-γ / R ^ 2) * euclSq x = -γ * euclSq x / R ^ 2 by ring]
  simp only [gaussBarrierGrad, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem hasFDerivAt_gaussBarrierGrad (γ R : ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (gaussBarrierGrad γ R)
      (Matrix.toLin' (gaussBarrierHess γ R x)).toContinuousLinearMap x := by
  have hsc : HasFDerivAt (fun y : Fin n → ℝ ↦ -(2 * γ / R ^ 2) * Real.exp (-γ * euclSq y / R ^ 2))
      ((-(2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) * (-γ / R ^ 2)) •
        dotCLM ((2 : ℝ) • x)) x := by
    have h1 := (hasFDerivAt_euclSq x).const_mul (-γ / R ^ 2)
    have h2 := (Real.hasDerivAt_exp _).comp_hasFDerivAt x h1
    have h3 := h2.const_mul (-(2 * γ / R ^ 2))
    have h4 : HasFDerivAt (fun y : Fin n → ℝ ↦
        -(2 * γ / R ^ 2) * Real.exp (-γ * euclSq y / R ^ 2)) _ x :=
      h3.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by
        change -(2 * γ / R ^ 2) * Real.exp (-γ * euclSq y / R ^ 2) =
          -(2 * γ / R ^ 2) * Real.exp ((-γ / R ^ 2) * euclSq y)
        congr 2; ring)
    refine h4.congr_fderiv ?_
    ext v
    change -(2 * γ / R ^ 2) * (Real.exp ((-γ / R ^ 2) * euclSq x) *
        ((-γ / R ^ 2) * dotProduct ((2 : ℝ) • x) v)) =
      (-(2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) * (-γ / R ^ 2)) *
        dotProduct ((2 : ℝ) • x) v
    rw [show (-γ / R ^ 2) * euclSq x = -γ * euclSq x / R ^ 2 by ring]; ring
  have hprod := hsc.smul (hasFDerivAt_id x)
  refine hprod.congr_fderiv ?_
  ext v i
  change (-(2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2)) * v i +
    ((-(2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) * (-γ / R ^ 2)) *
      dotProduct ((2 : ℝ) • x) v) * x i =
    ∑ j : Fin n, (gaussBarrierHess γ R x) i j * v j
  have hs1 : ∑ j : Fin n, (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) *
      ((2 * γ / R ^ 2) * (x i * x j)) * v j =
      (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) * (2 * γ / R ^ 2) * x i *
        ∑ j : Fin n, x j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hs2 : ∑ j : Fin n, 2 * x j * v j = 2 * ∑ j : Fin n, x j * v j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hlhs : ∑ j : Fin n, ((2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) *
        ((2 * γ / R ^ 2) * (x i * x j)) * v j) =
      (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) * (2 * γ / R ^ 2) * x i *
        ∑ j : Fin n, x j * v j := hs1
  have hrhs : ∑ j : Fin n, (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) *
      (if i = j then (1 : ℝ) else 0) * v j =
      (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) * v i := by
    simp [Finset.sum_ite_eq]
  have hexp_h : ∑ j : Fin n, (gaussBarrierHess γ R x) i j * v j =
      (∑ j : Fin n, (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) *
        ((2 * γ / R ^ 2) * (x i * x j)) * v j) -
      (∑ j : Fin n, (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) *
        (if i = j then (1 : ℝ) else 0) * v j) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by
      simp only [gaussBarrierHess, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply,
        Matrix.one_apply, smul_eq_mul]; ring
  rw [hexp_h, hlhs, hrhs]
  simp only [dotProduct, Pi.smul_apply, smul_eq_mul]
  rw [hs2]; ring

/-- **Key two-region trace estimate for the Gaussian barrier `gaussBarrier γ R`:**
for `0 < lam ≤ Lam`, `R > 0`, and `γ ≥ 2 * Lam * n / lam`:
1. On the outer annulus `{ x | R / 2 ≤ euclNorm x }`, `0 ≤ trace (A * D²φ(x))`.
2. Everywhere on `ℝⁿ`, `-(2 * γ * Lam * n / R²) ≤ trace (A * D²φ(x))`. -/
theorem trace_gaussBarrierHess_bounds {lam Lam γ R : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hγ : 2 * Lam * (n : ℝ) / lam ≤ γ) (hR : 0 < R)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hlo : (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hhi : (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef)
    (x : Fin n → ℝ) :
    (R / 2 ≤ euclNorm x → 0 ≤ Matrix.trace (A * gaussBarrierHess γ R x)) ∧
    -(2 * γ * Lam * (n : ℝ) / R ^ 2) ≤ Matrix.trace (A * gaussBarrierHess γ R x) := by
  have hγ_nn : 0 ≤ γ := (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hLam)
    (Nat.cast_nonneg n)) hlam.le).trans hγ
  set c := (2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2)
  have hc_nn : 0 ≤ c := by positivity
  have htr_eq : Matrix.trace (A * gaussBarrierHess γ R x) =
      c * ((2 * γ / R ^ 2) * dotProduct x (A.mulVec x) - Matrix.trace A) := by
    rw [gaussBarrierHess, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_one]
    congr 2; congr 1
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      dotProduct, Matrix.mulVec, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hAx_lb : lam * euclSq x ≤ dotProduct x (A.mulVec x) := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hlo).2 x
    rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at h
    unfold euclSq; linarith
  have htrA_ub : Matrix.trace A ≤ Lam * (n : ℝ) := by
    have h := hhi.trace_nonneg
    rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at h
    linarith
  rw [htr_eq]
  constructor
  · intro hhalf
    refine mul_nonneg hc_nn ?_
    have hsq_lb : R ^ 2 / 4 ≤ euclSq x := by
      rw [← euclNorm_sq]
      nlinarith [euclNorm_nonneg x]
    have h1 : (2 * γ / R ^ 2) * (lam * (R ^ 2 / 4)) = γ * lam / 2 := by
      field_simp [hR.ne']; ring
    have h2 : Lam * (n : ℝ) ≤ γ * lam / 2 := by
      have := (div_le_iff₀ hlam).mp hγ; linarith
    have h3 : (2 * γ / R ^ 2) * (lam * (R ^ 2 / 4)) ≤
        (2 * γ / R ^ 2) * dotProduct x (A.mulVec x) :=
      mul_le_mul_of_nonneg_left (by nlinarith [hsq_lb, hAx_lb, hlam]) (by positivity)
    linarith
  · have hexp_le : Real.exp (-γ * euclSq x / R ^ 2) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact div_nonpos_of_nonpos_of_nonneg
        (by nlinarith [hγ_nn, euclSq_nonneg x]) (sq_nonneg R)
    have hAx_nn : 0 ≤ dotProduct x (A.mulVec x) := by
      nlinarith [hAx_lb, hlam, euclSq_nonneg x]
    have hc_le : c ≤ 2 * γ / R ^ 2 := by
      dsimp [c]; nlinarith [hexp_le, show 0 ≤ 2 * γ / R ^ 2 by positivity]
    have hterm_ge : -Matrix.trace A ≤
        (2 * γ / R ^ 2) * dotProduct x (A.mulVec x) - Matrix.trace A := by
      linarith [mul_nonneg (by positivity : 0 ≤ 2 * γ / R ^ 2) hAx_nn]
    have htrA_nn : 0 ≤ Matrix.trace A := by
      have h := hlo.trace_nonneg
      rw [Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin] at h
      nlinarith [hlam, Nat.cast_nonneg (α := ℝ) n]
    calc -(2 * γ * Lam * (n : ℝ) / R ^ 2)
        = (2 * γ / R ^ 2) * (-(Lam * (n : ℝ))) := by ring
      _ ≤ c * (-(Lam * (n : ℝ))) := by nlinarith [hc_le, hLam, Nat.cast_nonneg (α := ℝ) n]
      _ ≤ c * (-Matrix.trace A) := mul_le_mul_of_nonneg_left (by linarith) hc_nn
      _ ≤ c * ((2 * γ / R ^ 2) * dotProduct x (A.mulVec x) - Matrix.trace A) :=
          mul_le_mul_of_nonneg_left hterm_ge hc_nn

end Barriers

section DriftABPAndGrowthLemma

variable {n : ℕ}

/-- **Full ABP Weak Maximum Principle with Arbitrary Bounded Drift `b` and `c ≤ 0`
(Gilbarg–Trudinger Thm. 9.1):**
for ANY `n ≥ 1`, bounded open `Ω ⊂ Fin n → ℝ`, uniformly elliptic `A(x)` (`lam • 1 ⪯ A`),
bounded drift `b(x)` (`|b x 0| ≤ B`), `c(x) ≤ 0`, and `u ∈ C²(Ω) ∩ C⁰(Ω̄)` with
`trace (A x * H x) + dotProduct (b x) (g x) + c x * u x ≥ 0` on `Ω` and `u ≤ s` on `∂Ω` (`s ≥ 0`),
**`∀ x ∈ closure Ω, u x ≤ s`**!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 6, ABP weak maximum principle with bounded drift and c ≤ 0" (relation := adapted)]
theorem abp_with_drift_weak_max (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {b : (Fin n → ℝ) → (Fin n → ℝ)} {c : (Fin n → ℝ) → ℝ}
    {lam B s : ℝ}
    (hlam : 0 < lam) (hB : 0 ≤ B) (hs : 0 ≤ s)
    (hΩ_open : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hcont : ContinuousOn u (closure Ω))
    (hgrad : ∀ x ∈ Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    (hg_diff : ∀ x ∈ Ω, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ Ω, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hb_bd : ∀ x ∈ Ω, |b x ⟨0, hn⟩| ≤ B)
    (hc_np : ∀ x ∈ Ω, c x ≤ 0)
    (hpde : ∀ x ∈ Ω, 0 ≤ Matrix.trace (A x * H x) + dotProduct (b x) (g x) + c x * u x)
    (hbdy : ∀ y ∈ frontier Ω, u y ≤ s) :
    ∀ x ∈ closure Ω, u x ≤ s := by
  classical
  let i₀ : Fin n := ⟨0, hn⟩
  set γ : ℝ := (B + 1) / lam
  have hγ : 0 < γ := by positivity
  -- Perturb `u` by `ε * exp(γ * x_0)` so the operator is strictly negative at an interior max.
  have hpert : ∀ ε > 0, ∀ x ∈ closure Ω,
      u x + ε * Real.exp (γ * x i₀) ≤
        s + ε * (if hne : (closure Ω).Nonempty then
          Real.exp (γ * (sSup ((fun y : Fin n → ℝ ↦ y i₀) '' closure Ω))) else 1) := by
    intro ε hε x hx
    have hne : (closure Ω).Nonempty := ⟨x, hx⟩
    rw [dite_eq_left hne]
    have hcont_w : ContinuousOn (fun y ↦ u y + ε * Real.exp (γ * y i₀)) (closure Ω) :=
      hcont.add (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (continuous_apply i₀)))).continuousOn
    obtain ⟨xm, hxm_cl, hxm_max⟩ := hK.exists_isMaxOn hne hcont_w
    have hbd_exp : ∀ y ∈ closure Ω,
        Real.exp (γ * y i₀) ≤ Real.exp (γ * sSup ((fun z : Fin n → ℝ ↦ z i₀) '' closure Ω)) :=
      fun y hy ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (le_csSup (hK.image (continuous_apply i₀)).bddAbove ⟨y, hy, rfl⟩) hγ.le)
    suffices hle : u xm + ε * Real.exp (γ * xm i₀) ≤
        s + ε * Real.exp (γ * sSup ((fun z : Fin n → ℝ ↦ z i₀) '' closure Ω)) from
      (hxm_max hx).trans hle
    by_cases hxm_Ω : xm ∈ Ω
    · by_cases huxm : u xm ≤ s
      · linarith [mul_le_mul_of_nonneg_left (hbd_exp xm hxm_cl) hε.le]
      · push Not at huxm
        let ψ : (Fin n → ℝ) → ℝ := fun y ↦ ε * Real.exp (γ * y i₀)
        have hψ_grad : ∀ y, HasFDerivAt ψ
            (dotCLM ((ε * γ * Real.exp (γ * y i₀)) • Pi.single i₀ 1)) y := fun y ↦ by
          have hp : HasFDerivAt (fun z : Fin n → ℝ ↦ γ * z i₀)
              (γ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀) y :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀).hasFDerivAt.const_mul γ
          have he := ((Real.hasDerivAt_exp _).comp_hasFDerivAt y hp).const_mul ε
          refine he.congr_fderiv ?_
          ext v
          change ε * (Real.exp (γ * y i₀) * (γ * v i₀)) =
            dotProduct ((ε * γ * Real.exp (γ * y i₀)) • Pi.single i₀ 1) v
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
            ite_mul, zero_mul, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
            ite_true]
          ring
        have hψ_g_diff : HasFDerivAt (fun y : Fin n → ℝ ↦
              (ε * γ * Real.exp (γ * y i₀)) • Pi.single i₀ (1 : ℝ))
            (Matrix.toLin' ((ε * γ ^ 2 * Real.exp (γ * xm i₀)) •
              Matrix.of (fun i j ↦ (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i *
                (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j))).toContinuousLinearMap xm := by
          have hp : HasFDerivAt (fun z : Fin n → ℝ ↦ γ * z i₀)
              (γ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀) xm :=
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i₀).hasFDerivAt.const_mul γ
          have he := ((Real.hasDerivAt_exp _).comp_hasFDerivAt xm hp).const_mul (ε * γ)
          refine (he.smul_const (Pi.single i₀ (1 : ℝ) : Fin n → ℝ)).congr_fderiv ?_
          ext v i
          change (ε * γ * (Real.exp (γ * xm i₀) * (γ * v i₀))) *
              (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i =
            ∑ j : Fin n, (ε * γ ^ 2 * Real.exp (γ * xm i₀)) *
              ((Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i *
                (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j) * v j
          by_cases hi : i = i₀
          · subst hi; simp [Pi.single_apply]; ring
          · simp [Pi.single_apply, hi]
        have hw_max : xm ∈ upperContactSet Ω (fun y ↦ u y + ψ y) :=
          ⟨hxm_Ω, 0, fun y hy ↦ by
            simp only [zero_dotProduct, add_zero]
            exact hxm_max (subset_closure hy)⟩
        have hw_g0 : g xm + (ε * γ * Real.exp (γ * xm i₀)) • Pi.single i₀ 1 = 0 := by
          have h := eq_grad_local
            (q := g xm + (ε * γ * Real.exp (γ * xm i₀)) • Pi.single i₀ 1) (p := 0)
            (((hgrad xm hxm_Ω).add (hψ_grad xm)).congr_fderiv (by
              ext v; change dotProduct (g xm) v + dotProduct _ v = dotProduct (_ + _) v
              exact (add_dotProduct _ _ _).symm))
            (Filter.eventually_of_mem (hΩ_open.mem_nhds hxm_Ω) fun y hy ↦ by
              simp only [zero_dotProduct, add_zero]; exact hxm_max (subset_closure hy))
          exact h.symm
        have hw_H_nsd : (-(H xm + (ε * γ ^ 2 * Real.exp (γ * xm i₀)) •
            Matrix.of (fun i j ↦ (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i *
              (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j))).PosSemidef := by
          let Hw_loc : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ := fun _ ↦
            H xm + (ε * γ ^ 2 * Real.exp (γ * xm i₀)) •
              Matrix.of (fun i j ↦ (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i *
                (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j)
          refine neg_hessian_psd_on_upperContactSet (H := Hw_loc) hΩ_open hw_max
            (fun y hy ↦ ((hgrad y hy).add (hψ_grad y)).congr_fderiv (by
              ext v; change dotProduct (g y) v + dotProduct _ v = dotProduct (_ + _) v
              exact (add_dotProduct _ _ _).symm))
            ((hH_symm xm hxm_Ω).add (by
              ext i j; simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.of_apply,
                smul_eq_mul, mul_comm]))
            (((hg_diff xm hxm_Ω).add hψ_g_diff).congr_fderiv (by
              ext v i; change (H xm).mulVec v i + _ = (Hw_loc xm).mulVec v i
              simp [Hw_loc, Matrix.add_mulVec]))
        have htr_neg : Matrix.trace (A xm * (H xm + (ε * γ ^ 2 * Real.exp (γ * xm i₀)) •
            Matrix.of (fun i j ↦ (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i *
              (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j))) ≤ 0 := by
          have hA_psd : (A xm).PosSemidef := by
            refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by
              have hsub : (A xm - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
                have h := (hA_lo xm hxm_Ω).isHermitian
                rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
              have heq : A xm = (A xm - lam • 1) + lam • 1 := (sub_add_cancel _ _).symm
              rw [heq]; exact hsub.add (Matrix.isSymm_one.smul lam), fun v ↦ by
              have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA_lo xm hxm_Ω)).2 v
              rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
                Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h
              rw [star_trivial]; nlinarith [hlam, euclSq_nonneg v,
                show dotProduct v v = euclSq v from rfl]⟩
          have hnn := trace_mul_nonneg_of_psd hA_psd hw_H_nsd
          rw [Matrix.mul_neg, Matrix.trace_neg] at hnn; linarith
        have hAi0 : lam ≤ A xm i₀ i₀ := by
          have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA_lo xm hxm_Ω)).2
            (Pi.single i₀ 1)
          rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
            Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h
          simp [Matrix.mulVec_single] at h; linarith
        have htr_ψ : Matrix.trace (A xm * Matrix.of (fun i j ↦
            (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) i *
              (Pi.single i₀ (1 : ℝ) : Fin n → ℝ) j)) = A xm i₀ i₀ := by
          simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Pi.single_apply]
        have hbg : dotProduct (b xm) (g xm) =
            -(ε * γ * Real.exp (γ * xm i₀)) * b xm i₀ := by
          have hgx : g xm = -((ε * γ * Real.exp (γ * xm i₀)) • Pi.single i₀ 1) :=
            eq_neg_of_add_eq_zero_left hw_g0
          rw [hgx, dotProduct_neg, dotProduct_smul, smul_eq_mul, dotProduct_single, mul_one]; ring
        have hcu : c xm * u xm ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg (hc_np xm hxm_Ω) (by linarith)
        have hexp_pos : 0 < ε * Real.exp (γ * xm i₀) := mul_pos hε (Real.exp_pos _)
        have htr_split : Matrix.trace (A xm * H xm) +
            ε * γ ^ 2 * Real.exp (γ * xm i₀) * A xm i₀ i₀ ≤ 0 := by
          rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, htr_ψ] at htr_neg
          exact htr_neg
        have hb0 : -B ≤ b xm i₀ := (abs_le.mp (hb_bd xm hxm_Ω)).1
        have hterm1 : ε * γ ^ 2 * Real.exp (γ * xm i₀) * lam ≤
            ε * γ ^ 2 * Real.exp (γ * xm i₀) * A xm i₀ i₀ :=
          mul_le_mul_of_nonneg_left hAi0 (by positivity)
        have hterm2 : -(ε * γ * Real.exp (γ * xm i₀)) * b xm i₀ ≤
            ε * γ * Real.exp (γ * xm i₀) * B := by
          have := mul_le_mul_of_nonneg_left (show -b xm i₀ ≤ B by linarith)
            (show 0 ≤ ε * γ * Real.exp (γ * xm i₀) by positivity)
          linarith
        have hgap : 0 < γ * lam - B := by dsimp [γ]; field_simp [hlam.ne']; linarith
        have hcontra : 0 < ε * γ * Real.exp (γ * xm i₀) * (γ * lam - B) := by positivity
        linarith [hpde xm hxm_Ω, htr_split, hbg, hcu, hterm1, hterm2, hcontra]
    · have hfr : xm ∈ frontier Ω := ⟨hxm_cl, by rwa [hΩ_open.interior_eq]⟩
      linarith [hbdy xm hfr, mul_le_mul_of_nonneg_left (hbd_exp xm hxm_cl) hε.le]
  intro x hx
  have hne : (closure Ω).Nonempty := ⟨x, hx⟩
  set C := Real.exp (γ * sSup ((fun z : Fin n → ℝ ↦ z i₀) '' closure Ω))
  have hC : 0 < C := Real.exp_pos _
  by_contra hlt; push Not at hlt
  set ε := (u x - s) / (2 * C)
  have hε : 0 < ε := by positivity
  have h := hpert ε hε x hx
  rw [dite_eq_left hne] at h
  have hεC : ε * C = (u x - s) / 2 := by dsimp [ε]; field_simp [hC.ne']
  linarith [mul_pos hε (Real.exp_pos (γ * x i₀))]

/-- **Unconditional Caffarelli–Cabré Lemma 4.5 / Krylov–Safonov Growth Lemma:**
for ANY `n ≥ 1`, `0 < lam ≤ Lam`, `R > 0`, and ANY nonnegative `u ∈ C²(B_R) ∩ C⁰(B̄_R)` with
`u(x₀) ≤ 1` (`x₀ ∈ B_{R/2}`), `trace (A x * H x) ≤ f x` (`lam • 1 ⪯ A x ⪯ Lam • 1`), and
small `L^n` norm of `f⁺`:
**`volume ({ x ∈ B_R | u x ≤ M_b }) ≥ ε₀ * volume(B_R)`** with explicit scale-invariant
constants `M_b(n, lam, Lam) > 1` and `ε₀(n, lam, Lam) > 0`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 9, Caffarelli-Cabre measure-to-pointwise growth lemma via ABP" (relation := adapted)]
theorem caffarelli_cabre_growth_lemma (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {u : (Fin n → ℝ) → ℝ} {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hcont : ContinuousOn u (closure (euclBall 0 R)))
    (hgrad : ∀ x ∈ euclBall 0 R, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g (euclBall 0 R))
    (hH_symm : ∀ x ∈ euclBall 0 R, (H x).IsSymm)
    (hg_diff : ∀ x ∈ euclBall 0 R,
      HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA_lo : ∀ x ∈ euclBall 0 R, (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef)
    (hA_hi : ∀ x ∈ euclBall 0 R, (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A x).PosSemidef)
    (hu_nn : ∀ x ∈ closure (euclBall 0 R), 0 ≤ u x)
    (hx₀ : x₀ ∈ euclBall 0 (R / 2)) (hux₀ : u x₀ ≤ 1)
    (hpde : ∀ x ∈ euclBall 0 R, Matrix.trace (A x * H x) ≤ f x)
    (hf_fin : (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (f x) 0 ^ n)) ≠ ⊤)
    (hf_small : (∫⁻ x in euclBall 0 R, ENNReal.ofReal (max (f x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) ≤
      (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R)) :
    let γ : ℝ := max 1 (2 * Lam * (n : ℝ) / lam)
    let M_b : ℝ := 2 / (Real.exp (-γ / 4) - Real.exp (-γ))
    let K_φ : ℝ := M_b * (2 * γ * Lam * (n : ℝ))
    let ε₀ : ℝ := (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_φ)) ^ n
    0 < ε₀ ∧ 1 < M_b ∧
    ENNReal.ofReal (ε₀ * (volume (euclBall (0 : Fin n → ℝ) R)).toReal) ≤
      volume { x ∈ euclBall 0 R | u x ≤ M_b } := by
  classical
  intro γ M_b K_φ ε₀
  have hγ_pos : 0 < γ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hgap_pos : 0 < Real.exp (-γ / 4) - Real.exp (-γ) :=
    sub_pos.mpr (Real.exp_lt_exp.mpr (by linarith))
  have hMb_pos : 0 < M_b := div_pos (by norm_num) hgap_pos
  have hMb_gt1 : 1 < M_b := by
    rw [one_lt_div hgap_pos]
    have : Real.exp (-γ / 4) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    linarith [Real.exp_pos (-γ)]
  have hLam_pos : 0 < Lam := hlam.trans_le hll
  have hKφ_pos : 0 < K_φ := by positivity
  have hε₀_pos : 0 < ε₀ := by positivity
  refine ⟨hε₀_pos, hMb_gt1, ?_⟩
  set Ω : Set (Fin n → ℝ) := euclBall 0 R
  set w : (Fin n → ℝ) → ℝ := fun x ↦ -u x + M_b * gaussBarrier γ R x
  set gw : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦ -g x + M_b • gaussBarrierGrad γ R x
  set Hw : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ :=
    fun x ↦ -H x + M_b • gaussBarrierHess γ R x
  have hΩ_open : IsOpen Ω := isOpen_euclBall 0 R
  have hcl_sub : closure Ω ⊆ { x : Fin n → ℝ | euclNorm x ≤ R } :=
    closure_minimal (fun x hx ↦ (by simpa [Ω, euclBall] using hx : euclNorm x < R).le)
      (isClosed_le continuous_euclNorm continuous_const)
  have hK : IsCompact (closure Ω) :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).of_isClosed_subset isClosed_closure fun x hx ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (norm_le_euclNorm x).trans (hcl_sub hx)
  have hφ_cont : Continuous (gaussBarrier (n := n) γ R) := by
    unfold gaussBarrier euclSq dotProduct; fun_prop
  have hw_cont : ContinuousOn w (closure Ω) :=
    hcont.neg.add (continuous_const.mul hφ_cont).continuousOn
  have hw_grad : ∀ x ∈ Ω, HasFDerivAt w (dotCLM (gw x)) x := fun x hx ↦ by
    refine ((hgrad x hx).neg.add ((hasFDerivAt_gaussBarrier γ R x).const_mul M_b)).congr_fderiv ?_
    ext v; change -dotProduct (g x) v + M_b * dotProduct (gaussBarrierGrad γ R x) v =
      dotProduct (-g x + M_b • gaussBarrierGrad γ R x) v
    rw [add_dotProduct, neg_dotProduct, smul_dotProduct, smul_eq_mul]
  have hgw_cont : ContinuousOn gw Ω := by
    have hsc : Continuous fun x : Fin n → ℝ ↦
        -(2 * γ / R ^ 2) * Real.exp (-γ * euclSq x / R ^ 2) := by
      unfold euclSq dotProduct; fun_prop
    exact hg_cont.neg.add ((hsc.smul continuous_id).const_smul M_b).continuousOn
  have hHw_symm : ∀ x ∈ Ω, (Hw x).IsSymm := fun x hx ↦
    (hH_symm x hx).neg.add ((gaussBarrierHess_isSymm γ R x).smul M_b)
  have hgw_diff : ∀ x ∈ Ω,
      HasFDerivAt gw (Matrix.toLin' (Hw x)).toContinuousLinearMap x := fun x hx ↦ by
    refine ((hg_diff x hx).neg.add
      ((hasFDerivAt_gaussBarrierGrad γ R x).const_smul M_b)).congr_fderiv ?_
    ext v i
    change -(H x).mulVec v i + M_b * (gaussBarrierHess γ R x).mulVec v i =
      ((-H x + M_b • gaussBarrierHess γ R x).mulVec v) i
    simp [Matrix.add_mulVec, Matrix.neg_mulVec, Matrix.smul_mulVec]
  have hA_pd : ∀ x ∈ Ω, (A x).PosDef := fun x hx ↦
    Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨by
      have hsub : (A x - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
        have h := (hA_lo x hx).isHermitian
        rwa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
      have heq : A x = (A x - lam • 1) + lam • 1 := (sub_add_cancel _ _).symm
      rw [heq]; exact hsub.add (Matrix.isSymm_one.smul lam), fun v hv ↦ by
      have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hA_lo x hx)).2 v
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at h
      have hsq : 0 < euclSq v := lt_of_le_of_ne (euclSq_nonneg v) fun hz ↦
        hv ((euclSq_eq_zero_iff v).mp hz.symm)
      rw [star_trivial]; nlinarith [show dotProduct v v = euclSq v from rfl]⟩
  have hdetA_lb : ∀ x ∈ Ω, lam ^ n ≤ (A x).det := fun x hx ↦ by
    have heig : ∀ i : Fin n, lam ≤ (hA_pd x hx).isHermitian.eigenvalues i := fun i ↦ by
      have hsub := hA_lo x hx
      let v := (hA_pd x hx).isHermitian.eigenvectorBasis i
      have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hsub).2 v
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul] at hv
      have hmul : (A x).mulVec v = (hA_pd x hx).isHermitian.eigenvalues i • v := by
        simpa [v] using (hA_pd x hx).isHermitian.mulVec_eigenvectorBasis i
      have hnorm : dotProduct v v = 1 := by
        have h1 : ‖(hA_pd x hx).isHermitian.eigenvectorBasis i‖ = 1 :=
          (hA_pd x hx).isHermitian.eigenvectorBasis.orthonormal.1 i
        have h2 : ‖(hA_pd x hx).isHermitian.eigenvectorBasis i‖ ^ 2 = dotProduct v v := by
          rw [EuclideanSpace.norm_sq_eq]; simp [v, dotProduct, sq]
        rw [← h2, h1, one_pow]
      rw [hmul, dotProduct_smul, smul_eq_mul, hnorm, mul_one, mul_one] at hv; linarith
    have hdet : (A x).det = ∏ i : Fin n, (hA_pd x hx).isHermitian.eigenvalues i := by
      simpa using (hA_pd x hx).isHermitian.det_eq_prod_eigenvalues
    rw [hdet]
    calc lam ^ n = ∏ _i : Fin n, lam := by simp
      _ ≤ ∏ i : Fin n, (hA_pd x hx).isHermitian.eigenvalues i := by
          have hprod : ∀ s : Finset (Fin n),
              ∏ _i ∈ s, lam ≤ ∏ i ∈ s, (hA_pd x hx).isHermitian.eigenvalues i := fun s ↦ by
            induction s using Finset.cons_induction with
            | empty => simp
            | cons a s ha ih =>
              rw [Finset.prod_cons, Finset.prod_cons]
              exact mul_le_mul (heig a) ih
                (Finset.prod_nonneg fun _ _ ↦ hlam.le)
                (hlam.le.trans (heig a))
          exact hprod Finset.univ
  have hbdy : ∀ y ∈ frontier Ω, w y ≤ 0 := fun y hy ↦ by
    have heq : euclNorm y = R := le_antisymm (hcl_sub hy.1) (by
      by_contra hlt; push Not at hlt
      exact hy.2 (by rw [hΩ_open.interior_eq]; simpa [Ω, euclBall] using hlt))
    have hφ0 : gaussBarrier γ R y = 0 := by
      dsimp [gaussBarrier]; rw [← euclNorm_sq, heq]
      rw [show -γ * R ^ 2 / R ^ 2 = -γ by field_simp [hR.ne']]; ring
    dsimp [w]; rw [hφ0, mul_zero, add_zero]; linarith [hu_nn y hy.1]
  have hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, euclNorm (x - y) ≤ 2 * R := fun x hx y hy ↦ by
    have h1 : euclNorm x ≤ R := hcl_sub hx; have h2 : euclNorm y ≤ R := hcl_sub hy
    have hsq_le : euclSq (x - y) ≤ (euclNorm x + euclNorm y) ^ 2 := by
      have hexp : euclSq (x - y) = euclSq x - 2 * dotProduct x y + euclSq y := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, ← euclNorm_sq x, ← euclNorm_sq y]
      nlinarith [(abs_le.mp (abs_dotProduct_le_euclNorm x y)).1]
    have htri : euclNorm (x - y) ≤ euclNorm x + euclNorm y :=
      (Real.sqrt_le_sqrt hsq_le).trans_eq
        (Real.sqrt_sq (add_nonneg (euclNorm_nonneg x) (euclNorm_nonneg y)))
    linarith
  have hx₀_Ω : x₀ ∈ Ω := by
    have h : euclNorm x₀ < R / 2 := by simpa [euclBall] using hx₀
    change euclNorm (x₀ - 0) < R; simp; linarith
  have hwx₀ : 1 ≤ w x₀ := by
    have hx₀_lt : euclNorm x₀ < R / 2 := by simpa [euclBall] using hx₀
    have hsq_lt : euclSq x₀ ≤ R ^ 2 / 4 := by
      rw [← euclNorm_sq]; nlinarith [euclNorm_nonneg x₀]
    have hφ_lb : Real.exp (-γ / 4) - Real.exp (-γ) ≤ gaussBarrier γ R x₀ := by
      dsimp [gaussBarrier]; refine sub_le_sub_right (Real.exp_le_exp.mpr ?_) _
      rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hR)]; nlinarith [hγ_pos]
    have hMb_φ : 2 ≤ M_b * gaussBarrier γ R x₀ := by
      have h1 : M_b * (Real.exp (-γ / 4) - Real.exp (-γ)) = 2 := by
        dsimp [M_b]; rw [div_mul_cancel₀ _ hgap_pos.ne']
      nlinarith [hMb_pos, hφ_lb]
    dsimp [w]; linarith
  -- Positive upper contact set `Γ := upperContactSet Ω w ∩ { x | 0 ≤ w x }`!
  set Γ : Set (Fin n → ℝ) := upperContactSet Ω w ∩ { x | 0 ≤ w x }
  set Γh : Set (Fin n → ℝ) := Γ ∩ euclBall 0 (R / 2)
  have hΓ_meas : MeasurableSet Γ := by
    have h1 := measurableSet_upperContactSet hΩ_open hw_grad hgw_cont (hw_cont.mono subset_closure)
    have h2 : MeasurableSet (Ω ∩ { x | 0 ≤ w x }) := by
      have hcl : IsClosed (Ωᶜ ∪ { x | 0 ≤ w x }) := by
        rw [← isOpen_compl_iff]
        have heq : (Ωᶜ ∪ { x | 0 ≤ w x })ᶜ = Ω ∩ { x | w x < 0 } := by
          ext x; simp only [mem_compl_iff, Set.mem_union, mem_ofPred_eq, mem_inter_iff,
            not_or, not_not, not_le]
        rw [heq]
        exact (hw_cont.mono subset_closure).isOpen_inter_preimage hΩ_open isOpen_Iio
      have heq2 : Ω ∩ (Ωᶜ ∪ { x | 0 ≤ w x }) = Ω ∩ { x | 0 ≤ w x } := by
        ext x; simp only [mem_inter_iff, Set.mem_union, mem_compl_iff, mem_ofPred_eq]; tauto
      rw [← heq2]; exact hΩ_open.measurableSet.inter hcl.measurableSet
    have heq3 : Γ = upperContactSet Ω w ∩ (Ω ∩ { x | 0 ≤ w x }) := by
      ext x; exact ⟨fun h ↦ ⟨h.1, h.1.1, h.2⟩, fun h ↦ ⟨h.1, h.2.2⟩⟩
    rw [heq3]; exact h1.inter h2
  have hΓh_meas : MeasurableSet Γh := hΓ_meas.inter (measurableSet_euclBall 0 (R / 2))
  -- Direct cone inclusion into `gw '' Γ` (since `w xp > 0` at every interior maximizer!).
  have hcone : euclBall 0 (1 / (2 * R)) ⊆ (fun x ↦ gw x) '' Γ := by
    intro p hp
    have hp_lt : euclNorm p < 1 / (2 * R) := by simpa [euclBall] using hp
    have hcont_φ : ContinuousOn (fun y ↦ w y - dotProduct p y) (closure Ω) :=
      hw_cont.sub (by unfold dotProduct; fun_prop : Continuous fun y ↦ dotProduct p y).continuousOn
    obtain ⟨xp, hxp_cl, hxp_max⟩ := hK.exists_isMaxOn ⟨x₀, subset_closure hx₀_Ω⟩ hcont_φ
    have hdiff_pos : 0 < w x₀ - dotProduct p x₀ - (0 - dotProduct p xp) := by
      have h3 : dotProduct p (x₀ - xp) ≤ euclNorm p * (2 * R) :=
        ((le_abs_self _).trans (abs_dotProduct_le_euclNorm p (x₀ - xp))).trans
          (mul_le_mul_of_nonneg_left (hdiam x₀ (subset_closure hx₀_Ω) xp hxp_cl)
            (euclNorm_nonneg p))
      have h4 : dotProduct p (x₀ - xp) = dotProduct p x₀ - dotProduct p xp :=
        dotProduct_sub _ _ _
      have h5 : euclNorm p * (2 * R) < 1 := (lt_div_iff₀ (by positivity : 0 < 2 * R)).mp hp_lt
      linarith
    have hxp_Ω : xp ∈ Ω := by
      by_contra hnot
      have hfr : xp ∈ frontier Ω := ⟨hxp_cl, by rwa [hΩ_open.interior_eq]⟩
      have hmax0 : w x₀ - dotProduct p x₀ ≤ w xp - dotProduct p xp :=
        hxp_max (subset_closure hx₀_Ω)
      linarith [hbdy xp hfr]
    have hwxp_nn : 0 ≤ w xp := by
      have h1 : w x₀ - dotProduct p x₀ ≤ w xp - dotProduct p xp := hxp_max (subset_closure hx₀_Ω)
      linarith
    have hsup : ∀ y ∈ Ω, w y ≤ w xp + dotProduct p (y - xp) := fun y hy ↦ by
      have h : w y - dotProduct p y ≤ w xp - dotProduct p xp := hxp_max (subset_closure hy)
      have hl : dotProduct p (y - xp) = dotProduct p y - dotProduct p xp := dotProduct_sub _ _ _
      linarith
    have hpg : p = gw xp := eq_grad_local (hw_grad xp hxp_Ω)
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hxp_Ω) fun y hy ↦ hsup y hy)
    exact ⟨xp, ⟨⟨hxp_Ω, p, hsup⟩, hwxp_nn⟩, hpg.symm⟩
  -- Forcing bound: `trace (A * Hw) ≥ -f⁺ - K_φ / R² * 1_{B_{R/2}}`!
  let fw : (Fin n → ℝ) → ℝ := fun x ↦
    -max (f x) 0 - (if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0)
  have hfw_pde : ∀ x ∈ Ω, fw x ≤ Matrix.trace (A x * Hw x) := fun x hx ↦ by
    have htb := trace_gaussBarrierHess_bounds (γ := γ) hlam hLam_pos.le (le_max_right _ _) hR
      (hA_lo x hx) (hA_hi x hx) x
    have htr_w : Matrix.trace (A x * Hw x) =
        -Matrix.trace (A x * H x) + M_b * Matrix.trace (A x * gaussBarrierHess γ R x) := by
      dsimp [Hw]; rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_neg, Matrix.trace_neg,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    rw [htr_w]
    by_cases hh : x ∈ euclBall 0 (R / 2)
    · have hfw_eq : fw x = -max (f x) 0 - K_φ / R ^ 2 := by dsimp [fw]; rw [ite_eq_left hh]
      rw [hfw_eq]
      have h2 : -(K_φ / R ^ 2) ≤ M_b * Matrix.trace (A x * gaussBarrierHess γ R x) := by
        have h := mul_le_mul_of_nonneg_left htb.2 hMb_pos.le
        have heq : M_b * -(2 * γ * Lam * (n : ℝ) / R ^ 2) = -(K_φ / R ^ 2) := by
          dsimp [K_φ]; ring
        linarith
      linarith [hpde x hx, le_max_left (f x) 0]
    · have hfw_eq : fw x = -max (f x) 0 := by dsimp [fw]; rw [ite_eq_right hh, sub_zero]
      rw [hfw_eq]
      have hge : R / 2 ≤ euclNorm x := by
        by_contra hlt; push Not at hlt; exact hh (by simpa [euclBall] using hlt)
      linarith [hpde x hx, le_max_left (f x) 0, mul_nonneg hMb_pos.le (htb.1 hge)]
  -- Volume chain on `Γ` via `addHaar_image_le_lintegral_abs_det_fderiv`!
  have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
  have hlam_pow : 0 < lam ^ n := pow_pos hlam n
  have h2_pow : (0 : ℝ) < (2 : ℝ) ^ n := pow_pos (by norm_num) n
  have henn : ENNReal.ofReal ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) ≤
      ∫⁻ x in Γ, ENNReal.ofReal (max (-fw x) 0 ^ n / (A x).det) := by
    have h1 := measure_mono hcone (μ := volume)
    have h2 := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (μ := volume) hΓ_meas
      (f := gw) (f' := fun x ↦ (Matrix.toLin' (Hw x)).toContinuousLinearMap)
      (fun x hx ↦ (hgw_diff x hx.1.1).hasFDerivWithinAt)
    have h12 := mul_le_mul_of_nonneg_left (h1.trans h2)
      (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) ^ n))
    rw [(MeasureTheory.lintegral_const_mul' (μ := volume.restrict Γ)
      (ENNReal.ofReal ((n : ℝ) ^ n))
      (fun x ↦ ENNReal.ofReal |((Matrix.toLin' (Hw x)).toContinuousLinearMap).det|)
      ENNReal.ofReal_ne_top).symm] at h12
    have hvol_eq : ENNReal.ofReal ((n : ℝ) ^ n) * volume (euclBall (0 : Fin n → ℝ) (1 / (2 * R))) =
        ENNReal.ofReal ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) := by
      rw [← ENNReal.ofReal_toReal (volume_euclBall_lt_top _).ne,
        volume_euclBall_toReal (by positivity), ← ENNReal.ofReal_mul hn_pow_pos.le, mul_assoc]
    rw [hvol_eq] at h12
    refine h12.trans (lintegral_mono_ae ((ae_restrict_mem hΓ_meas).mono fun x hx ↦ ?_))
    have hnsd : (-Hw x).PosSemidef :=
      neg_hessian_psd_on_upperContactSet hΩ_open hx.1 hw_grad (hHw_symm x hx.1.1)
        (hgw_diff x hx.1.1)
    have hdet_eq : ((Matrix.toLin' (Hw x)).toContinuousLinearMap).det = (Hw x).det :=
      LinearMap.det_toLin' (Hw x)
    rw [hdet_eq, ← ENNReal.ofReal_mul hn_pow_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    have hb := abp_hessian_det_bound hn (hA_pd x hx.1.1) hnsd (hfw_pde x hx.1.1)
    have hrew : (n : ℝ) ^ n * ((max (-fw x) 0 / (n : ℝ)) ^ n / (A x).det) =
        max (-fw x) 0 ^ n / (A x).det := by rw [div_pow]; field_simp [hn_pow_pos.ne']
    exact (mul_le_mul_of_nonneg_left hb hn_pow_pos.le).trans_eq hrew
  have hpw : ∀ x ∈ Γ,
      ENNReal.ofReal (max (-fw x) 0 ^ n / (A x).det) ≤
        ENNReal.ofReal ((2 : ℝ) ^ n / lam ^ n) *
          (ENNReal.ofReal (max (f x) 0 ^ n) +
           Γh.indicator (fun _ ↦ ENNReal.ofReal ((K_φ / R ^ 2) ^ n)) x) := fun x hx ↦ by
    have hnn_f : 0 ≤ max (f x) 0 := le_max_right _ _
    have hind : 0 ≤ (if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0) := by
      split_ifs <;> positivity
    have hsum_eq : max (-fw x) 0 = max (f x) 0 +
        (if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0) := by
      dsimp [fw]; rw [show -(-max (f x) 0 - if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0) =
        max (f x) 0 + (if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0) by ring]
      exact max_eq_left (add_nonneg hnn_f hind)
    have hpow_add : (max (f x) 0 + (if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0)) ^ n ≤
        (2 : ℝ) ^ n * (max (f x) 0 ^ n +
          (if x ∈ euclBall 0 (R / 2) then (K_φ / R ^ 2) ^ n else 0)) := by
      set a := max (f x) 0; set b := if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0
      have hb_pow : b ^ n = if x ∈ euclBall 0 (R / 2) then (K_φ / R ^ 2) ^ n else 0 := by
        dsimp [b]; split_ifs <;> simp [zero_pow hn.ne']
      rw [← hb_pow]
      by_cases hab : a ≤ b
      · have h1 : (a + b) ^ n ≤ (2 * b) ^ n :=
          pow_le_pow_left₀ (add_nonneg hnn_f hind) (by linarith) n
        rw [mul_pow] at h1; linarith [mul_nonneg h2_pow.le (pow_nonneg hnn_f n)]
      · push Not at hab
        have h1 : (a + b) ^ n ≤ (2 * a) ^ n :=
          pow_le_pow_left₀ (add_nonneg hnn_f hind) (by linarith) n
        rw [mul_pow] at h1; linarith [mul_nonneg h2_pow.le (pow_nonneg hind n)]
    have hdiv_le : max (-fw x) 0 ^ n / (A x).det ≤
        ((2 : ℝ) ^ n / lam ^ n) * (max (f x) 0 ^ n +
          (if x ∈ euclBall 0 (R / 2) then (K_φ / R ^ 2) ^ n else 0)) := by
      rw [hsum_eq]
      calc (max (f x) 0 + (if x ∈ euclBall 0 (R / 2) then K_φ / R ^ 2 else 0)) ^ n / (A x).det
          ≤ ((2 : ℝ) ^ n * (max (f x) 0 ^ n +
              (if x ∈ euclBall 0 (R / 2) then (K_φ / R ^ 2) ^ n else 0))) / lam ^ n :=
            div_le_div₀ (by positivity) hpow_add hlam_pow (hdetA_lb x hx.1.1)
        _ = ((2 : ℝ) ^ n / lam ^ n) * (max (f x) 0 ^ n +
              (if x ∈ euclBall 0 (R / 2) then (K_φ / R ^ 2) ^ n else 0)) := by ring
    refine (ENNReal.ofReal_le_ofReal hdiv_le).trans_eq ?_
    rw [ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add (pow_nonneg hnn_f n) (by split_ifs <;> positivity)]
    congr 2; by_cases hh : x ∈ euclBall 0 (R / 2)
    · have hmem : x ∈ Γh := ⟨hx, hh⟩
      simp [hh, hmem]
    · have hnot : x ∉ Γh := fun h ↦ hh h.2
      simp [hh, hnot]
  have hRHS_le : ∫⁻ x in Γ, ENNReal.ofReal (max (-fw x) 0 ^ n / (A x).det) ≤
      ENNReal.ofReal ((2 : ℝ) ^ n / lam ^ n) *
        ((∫⁻ x in Ω, ENNReal.ofReal (max (f x) 0 ^ n)) +
         ENNReal.ofReal ((K_φ / R ^ 2) ^ n) * volume Γh) := by
    have h1 := lintegral_mono_ae (μ := volume.restrict Γ) ((ae_restrict_mem hΓ_meas).mono hpw)
    rw [MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ bot_le)
    rw [MeasureTheory.lintegral_add_right _ (measurable_const.indicator hΓh_meas)]
    refine add_le_add (lintegral_mono_set fun _ hx ↦ hx.1.1) ?_
    rw [MeasureTheory.lintegral_indicator hΓh_meas, MeasureTheory.setLIntegral_const,
      Measure.restrict_apply hΓh_meas, Set.inter_eq_left.mpr (fun _ hx ↦ hx.1)]
  have hcomb := henn.trans hRHS_le
  have hΓh_fin : volume Γh < ⊤ :=
    (measure_mono (fun _ hx ↦ hx.1.1.1 : Γh ⊆ Ω)).trans_lt (volume_euclBall_lt_top R)
  have hreal := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.add_ne_top.mpr ⟨hf_fin, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΓh_fin.ne⟩))
    hcomb
  have hω_pos : 0 < unitBallVol n := unitBallVol_pos n
  rw [ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg hn_pow_pos.le (by positivity)) hω_pos.le),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_add hf_fin (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hΓh_fin.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)] at hreal
  set If := (∫⁻ x in Ω, ENNReal.ofReal (max (f x) 0 ^ n)).toReal
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hIf_half : If ≤ (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
    have h1 := pow_le_pow_left₀ (Real.rpow_nonneg ENNReal.toReal_nonneg _) hf_small n
    have hl : (If ^ (1 / (n : ℝ))) ^ n = If := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hω_pow : (unitBallVol n ^ (1 / (n : ℝ))) ^ n = unitBallVol n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hω_pos.le,
        one_div_mul_cancel hn_pos.ne', Real.rpow_one]
    have hr : ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R)) ^ n =
        (1 / 2 : ℝ) ^ n * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
      have hfac : (n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)) * lam / (8 * R) =
          (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) * unitBallVol n ^ (1 / (n : ℝ)) := by ring
      rw [hfac, mul_pow, mul_pow, hω_pow]
    rw [hl, hr] at h1
    have hhalf : (1 / 2 : ℝ) ^ n ≤ 1 / 2 := by
      have heq : n = (n - 1) + 1 := (Nat.sub_add_cancel hn).symm
      rw [heq, pow_succ]
      have hle1 : (1 / 2 : ℝ) ^ (n - 1) ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
      linarith
    have hpos_rhs : 0 ≤ ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by positivity
    calc If ≤ (1 / 2 : ℝ) ^ n * (((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n) := by
          linarith
      _ ≤ (1 / 2 : ℝ) * (((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n) :=
          mul_le_mul_of_nonneg_right hhalf hpos_rhs
      _ = (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by ring
  have hmul_real : ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n ≤
      If + (K_φ / R ^ 2) ^ n * (volume Γh).toReal := by
    have h1 := mul_le_mul_of_nonneg_left hreal (by positivity : 0 ≤ lam ^ n / (2 : ℝ) ^ n)
    have hl : lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) =
        ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
      have hbase : lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n) =
          ((n : ℝ) * lam / (4 * R)) ^ n := by
        rw [← div_pow, ← mul_pow, ← mul_pow]; congr 1; field_simp [hR.ne']; ring
      rw [show lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n * unitBallVol n) =
        (lam ^ n / (2 : ℝ) ^ n * ((n : ℝ) ^ n * (1 / (2 * R)) ^ n)) * unitBallVol n by ring,
        hbase]
    have hr : lam ^ n / (2 : ℝ) ^ n *
        ((2 : ℝ) ^ n / lam ^ n * (If + (K_φ / R ^ 2) ^ n * (volume Γh).toReal)) =
        If + (K_φ / R ^ 2) ^ n * (volume Γh).toReal := by
      field_simp [hlam_pow.ne', h2_pow.ne']
    linarith
  have hvol_Γh : ε₀ * (volume Ω).toReal ≤ (volume Γh).toReal := by
    rw [volume_euclBall_toReal hR]
    have h1 : (K_φ / R ^ 2) ^ n * (ε₀ * (R ^ n * unitBallVol n)) =
        (1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * R)) ^ n * unitBallVol n := by
      dsimp [ε₀]
      rw [show (K_φ / R ^ 2) ^ n * ((1 / 2 : ℝ) * ((n : ℝ) * lam / (4 * K_φ)) ^ n *
          (R ^ n * unitBallVol n)) =
        (1 / 2 : ℝ) * (((K_φ / R ^ 2) * ((n : ℝ) * lam / (4 * K_φ)) * R) ^ n * unitBallVol n) by
          rw [mul_pow, mul_pow]; ring]
      rw [show (K_φ / R ^ 2) * ((n : ℝ) * lam / (4 * K_φ)) * R = (n : ℝ) * lam / (4 * R) by
        field_simp [hKφ_pos.ne', hR.ne']]; ring
    have hK_pos : 0 < (K_φ / R ^ 2) ^ n := by positivity
    nlinarith [hIf_half, hmul_real, h1, hK_pos]
  have hsub_u : Γh ⊆ { x ∈ Ω | u x ≤ M_b } := fun x hx ↦ by
    refine ⟨hx.1.1.1, ?_⟩
    have hw_nn : 0 ≤ w x := hx.1.2
    have hφ_le : gaussBarrier γ R x ≤ 1 := by
      dsimp [gaussBarrier]
      have h1 : Real.exp (-γ * euclSq x / R ^ 2) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hγ_pos, euclSq_nonneg x]) (sq_nonneg R)
      linarith [Real.exp_pos (-γ)]
    dsimp [w] at hw_nn; nlinarith [hMb_pos, hφ_le]
  calc ENNReal.ofReal (ε₀ * (volume Ω).toReal)
      ≤ ENNReal.ofReal (volume Γh).toReal := ENNReal.ofReal_le_ofReal hvol_Γh
    _ = volume Γh := ENNReal.ofReal_toReal hΓh_fin.ne
    _ ≤ volume { x ∈ Ω | u x ≤ M_b } := measure_mono hsub_u

end DriftABPAndGrowthLemma

end OptimizationDynamics.PDE.Viscosity
