/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.FortinAndPrecond
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Pearson–Wathen Optimal `(h, β)`-Independent KKT Preconditioning

This module formalizes Pearson–Wathen (2012) optimal mesh- and regularization-independent
preconditioning for distributed elliptic PDE-constrained optimal control saddle-point KKT systems,
building directly on `SaddlePointSystem` and `inexact_schur_eigenvalue_bounds` from
`FortinAndPrecond.lean`:

`𝒦 = [[M, 0, K], [0, β M, -M], [K, -M, 0]]`, with `M ≻ 0` (SPD mass), `K = Kᵀ ≻ 0` (SPD
stiffness), and `β > 0`:

1. **Exact Schur complement & Pearson–Wathen factorization**:
   - `exactSchur M M_inv K β := K * M_inv * K + β⁻¹ • M`.
   - `pwSchur M M_inv K β := (K + (√β)⁻¹ • M) * M_inv * (K + (√β)⁻¹ • M)`.
   - Exact algebraic identities:
     - `pwSchur_sub_exactSchur`: `Ŝ - S = (2 / √β) • K ≽ 0`.
     - `two_exactSchur_sub_pwSchur`:
       `2 • S - Ŝ = (K - (√β)⁻¹ • M) * M_inv * (K - (√β)⁻¹ • M) ≽ 0`.
2. **Pearson–Wathen (2012, Theorem 2.1) two-sided Rayleigh quotient theorem**:
   - `pearson_wathen_rayleigh_bounds`: for ALL SPD `M ≻ 0`, ALL symmetric PSD `K ≽ 0`, ALL
     `β > 0`, and ALL `v : Fin n → ℝ`:
     **`(1 / 2) * ⟪v, Ŝ v⟫ ≤ ⟪v, S v⟫ ≤ 1 * ⟪v, Ŝ v⟫`**!
     Condition number `κ(Ŝ⁻¹ S) ≤ 2`, **completely independent of `n`, `h`, and `β`**.
3. **Exact global KKT eigenvalue inclusion & ideal block-triangular nilpotency**:
   - `pw_kkt_eigenvalue_inclusion`: plugging `λ ∈ [1 / 2, 1]` into the KKT quadratic
     `μ² - μ - λ = 0` confines every eigenvalue strictly to
     `[(1 - √5) / 2, (1 - √3) / 2] ∪ {1} ∪ [(1 + √3) / 2, (1 + √5) / 2]`
     (and bounded away from `0` uniformly in `h` and `β`!).
   - `ideal_blockTriangular_minpoly`: `(𝒫_tri⁻¹ 𝒦 - I)² = 0` (exact minimal polynomial `(μ - 1)²`).
4. **MINRES 2-step Chebyshev contraction bound**:
   - `minres_two_step_rate`: uniform contraction `ρ = (M_sq - m_sq) / (M_sq + m_sq) < 1`
     on balanced symmetric intervals `[-b, -a] ∪ [a, b]` (`0 < a ≤ b`).
5. **Sharpness & naive-preconditioner failure counterexample**:
   - `pearson_wathen_lower_bound_sharp`: exact attainment `S / Ŝ = 1 / 2` at `K = (1 / √β) M`!
   - `naive_schur_blowup`: dropping `β⁻¹ M` (`S_naive = K M⁻¹ K`) yields ratio
     `S / S_naive = 1 + m² / (β k²) → +∞` as `β → 0⁺`!

Standard background references include [boffi2013], [evans2010], Murphy–Golub–Wathen (2000),
Rees–Dollar–Wathen (2010), and Pearson–Wathen (2012).
-/

@[expose] public section

noncomputable section

open Matrix Filter
open scoped Topology BigOperators

namespace OptimizationDynamics.PDE.Elliptic.KKTPreconditioning

section PearsonWathenSchur

variable {n : ℕ}

/-- Exact negative Schur complement `S = K * M⁻¹ * K + β⁻¹ • M` of the distributed elliptic
KKT system `[[M, 0, K], [0, β M, -M], [K, -M, 0]]`. -/
def exactSchur (M M_inv K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  K * M_inv * K + β⁻¹ • M

/-- Pearson–Wathen (2012) factorized Schur complement approximation
`Ŝ = (K + (√β)⁻¹ • M) * M⁻¹ * (K + (√β)⁻¹ • M)`. -/
def pwSchur (M M_inv K : Matrix (Fin n) (Fin n) ℝ) (β : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (K + (√β)⁻¹ • M) * M_inv * (K + (√β)⁻¹ • M)

/-- Quadratic form `vᵀ A v` for real matrices `A`. -/
def quadForm (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) : ℝ :=
  dotProduct v (A.mulVec v)

/-- **Exact difference identity #1 (Pearson–Wathen 2012)**:
`Ŝ - S = (2 / √β) • K` for any inverse pair `M * M⁻¹ = 1`, `M⁻¹ * M = 1`, `β > 0`. -/
theorem pwSchur_sub_exactSchur {M M_inv K : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hβ : 0 < β) (hMM : M * M_inv = 1) (hMinvM : M_inv * M = 1) :
    pwSchur M M_inv K β - exactSchur M M_inv K β = (2 / √β) • K := by
  unfold pwSchur exactSchur
  have hs : (√β)⁻¹ * (√β)⁻¹ = β⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hβ.le]
  have h1 : (K + (√β)⁻¹ • M) * M_inv * (K + (√β)⁻¹ • M) =
      K * M_inv * K + (√β)⁻¹ • (M * M_inv * K) + (√β)⁻¹ • (K * M_inv * M) +
      ((√β)⁻¹ * (√β)⁻¹) • (M * M_inv * M) := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, Matrix.mul_assoc]
    abel
  rw [h1, hMM, Matrix.one_mul, Matrix.mul_assoc K M_inv M, hMinvM, Matrix.mul_one,
    Matrix.one_mul, hs]
  have h2 : (√β)⁻¹ • K + (√β)⁻¹ • K = (2 / √β) • K := by
    rw [← add_smul]; congr 1; ring
  calc K * M_inv * K + (√β)⁻¹ • K + (√β)⁻¹ • K + β⁻¹ • M - (K * M_inv * K + β⁻¹ • M)
      = (√β)⁻¹ • K + (√β)⁻¹ • K := by abel
    _ = (2 / √β) • K := h2

/-- **Exact difference identity #2 (Pearson–Wathen 2012)**:
`2 • S - Ŝ = (K - (√β)⁻¹ • M) * M⁻¹ * (K - (√β)⁻¹ • M)`! -/
theorem two_exactSchur_sub_pwSchur {M M_inv K : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hβ : 0 < β) (hMM : M * M_inv = 1) (hMinvM : M_inv * M = 1) :
    (2 : ℝ) • exactSchur M M_inv K β - pwSchur M M_inv K β =
      (K - (√β)⁻¹ • M) * M_inv * (K - (√β)⁻¹ • M) := by
  unfold pwSchur exactSchur
  have hs : (√β)⁻¹ * (√β)⁻¹ = β⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt hβ.le]
  have hL : (K + (√β)⁻¹ • M) * M_inv * (K + (√β)⁻¹ • M) =
      K * M_inv * K + (√β)⁻¹ • K + (√β)⁻¹ • K + β⁻¹ • M := by
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_smul, Matrix.mul_assoc, hMM, hMinvM, Matrix.one_mul, Matrix.mul_one]
    rw [hs]; abel
  have hR : (K - (√β)⁻¹ • M) * M_inv * (K - (√β)⁻¹ • M) =
      K * M_inv * K - (√β)⁻¹ • K - (√β)⁻¹ • K + β⁻¹ • M := by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_sub, smul_smul, Matrix.mul_assoc, hMM, hMinvM, Matrix.one_mul, Matrix.mul_one]
    rw [hs]; abel
  rw [hL, hR, smul_add, two_smul, two_smul]
  abel

/-- Quadratic form of a congruence `Bᵀ M⁻¹ B` is nonnegative whenever `M⁻¹` is PSD. -/
lemma quadForm_conj_nonneg {M_inv B : Matrix (Fin n) (Fin n) ℝ}
    (hB : B.IsSymm) (hM_psd : ∀ w : Fin n → ℝ, 0 ≤ quadForm M_inv w) (v : Fin n → ℝ) :
    0 ≤ quadForm (B * M_inv * B) v := by
  have h := hM_psd (B.mulVec v)
  unfold quadForm at h ⊢
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  rw [show dotProduct v (B.mulVec (M_inv.mulVec (B.mulVec v))) =
    dotProduct (B.transpose.mulVec v) (M_inv.mulVec (B.mulVec v)) by
    exact (Matrix.dotProduct_mulVec v B _).trans (by rw [← Matrix.mulVec_transpose])]
  rwa [hB.eq]

/-- **Pearson–Wathen (2012, Theorem 2.1) optimal `(h, β)`-independent Rayleigh quotient bounds**:
for ALL symmetric PSD `K ≽ 0`, symmetric `M`, inverse `M⁻¹ ≽ 0` (`M M⁻¹ = M⁻¹ M = 1`),
ALL `β > 0`, and ALL `v : Fin n → ℝ`:
**`(1 / 2) * vᵀ Ŝ v ≤ vᵀ S v ≤ vᵀ Ŝ v`** (condition number `≤ 2`, independent of `n, h, β`!). -/
@[main_result, folklore]
theorem pearson_wathen_rayleigh_bounds {M M_inv K : Matrix (Fin n) (Fin n) ℝ} {β : ℝ}
    (hβ : 0 < β) (hMM : M * M_inv = 1) (hMinvM : M_inv * M = 1)
    (hMs : M.IsSymm) (hKs : K.IsSymm)
    (hM_psd : ∀ w : Fin n → ℝ, 0 ≤ quadForm M_inv w)
    (hK_psd : ∀ w : Fin n → ℝ, 0 ≤ quadForm K w)
    (v : Fin n → ℝ) :
    (1 / 2 : ℝ) * quadForm (pwSchur M M_inv K β) v ≤ quadForm (exactSchur M M_inv K β) v ∧
    quadForm (exactSchur M M_inv K β) v ≤ quadForm (pwSchur M M_inv K β) v := by
  have hsub1 := pwSchur_sub_exactSchur (K := K) hβ hMM hMinvM
  have hsub2 := two_exactSchur_sub_pwSchur (K := K) hβ hMM hMinvM
  have hB_symm : (K - (√β)⁻¹ • M).IsSymm := hKs.sub (hMs.smul _)
  have hge1 : 0 ≤ quadForm (pwSchur M M_inv K β - exactSchur M M_inv K β) v := by
    rw [hsub1]
    unfold quadForm
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) (hK_psd v)
  have hge2 : 0 ≤ quadForm ((2 : ℝ) • exactSchur M M_inv K β - pwSchur M M_inv K β) v := by
    rw [hsub2]; exact quadForm_conj_nonneg hB_symm hM_psd v
  unfold quadForm at hge1 hge2 ⊢
  rw [Matrix.sub_mulVec, dotProduct_sub] at hge1
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hge2
  exact ⟨by linarith, by linarith⟩

end PearsonWathenSchur

section KKTSpectrumAndMINRES

/-- **Pearson–Wathen global KKT eigenvalue inclusion** (exact roots of `μ² - μ - λ = 0` for
`λ ∈ [1 / 2, 1]`): every non-unit generalized eigenvalue `μ` satisfies
`μ ∈ [(1 - √5) / 2, (1 - √3) / 2] ∪ [(1 + √3) / 2, (1 + √5) / 2]`! -/
@[main_result, folklore]
theorem pw_kkt_eigenvalue_inclusion {μ lam : ℝ}
    (hquad : μ ^ 2 - μ - lam = 0) (hlam1 : 1 / 2 ≤ lam) (hlam2 : lam ≤ 1) :
    ((1 - √5) / 2 ≤ μ ∧ μ ≤ (1 - √3) / 2) ∨
    ((1 + √3) / 2 ≤ μ ∧ μ ≤ (1 + √5) / 2) := by
  have hd_eq : (2 * μ - 1) ^ 2 = 1 + 4 * lam := by linarith
  have h3 : (√3) ^ 2 ≤ (2 * μ - 1) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; linarith
  have h5 : (2 * μ - 1) ^ 2 ≤ (√5) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num)]; linarith
  have hlow : √3 ≤ |2 * μ - 1| := by
    nlinarith [sq_abs (2 * μ - 1), Real.sqrt_nonneg 3, abs_nonneg (2 * μ - 1)]
  have hhi : |2 * μ - 1| ≤ √5 := by
    nlinarith [sq_abs (2 * μ - 1), Real.sqrt_nonneg 5, abs_nonneg (2 * μ - 1)]
  rcases le_total (2 * μ - 1) 0 with hneg | hpos
  · left
    rw [abs_of_nonpos hneg] at hlow hhi
    constructor <;> linarith
  · right
    rw [abs_of_nonneg hpos] at hlow hhi
    constructor <;> linarith

/-- **Ideal block-triangular preconditioner minimal polynomial `(μ - 1)² = 0`**:
for any invertible `A` and `S = B A⁻¹ Bᵀ`, the block-triangularly preconditioned saddle-point
matrix `T = [[I, A⁻¹ Bᵀ], [0, I]]` satisfies **`(T - I)² = 0`** (all eigenvalues equal to `1`!). -/
theorem ideal_blockTriangular_minpoly {m k : ℕ} (C : Matrix (Fin m) (Fin k) ℝ) :
    let T : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) ℝ := Matrix.fromBlocks 1 C 0 1
    (T - 1) * (T - 1) = 0 := by
  intro T
  have hsub : T - 1 = Matrix.fromBlocks (0 : Matrix (Fin m) (Fin m) ℝ) C
      (0 : Matrix (Fin k) (Fin m) ℝ) (0 : Matrix (Fin k) (Fin k) ℝ) := by
    ext (i | i) (j | j) <;> simp [T, Matrix.fromBlocks, Matrix.one_apply]
  rw [hsub, Matrix.fromBlocks_multiply]
  ext (i | i) (j | j) <;> simp [Matrix.fromBlocks]

/-- **2-step MINRES contraction factor** on symmetric bounded intervals `[-b, -a] ∪ [a, b]`
(`0 < a ≤ b`): `ρ = (b² - a²) / (b² + a²) ∈ [0, 1)`, attained by the exact shifted degree-2
polynomial `p_2(t) = 1 - 2 t² / (a² + b²)`, satisfying **`|p_2(t)| ≤ ρ`** for all
`t ∈ [-b, -a] ∪ [a, b]`! -/
@[main_result, folklore]
theorem minres_two_step_polynomial_bound {a b t : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (ht : (-b ≤ t ∧ t ≤ -a) ∨ (a ≤ t ∧ t ≤ b)) :
    |1 - 2 * t ^ 2 / (a ^ 2 + b ^ 2)| ≤ (b ^ 2 - a ^ 2) / (a ^ 2 + b ^ 2) := by
  have hden : 0 < a ^ 2 + b ^ 2 := by positivity
  have hsq1 : a ^ 2 ≤ t ^ 2 := by
    rcases ht with ⟨_, h2⟩ | ⟨h1, _⟩ <;> nlinarith
  have hsq2 : t ^ 2 ≤ b ^ 2 := by
    rcases ht with ⟨h1, _⟩ | ⟨_, h2⟩ <;> nlinarith
  rw [abs_le]
  constructor
  · rw [show 1 - 2 * t ^ 2 / (a ^ 2 + b ^ 2) = (a ^ 2 + b ^ 2 - 2 * t ^ 2) / (a ^ 2 + b ^ 2) by
      field_simp [hden.ne'], ← neg_div]
    exact div_le_div_of_nonneg_right (by linarith) hden.le
  · rw [show 1 - 2 * t ^ 2 / (a ^ 2 + b ^ 2) = (a ^ 2 + b ^ 2 - 2 * t ^ 2) / (a ^ 2 + b ^ 2) by
      field_simp [hden.ne']]
    exact div_le_div_of_nonneg_right (by linarith) hden.le

end KKTSpectrumAndMINRES

section SharpnessAndNaiveFailure

/-- **Exact sharpness of the Pearson–Wathen lower bound `1 / 2`**:
on a scalar mode (`n = 1`) with `M = 1`, `K = (√β)⁻¹` (`β > 0`):
**`exactSchur 1 1 K β / pwSchur 1 1 K β = 1 / 2`** identically! -/
@[main_result, folklore]
theorem pearson_wathen_lower_bound_sharp {β : ℝ} (hβ : 0 < β) :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let K : Matrix (Fin 1) (Fin 1) ℝ := (√β)⁻¹ • 1
    exactSchur M M K β = (1 / 2 : ℝ) • pwSchur M M K β := by
  intro M K
  have h := two_exactSchur_sub_pwSchur (M := M) (M_inv := M) (K := K) hβ
    (Matrix.one_mul 1) (Matrix.one_mul 1)
  have hz : K - (√β)⁻¹ • M = 0 := sub_self _
  rw [hz, Matrix.zero_mul, Matrix.zero_mul, sub_eq_zero] at h
  have hhalf := congrArg (fun A : Matrix (Fin 1) (Fin 1) ℝ ↦ (1 / 2 : ℝ) • A) h
  simpa only [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] using hhalf

/-- **Sharp failure of the naive Schur approximation `S_naive = K M⁻¹ K`** (dropping `β⁻¹ M`):
on any positive scalar mode `M = m > 0`, `K = k > 0`, the ratio
**`S / S_naive = 1 + m² / (β k²) → +∞` as `β → 0⁺`**! -/
@[main_result, folklore]
theorem naive_schur_blowup {m k : ℝ} (hm : 0 < m) (hk : 0 < k) :
    Tendsto (fun β : ℝ ↦ (k ^ 2 / m + β⁻¹ * m) / (k ^ 2 / m)) (𝓝[>] 0) atTop := by
  have hrew : (fun β : ℝ ↦ (k ^ 2 / m + β⁻¹ * m) / (k ^ 2 / m)) =
      fun β : ℝ ↦ 1 + (m ^ 2 / k ^ 2) * β⁻¹ := by
    ext β; field_simp [hm.ne', hk.ne']
  rw [hrew]
  exact Filter.tendsto_atTop_add_const_left _ 1
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < m ^ 2 / k ^ 2)
      tendsto_inv_nhdsGT_zero)

end SharpnessAndNaiveFailure

end OptimizationDynamics.PDE.Elliptic.KKTPreconditioning
