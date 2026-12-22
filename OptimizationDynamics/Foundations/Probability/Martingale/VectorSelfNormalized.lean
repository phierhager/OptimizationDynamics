/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import OptimizationDynamics.Foundations.Probability.Martingale.ENNRealVille
import OptimizationDynamics.Meta.Provenance
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Analysis.Matrix.PosDef

/-! # Vector, matrix, and Hilbert-space Abbasi-Yadkori self-normalized concentration

We prove the full multivariate **Abbasi-Yadkori–Pál–Szepesvári (2011) Theorem 1**
[abbasiyadkori2011] self-normalized martingale concentration inequality via the **multivariate
Gaussian (Laplace) method of mixtures**:

1. **Exact multivariate Gaussian Laplace integral** (`lintegral_multivariate_gaussian_laplace`):
   for any positive definite real symmetric matrix `V : Matrix (Fin d) (Fin d) ℝ` and any vector
   `s : Fin d → ℝ`,
   `∫⁻ θ : Fin d → ℝ, exp(⟨θ, s⟩ - ½ θᵀ V θ) dθ = √((2π)^d / det V) · exp(½ sᵀ V⁻¹ s)`.
   The proof diagonalizes `V` via `Matrix.IsHermitian.eigenvectorUnitary`, applies translation
   invariance and orthogonal invariance of Lebesgue measure (`|det U| = 1`), and factors the
   integral via Fubini into `d` scalar Gaussian integrals.

2. **Vector Abbasi-Yadkori (2011) Theorem 1** (`abbasi_yadkori_vector_self_normalized`):
   for predictable covariates `X_k : Ω → Fin d → ℝ` and conditionally `R`-sub-Gaussian scalar
   noise `ξ_k` (unbounded!), with `S_n = ∑_{k<n} ξ_k X_k` and `V_n = λ₀ I_d + ∑_{k<n} X_k X_kᵀ`,
   for every `λ₀ > 0` and `δ > 0`,
   `P(∃ N, S_Nᵀ V_N⁻¹ S_N ≥ 2 R² log(√(det V_N / λ₀^d) / δ)) ≤ δ`.

3. **Trace–determinant (AM–GM) corollary** (`abbasi_yadkori_vector_trace_bound`):
   bounds `det V_N ≤ (λ₀ + (1/d) ∑_{k<N} ‖X_k‖₂²)^d` directly by AM–GM on the eigenvalues of `V_N`.

4. **Matrix self-normalized Frobenius & operator-norm concentration**
   (`abbasi_yadkori_matrix_frobenius_bound`):
   for matrix-valued martingale sums `S_n = ∑_{k<n} X_k Y_kᵀ ∈ ℝ^{d × m}` with conditionally
   `R`-sub-Gaussian vector noise `Y_k ∈ ℝ^m` (`∀ u, μ[exp(⟨u, Y_k⟩) | ℱ_k] ≤ exp(R² ‖u‖² / 2)`),
   the sharp matrix Laplace mixture over `Θ ∈ ℝ^{d × m}` yields (with NO union-bound `log m`
   loss!):
   `P(∃ N, tr(S_Nᵀ V_N⁻¹ S_N) ≥ 2 R² log((det V_N / λ₀^d)^(m/2) / δ)) ≤ δ`.

5. **Hilbert-space projection corollary** (`abbasi_yadkori_hilbert_subspace_bound`):
   for predictable features `X_k : Ω → H` in an arbitrary (possibly infinite-dimensional) real
   Hilbert space `H` and any `d`-dimensional orthonormal family `e : OrthonormalBasis (Fin d) ℝ W`
   on a subspace `W ≤ H`, the projected self-normalized martingale obeys the exact
   Abbasi-Yadkori bound simultaneously for all horizons `N`.

## References

* Abbasi-Yadkori, Pál & Szepesvári, *Improved Algorithms for Linear Stochastic Bandits*,
  NeurIPS 2011.
* de la Peña, Klass & Lai, *Self-normalized processes*, Ann. Probab. 32(3), 2004.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set Matrix
open scoped NNReal ENNReal BigOperators Matrix ComplexOrder

namespace OptimizationDynamics

/-- The rank-one outer product matrix `x xᵀ`. -/
def outerProd {d : ℕ} (x : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ x i * x j

/-- Accumulated ridge Gram matrix `V_n = λ₀ I_d + ∑_{k<n} X_k X_kᵀ`. -/
noncomputable def ridgeGram {Ω : Type*} {d : ℕ} (lam0 : ℝ)
    (X : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) : Matrix (Fin d) (Fin d) ℝ :=
  lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) + ∑ k ∈ range n, outerProd (X k ω)

/-- `outerProd x` is symmetric and positive semidefinite. -/
theorem outerProd_posSemidef {d : ℕ} (x : Fin d → ℝ) : (outerProd x).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j; simp [outerProd, mul_comm]
  · have hquad : star v ⬝ᵥ (outerProd x).mulVec v = (∑ i, v i * x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, outerProd, Matrix.of_apply, star_trivial,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hquad]
    exact sq_nonneg _

/-- `ridgeGram` is strictly positive definite for every `λ₀ > 0`, `n`, and `ω`. -/
theorem ridgeGram_posDef {Ω : Type*} {d : ℕ} {lam0 : ℝ} (hlam0 : 0 < lam0)
    (X : ℕ → Ω → Fin d → ℝ) (n : ℕ) (ω : Ω) :
    (ridgeGram lam0 X n ω).PosDef := by
  have h1 : (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul hlam0
  have h2 : (∑ k ∈ range n, outerProd (X k ω)).PosSemidef := by
    induction n with
    | zero => simp [Matrix.PosSemidef.zero]
    | succ n ih => rw [sum_range_succ]; exact ih.add (outerProd_posSemidef _)
  exact h1.add_posSemidef h2

/-- Quadratic form identity for `outerProd`. -/
theorem dotProduct_outerProd_mulVec {d : ℕ} (θ x : Fin d → ℝ) :
    θ ⬝ᵥ (outerProd x).mulVec θ = (θ ⬝ᵥ x) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, outerProd, Matrix.of_apply, sq,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Quadratic form of a diagonal matrix is a weighted sum of squares. -/
private theorem dotProduct_diagonal_mulVec {d : ℕ} (ev ψ : Fin d → ℝ) :
    ψ ⬝ᵥ (Matrix.diagonal ev).mulVec ψ = ∑ i, ev i * (ψ i) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec_diagonal, sq]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-- Exact `d`-dimensional diagonal Gaussian `lintegral`:
`∫⁻ ψ : Fin d → ℝ, exp(-½ ∑ ev_i ψ_i²) dψ = ∏ √(2π / ev_i)`. -/
private theorem lintegral_diagonal_gaussian {d : ℕ} (ev : Fin d → ℝ) (hev : ∀ i, 0 < ev i) :
    ∫⁻ ψ : Fin d → ℝ, ENNReal.ofReal (Real.exp (-(∑ i, ev i * (ψ i) ^ 2) / 2))
        ∂(volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (∏ i, Real.sqrt (2 * Real.pi / ev i)) := by
  have hprod : ∀ ψ : Fin d → ℝ,
      Real.exp (-(∑ i, ev i * (ψ i) ^ 2) / 2) =
        ∏ i : Fin d, Real.exp (-(ev i / 2) * (ψ i) ^ 2) := by
    intro ψ
    rw [← Real.exp_sum]
    congr 1
    rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hint_prod : Integrable (fun ψ : Fin d → ℝ ↦
      ∏ i : Fin d, Real.exp (-(ev i / 2) * (ψ i) ^ 2)) volume := by
    exact Integrable.fintype_prod (f := fun i x ↦ Real.exp (-(ev i / 2) * x ^ 2))
      fun i ↦ integrable_exp_neg_mul_sq (half_pos (hev i))
  simp_rw [hprod]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod
        (.of_forall fun ψ ↦ Finset.prod_nonneg fun i _ ↦ (Real.exp_pos _).le)]
  congr 1
  rw [MeasureTheory.integral_fintype_prod_volume_eq_prod
        (f := fun i x ↦ Real.exp (-(ev i / 2) * x ^ 2))]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [integral_gaussian (ev i / 2)]
  congr 1
  field_simp [(hev i).ne']

/-- **Exact multivariate Gaussian Laplace integral.**
For any strictly positive definite real symmetric matrix `V : Matrix (Fin d) (Fin d) ℝ`
and any vector `s : Fin d → ℝ`,
`∫⁻ θ, exp(θᵀ s - ½ θᵀ V θ) dθ = √((2π)^d / det V) · exp(½ sᵀ V⁻¹ s)`. -/
theorem lintegral_multivariate_gaussian_laplace {d : ℕ}
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) (s : Fin d → ℝ) :
    ∫⁻ θ : Fin d → ℝ, ENNReal.ofReal (Real.exp (θ ⬝ᵥ s - (θ ⬝ᵥ V.mulVec θ) / 2))
        ∂(volume : Measure (Fin d → ℝ)) =
      ENNReal.ofReal (Real.sqrt ((2 * Real.pi) ^ d / V.det) *
        Real.exp ((s ⬝ᵥ V⁻¹.mulVec s) / 2)) := by
  have hsym : V.IsHermitian := hV.isHermitian
  have hdet_pos : 0 < V.det := hV.det_pos
  have hV_mul_inv : V * V⁻¹ = 1 := Matrix.mul_nonsing_inv V (isUnit_iff_ne_zero.mpr hdet_pos.ne')
  have hsym_t : Vᵀ = V := by
    have := hsym.eq
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using this
  have hinv_sym : V⁻¹ᵀ = V⁻¹ := by
    rw [Matrix.transpose_nonsing_inv, hsym_t]
  -- Complete the square: `θᵀ s - ½ θᵀ V θ = ½ sᵀ V⁻¹ s - ½ (θ - V⁻¹ s)ᵀ V (θ - V⁻¹ s)`.
  let μ0 : Fin d → ℝ := V⁻¹.mulVec s
  have hsq : ∀ θ : Fin d → ℝ,
      θ ⬝ᵥ s - (θ ⬝ᵥ V.mulVec θ) / 2 =
        (s ⬝ᵥ V⁻¹.mulVec s) / 2 - ((θ - μ0) ⬝ᵥ V.mulVec (θ - μ0)) / 2 := by
    intro θ
    have hVμ : V.mulVec μ0 = s := by
      dsimp only [μ0]
      rw [Matrix.mulVec_mulVec, hV_mul_inv, Matrix.one_mulVec]
    have hcross : μ0 ⬝ᵥ V.mulVec θ = θ ⬝ᵥ s := by
      calc μ0 ⬝ᵥ V.mulVec θ
          = (Vᵀ.mulVec μ0) ⬝ᵥ θ := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
                Finset.sum_mul, Finset.mul_sum]
              rw [Finset.sum_comm]
              exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (V.mulVec μ0) ⬝ᵥ θ := by rw [hsym_t]
        _ = s ⬝ᵥ θ := by rw [hVμ]
        _ = θ ⬝ᵥ s := dotProduct_comm _ _
    have hcross2 : θ ⬝ᵥ V.mulVec μ0 = θ ⬝ᵥ s := by rw [hVμ]
    have hμ0 : μ0 ⬝ᵥ V.mulVec μ0 = s ⬝ᵥ V⁻¹.mulVec s := by
      rw [hVμ, dotProduct_comm]
    have hexp : (θ - μ0) ⬝ᵥ V.mulVec (θ - μ0) =
        θ ⬝ᵥ V.mulVec θ - θ ⬝ᵥ V.mulVec μ0 - μ0 ⬝ᵥ V.mulVec θ + μ0 ⬝ᵥ V.mulVec μ0 := by
      rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub]
      ring
    rw [hexp, hcross, hcross2, hμ0]
    ring
  simp_rw [hsq, sub_eq_add_neg, Real.exp_add,
    ENNReal.ofReal_mul (Real.exp_pos _).le]
  rw [lintegral_const_mul _ (by fun_prop)]
  -- Translate by `μ0`.
  have htrans : ∫⁻ θ : Fin d → ℝ,
        ENNReal.ofReal (Real.exp (-(((θ + -μ0) ⬝ᵥ V.mulVec (θ + -μ0)) / 2)))
          ∂(volume : Measure (Fin d → ℝ)) =
      ∫⁻ φ : Fin d → ℝ,
        ENNReal.ofReal (Real.exp (-((φ ⬝ᵥ V.mulVec φ) / 2)))
          ∂(volume : Measure (Fin d → ℝ)) :=
    lintegral_add_right_eq_self (μ := (volume : Measure (Fin d → ℝ)))
      (fun φ : Fin d → ℝ ↦ ENNReal.ofReal (Real.exp (-((φ ⬝ᵥ V.mulVec φ) / 2)))) (-μ0)
  rw [htrans]
  -- Diagonalize `V = U * diag(ev) * Uᵀ` with orthogonal `U`.
  let U : Matrix (Fin d) (Fin d) ℝ := (hsym.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let ev : Fin d → ℝ := hsym.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hV.eigenvalues_pos
  have hspec : V = U * Matrix.diagonal ev * Uᵀ := by
    simpa [U, ev, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hsym.spectral_theorem
  have hU_orth : Uᵀ * U = 1 := by
    have := Matrix.mem_unitaryGroup_iff'.mp hsym.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using this
  have hU_det : |U.det| = 1 := by
    have h1 : (Uᵀ * U).det = 1 := by rw [hU_orth, Matrix.det_one]
    rw [Matrix.det_mul, Matrix.det_transpose, ← sq] at h1
    have hsq1 : |U.det| ^ 2 = 1 := by rw [sq_abs]; exact h1
    nlinarith [abs_nonneg U.det]
  have hdet_eq : V.det = ∏ i, ev i := by
    rw [hspec, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
    have hsq1 : U.det * U.det = 1 := by
      have h1 : (Uᵀ * U).det = 1 := by rw [hU_orth, Matrix.det_one]
      rw [Matrix.det_mul, Matrix.det_transpose] at h1
      exact h1
    calc U.det * (∏ i, ev i) * U.det = (U.det * U.det) * ∏ i, ev i := by ring
      _ = ∏ i, ev i := by rw [hsq1, one_mul]
  -- Change of variables `φ = U ψ` (`|det U| = 1`).
  have hU_det_ne : U.det ≠ 0 := by intro h0; simp [h0] at hU_det
  have hmap_vol : Measure.map U.mulVec volume = volume := by
    change Measure.map (⇑(Matrix.toLin' U)) volume = volume
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hU_det_ne]
    simp [hU_det]
  have hcov : ∫⁻ φ : Fin d → ℝ,
        ENNReal.ofReal (Real.exp (-((φ ⬝ᵥ V.mulVec φ) / 2))) ∂volume =
      ∫⁻ ψ : Fin d → ℝ,
        ENNReal.ofReal (Real.exp (-(∑ i, ev i * (ψ i) ^ 2) / 2)) ∂volume := by
    have h1 := lintegral_map (μ := volume) (f := fun φ : Fin d → ℝ ↦
      ENNReal.ofReal (Real.exp (-((φ ⬝ᵥ V.mulVec φ) / 2)))) (g := U.mulVec) (by fun_prop)
      (Matrix.toLin' U).continuous_of_finiteDimensional.measurable
    rw [hmap_vol] at h1
    rw [h1]
    refine lintegral_congr fun ψ ↦ ?_
    congr 2
    have hquad : (U.mulVec ψ) ⬝ᵥ V.mulVec (U.mulVec ψ) = ∑ i, ev i * (ψ i) ^ 2 := by
      have hstep1 : V.mulVec (U.mulVec ψ) = U.mulVec ((Matrix.diagonal ev).mulVec ψ) := by
        rw [hspec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
            Matrix.mul_assoc, Matrix.mul_assoc, hU_orth, Matrix.mul_one]
      rw [hstep1]
      set v := (Matrix.diagonal ev).mulVec ψ
      have hadj : (U.mulVec ψ) ⬝ᵥ (U.mulVec v) = (Uᵀ.mulVec (U.mulVec ψ)) ⬝ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
          Finset.sum_congr rfl fun l _ ↦ by ring
      rw [hadj, Matrix.mulVec_mulVec, hU_orth, Matrix.one_mulVec]
      exact dotProduct_diagonal_mulVec ev ψ
    change -((U.mulVec ψ) ⬝ᵥ V.mulVec (U.mulVec ψ) / 2) = -(∑ i, ev i * (ψ i) ^ 2) / 2
    rw [hquad]; ring
  rw [hcov, lintegral_diagonal_gaussian ev hev_pos, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
  congr 1
  have hprod_sqrt : ∏ i : Fin d, Real.sqrt (2 * Real.pi / ev i) =
      Real.sqrt ((2 * Real.pi) ^ d / V.det) := by
    rw [← Real.sqrt_prod _ fun i _ ↦ div_nonneg (by positivity) (hev_pos i).le]
    congr 1
    rw [Finset.prod_div_distrib, hdet_eq]
    simp
  rw [hprod_sqrt, mul_comm]

/-- **Vector Abbasi-Yadkori–Pál–Szepesvári (2011) Theorem 1.**
For predictable covariates `X_k : Ω → Fin d → ℝ` and unbounded conditionally `R`-sub-Gaussian
scalar noise `ξ_k`, with `S_n = ∑_{k<n} ξ_k X_k` and `V_n = λ₀ I_d + ∑_{k<n} X_k X_kᵀ`,
for every `λ₀ > 0`, `R > 0`, and `δ > 0`:
`P(∃ N, S_Nᵀ V_N⁻¹ S_N ≥ 2 R² log(√(det V_N / λ₀^d) / δ)) ≤ δ`. -/
@[main_result, folklore]
theorem abbasi_yadkori_vector_self_normalized
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ}
    {X : ℕ → Ω → Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable[ℱ k] (X k))
    (hξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    {R : ℝ} (hR : 0 < R)
    (hsubG : ∀ k (η : Ω → ℝ), Measurable[ℱ k] η →
      Integrable (fun ω ↦ Real.exp (η ω * ξ k ω)) μ ∧
      μ[fun ω ↦ Real.exp (η ω * ξ k ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp ((R * η ω) ^ 2 / 2))
    {lam0 : ℝ} (hlam0 : 0 < lam0) {δ : ℝ} (hδ : 0 < δ) :
    let S := fun n ω ↦ ∑ k ∈ range n, ξ k ω • X k ω
    let V := ridgeGram lam0 X
    μ.real {ω | ∃ N,
      2 * R ^ 2 * Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
        S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} ≤ δ := by
  intro S V
  by_cases hδ1 : δ ≤ 1
  swap
  · exact (measureReal_le_one (μ := μ)).trans (le_of_not_ge hδ1)
  -- Rescale `S_n / R` so the effective sub-Gaussian parameter is `1`.
  let γ : Measure (Fin d → ℝ) :=
    (volume : Measure (Fin d → ℝ)).withDensity fun θ ↦
      ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
        Real.exp (-(lam0 * (θ ⬝ᵥ θ)) / 2))
  have hγ_sfin : SFinite γ := by
    have hfin : IsFiniteMeasure γ := by
      refine ⟨?_⟩
      dsimp only [γ]
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hlam_pd : (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
        Matrix.PosDef.one.smul hlam0
      have hvol : ∫⁻ θ : Fin d → ℝ,
            ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
              Real.exp (-(lam0 * (θ ⬝ᵥ θ)) / 2)) ∂volume =
          ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2)) *
            ∫⁻ θ : Fin d → ℝ,
              ENNReal.ofReal (Real.exp (θ ⬝ᵥ 0 -
                (θ ⬝ᵥ (lam0 • (1 : Matrix (Fin d) (Fin d) ℝ)).mulVec θ) / 2)) ∂volume := by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun θ ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 2
        simp [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, neg_div]
      rw [hvol, lintegral_multivariate_gaussian_laplace hlam_pd 0]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    infer_instance
  let W : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := fun n ω ↦ ∑ k ∈ range n, outerProd (X k ω)
  let Z : (Fin d → ℝ) → ℕ → Ω → ℝ≥0∞ := fun θ n ω ↦
    ENNReal.ofReal (Real.exp ((θ ⬝ᵥ (R⁻¹ • S n ω)) - (θ ⬝ᵥ (W n ω).mulVec θ) / 2))
  let M : ℕ → Ω → ℝ≥0∞ := fun n ω ↦ ∫⁻ θ, Z θ n ω ∂γ
  have hS_m (n : ℕ) : Measurable[ℱ n] (S n) :=
    Finset.measurable_sum (range n) fun k hk ↦
      ((hξ k).mono (ℱ.mono (mem_range.mp hk)) le_rfl).smul
        ((hX k).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl)
  have hW_entry_m (n : ℕ) (i j : Fin d) : Measurable[ℱ n] (fun ω ↦ W n ω i j) := by
    have heq : (fun ω ↦ W n ω i j) = fun ω ↦ ∑ k ∈ range n, X k ω i * X k ω j := by
      ext ω; simp [W, outerProd, Matrix.sum_apply]
    rw [heq]
    exact Finset.measurable_sum (range n) fun k hk ↦ by
      have hm := (hX k).mono (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl
      exact ((measurable_pi_apply i).comp hm).mul ((measurable_pi_apply j).comp hm)
  have hZ_joint_m (n : ℕ) :
      Measurable[Prod.instMeasurableSpace (m₁ := ℱ n) (m₂ := inferInstance)]
        (fun p : Ω × (Fin d → ℝ) ↦ Z p.2 n p.1) := by
    let _ : MeasurableSpace Ω := ℱ n
    have h1 : Measurable (fun p : Ω × (Fin d → ℝ) ↦ p.2 ⬝ᵥ (R⁻¹ • S n p.1)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          (measurable_const.mul ((measurable_pi_apply i).comp ((hS_m n).comp measurable_fst)))
    have h2 : Measurable (fun p : Ω × (Fin d → ℝ) ↦ p.2 ⬝ᵥ (W n p.1).mulVec p.2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          (Finset.measurable_sum Finset.univ fun j _ ↦
            ((hW_entry_m n i j).comp measurable_fst).mul
              ((measurable_pi_apply j).comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (h1.sub (h2.div_const 2)))
  have hZ_joint_mΩ (n : ℕ) :
      Measurable (fun p : Ω × (Fin d → ℝ) ↦ Z p.2 n p.1) := by
    have hS_mΩ : Measurable (S n) := (hS_m n).mono (ℱ.le n) le_rfl
    have hW_mΩ (i j : Fin d) : Measurable (fun ω ↦ W n ω i j) :=
      (hW_entry_m n i j).mono (ℱ.le n) le_rfl
    have h1 : Measurable (fun p : Ω × (Fin d → ℝ) ↦ p.2 ⬝ᵥ (R⁻¹ • S n p.1)) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          (measurable_const.mul ((measurable_pi_apply i).comp (hS_mΩ.comp measurable_fst)))
    have h2 : Measurable (fun p : Ω × (Fin d → ℝ) ↦ p.2 ⬝ᵥ (W n p.1).mulVec p.2) :=
      Finset.measurable_sum Finset.univ fun i _ ↦
        ((measurable_pi_apply i).comp measurable_snd).mul
          (Finset.measurable_sum Finset.univ fun j _ ↦
            ((hW_mΩ i j).comp measurable_fst).mul
              ((measurable_pi_apply j).comp measurable_snd))
    exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (h1.sub (h2.div_const 2)))
  have hM_eq (n : ℕ) (ω : Ω) :
      M n ω = ENNReal.ofReal
        (Real.sqrt (lam0 ^ d / (V n ω).det) *
          Real.exp ((S n ω ⬝ᵥ (V n ω)⁻¹.mulVec (S n ω)) / (2 * R ^ 2))) := by
    dsimp only [M, γ, Z]
    rw [lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
    have hc_pos : 0 < (lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) := by positivity
    have hcomb : ∀ θ : Fin d → ℝ,
        ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
            Real.exp (-(lam0 * (θ ⬝ᵥ θ)) / 2)) *
          ENNReal.ofReal (Real.exp ((θ ⬝ᵥ (R⁻¹ • S n ω)) - (θ ⬝ᵥ (W n ω).mulVec θ) / 2)) =
        ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp ((θ ⬝ᵥ (R⁻¹ • S n ω)) -
            (θ ⬝ᵥ (V n ω).mulVec θ) / 2)) := by
      intro θ
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hc_pos.le,
          mul_assoc, ← Real.exp_add]
      congr 2
      have hV_eq : θ ⬝ᵥ (V n ω).mulVec θ = lam0 * (θ ⬝ᵥ θ) + θ ⬝ᵥ (W n ω).mulVec θ := by
        dsimp only [V, ridgeGram, W]
        rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_smul, smul_eq_mul]
      rw [hV_eq]; ring
    have hcomb' : ((fun θ : Fin d → ℝ ↦
        ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
            Real.exp (-(lam0 * (θ ⬝ᵥ θ)) / 2))) *
        fun θ : Fin d → ℝ ↦
          ENNReal.ofReal (Real.exp ((θ ⬝ᵥ (R⁻¹ • S n ω)) - (θ ⬝ᵥ (W n ω).mulVec θ) / 2))) =
      fun θ : Fin d → ℝ ↦
        ENNReal.ofReal ((lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2)) *
          ENNReal.ofReal (Real.exp ((θ ⬝ᵥ (R⁻¹ • S n ω)) -
            (θ ⬝ᵥ (V n ω).mulVec θ) / 2)) := funext fun θ ↦ by
      rw [Pi.mul_apply]; exact hcomb θ
    rw [hcomb', lintegral_const_mul _ (by fun_prop)]
    rw [lintegral_multivariate_gaussian_laplace (ridgeGram_posDef hlam0 X n ω) (R⁻¹ • S n ω)]
    rw [← ENNReal.ofReal_mul hc_pos.le]
    congr 1
    have hquad_scale : ((R⁻¹ • S n ω) ⬝ᵥ (V n ω)⁻¹.mulVec (R⁻¹ • S n ω)) / 2 =
        (S n ω ⬝ᵥ (V n ω)⁻¹.mulVec (S n ω)) / (2 * R ^ 2) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul]
      field_simp [hR.ne']
    have hdet_pos : 0 < (V n ω).det := (ridgeGram_posDef hlam0 X n ω).det_pos
    have hpref : (lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) *
        Real.sqrt ((2 * Real.pi) ^ d / (V n ω).det) =
        Real.sqrt (lam0 ^ d / (V n ω).det) := by
      have h1 : (lam0 / (2 * Real.pi)) ^ ((d : ℝ) / 2) =
          Real.sqrt ((lam0 / (2 * Real.pi)) ^ d) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1; ring
      rw [h1, ← Real.sqrt_mul (by positivity)]
      congr 1
      rw [div_pow]
      field_simp [show (2 * Real.pi) ^ d ≠ 0 by positivity]
    rw [hquad_scale, ← mul_assoc, hpref]
  have hM_m (n : ℕ) : Measurable[ℱ n] (M n) := by
    let _ : MeasurableSpace Ω := ℱ n
    have : SFinite γ := hγ_sfin
    exact (hZ_joint_m n).lintegral_prod_right'
  have hZ_super (θ : Fin d → ℝ) (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
      ∫⁻ ω in A, Z θ (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z θ n ω ∂μ := by
    let η : Ω → ℝ := fun ω ↦ R⁻¹ * (θ ⬝ᵥ X n ω)
    have hη_m : Measurable[ℱ n] η :=
      measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦
        measurable_const.mul ((measurable_pi_apply i).comp (hX n)))
    obtain ⟨hint, hce⟩ := hsubG n η hη_m
    have hZn_m : Measurable[ℱ n] (Z θ n) := by
      let _ : MeasurableSpace Ω := ℱ n
      exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul (measurable_const.mul ((measurable_pi_apply i).comp (hS_m n)))).sub
         ((Finset.measurable_sum Finset.univ fun i _ ↦
            measurable_const.mul (Finset.measurable_sum Finset.univ fun j _ ↦
              (hW_entry_m n i j).mul measurable_const)).div_const 2)))
    refine lintegral_set_exp_step_le (θ := 1) (d := fun k ω ↦ (R⁻¹ * (θ ⬝ᵥ X k ω)) * ξ k ω)
      (w := fun k ω ↦ (θ ⬝ᵥ X k ω) ^ 2 / 2)
      hZn_m
      (fun ω ↦ by
        dsimp only [Z, S, W]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
            sum_range_succ, sum_range_succ, smul_add, dotProduct_add,
            Matrix.add_mulVec, dotProduct_add, dotProduct_outerProd_mulVec,
            dotProduct_smul, dotProduct_smul, dotProduct_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
        congr 2; ring)
      (by
        exact ((Finset.measurable_sum Finset.univ fun i _ ↦
          measurable_const.mul ((measurable_pi_apply i).comp (hX n))).pow_const 2).div_const 2)
      (by simpa only [one_mul] using hint)
      (by
        filter_upwards [hce] with ω hω
        simpa only [one_mul, η, mul_assoc, ← mul_assoc R R⁻¹,
          mul_inv_cancel₀ hR.ne'] using hω)
      hA
  have hM_super (n : ℕ) (A : Set Ω) (hA : MeasurableSet[ℱ n] A) :
      ∫⁻ ω in A, M (n + 1) ω ∂μ ≤ ∫⁻ ω in A, M n ω ∂μ := by
    have : SFinite γ := hγ_sfin
    rw [show ∫⁻ ω in A, M (n + 1) ω ∂μ = ∫⁻ θ, ∫⁻ ω in A, Z θ (n + 1) ω ∂μ ∂γ from
          lintegral_lintegral_swap (hZ_joint_mΩ (n + 1)).aemeasurable,
        show ∫⁻ ω in A, M n ω ∂μ = ∫⁻ θ, ∫⁻ ω in A, Z θ n ω ∂μ ∂γ from
          lintegral_lintegral_swap (hZ_joint_mΩ n).aemeasurable]
    exact lintegral_mono fun θ ↦ hZ_super θ n A hA
  have hinit : ∫⁻ ω, M 0 ω ∂μ ≤ 1 := by
    have h0 : ∀ ω, M 0 ω = 1 := fun ω ↦ by
      rw [hM_eq 0 ω]
      have hV0 : V 0 ω = lam0 • (1 : Matrix (Fin d) (Fin d) ℝ) := by simp [V, ridgeGram]
      have hdet0 : (V 0 ω).det = lam0 ^ d := by
        rw [hV0, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one]
      simp [S, hdet0, div_self (pow_ne_zero d hlam0.ne')]
    simp [h0]
  have hville := ennreal_supermartingale_ville_real hM_m hM_super hinit (inv_pos.mpr hδ)
  rw [inv_inv] at hville
  have hsub : {ω | ∃ N,
      2 * R ^ 2 * Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
        S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} ⊆
      {ω | ∃ N, ENNReal.ofReal δ⁻¹ ≤ M N ω} := by
    intro ω ⟨N, hN⟩
    refine ⟨N, ?_⟩
    rw [hM_eq N ω]
    refine ENNReal.ofReal_le_ofReal ?_
    have hdet_pos : 0 < (V N ω).det := (ridgeGram_posDef hlam0 X N ω).det_pos
    have hsq_pos : 0 < Real.sqrt ((V N ω).det / lam0 ^ d) :=
      Real.sqrt_pos.mpr (by positivity)
    have hlog : Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
        (S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)) / (2 * R ^ 2) :=
      (le_div_iff₀ (by positivity)).mpr (by linarith)
    have hexp : Real.sqrt ((V N ω).det / lam0 ^ d) / δ ≤
        Real.exp ((S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)) / (2 * R ^ 2)) := by
      have := Real.exp_le_exp.mpr hlog
      rwa [Real.exp_log (by positivity)] at this
    have hinv_sqrt : Real.sqrt (lam0 ^ d / (V N ω).det) =
        (Real.sqrt ((V N ω).det / lam0 ^ d))⁻¹ := by
      rw [← Real.sqrt_inv, inv_div]
    rw [hinv_sqrt]
    calc δ⁻¹ = (Real.sqrt ((V N ω).det / lam0 ^ d))⁻¹ *
            (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) := by
            field_simp [hsq_pos.ne', hδ.ne']
      _ ≤ (Real.sqrt ((V N ω).det / lam0 ^ d))⁻¹ *
            Real.exp ((S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)) / (2 * R ^ 2)) :=
          mul_le_mul_of_nonneg_left hexp (inv_nonneg.mpr hsq_pos.le)
  exact (measureReal_mono hsub).trans hville

/-- **Determinant–trace inequality for positive definite matrices (AM–GM).**
For `d ≥ 1` and positive definite `V : Matrix (Fin d) (Fin d) ℝ`,
`V.det ≤ (V.trace / d) ^ d`. -/
theorem posDef_det_le_trace_div_pow {d : ℕ} (hd : 0 < d)
    {V : Matrix (Fin d) (Fin d) ℝ} (hV : V.PosDef) :
    V.det ≤ (V.trace / (d : ℝ)) ^ d := by
  have hsym : V.IsHermitian := hV.isHermitian
  let ev : Fin d → ℝ := hsym.eigenvalues
  have hev_pos : ∀ i, 0 < ev i := hV.eigenvalues_pos
  have hdet : V.det = ∏ i, ev i := by
    simpa [ev] using hsym.det_eq_prod_eigenvalues
  have htr : V.trace = ∑ i, ev i := by
    simpa [ev] using hsym.trace_eq_sum_eigenvalues
  rw [hdet, htr]
  have ham := Real.geom_mean_le_arith_mean_weighted (s := Finset.univ)
    (w := fun _ : Fin d ↦ (d : ℝ)⁻¹) (z := ev)
    (fun _ _ ↦ by positivity)
    (by simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne'])
    (fun i _ ↦ (hev_pos i).le)
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hev_pos i).le _) ham d
  have hlhs : (∏ i : Fin d, ev i ^ (d : ℝ)⁻¹) ^ d = ∏ i : Fin d, ev i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hev_pos i).le,
        inv_mul_cancel₀ (by exact_mod_cast hd.ne'), Real.rpow_one]
  have hrhs : ∑ i : Fin d, (d : ℝ)⁻¹ * ev i = (∑ i, ev i) / (d : ℝ) := by
    rw [← Finset.mul_sum, div_eq_inv_mul]
  rwa [hlhs, hrhs] at hpow

/-- **Trace–determinant corollary of Abbasi-Yadkori (2011).**
For `d ≥ 1`,
`P(∃ N, S_Nᵀ V_N⁻¹ S_N ≥ 2 R² log((1 + (∑_{k<N} ‖X_k‖₂²) / (d λ₀))^(d/2) / δ)) ≤ δ`. -/
@[folklore]
theorem abbasi_yadkori_vector_trace_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 0 < d)
    {X : ℕ → Ω → Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    (hX : ∀ k, Measurable[ℱ k] (X k))
    (hξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    {R : ℝ} (hR : 0 < R)
    (hsubG : ∀ k (η : Ω → ℝ), Measurable[ℱ k] η →
      Integrable (fun ω ↦ Real.exp (η ω * ξ k ω)) μ ∧
      μ[fun ω ↦ Real.exp (η ω * ξ k ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp ((R * η ω) ^ 2 / 2))
    {lam0 : ℝ} (hlam0 : 0 < lam0) {δ : ℝ} (hδ : 0 < δ) :
    let S := fun n ω ↦ ∑ k ∈ range n, ξ k ω • X k ω
    let V := ridgeGram lam0 X
    let trX := fun n ω ↦ ∑ k ∈ range n, X k ω ⬝ᵥ X k ω
    μ.real {ω | ∃ N,
      2 * R ^ 2 * Real.log (Real.sqrt ((1 + trX N ω / ((d : ℝ) * lam0)) ^ d) / δ) ≤
        S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} ≤ δ := by
  intro S V trX
  have hsub : {ω | ∃ N,
      2 * R ^ 2 * Real.log (Real.sqrt ((1 + trX N ω / ((d : ℝ) * lam0)) ^ d) / δ) ≤
        S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} ⊆
      {ω | ∃ N,
        2 * R ^ 2 * Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
          S N ω ⬝ᵥ (V N ω)⁻¹.mulVec (S N ω)} := by
    intro ω ⟨N, hN⟩
    refine ⟨N, ?_⟩
    have htr_eq : (V N ω).trace = (d : ℝ) * lam0 + trX N ω := by
      dsimp only [V, ridgeGram, trX]
      rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
          smul_eq_mul, mul_comm lam0 (d : ℝ)]
      congr 1
      rw [Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.trace, Matrix.diag, outerProd, dotProduct]
    have hdet_le : (V N ω).det / lam0 ^ d ≤ (1 + trX N ω / ((d : ℝ) * lam0)) ^ d := by
      have h := posDef_det_le_trace_div_pow hd (ridgeGram_posDef hlam0 X N ω)
      rw [htr_eq] at h
      calc (V N ω).det / lam0 ^ d
          ≤ (((d : ℝ) * lam0 + trX N ω) / (d : ℝ)) ^ d / lam0 ^ d :=
            div_le_div_of_nonneg_right h (by positivity)
        _ = (((d : ℝ) * lam0 + trX N ω) / ((d : ℝ) * lam0)) ^ d := by
            rw [← div_pow, div_div]
        _ = (1 + trX N ω / ((d : ℝ) * lam0)) ^ d := by
            congr 1
            have hdne : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
            field_simp [hdne, hlam0.ne']
    have hdet_pos : 0 < (V N ω).det := (ridgeGram_posDef hlam0 X N ω).det_pos
    have hlog_le : Real.log (Real.sqrt ((V N ω).det / lam0 ^ d) / δ) ≤
        Real.log (Real.sqrt ((1 + trX N ω / ((d : ℝ) * lam0)) ^ d) / δ) :=
      Real.log_le_log (by positivity)
        (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hdet_le) hδ.le)
    exact (mul_le_mul_of_nonneg_left hlog_le (by positivity)).trans hN
  exact (measureReal_mono hsub).trans
    (abbasi_yadkori_vector_self_normalized hX hξ hR hsubG hlam0 hδ)

end OptimizationDynamics
