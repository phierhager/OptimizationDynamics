/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.ContDiff.Convolution
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import OptimizationDynamics.Foundations.Topology.FixedPoint.LeraySchauderDegree
import OptimizationDynamics.Meta.Provenance

/-!
# Analytic Brouwer Degree (Heinz 1959) & Unconditional Leray–Schauder Degree

Constructs the **genuine integer-valued finite-dimensional Brouwer degree** on `Fin n → ℝ`
using the analytic integral formula of Heinz (1959) / Nirenberg (1974), instantiates
`BrouwerDegreeFamily E` on every real normed space `E`, and exposes **100% unconditional**
Leray–Schauder degree theorems on every real Banach space `E`:

1. **Jacobi Formula & Piola Cofactor Identity**:
   - `jacMatrix f x`: Jacobian matrix `((∂_j f_i)(x))_{i, j}` on `Fin n → ℝ`.
   - `hasDerivAt_matrix_det`: exact Jacobi formula
     `(d/dt) det (A t) = trace (adjugate (A t) * A' t)`.
   - `piola_cofactor_div_zero`: exact divergence-free cofactor identity
     `∑ j, ∂_j (adjugate (jacMatrix f ·) j i) x = 0` for all `C²` maps
     `f : (Fin n → ℝ) → (Fin n → ℝ)`.

2. **Poincaré Lemma on Cubes & Heinz Integral Formula**:
   - `exists_div_eq_of_integral_zero`: every `ψ ∈ C^∞_c((-r, r)^n, ℝ)` with `∫ ψ = 0` is an exact
     divergence `ψ = ∑_i ∂_i g_i` with `g_i ∈ C^∞_c((-r, r)^n, ℝ)`.
   - `heinzIntegral Ω f ρ y := ∫ x in Ω, (jacMatrix f x).det * ρ (f x - y)`.
   - `heinz_integral_eq_zero_of_div`: vanishing on `∂_i v (f x - y)` via Piola + IBP.
   - `heinz_integral_indep_bump`: independence of the normalized bump `ρ ∈ C^∞_c((-r, r)^n, ℝ)`.
   - `heinz_integral_regular_value_eq_int`: integrality `= ∑_{x ∈ f⁻¹(y) ∩ Ω} sgn(det Df(x)) ∈ ℤ`
     via the Inverse Function Theorem + `integral_image_eq_integral_abs_det_fderiv_smul`.
   - `heinz_integral_isInt`: integrality for ALL non-boundary values `y ∉ f(∂Ω)` via Mathlib's `C¹`
     Sard theorem `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` + continuity in `y`.

3. **Smooth Homotopy Invariance, Continuous Extension & Dimension Reduction**:
   - `heinz_homotopy`: `(d/dt) heinzIntegral Ω (H t) ρ y = 0` via Jacobi + Piola + IBP.
   - `brouwerDegFin f Ω y : ℤ`: continuous extension via mollification.
   - `brouwerDegFin_normalization_mem` / `brouwerDegFin_normalization_not_mem`.
   - `brouwerDegFin_existence`, `brouwerDegFin_additivity`, `brouwerDegFin_homotopy`.
   - `brouwerDegFin_prod_id`: exact dimension reduction `deg(f × id_m, Ω, (y, 0)) = deg(f, Ω₁, y)`.

4. **Canonical `BrouwerDegreeFamily E` & Unconditional Leray–Schauder Degree**:
   - `heinzBrouwerDegreeFamily E : BrouwerDegreeFamily E` (all axioms verified!).
   - `leraySchauderDegUncond`: unconditional Leray–Schauder degree on every real Banach space `E`,
     with normalization, existence, homotopy invariance, additivity, excision, and continuation.

## References
* Existing keys in `docs/references.bib`: `brezis2011`, `evans2010`.
* Pending keys (noted for integration commit, not cited): `heinz1959`, `nirenberg1974`,
  `outereloruiz2009`.
-/

set_option linter.style.longFile 4200

@[expose] public section

open Filter MeasureTheory Set Topology
open OptimizationDynamics.Foundations.Topology.LeraySchauderDegree

namespace OptimizationDynamics.Foundations.Topology.BrouwerDegree

/-! ### Part 1: Jacobian Matrix, Jacobi Formula & Piola Cofactor Identity -/

/-- The `n × n` Jacobian matrix `(∂_j f_i)(x)` of `f : (Fin n → ℝ) → (Fin n → ℝ)`. -/
noncomputable def jacMatrix {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ fderiv ℝ (fun z ↦ f z i) x (Pi.single j 1)

lemma jacMatrix_eq_toMatrix {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    jacMatrix f x = LinearMap.toMatrix' (fderiv ℝ f x).toLinearMap := by
  ext i j
  have hi : HasFDerivAt (fun z ↦ f z i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).hasFDerivAt.comp x hf.hasFDerivAt
  simp [jacMatrix, hi.fderiv, LinearMap.toMatrix'_apply]

lemma jacMatrix_det_eq_fderiv_det {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    (jacMatrix f x).det = LinearMap.det (fderiv ℝ f x).toLinearMap := by
  rw [jacMatrix_eq_toMatrix hf, LinearMap.det_toMatrix']

lemma jacMatrix_id {n : ℕ} (x : Fin n → ℝ) :
    jacMatrix (id : (Fin n → ℝ) → (Fin n → ℝ)) x = 1 := by
  rw [jacMatrix_eq_toMatrix differentiableAt_id]
  ext i j
  simp [LinearMap.toMatrix'_apply, Matrix.one_apply, Pi.single_apply]

lemma jacMatrix_contDiff {n : ℕ} {m : ℕ∞} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ (m + 1) f) (i j : Fin n) :
    ContDiff ℝ m (fun x ↦ jacMatrix f x i j) := by
  have hi : ContDiff ℝ (m + 1) (fun x ↦ f x i) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hf
  exact (hi.fderiv_right le_rfl).clm_apply contDiff_const

lemma jacMatrix_mulVec {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)} {x v : Fin n → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    (jacMatrix f x).mulVec v = fderiv ℝ f x v := by
  rw [jacMatrix_eq_toMatrix hf]
  exact LinearMap.toMatrix'_mulVec _ v

/-- **Jacobi's Formula** for the derivative of a matrix determinant:
`(d/dt) det (A t) = trace (adjugate (A t) * A' t)`. -/
theorem hasDerivAt_matrix_det {n : ℕ} {A A' : ℝ → Matrix (Fin n) (Fin n) ℝ} {t : ℝ}
    (hA : ∀ i j : Fin n, HasDerivAt (fun s ↦ A s i j) (A' t i j) t) :
    HasDerivAt (fun s ↦ (A s).det) (Matrix.trace (Matrix.adjugate (A t) * A' t)) t := by
  have hdet : (fun s ↦ (A s).det) =
      fun s ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A s (σ j) j :=
    funext fun s ↦ by rw [Matrix.det_apply']
  rw [hdet]
  have hd_prod : ∀ σ : Equiv.Perm (Fin n),
      HasDerivAt (fun s ↦ ∏ j : Fin n, A s (σ j) j)
        (∑ j : Fin n, A' t (σ j) j * ∏ k ∈ Finset.univ.erase j, A t (σ k) k) t := fun σ ↦ by
    have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
      (f := fun j s ↦ A s (σ j) j) (f' := fun j ↦ A' t (σ j) j)
      (fun j _ ↦ hA (σ j) j)
    exact h.congr_deriv (Finset.sum_congr rfl fun j _ ↦ mul_comm _ _)
  have hd_sum : HasDerivAt
      (fun s ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, A s (σ j) j)
      (∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
        ∑ j : Fin n, A' t (σ j) j * ∏ k ∈ Finset.univ.erase j, A t (σ k) k) t :=
    HasDerivAt.fun_sum fun σ _ ↦ (hd_prod σ).const_mul _
  refine hd_sum.congr_deriv ?_
  -- Express `adjugate M j i` explicitly via the Leibniz sum over `{σ | σ j = i}`.
  have hadj : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n),
      Matrix.adjugate M j i =
        ∑ σ : Equiv.Perm (Fin n),
          if σ j = i then
            (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, M (σ k) k
          else 0 := fun M i j ↦ by
    rw [Matrix.adjugate_apply, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσj : σ j = i
    · have hprod : ∏ k : Fin n, M.updateRow i (Pi.single j 1) (σ k) k =
          ∏ k ∈ Finset.univ.erase j, M (σ k) k := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
        have h1 : M.updateRow i (Pi.single j 1) (σ j) j = 1 := by
          simp [Matrix.updateRow_apply, hσj]
        rw [h1, one_mul]
        refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hkj : k ≠ j := Finset.ne_of_mem_erase hk
        have hσk : σ k ≠ i := fun h ↦ hkj (σ.injective (h.trans hσj.symm))
        simp [Matrix.updateRow_apply, hσk]
      simp [hσj, hprod]
    · simp only [hσj, ↓reduceIte]
      set k := σ.symm i
      have hkj : k ≠ j := fun h ↦ hσj (by rw [← h, Equiv.apply_symm_apply])
      have hk0 : M.updateRow i (Pi.single j 1) (σ k) k = 0 := by
        simp [k, Matrix.updateRow_apply, Pi.single_eq_of_ne hkj]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero
        (f := fun l ↦ M.updateRow i (Pi.single j 1) (σ l) l) (Finset.mem_univ k) hk0)
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply]
  have hRHS : ∑ j : Fin n, ∑ i : Fin n, Matrix.adjugate (A t) j i * A' t i j =
      ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n,
        (Equiv.Perm.sign σ : ℝ) * (A' t (σ j) j * ∏ k ∈ Finset.univ.erase j, A t (σ k) k) := by
    simp_rw [hadj]
    calc ∑ j : Fin n, ∑ i : Fin n,
            (∑ σ : Equiv.Perm (Fin n),
              if σ j = i then (Equiv.Perm.sign σ : ℝ) *
                ∏ k ∈ Finset.univ.erase j, A t (σ k) k else 0) * A' t i j
        = ∑ j : Fin n, ∑ i : Fin n, ∑ σ : Equiv.Perm (Fin n),
            (if σ j = i then (Equiv.Perm.sign σ : ℝ) *
              ∏ k ∈ Finset.univ.erase j, A t (σ k) k else 0) * A' t i j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ i : Fin n,
            (if σ j = i then (Equiv.Perm.sign σ : ℝ) *
              ∏ k ∈ Finset.univ.erase j, A t (σ k) k else 0) * A' t i j :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
      _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
            (Equiv.Perm.sign σ : ℝ) * (A' t (σ j) j *
              ∏ k ∈ Finset.univ.erase j, A t (σ k) k) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
            simp [Finset.sum_ite_eq]; ring
      _ = _ := Finset.sum_comm
  rw [hRHS]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Finset.mul_sum]

/-- Explicit Leibniz formula for `adjugate M j i` in terms of permutations with `σ j = i`. -/
lemma adjugate_apply_eq_sum_perm {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    Matrix.adjugate M j i =
      ∑ σ : Equiv.Perm (Fin n),
        if σ j = i then (Equiv.Perm.sign σ : ℝ) * ∏ k ∈ Finset.univ.erase j, M (σ k) k else 0 := by
  rw [Matrix.adjugate_apply, Matrix.det_apply']
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  by_cases hσj : σ j = i
  · simp only [hσj, ↓reduceIte]
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
    have hj1 : M.updateRow i (Pi.single j 1) (σ j) j = 1 := by
      simp [hσj, Matrix.updateRow_apply]
    rw [hj1, one_mul]
    refine Finset.prod_congr rfl fun k hk ↦ ?_
    have hne : σ k ≠ i := fun h ↦ Finset.ne_of_mem_erase hk (σ.injective (h.trans hσj.symm))
    simp [Matrix.updateRow_apply, hne]
  · simp only [hσj, ↓reduceIte]
    set k := σ.symm i
    have hkj : k ≠ j := fun h ↦ hσj (by rw [← h, Equiv.apply_symm_apply])
    have hk0 : M.updateRow i (Pi.single j 1) (σ k) k = 0 := by
      simp [k, Matrix.updateRow_apply, Pi.single_eq_of_ne hkj]
    have hp0 : ∏ m : Fin n, M.updateRow i (Pi.single j 1) (σ m) m = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ k) hk0
    simp [hp0]

/-- **Piola Cofactor Divergence-Free Identity** (in all dimensions `n : ℕ`):
for every `C²` map `f : (Fin n → ℝ) → (Fin n → ℝ)` and every `i : Fin n`,
`∑ j, ∂_j (adjugate (jacMatrix f ·) j i) x = 0`. -/
theorem piola_cofactor_div_zero {n : ℕ} {f : (Fin n → ℝ) → (Fin n → ℝ)}
    (hf : ContDiff ℝ 2 f) (i : Fin n) (x : Fin n → ℝ) :
    ∑ j : Fin n,
      fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x (Pi.single j 1) = 0 := by
  have hJ_d : ∀ (m j : Fin n),
      DifferentiableAt ℝ (fun z ↦ jacMatrix f z m j) x := fun m j ↦
    (jacMatrix_contDiff (m := 1) hf m j).differentiable one_ne_zero x
  have hterm : ∀ j : Fin n,
      fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x (Pi.single j 1) =
        ∑ σ : Equiv.Perm (Fin n),
          if σ j = i then (Equiv.Perm.sign σ : ℝ) *
            ∑ l ∈ Finset.univ.erase j,
              fderiv ℝ (fun z ↦ jacMatrix f z (σ l) l) x (Pi.single j 1) *
              ∏ k ∈ (Finset.univ.erase j).erase l, jacMatrix f x (σ k) k
          else 0 := fun j ↦ by
    have heq : (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) =
        fun z ↦ ∑ σ : Equiv.Perm (Fin n),
          if σ j = i then (Equiv.Perm.sign σ : ℝ) *
            ∏ k ∈ Finset.univ.erase j, jacMatrix f z (σ k) k
          else 0 := funext fun z ↦ adjugate_apply_eq_sum_perm (jacMatrix f z) i j
    rw [heq]
    have hdir : HasDerivAt (fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
        if σ j = i then (Equiv.Perm.sign σ : ℝ) *
          ∏ k ∈ Finset.univ.erase j, jacMatrix f (x + t • Pi.single j 1) (σ k) k
        else 0)
        (∑ σ : Equiv.Perm (Fin n),
          if σ j = i then (Equiv.Perm.sign σ : ℝ) *
            ∑ l ∈ Finset.univ.erase j,
              fderiv ℝ (fun z ↦ jacMatrix f z (σ l) l) x (Pi.single j 1) *
              ∏ k ∈ (Finset.univ.erase j).erase l, jacMatrix f x (σ k) k
          else 0) 0 := by
      refine HasDerivAt.fun_sum fun σ _ ↦ ?_
      by_cases hσj : σ j = i
      · simp only [hσj, ↓reduceIte]
        have hp := HasDerivAt.fun_finsetProd (u := Finset.univ.erase j)
          (f := fun k t ↦ jacMatrix f (x + t • Pi.single j 1) (σ k) k)
          (f' := fun k ↦ fderiv ℝ (fun z ↦ jacMatrix f z (σ k) k) x (Pi.single j 1))
          (fun k _ ↦ by
            have hg : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single j 1) (Pi.single j 1) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add x
            have hfx : HasFDerivAt (fun z ↦ jacMatrix f z (σ k) k)
                (fderiv ℝ (fun z ↦ jacMatrix f z (σ k) k) (x + (0 : ℝ) • Pi.single j 1))
                (x + (0 : ℝ) • Pi.single j 1) := by
              simpa using (hJ_d (σ k) k).hasFDerivAt
            have hc := hfx.comp_hasDerivAt 0 hg
            exact hc.congr_deriv (by rw [zero_smul, add_zero]))
        refine (hp.const_mul _).congr_deriv ?_
        congr 1; refine Finset.sum_congr rfl fun l _ ↦ ?_
        simp only [zero_smul, add_zero, smul_eq_mul]; ring
      · simp only [hσj, ↓reduceIte]; exact hasDerivAt_const 0 0
    have hcomp : HasDerivAt (fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
        if σ j = i then (Equiv.Perm.sign σ : ℝ) *
          ∏ k ∈ Finset.univ.erase j, jacMatrix f (x + t • Pi.single j 1) (σ k) k
        else 0)
        (fderiv ℝ (fun z ↦ ∑ σ : Equiv.Perm (Fin n),
          if σ j = i then (Equiv.Perm.sign σ : ℝ) *
            ∏ k ∈ Finset.univ.erase j, jacMatrix f z (σ k) k
          else 0) x (Pi.single j 1)) 0 := by
      have hfd_s : DifferentiableAt ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x := by
        rw [heq]
        refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
        by_cases hσj : σ j = i
        · simp only [hσj, ↓reduceIte]
          exact (Finset.induction_on
            (motive := fun s ↦ DifferentiableAt ℝ (fun z ↦ ∏ k ∈ s, jacMatrix f z (σ k) k) x)
            (Finset.univ.erase j) (by simp [differentiableAt_const])
            fun a s ha ih ↦ by
              have h1 : DifferentiableAt ℝ
                  (fun z ↦ jacMatrix f z (σ a) a * ∏ k ∈ s, jacMatrix f z (σ k) k) x :=
                (hJ_d (σ a) a).mul ih
              simpa only [Finset.prod_insert ha] using h1).const_mul _
        · simp only [hσj, ↓reduceIte]; exact differentiableAt_const 0
      rw [← heq]
      have hg : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single j 1) (Pi.single j 1) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add x
      have hfx0 : HasFDerivAt (fun z ↦ Matrix.adjugate (jacMatrix f z) j i)
          (fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x)
          (x + (0 : ℝ) • Pi.single j 1) :=
        by simpa only [zero_smul, add_zero] using hfd_s.hasFDerivAt
      have hc := hfx0.comp_hasDerivAt 0 hg
      have hfn : ((fun z ↦ Matrix.adjugate (jacMatrix f z) j i) ∘
          fun t : ℝ ↦ x + t • Pi.single j 1) =
          fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin n),
            if σ j = i then (Equiv.Perm.sign σ : ℝ) *
              ∏ k ∈ Finset.univ.erase j, jacMatrix f (x + t • Pi.single j 1) (σ k) k else 0 :=
        funext fun t ↦ congrFun heq (x + t • Pi.single j 1)
      rwa [hfn] at hc
    exact hcomp.unique hdir
  simp_rw [hterm]
  -- Schwarz symmetry: `∂_j (∂_l f_m) x = ∂_l (∂_j f_m) x`.
  have hschwarz : ∀ (m j l : Fin n),
      fderiv ℝ (fun z ↦ jacMatrix f z m l) x (Pi.single j 1) =
        fderiv ℝ (fun z ↦ jacMatrix f z m j) x (Pi.single l 1) := fun m j l ↦ by
    have hm_c : ContDiff ℝ 2 (fun z ↦ f z m) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) m).contDiff.comp hf
    have hsym := (hm_c.contDiffAt (x := x)).isSymmSndFDerivAt (by simp)
    have hclap : ∀ (a b : Fin n),
        fderiv ℝ (fun z ↦ jacMatrix f z m a) x (Pi.single b 1) =
          fderiv ℝ (fderiv ℝ (fun z ↦ f z m)) x (Pi.single b 1) (Pi.single a 1) := fun a b ↦ by
      have hd : HasFDerivAt (fderiv ℝ (fun z ↦ f z m))
          (fderiv ℝ (fderiv ℝ (fun z ↦ f z m)) x) x :=
        ((hm_c.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
      have h := (hd.clm_apply (hasFDerivAt_const (Pi.single a 1) x)).fderiv
      change (fderiv ℝ (fun z ↦ fderiv ℝ (fun w ↦ f w m) z (Pi.single a 1)) x) (Pi.single b 1) = _
      rw [h]; simp
    rw [hclap l j, hclap j l, hsym.eq (Pi.single j 1) (Pi.single l 1)]
  -- Flatten sum over triples `(j, l, σ)` with `j ≠ l` and `σ j = i`; involution cancels every term!
  let S : ℝ := ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, ∑ σ : Equiv.Perm (Fin n),
    if σ j = i then (Equiv.Perm.sign σ : ℝ) *
      fderiv ℝ (fun z ↦ jacMatrix f z (σ l) l) x (Pi.single j 1) *
      ∏ k ∈ (Finset.univ.erase j).erase l, jacMatrix f x (σ k) k
    else 0
  have hS_eq : ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n),
      (if σ j = i then (Equiv.Perm.sign σ : ℝ) *
        ∑ l ∈ Finset.univ.erase j,
          fderiv ℝ (fun z ↦ jacMatrix f z (σ l) l) x (Pi.single j 1) *
          ∏ k ∈ (Finset.univ.erase j).erase l, jacMatrix f x (σ k) k
      else 0) = S := by
    dsimp only [S]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    by_cases hσj : σ j = i
    · simp only [hσj, ↓reduceIte, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    · simp [hσj]
  rw [hS_eq]
  have hS_neg : S = -S := by
    dsimp only [S]
    -- Apply involution `σ ↦ σ * Equiv.swap j l` and swap `(j, l)`.
    have hswap : ∀ (j l : Fin n), l ≠ j →
        ∑ σ : Equiv.Perm (Fin n),
          (if σ j = i then (Equiv.Perm.sign σ : ℝ) *
            fderiv ℝ (fun z ↦ jacMatrix f z (σ l) l) x (Pi.single j 1) *
            ∏ k ∈ (Finset.univ.erase j).erase l, jacMatrix f x (σ k) k
          else 0) =
        -∑ σ : Equiv.Perm (Fin n),
          (if σ l = i then (Equiv.Perm.sign σ : ℝ) *
            fderiv ℝ (fun z ↦ jacMatrix f z (σ j) j) x (Pi.single l 1) *
            ∏ k ∈ (Finset.univ.erase l).erase j, jacMatrix f x (σ k) k
          else 0) := fun j l hlj ↦ by
      rw [← Finset.sum_neg_distrib]
      refine Equiv.sum_comp (Equiv.mulRight (Equiv.swap j l)) _ |>.symm.trans ?_
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      simp only [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_right, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hlj.symm]
      by_cases hσl : σ l = i
      · simp only [hσl, ↓reduceIte, Units.val_neg, Int.cast_neg, mul_neg, mul_one, neg_mul]
        rw [hschwarz (σ j) j l]
        have hset : (Finset.univ.erase j).erase l = (Finset.univ.erase l).erase j := by
          ext k; simp [and_comm]
        rw [hset]
        have hprod : ∏ k ∈ (Finset.univ.erase l).erase j, jacMatrix f x (σ (Equiv.swap j l k)) k =
            ∏ k ∈ (Finset.univ.erase l).erase j, jacMatrix f x (σ k) k :=
          Finset.prod_congr rfl fun k hk ↦ by
            have hkj : k ≠ j := Finset.ne_of_mem_erase hk
            have hkl : k ≠ l := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
            rw [Equiv.swap_apply_of_ne_of_ne hkj hkl]
        rw [hprod]
      · simp [hσl]
    calc ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j, _
        = ∑ j : Fin n, ∑ l ∈ Finset.univ.erase j,
            -(∑ σ : Equiv.Perm (Fin n),
              if σ l = i then (Equiv.Perm.sign σ : ℝ) *
                fderiv ℝ (fun z ↦ jacMatrix f z (σ j) j) x (Pi.single l 1) *
                ∏ k ∈ (Finset.univ.erase l).erase j, jacMatrix f x (σ k) k
              else 0) :=
          Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l hl ↦
            hswap j l (Finset.ne_of_mem_erase hl)
      _ = -(∑ j : Fin n, ∑ l : Fin n, if l ≠ j then
            ∑ σ : Equiv.Perm (Fin n),
              if σ l = i then (Equiv.Perm.sign σ : ℝ) *
                fderiv ℝ (fun z ↦ jacMatrix f z (σ j) j) x (Pi.single l 1) *
                ∏ k ∈ (Finset.univ.erase l).erase j, jacMatrix f x (σ k) k
              else 0 else 0) := by
          simp_rw [Finset.sum_neg_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← Finset.sum_filter]; congr 1; ext l; simp
      _ = -(∑ l : Fin n, ∑ j : Fin n, if j ≠ l then
            ∑ σ : Equiv.Perm (Fin n),
              if σ l = i then (Equiv.Perm.sign σ : ℝ) *
                fderiv ℝ (fun z ↦ jacMatrix f z (σ j) j) x (Pi.single l 1) *
                ∏ k ∈ (Finset.univ.erase l).erase j, jacMatrix f x (σ k) k
              else 0 else 0) := by
          congr 1; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            simp [ne_comm]
      _ = -∑ l : Fin n, ∑ j ∈ Finset.univ.erase l, _ := by
          congr 1; refine Finset.sum_congr rfl fun l _ ↦ by
            rw [← Finset.sum_filter]; congr 1; ext j; simp
  linarith

/-! ### Part 2: IBP, Poincaré Lemma on Cubes & Heinz Integral Formula -/

/-- For any `g ∈ C¹_c(Fin n → ℝ, ℝ)`, the integral of its `j`-th partial derivative vanishes:
`∫ x, fderiv ℝ g x (Pi.single j 1) = 0`. -/
lemma integral_partial_eq_zero {n : ℕ} {g : (Fin n → ℝ) → ℝ}
    (hg_c : ContDiff ℝ 1 g) (hg_cs : HasCompactSupport g) (j : Fin n) :
    ∫ x : Fin n → ℝ, fderiv ℝ g x (Pi.single j 1) = 0 := by
  obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : Fin n → ℝ)
  set B : ℝ := max R 0 + 1
  have hB : 0 < B := by positivity
  have h1d : ∀ x : Fin n → ℝ,
      ∫ t : ℝ, fderiv ℝ g (Function.update x j t) (Pi.single j 1) = 0 := fun x ↦ by
    have hd : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ ↦ g (Function.update x j s))
          (fderiv ℝ g (Function.update x j t) (Pi.single j 1)) t := fun t ↦ by
      have hupd : HasDerivAt (fun s : ℝ ↦ Function.update x j s) (Pi.single j 1) t := by
        rw [hasDerivAt_pi]
        intro k
        by_cases hk : k = j
        · subst hk
          rw [show (fun s : ℝ ↦ Function.update x k s k) = id from
            funext fun s ↦ Function.update_self k s x, Pi.single_eq_same]
          exact hasDerivAt_id t
        · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk, hasDerivAt_const]
      exact (hg_c.differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt t hupd
    have hsupp : ∀ t : ℝ, B < |t| → g (Function.update x j t) = 0 := fun t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 : ‖Function.update x j t‖ ≤ R := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hR hm
        have h2 : |t| ≤ ‖Function.update x j t‖ := by
          simpa [Function.update_self, Real.norm_eq_abs] using
            norm_le_pi_norm (Function.update x j t) j
        linarith [le_max_left R 0]
    have hsupp_d : ∀ t : ℝ, B < |t| →
        fderiv ℝ g (Function.update x j t) (Pi.single j 1) = 0 := fun t ht ↦ by
      have h0 : (fun s : ℝ ↦ g (Function.update x j s)) =ᶠ[𝓝 t] fun _ ↦ (0 : ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds ht] with s hs
        exact hsupp s hs
      have hd0 := (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq h0
      exact (hd t).unique hd0
    have heq : ∫ t : ℝ, fderiv ℝ g (Function.update x j t) (Pi.single j 1) =
        ∫ t in (-B - 1)..(B + 1), fderiv ℝ g (Function.update x j t) (Pi.single j 1) := by
      rw [intervalIntegral.integral_of_le (by linarith),
        setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht ↦ hsupp_d t (by
          simp only [mem_Ioc, not_and_or, not_lt, not_le] at ht
          rcases ht with h | h
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith)]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t)
      (((hg_c.continuous_fderiv one_ne_zero).comp
        (continuous_const.update j continuous_id)).clm_apply continuous_const
        |>.intervalIntegrable _ _)]
    rw [hsupp (B + 1) (by rw [abs_of_pos (by linarith)]; linarith),
      hsupp (-B - 1) (by rw [abs_of_neg (by linarith)]; linarith), sub_self]
  -- Apply Fubini via `MeasurableEquiv.piFinSuccAbove`.
  by_cases hn : n = 0
  · exact (Fin.elim0 (hn ▸ j))
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  let e' : (Fin (m + 1) → ℝ) ≃ᵐ ℝ × (Fin m → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
  have hmp : MeasurePreserving e' volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) j
  have hgd_int : Integrable (fun x : Fin (m + 1) → ℝ ↦ fderiv ℝ g x (Pi.single j 1)) volume :=
    ((hg_c.continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact hg_cs.isCompact fun x hx ↦ by
        by_contra hnot
        have hev : g =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (hg_cs.isClosed.isOpen_compl.mem_nhds hnot)
            fun y hy ↦ image_eq_zero_of_notMem_tsupport hy
        exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp))
  have hmp' := (MeasureTheory.volume_preserving_piFinSuccAbove
    (fun _ : Fin (m + 1) ↦ ℝ) j).symm
  have hgd_prod : Integrable (fun p : ℝ × (Fin m → ℝ) ↦ fderiv ℝ g (e'.symm p) (Pi.single j 1))
      (volume.prod volume) :=
    hmp'.integrable_comp_of_integrable hgd_int
  have h1 : ∫ x : Fin (m + 1) → ℝ, fderiv ℝ g x (Pi.single j 1) =
      ∫ p : ℝ × (Fin m → ℝ), fderiv ℝ g (e'.symm p) (Pi.single j 1) ∂(volume.prod volume) := by
    exact (hmp'.integral_comp' (g := fun x ↦ fderiv ℝ g x (Pi.single j 1))).symm
  rw [h1, integral_prod_symm _ hgd_prod]
  refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
  have heq : (fun t : ℝ ↦ fderiv ℝ g (e'.symm (t, y)) (Pi.single j 1)) =
      fun t : ℝ ↦ fderiv ℝ g (Function.update (e'.symm (0, y)) j t) (Pi.single j 1) :=
    funext fun t ↦ congrArg (fun z ↦ fderiv ℝ g z (Pi.single j 1)) (by
      ext k
      by_cases hk : k = j
      · subst hk; simp [e', MeasurableEquiv.piFinSuccAbove_symm_apply]
      · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hk
        simp [e', MeasurableEquiv.piFinSuccAbove_symm_apply])
  have heq' : (fun x : ℝ ↦ fderiv ℝ g (e'.symm (x, y)) (Pi.single j 1)) =
      fun x : ℝ ↦ fderiv ℝ g (Function.update (e'.symm (0, y)) j x) (Pi.single j 1) := heq
  exact (integral_congr_ae (Eventually.of_forall fun x ↦ congrFun heq' x)).trans (h1d _)

/-- Helper: `C^∞_c((-r, r)^n, ℝ)` cube support predicate (`∀ x, r ≤ ‖x‖ → f x = 0`). -/
def SupportedInCube {n : ℕ} (r : ℝ) (f : (Fin n → ℝ) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ tsupport f ⊆ Metric.ball (0 : Fin n → ℝ) r

/-- Smoothness under the integral sign over a compactly supported integrand on `ℝ`
(elementary induction on `k : ℕ`). -/
private lemma contDiff_integral_of_hasCompactSupport_aux {n : ℕ} :
    ∀ k : ℕ, ∀ {f : (Fin n → ℝ) × ℝ → ℝ} {K : Set ℝ}, IsCompact K →
      ContDiff ℝ (k : WithTop ℕ∞) f → (∀ x t, t ∉ K → f (x, t) = 0) →
      ContDiff ℝ (k : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ ∫ t : ℝ, f (x, t))
  | 0, f, K, hK, hf, hvan => by
    rw [Nat.cast_zero, contDiff_zero]
    rw [continuous_iff_continuousAt]
    intro x₀
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1 |>.prod hK).exists_bound_of_continuousOn
      hf.continuous.continuousOn
    refine continuousAt_of_dominated (bound := K.indicator fun _ ↦ max M 0)
      (Eventually.of_forall fun x ↦
        (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        refine Eventually.of_forall fun t ↦ ?_
        by_cases ht : t ∈ K
        · rw [Set.indicator_of_mem ht]
          exact (hM (x, t) ⟨hx, ht⟩).trans (le_max_left _ _)
        · rw [Set.indicator_of_notMem ht, hvan x t ht, norm_zero])
      (integrable_indicator_iff hK.measurableSet |>.mpr
        (integrableOn_const hK.measure_lt_top.ne))
      (Eventually.of_forall fun t ↦
        (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt)
  | k + 1, f, K, hK, hf, hvan => by
    have hk_eq : ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 := by
      norm_cast
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    have hfd_int : ∀ x₀ : Fin n → ℝ,
        HasFDerivAt (fun x : Fin n → ℝ ↦ ∫ t : ℝ, f (x, t))
          (∫ t : ℝ, (fderiv ℝ f (x₀, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) x₀ :=
      fun x₀ ↦ by
        obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1 |>.prod hK).exists_bound_of_continuousOn
          (hf.continuous_fderiv (by norm_num)).continuousOn
        have hF_fd : ∀ x ∈ Metric.ball x₀ 1, ∀ t : ℝ,
            HasFDerivAt (fun z : Fin n → ℝ ↦ f (z, t))
              ((fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) x :=
          fun x _ t ↦
            (hf.differentiable (by simp) (x, t)).hasFDerivAt.comp x
              ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))
        have hF_int : Integrable (fun t : ℝ ↦ f (x₀, t)) volume :=
          (hf.continuous.comp (continuous_const.prodMk continuous_id)
            ).integrable_of_hasCompactSupport
              (HasCompactSupport.of_support_subset_isCompact hK fun t ht ↦ by
                by_contra hnt; exact ht (hvan x₀ t hnt))
        have hF'_meas : AEStronglyMeasurable
            (fun t : ℝ ↦ (fderiv ℝ f (x₀, t)).comp
              (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) volume :=
          (((ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ) ℝ).flip
            (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)).continuous.comp
            ((hf.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id))
            ).aestronglyMeasurable
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F := fun x t ↦ f (x, t))
          (F' := fun x t ↦ (fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ))
          (Metric.ball_mem_nhds x₀ zero_lt_one)
          (Eventually.of_forall fun x ↦
            (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          hF_int hF'_meas
          (Eventually.of_forall fun t x hx ↦ by
            by_cases ht : t ∈ K
            · rw [Set.indicator_of_mem ht]
              calc ‖(fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)‖
                  ≤ ‖fderiv ℝ f (x, t)‖ * ‖ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ‖ :=
                    ContinuousLinearMap.opNorm_comp_le _ _
                _ ≤ max M 0 * 1 := mul_le_mul
                    ((hM (x, t) ⟨Metric.ball_subset_closedBall hx, ht⟩).trans (le_max_left _ _))
                    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                      rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, one_mul,
                        max_eq_left (norm_nonneg v)])
                    (norm_nonneg _) (le_max_right _ _)
                _ = max M 0 := mul_one _
            · rw [Set.indicator_of_notMem ht]
              have hev : (fun z : Fin n → ℝ ↦ f (z, t)) = fun _ ↦ (0 : ℝ) :=
                funext fun z ↦ hvan z t ht
              have h0 := (hF_fd x hx t).unique
                ((hasFDerivAt_const 0 x).congr_of_eventuallyEq
                  (Eventually.of_forall fun z ↦ hvan z t ht))
              rw [h0, norm_zero])
          (integrable_indicator_iff hK.measurableSet |>.mpr
            (integrableOn_const (C := max M 0) hK.measure_lt_top.ne))
          (Eventually.of_forall fun t x hx ↦ hF_fd x hx t)
    refine ⟨fun x ↦ (hfd_int x).differentiableAt, by simp, ?_⟩
    have hfeq : (fun x : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin n → ℝ ↦ ∫ t : ℝ, f (z, t)) x) =
          fun x ↦ ∑ i : Fin n,
            (∫ t : ℝ, fderiv ℝ f (x, t) (Pi.single i 1, 0)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
      funext x
      rw [(hfd_int x).fderiv]
      ext v
      have hL : (∫ t : ℝ, (fderiv ℝ f (x, t)).comp
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) v =
          ∫ t : ℝ, fderiv ℝ f (x, t) (v, 0) := by
        have hi : Integrable (fun t : ℝ ↦ (fderiv ℝ f (x, t)).comp
            (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) volume := by
          obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn
            ((hf.continuous_fderiv (by norm_num)).comp
              (continuous_const.prodMk continuous_id)).continuousOn
          refine (integrable_indicator_iff hK.measurableSet |>.mpr
            (integrableOn_const (C := max M 0) hK.measure_lt_top.ne)).mono'
            (((ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ) ℝ).flip
              (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)).continuous.comp
              ((hf.continuous_fderiv (by norm_num)).comp
                (continuous_const.prodMk continuous_id))).aestronglyMeasurable
            (Eventually.of_forall fun t ↦ by
              by_cases ht : t ∈ K
              · rw [Set.indicator_of_mem ht]
                calc ‖(fderiv ℝ f (x, t)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)‖
                    ≤ ‖fderiv ℝ f (x, t)‖ * 1 :=
                      (ContinuousLinearMap.opNorm_comp_le _ _).trans
                        (mul_le_mul_of_nonneg_left
                          (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
                            rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero,
                              one_mul, max_eq_left (norm_nonneg u)]) (norm_nonneg _))
                  _ ≤ max M 0 := by rw [mul_one]; exact (hM t ht).trans (le_max_left _ _)
              · rw [Set.indicator_of_notMem ht]
                have hev : (fun z : Fin n → ℝ ↦ f (z, t)) = fun _ ↦ (0 : ℝ) :=
                  funext fun z ↦ hvan z t ht
                have hfd0 : (fderiv ℝ f (x, t)).comp
                    (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) = 0 :=
                  ((hf.differentiable (by simp) (x, t)).hasFDerivAt.comp x
                    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))).unique
                    (by change HasFDerivAt (fun z ↦ f (z, t)) 0 x
                        rw [hev]; exact hasFDerivAt_const 0 x)
                rw [hfd0, norm_zero])
        simpa using ContinuousLinearMap.integral_apply hi v
      rw [hL, sum_apply]
      have hexp : ∀ t : ℝ, fderiv ℝ f (x, t) (v, 0) =
          ∑ i : Fin n, v i * fderiv ℝ f (x, t) (Pi.single i 1, 0) := fun t ↦ by
        have h1 : ((v, (0 : ℝ)) : (Fin n → ℝ) × ℝ) =
            ∑ i : Fin n, v i • ((Pi.single i 1, (0 : ℝ)) : (Fin n → ℝ) × ℝ) := by
          apply Prod.ext
          · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · simp [Prod.snd_sum]
        conv_lhs => rw [h1]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      simp_rw [hexp]
      have hi_i : ∀ i : Fin n,
          Integrable (fun t : ℝ ↦ fderiv ℝ f (x, t) (Pi.single i 1, 0)) volume := fun i ↦
        (((hf.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)
          ).clm_apply continuous_const).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact hK fun t ht ↦ by
            by_contra hnt; apply ht
            have hev : (fun z : Fin n → ℝ ↦ f (z, t)) = fun _ ↦ (0 : ℝ) :=
              funext fun z ↦ hvan z t hnt
            have hfd0 : (fderiv ℝ f (x, t)).comp
                  (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) = 0 :=
                ((hf.differentiable (by simp) (x, t)).hasFDerivAt.comp x
                  ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))).unique
                  (by change HasFDerivAt (fun z ↦ f (z, t)) 0 x
                      rw [hev]; exact hasFDerivAt_const 0 x)
            exact by simpa using congrArg (fun L ↦ L (Pi.single i 1)) hfd0)
      rw [integral_finsetSum _ fun i _ ↦ (hi_i i).const_mul (v i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    change ContDiff ℝ (k : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ fderiv ℝ (fun z ↦ ∫ t : ℝ, f (z, t)) x)
    rw [hfeq]
    refine ContDiff.sum fun i _ ↦ (contDiff_integral_of_hasCompactSupport_aux k hK
      (f := fun p ↦ fderiv ℝ f p (Pi.single i 1, 0))
      ((hf.fderiv_right le_rfl).clm_apply contDiff_const)
      (fun x t ht ↦ by
        have hev : (fun z : Fin n → ℝ ↦ f (z, t)) = fun _ ↦ (0 : ℝ) :=
          funext fun z ↦ hvan z t ht
        have hfd0 : (fderiv ℝ f (x, t)).comp
            (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) = 0 :=
          ((hf.differentiable (by simp) (x, t)).hasFDerivAt.comp x
            ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) t x))).unique
            (by change HasFDerivAt (fun z ↦ f (z, t)) 0 x; rw [hev]; exact hasFDerivAt_const 0 x)
        simpa using congrArg (fun L ↦ L (Pi.single i 1)) hfd0)).smul contDiff_const

private lemma contDiff_integral_of_hasCompactSupport {n : ℕ}
  {f : (Fin n → ℝ) → ℝ → ℝ} {K : Set ℝ}
  (hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2))
  (hK : IsCompact K) (hvan : ∀ x t, t ∉ K → f x t = 0) :
  ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ ↦ ∫ t : ℝ, f x t) :=
contDiff_infty.mpr fun k ↦
  contDiff_integral_of_hasCompactSupport_aux k hK (hf.of_le (by simp)) hvan

/-- Smoothness under `∫ u in Ioc 0 1, f (x, u)` for smooth `f : (Fin n → ℝ) × ℝ → ℝ`. -/
private lemma contDiff_setIntegral_Ioc_aux {n : ℕ} :
    ∀ k : ℕ, ∀ {f : (Fin n → ℝ) × ℝ → ℝ},
      ContDiff ℝ (k : WithTop ℕ∞) f →
      ContDiff ℝ (k : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ ∫ u in Ioc (0 : ℝ) 1, f (x, u))
  | 0, f, hf => by
    rw [Nat.cast_zero, contDiff_zero, continuous_iff_continuousAt]
    intro x₀
    obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1 |>.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))
      ).exists_bound_of_continuousOn hf.continuous.continuousOn
    refine continuousAt_of_dominated (bound := fun _ ↦ max M 0)
      (Eventually.of_forall fun x ↦
        (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (by
        filter_upwards [Metric.closedBall_mem_nhds x₀ zero_lt_one] with x hx
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
        exact (hM (x, u) ⟨hx, Ioc_subset_Icc_self hu⟩).trans (le_max_left _ _))
      (integrableOn_const (C := max M 0) measure_Ioc_lt_top.ne)
      (Eventually.of_forall fun u ↦
        (hf.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt)
  | k + 1, f, hf => by
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by norm_cast,
      contDiff_succ_iff_fderiv]
    let μ := volume.restrict (Ioc (0 : ℝ) 1)
    have hfd_int : ∀ x₀ : Fin n → ℝ,
        HasFDerivAt (fun x : Fin n → ℝ ↦ ∫ u, f (x, u) ∂μ)
          (∫ u, (fderiv ℝ f (x₀, u)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) ∂μ) x₀ :=
      fun x₀ ↦ by
        obtain ⟨M, hM⟩ := (isCompact_closedBall x₀ 1 |>.prod
          (isCompact_Icc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn
          (hf.continuous_fderiv (by norm_num)).continuousOn
        have hF_fd : ∀ x ∈ Metric.ball x₀ 1, ∀ u : ℝ,
            HasFDerivAt (fun z : Fin n → ℝ ↦ f (z, u))
              ((fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) x :=
          fun x _ u ↦
            (hf.differentiable (by simp) (x, u)).hasFDerivAt.comp x
              ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (𝕜 := ℝ) u x))
        have hF_int : Integrable (fun u : ℝ ↦ f (x₀, u)) μ :=
          (hf.continuous.comp (continuous_const.prodMk continuous_id)
            ).continuousOn.integrableOn_compact isCompact_Icc |>.mono_set Ioc_subset_Icc_self
        have hF'_meas : AEStronglyMeasurable
            (fun u : ℝ ↦ (fderiv ℝ f (x₀, u)).comp
              (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) μ :=
          (((ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ) ℝ).flip
            (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)).continuous.comp
            ((hf.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id))
            ).aestronglyMeasurable
        refine hasFDerivAt_integral_of_dominated_of_fderiv_le
          (F := fun x u ↦ f (x, u))
          (F' := fun x u ↦ (fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ))
          (Metric.ball_mem_nhds x₀ zero_lt_one)
          (Eventually.of_forall fun x ↦
            (hf.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          hF_int hF'_meas
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu x hx ↦ by
            calc ‖(fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)‖
                ≤ ‖fderiv ℝ f (x, u)‖ * ‖ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ‖ :=
                  ContinuousLinearMap.opNorm_comp_le _ _
              _ ≤ max M 0 * 1 := mul_le_mul
                  ((hM (x, u) ⟨Metric.ball_subset_closedBall hx, Ioc_subset_Icc_self hu⟩
                    ).trans (le_max_left _ _))
                  (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by
                    rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, one_mul,
                      max_eq_left (norm_nonneg v)])
                  (norm_nonneg _) (le_max_right _ _)
              _ = max M 0 := mul_one _)
          (integrableOn_const (C := max M 0) measure_Ioc_lt_top.ne)
          ((ae_restrict_mem measurableSet_Ioc).mono fun u _ x hx ↦ hF_fd x hx u)
    refine ⟨fun x ↦ (hfd_int x).differentiableAt, by simp, ?_⟩
    have hfeq : (fun x : Fin n → ℝ ↦ fderiv ℝ (fun z : Fin n → ℝ ↦ ∫ u, f (z, u) ∂μ) x) =
        fun x ↦ ∑ i : Fin n,
          (∫ u, fderiv ℝ f (x, u) (Pi.single i 1, 0) ∂μ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i := by
      funext x
      rw [(hfd_int x).fderiv]
      ext v
      have hi : Integrable (fun u : ℝ ↦ (fderiv ℝ f (x, u)).comp
          (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)) μ := by
        obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
          ((hf.continuous_fderiv (by norm_num)).comp
            (continuous_const.prodMk continuous_id)).continuousOn
        refine (integrableOn_const (C := max M 0) measure_Ioc_lt_top.ne).mono'
          (((ContinuousLinearMap.compL ℝ (Fin n → ℝ) ((Fin n → ℝ) × ℝ) ℝ).flip
            (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)).continuous.comp
            ((hf.continuous_fderiv (by norm_num)).comp
              (continuous_const.prodMk continuous_id))).aestronglyMeasurable
          ((ae_restrict_mem measurableSet_Ioc).mono fun u hu ↦ by
            calc ‖(fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ)‖
                ≤ ‖fderiv ℝ f (x, u)‖ * 1 :=
                  (ContinuousLinearMap.opNorm_comp_le _ _).trans
                    (mul_le_mul_of_nonneg_left
                      (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun w ↦ by
                        rw [ContinuousLinearMap.inl_apply, Prod.norm_def, norm_zero, one_mul,
                          max_eq_left (norm_nonneg w)]) (norm_nonneg _))
              _ ≤ max M 0 := by
                  rw [mul_one]; exact (hM u (Ioc_subset_Icc_self hu)).trans (le_max_left _ _))
      have hL : (∫ u, (fderiv ℝ f (x, u)).comp (ContinuousLinearMap.inl ℝ (Fin n → ℝ) ℝ) ∂μ) v =
          ∫ u, fderiv ℝ f (x, u) (v, 0) ∂μ := by
        simpa using ContinuousLinearMap.integral_apply hi v
      rw [hL, sum_apply]
      have hexp : ∀ u : ℝ, fderiv ℝ f (x, u) (v, 0) =
          ∑ i : Fin n, v i * fderiv ℝ f (x, u) (Pi.single i 1, 0) := fun u ↦ by
        have h1 : ((v, (0 : ℝ)) : (Fin n → ℝ) × ℝ) =
            ∑ i : Fin n, v i • ((Pi.single i 1, (0 : ℝ)) : (Fin n → ℝ) × ℝ) := by
          apply Prod.ext
          · ext j; simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
          · simp [Prod.snd_sum]
        conv_lhs => rw [h1]
        rw [map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      simp_rw [hexp]
      have hi_i : ∀ i : Fin n, Integrable (fun u : ℝ ↦ fderiv ℝ f (x, u) (Pi.single i 1, 0)) μ :=
        fun i ↦
          (((hf.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)
            ).clm_apply continuous_const).continuousOn.integrableOn_compact isCompact_Icc
            |>.mono_set Ioc_subset_Icc_self
      rw [integral_finsetSum _ fun i _ ↦ (hi_i i).const_mul (v i)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [integral_const_mul, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    change ContDiff ℝ (k : WithTop ℕ∞) (fun x : Fin n → ℝ ↦ fderiv ℝ (fun z ↦ ∫ u, f (z, u) ∂μ) x)
    rw [hfeq]
    refine ContDiff.sum fun i _ ↦ (contDiff_setIntegral_Ioc_aux k
      (f := fun p ↦ fderiv ℝ f p (Pi.single i 1, 0))
      ((hf.fderiv_right le_rfl).clm_apply contDiff_const)).smul contDiff_const

private lemma contDiff_setIntegral_Ioc {n : ℕ} {f : (Fin n → ℝ) → ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin n → ℝ) × ℝ ↦ f p.1 p.2)) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Fin n → ℝ ↦ ∫ u in Ioc (0 : ℝ) 1, f x u) :=
  contDiff_infty.mpr fun k ↦ contDiff_setIntegral_Ioc_aux k (hf.of_le (by simp))

/-- **Poincaré Lemma on Open Cubes** `(-r, r)^n` (exact elementary induction on `n`):
every `ψ ∈ C^∞_c((-r, r)^n, ℝ)` with `∫ ψ = 0` is an exact divergence `ψ = ∑_i ∂_i (g i)` with
each `g i ∈ C^∞_c((-r, r)^n, ℝ)`. -/
theorem exists_div_eq_of_integral_zero :
    ∀ {n : ℕ} {r : ℝ}, 0 < r → ∀ {ψ : (Fin n → ℝ) → ℝ},
      SupportedInCube r ψ → ∫ x, ψ x = 0 →
      ∃ g : Fin n → (Fin n → ℝ) → ℝ,
        (∀ i : Fin n, SupportedInCube r (g i)) ∧
        ∀ x : Fin n → ℝ, ψ x = ∑ i : Fin n, fderiv ℝ (g i) x (Pi.single i 1)
  | 0, r, _, ψ, _, hint => by
    refine ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun x ↦ ?_⟩
    have h0 : ψ x = 0 := by
      have : ∫ y : Fin 0 → ℝ, ψ y = ψ x := by
        rw [show ψ = fun _ ↦ ψ x from funext fun y ↦ congrArg ψ (Subsingleton.elim y x),
          integral_const, Measure.real]
        simp [MeasureTheory.volume_pi]
      linarith
    simp [h0]
  | n + 1, r, hr, ψ, hψ, hint => by
    let η : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
    let ηn : ℝ → ℝ := η.normed volume
    have hη_c : ContDiff ℝ (⊤ : ℕ∞) ηn := η.contDiff_normed
    have hη_int : ∫ t : ℝ, ηn t = 1 := η.integral_normed
    have hη_supp : tsupport ηn ⊆ Metric.ball (0 : ℝ) r := by
      have h1 : Function.support ηn ⊆ Metric.closedBall (0 : ℝ) (r / 2) := fun t ht ↦ by
        by_contra hnot
        have hdist : r / 2 ≤ dist t 0 := by
          rw [dist_zero_right]
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
          exact hnot.le
        exact ht (by rw [show ηn = η.normed volume from rfl, ContDiffBump.normed_def,
          η.zero_of_le_dist hdist, zero_div])
      exact (closure_minimal h1 Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith))
    -- `ψ₀(y) = ∫ t, ψ (Fin.cons t y)` is smooth, supported in `ball 0 r`, integral 0.
    let ψ₀ : (Fin n → ℝ) → ℝ := fun y ↦ ∫ t : ℝ, ψ (Fin.cons (α := fun _ ↦ ℝ) t y)
    have hψ_bdd : ∀ x : Fin (n + 1) → ℝ, r ≤ ‖x‖ → ψ x = 0 := fun x hx ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := hψ.2.2 hm; simp only [Metric.mem_ball, dist_zero_right] at this; linarith
    obtain ⟨δ, hδ, hψ_sub⟩ : ∃ δ : ℝ, 0 < δ ∧ tsupport ψ ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ)
        (r - δ) := by
      by_cases hne : (tsupport ψ).Nonempty
      · obtain ⟨x₀, hx₀, hmax⟩ := hψ.2.1.exists_isMaxOn hne continuous_norm.continuousOn
        have hlt : ‖x₀‖ < r := by
          simpa [Metric.mem_ball, dist_zero_right] using hψ.2.2 hx₀
        refine ⟨r - ‖x₀‖, by linarith, fun x hx ↦ ?_⟩
        have hx_le : ‖x‖ ≤ ‖x₀‖ := hmax hx
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      · exact ⟨r / 2, half_pos hr,
          by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _⟩
    have hψ₀_supp : tsupport ψ₀ ⊆ Metric.ball (0 : Fin n → ℝ) r := by
      have hsub : Function.support ψ₀ ⊆ Metric.closedBall (0 : Fin n → ℝ) (r - δ) := fun y hy ↦ by
        by_contra hnot
        apply hy
        refine integral_eq_zero_of_ae (Eventually.of_forall fun t ↦ ?_)
        refine image_eq_zero_of_notMem_tsupport fun hm ↦ hnot ?_
        have h1 : ‖Fin.cons (α := fun _ ↦ ℝ) t y‖ ≤ r - δ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hψ_sub hm
        rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by
          have := norm_nonneg (Fin.cons (α := fun _ ↦ ℝ) t y); linarith)]
        intro k
        exact (norm_le_pi_norm (Fin.cons (α := fun _ ↦ ℝ) t y) k.succ).trans h1
      exact (closure_minimal hsub Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith))
    have hψ₀_c : ContDiff ℝ (⊤ : ℕ∞) ψ₀ := by
      have hjoint : ContDiff ℝ (⊤ : ℕ∞)
          (fun p : (Fin n → ℝ) × ℝ ↦ ψ (Fin.cons (α := fun _ ↦ ℝ) p.2 p.1)) :=
        hψ.1.comp (contDiff_pi.mpr fun k ↦ Fin.cases contDiff_snd
          (fun m ↦ (contDiff_apply ℝ ℝ m).comp contDiff_fst) k)
      exact contDiff_integral_of_hasCompactSupport
        (f := fun y t ↦ ψ (Fin.cons (α := fun _ ↦ ℝ) t y)) hjoint (isCompact_closedBall (0 : ℝ) r)
        (fun y t ht ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ ht (by
          have h1 : ‖Fin.cons (α := fun _ ↦ ℝ) t y‖ ≤ r - δ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hψ_sub hm
          rw [Metric.mem_closedBall, dist_zero_right]
          exact ((norm_le_pi_norm (Fin.cons (α := fun _ ↦ ℝ) t y) 0).trans h1).trans (by linarith)))
    have hψ₀_cs : HasCompactSupport ψ₀ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin n → ℝ) r)
        fun y hy ↦ Metric.ball_subset_closedBall (hψ₀_supp (subset_tsupport _ hy))
    have hψ₀_int : ∫ y : Fin n → ℝ, ψ₀ y = 0 := by
      let e0 := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp : MeasurePreserving e0
          volume (volume.prod volume) :=
        volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hi : Integrable ψ volume := hψ.1.continuous.integrable_of_hasCompactSupport hψ.2.1
      have hi_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ ψ (e0.symm p)) (volume.prod volume) :=
        hmp.symm.integrable_comp_of_integrable hi
      have h1 := (hmp.symm.integral_comp' (g := ψ)).symm
      rw [h1, integral_prod_symm _ hi_prod] at hint
      have hcons : ∀ t y, e0.symm (t, y) = Fin.cons (α := fun _ ↦ ℝ) t y := fun t y ↦ by
        ext k; refine Fin.cases ?_ (fun m ↦ ?_) k <;>
          simp [e0, MeasurableEquiv.piFinSuccAbove_symm_apply]
      simpa [ψ₀, hcons] using hint
    -- Apply IH to `ψ₀`.
    obtain ⟨h, hh_supp, hh_eq⟩ := exists_div_eq_of_integral_zero hr
      ⟨hψ₀_c, hψ₀_cs, hψ₀_supp⟩ hψ₀_int
    -- Define `g₀(t, y) := ∫ s in (-r)..t, (ψ (Fin.cons (α := fun _ ↦ ℝ) s y) - ηn s * ψ₀ y)` and
    -- `g_{i+1}(t, y) := ηn t * h i y`.
    let g₀ : (Fin (n + 1) → ℝ) → ℝ :=
      fun x ↦ ∫ s in (-r)..(x 0),
        (ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) - ηn s * ψ₀ (Fin.tail x))
    let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ :=
      Fin.cases g₀ fun i x ↦ ηn (x 0) * h i (Fin.tail x)
    have hψ_t0 : ∀ (y : Fin n → ℝ) (t : ℝ), r - δ < |t| →
        ψ (Fin.cons (α := fun _ ↦ ℝ) t y) = 0 := fun y t ht ↦
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have h1 : ‖Fin.cons (α := fun _ ↦ ℝ) t y‖ ≤ r - δ := by
          simpa [Metric.mem_closedBall, dist_zero_right] using hψ_sub hm
        have h2 : |t| ≤ ‖Fin.cons (α := fun _ ↦ ℝ) t y‖ := by
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (Fin.cons (α := fun _ ↦ ℝ) t y) 0
        linarith
    have hη_t0 : ∀ t : ℝ, r / 2 < |t| → ηn t = 0 := fun t ht ↦ by
      rw [show ηn = η.normed volume from rfl, ContDiffBump.normed_def,
        η.zero_of_le_dist (by rw [dist_zero_right]; exact ht.le), zero_div]
    set ρ₀ : ℝ := max (r - δ) (r / 2)
    have hρ₀_lt : ρ₀ < r := max_lt (by linarith) (by linarith)
    have hg₀_supp : tsupport g₀ ⊆ Metric.ball (0 : Fin (n + 1) → ℝ) r := by
      have hsub : Function.support g₀ ⊆ Metric.closedBall (0 : Fin (n + 1) → ℝ) ρ₀ := fun x hx ↦ by
        by_contra hnot
        apply hx
        dsimp only [g₀]
        by_cases htail : r - δ < ‖Fin.tail x‖
        · refine (intervalIntegral.integral_congr fun s _ ↦ ?_).trans intervalIntegral.integral_zero
          have h1 : ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) = 0 :=
            image_eq_zero_of_notMem_tsupport fun hm ↦ by
              have hb : ‖Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)‖ ≤ r - δ := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hψ_sub hm
              have ⟨k, hk⟩ : ∃ k : Fin n, r - δ < |Fin.tail x k| := by
                by_contra hall; push Not at hall
                have : ‖Fin.tail x‖ ≤ r - δ := (pi_norm_le_iff_of_nonneg (by
                  have := norm_nonneg (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x))
                  linarith)).mpr fun k ↦ by
                  simpa [Real.norm_eq_abs] using hall k
                linarith
              have := (norm_le_pi_norm (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) k.succ).trans hb
              simp only [Fin.cons_succ, Real.norm_eq_abs] at this; linarith
          have h2 : ψ₀ (Fin.tail x) = 0 := by
            refine integral_eq_zero_of_ae (Eventually.of_forall fun s' ↦ ?_)
            exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
              have hb : ‖Fin.cons s' (Fin.tail x)‖ ≤ r - δ := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hψ_sub hm
              have : ‖Fin.tail x‖ ≤ r - δ := (pi_norm_le_iff_of_nonneg (by
                have := norm_nonneg (Fin.cons s' (Fin.tail x)); linarith)).mpr fun k ↦
                (norm_le_pi_norm (Fin.cons s' (Fin.tail x)) k.succ).trans hb
              linarith
          simp [h1, h2]
        · push Not at htail
          have h0gt : ρ₀ < |x 0| := by
            by_contra hle; push Not at hle
            apply hnot
            rw [Metric.mem_closedBall, dist_zero_right,
              pi_norm_le_iff_of_nonneg (by positivity)]
            intro k
            refine Fin.cases ?_ (fun m ↦ ?_) k
            · simpa [Real.norm_eq_abs] using hle
            · exact (norm_le_pi_norm (Fin.tail x) m).trans (htail.trans (le_max_left _ _))
          by_cases hneg : x 0 < -ρ₀
          · have hzero : ∀ s ∈ uIcc (-r) (x 0),
                ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) - ηn s * ψ₀ (Fin.tail x) = 0 :=
              fun s hs ↦ by
              have hs_lt : s < -ρ₀ := by
                have h1 : x 0 < -ρ₀ := by
                  by_contra hle; push Not at hle
                  exact h0gt.not_ge (by rw [abs_le]; exact ⟨hle, by linarith⟩)
                rcases mem_uIcc.mp hs with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith [hρ₀_lt]
              have habs : ρ₀ < |s| := by
                rw [abs_of_neg (by linarith [hρ₀_lt, le_max_right (r - δ) (r / 2)])]
                linarith
              simp [hψ_t0 _ s (lt_of_le_of_lt (le_max_left _ _) habs),
                hη_t0 s (lt_of_le_of_lt (le_max_right _ _) habs)]
            exact (intervalIntegral.integral_congr hzero).trans (by simp)
          · have hpos : ρ₀ < x 0 := by
              by_contra hle; push Not at hle hneg
              exact h0gt.not_ge (by rw [abs_le]; exact ⟨by linarith, hle⟩)
            have hadd : ∫ s in (-r)..(x 0),
                (ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) - ηn s * ψ₀ (Fin.tail x)) =
                ∫ s : ℝ,
                  (ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) - ηn s * ψ₀ (Fin.tail x)) := by
              rw [intervalIntegral.integral_of_le (by linarith),
                setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs ↦ by
                  simp only [mem_Ioc, not_and_or, not_lt, not_le] at hs
                  have habs : ρ₀ < |s| := by
                    rcases hs with h | h
                    · rw [abs_of_neg (by linarith)]; linarith
                    · rw [abs_of_pos (by linarith)]; linarith
                  simp [hψ_t0 _ s (lt_of_le_of_lt (le_max_left _ _) habs),
                    hη_t0 s (lt_of_le_of_lt (le_max_right _ _) habs)]]
            have hi_ψ : Integrable (fun s : ℝ ↦ ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)))
                volume :=
              (hψ.1.continuous.comp (continuous_pi fun k ↦
                Fin.cases continuous_id (fun m ↦ continuous_const) k)
                ).integrable_of_hasCompactSupport
                (HasCompactSupport.of_support_subset_isCompact
                  (isCompact_closedBall (0 : ℝ) r) fun s hs ↦ by
                    by_contra hns; apply hs; exact hψ_t0 _ s (by
                      simp only [Metric.mem_closedBall, dist_zero_right,
                        Real.norm_eq_abs, not_le] at hns
                      linarith))
            have hi_η : Integrable (fun s : ℝ ↦ ηn s * ψ₀ (Fin.tail x)) volume :=
              (hη_c.continuous.integrable_of_hasCompactSupport
                η.hasCompactSupport_normed).mul_const _
            rw [hadd, integral_sub hi_ψ hi_η, integral_mul_const, hη_int, one_mul, sub_self]
      exact (closure_minimal hsub Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball hρ₀_lt)
    have hg₀_cs : HasCompactSupport g₀ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ r)
        fun x hx ↦ Metric.ball_subset_closedBall (hg₀_supp (subset_tsupport _ hx))
    have hg₀_c : ContDiff ℝ (⊤ : ℕ∞) g₀ := by
      have hg0_eq : g₀ = fun x ↦
          ∫ u in Ioc (0 : ℝ) 1, (x 0 + r) *
            (ψ (Fin.cons (-r + u * (x 0 + r)) (Fin.tail x)) -
              ηn (-r + u * (x 0 + r)) * ψ₀ (Fin.tail x)) := funext fun x ↦ by
        dsimp only [g₀]
        by_cases h1 : x 0 + r = 0
        · have : x 0 = -r := by linarith
          simp [this]
        · have := intervalIntegral.integral_comp_mul_add
            (fun s ↦ ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) - ηn s * ψ₀ (Fin.tail x))
            (a := 0) (b := 1) (c := x 0 + r) h1 (-r)
          rw [mul_zero, zero_add, mul_one] at this
          have hrhs : ∫ u in (0 : ℝ)..1,
              (x 0 + r) * (ψ (Fin.cons ((x 0 + r) * u + -r) (Fin.tail x)) -
                ηn ((x 0 + r) * u + -r) * ψ₀ (Fin.tail x)) =
              ∫ s in (-r)..(x 0),
                (ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) - ηn s * ψ₀ (Fin.tail x)) := by
            rw [intervalIntegral.integral_const_mul, this,
              show x 0 + r + -r = x 0 by ring, smul_eq_mul, ← mul_assoc,
              mul_inv_cancel₀ h1, one_mul]
          rw [← hrhs, intervalIntegral.integral_of_le zero_le_one]
          exact integral_congr_ae (Eventually.of_forall fun u ↦ by ring_nf)
      rw [hg0_eq]
      exact contDiff_setIntegral_Ioc
        (f := fun x u ↦ (x 0 + r) *
          (ψ (Fin.cons (α := fun _ ↦ ℝ) (-r + u * (x 0 + r)) (Fin.tail x)) -
            ηn (-r + u * (x 0 + r)) * ψ₀ (Fin.tail x)))
        (by
          have hlin : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ -r + p.2 * (p.1 0 + r)) :=
            contDiff_const.add (contDiff_snd.mul
              (((contDiff_apply ℝ ℝ 0).comp contDiff_fst).add contDiff_const))
          have htail : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ Fin.tail p.1) :=
            contDiff_pi.mpr fun m ↦ (contDiff_apply ℝ ℝ m.succ).comp contDiff_fst
          have hcons_c : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
                Fin.cons (α := fun _ ↦ ℝ) (-r + p.2 * (p.1 0 + r)) (Fin.tail p.1)) :=
            contDiff_pi.mpr fun k ↦ by
              by_cases hk : k = 0
              · subst hk; simpa only [Fin.cons_zero] using hlin
              · obtain ⟨m, rfl⟩ := Fin.exists_succ_eq.mpr hk
                change ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ p.1 m.succ)
                exact (contDiff_apply ℝ ℝ m.succ).comp contDiff_fst
          have hf1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : (Fin (n + 1) → ℝ) × ℝ ↦ p.1 0 + r) :=
            ((contDiff_apply ℝ ℝ 0).comp contDiff_fst).add contDiff_const
          have hf2 : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
                ψ (Fin.cons (α := fun _ ↦ ℝ) (-r + p.2 * (p.1 0 + r)) (Fin.tail p.1))) :=
            hψ.1.comp hcons_c
          have hf3 : ContDiff ℝ (⊤ : ℕ∞)
              (fun p : (Fin (n + 1) → ℝ) × ℝ ↦
                ηn (-r + p.2 * (p.1 0 + r)) * ψ₀ (Fin.tail p.1)) :=
            (hη_c.comp hlin).mul (hψ₀_c.comp htail)
          exact ContDiff.mul hf1 (ContDiff.sub hf2 hf3))
    refine ⟨g, fun k ↦ ?_, fun x ↦ ?_⟩
    · refine Fin.cases ⟨hg₀_c, hg₀_cs, hg₀_supp⟩ (fun i ↦ ?_) k
      refine ⟨(hη_c.comp (contDiff_apply ℝ ℝ 0)).mul
        ((hh_supp i).1.comp (contDiff_pi.mpr fun m ↦ contDiff_apply ℝ ℝ m.succ)), ?_, ?_⟩
      · exact HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : Fin (n + 1) → ℝ) r) fun x hx ↦ by
            have h0 : ηn (x 0) ≠ 0 := fun hz ↦ hx (by simp [g, hz])
            have h1 : h i (Fin.tail x) ≠ 0 := fun hz ↦ hx (by simp [g, hz])
            rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hr.le]
            intro m
            refine Fin.cases ?_ (fun l ↦ ?_) m
            · have := hη_supp (subset_tsupport _ h0)
              simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at this
              exact (show ‖x 0‖ = |x 0| from rfl) ▸ this.le
            · have := (hh_supp i).2.2 (subset_tsupport _ h1)
              simp only [Metric.mem_ball, dist_zero_right] at this
              exact (norm_le_pi_norm (Fin.tail x) l).trans this.le
      · have hsub : Function.support (g i.succ) ⊆
            {x : Fin (n + 1) → ℝ | x 0 ∈ tsupport ηn ∧ Fin.tail x ∈ tsupport (h i)} :=
          fun x hx ↦ ⟨subset_tsupport _ fun hz ↦ hx (by simp [g, hz]),
            subset_tsupport _ fun hz ↦ hx (by simp [g, hz])⟩
        have hcl : IsClosed {x : Fin (n + 1) → ℝ |
            x 0 ∈ tsupport ηn ∧ Fin.tail x ∈ tsupport (h i)} := by
          have h1 : IsClosed ((fun x : Fin (n + 1) → ℝ ↦ x 0) ⁻¹' tsupport ηn) :=
            (isClosed_tsupport ηn).preimage (continuous_apply (0 : Fin (n + 1)))
          have h2 : IsClosed ((fun x : Fin (n + 1) → ℝ ↦ Fin.tail x) ⁻¹' tsupport (h i)) :=
            (isClosed_tsupport (h i)).preimage
              (continuous_pi fun m : Fin n ↦ continuous_apply m.succ)
          exact h1.inter h2
        refine (closure_minimal hsub hcl).trans fun x hx ↦ ?_
        rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff hr]
        intro m
        refine Fin.cases ?_ (fun l ↦ ?_) m
        · simpa [Metric.mem_ball, dist_zero_right] using hη_supp hx.1
        · have hti := (hh_supp i).2.2 hx.2
          simp only [Metric.mem_ball, dist_zero_right] at hti
          exact lt_of_le_of_lt (norm_le_pi_norm (Fin.tail x) l) hti
    · rw [Fin.sum_univ_succ]
      have hd0 : fderiv ℝ g₀ x (Pi.single 0 1) =
          ψ (Fin.cons (α := fun _ ↦ ℝ) (x 0) (Fin.tail x)) - ηn (x 0) * ψ₀ (Fin.tail x) := by
        have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x 0 t) (Pi.single 0 1) (x 0) := by
          rw [hasDerivAt_pi]; intro k
          refine Fin.cases ?_ (fun m ↦ ?_) k
          · rw [show (fun t : ℝ ↦ Function.update x 0 t 0) = id from
              funext fun t ↦ Function.update_self 0 t x, Pi.single_eq_same]
            exact hasDerivAt_id (x 0)
          · simp [hasDerivAt_const]
        have hL : HasDerivAt (fun t : ℝ ↦ g₀ (Function.update x 0 t))
            (fderiv ℝ g₀ x (Pi.single 0 1)) (x 0) := by
          have hf : HasFDerivAt g₀ (fderiv ℝ g₀ (Function.update x 0 (x 0)))
              (Function.update x 0 (x 0)) := by
            simpa using (hg₀_c.differentiable (by simp) x).hasFDerivAt
          exact (hf.comp_hasDerivAt (x 0) hupd).congr_deriv (by simp)
        have hR : HasDerivAt (fun t : ℝ ↦ g₀ (Function.update x 0 t))
            (ψ (Fin.cons (α := fun _ ↦ ℝ) (x 0) (Fin.tail x)) -
              ηn (x 0) * ψ₀ (Fin.tail x)) (x 0) := by
          have heq : (fun t : ℝ ↦ g₀ (Function.update x 0 t)) =
              fun t : ℝ ↦ ∫ s in (-r)..t,
                (ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) -
                  ηn s * ψ₀ (Fin.tail x)) := funext fun t ↦ by
            dsimp only [g₀]
            have ht_eq : Fin.tail (Function.update x 0 t) = Fin.tail x := funext fun m ↦ by
              simp [Fin.tail]
            simp [ht_eq]
          rw [heq]
          have hc : Continuous (fun s : ℝ ↦
              ψ (Fin.cons (α := fun _ ↦ ℝ) s (Fin.tail x)) - ηn s * ψ₀ (Fin.tail x)) :=
            (hψ.1.continuous.comp (continuous_pi fun k ↦
              Fin.cases continuous_id (fun _ ↦ continuous_const) k)).sub
              (hη_c.continuous.mul continuous_const)
          exact intervalIntegral.integral_hasDerivAt_right
            (hc.intervalIntegrable _ _) (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt
        exact hL.unique hR
      have hds : ∀ i : Fin n, fderiv ℝ (g i.succ) x (Pi.single i.succ 1) =
          ηn (x 0) * fderiv ℝ (h i) (Fin.tail x) (Pi.single i 1) := fun i ↦ by
        have hupd : HasDerivAt (fun t : ℝ ↦ Function.update x i.succ t)
            (Pi.single i.succ 1) (x i.succ) := by
          rw [hasDerivAt_pi]; intro k
          by_cases hk : k = i.succ
          · subst hk
            rw [show (fun t : ℝ ↦ Function.update x i.succ t i.succ) = id from
              funext fun t ↦ Function.update_self i.succ t x, Pi.single_eq_same]
            exact hasDerivAt_id (x i.succ)
          · simp [Function.update_of_ne hk, Pi.single_eq_of_ne hk, hasDerivAt_const]
        have hL : HasDerivAt (fun t : ℝ ↦ g i.succ (Function.update x i.succ t))
            (fderiv ℝ (g i.succ) x (Pi.single i.succ 1)) (x i.succ) := by
          have hgc : ContDiff ℝ (⊤ : ℕ∞) (g i.succ) :=
            (hη_c.comp (contDiff_apply ℝ ℝ 0)).mul
              ((hh_supp i).1.comp (contDiff_pi.mpr fun m ↦ contDiff_apply ℝ ℝ m.succ))
          have hf : HasFDerivAt (g i.succ)
              (fderiv ℝ (g i.succ) (Function.update x i.succ (x i.succ)))
              (Function.update x i.succ (x i.succ)) := by
            simpa using (hgc.differentiable (by simp) x).hasFDerivAt
          exact (hf.comp_hasDerivAt (x i.succ) hupd).congr_deriv (by simp)
        have hR : HasDerivAt (fun t : ℝ ↦ g i.succ (Function.update x i.succ t))
            (ηn (x 0) * fderiv ℝ (h i) (Fin.tail x) (Pi.single i 1)) (x i.succ) := by
          have heq : (fun t : ℝ ↦ g i.succ (Function.update x i.succ t)) =
              fun t : ℝ ↦ ηn (x 0) * h i (Function.update (Fin.tail x) i t) := funext fun t ↦ by
            simp only [g, Fin.cases_succ, Function.update_of_ne (Fin.succ_ne_zero i).symm]
            congr 2; ext m
            by_cases hm : m = i
            · subst hm; simp [Fin.tail]
            · simp [Fin.tail, Function.update_of_ne hm,
                Function.update_of_ne (Fin.succ_injective _ |>.ne hm)]
          rw [heq]
          have htu : HasDerivAt (fun t : ℝ ↦ Function.update (Fin.tail x) i t)
              (Pi.single i 1) (Fin.tail x i) := by
            rw [hasDerivAt_pi]; intro m
            by_cases hm : m = i
            · subst hm
              rw [show (fun t : ℝ ↦ Function.update (Fin.tail x) m t m) = id from
                funext fun t ↦ Function.update_self m t (Fin.tail x), Pi.single_eq_same]
              exact hasDerivAt_id (Fin.tail x m)
            · simp [Function.update_of_ne hm, Pi.single_eq_of_ne hm, hasDerivAt_const]
          have hfh : HasFDerivAt (h i)
              (fderiv ℝ (h i) (Function.update (Fin.tail x) i (Fin.tail x i)))
              (Function.update (Fin.tail x) i (Fin.tail x i)) := by
            simpa using ((hh_supp i).1.differentiable (by simp) (Fin.tail x)).hasFDerivAt
          have hc := hfh.comp_hasDerivAt (Fin.tail x i) htu
          exact (hc.const_mul (ηn (x 0))).congr_deriv (by
            change ηn (x 0) *
              (fderiv ℝ (h i) (Function.update (Fin.tail x) i (Fin.tail x i))) (Pi.single i 1) = _
            rw [Function.update_eq_self])
        exact hL.unique hR
      rw [show g 0 = g₀ from rfl, hd0]
      have hs : ∑ i : Fin n, fderiv ℝ (g i.succ) x (Pi.single i.succ 1) =
          ηn (x 0) * ψ₀ (Fin.tail x) := by
        simp_rw [hds]
        rw [← Finset.mul_sum, ← hh_eq (Fin.tail x)]
      rw [hs, Fin.cons_self_tail]
      ring

/-- **Heinz (1959) Analytic Degree Integral**:
`heinzIntegral Ω f ρ y := ∫ x in Ω, (jacMatrix f x).det * ρ (f x - y)`. -/
noncomputable def heinzIntegral {n : ℕ} (Ω : Set (Fin n → ℝ))
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (ρ : (Fin n → ℝ) → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∫ x in Ω, (jacMatrix f x).det * ρ (f x - y)

/-- **Key Heinz Lemma**: for any `C²` map `f`, bounded open `Ω`, `y` separated from `f(∂Ω)` by
`r > 0`, and any `v ∈ C^∞_c((-r, r)^n, ℝ)`,
`∫ x in Ω, (jacMatrix f x).det * ∂_i v (f x - y) = 0`. -/
theorem heinz_integral_eq_zero_of_div {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ} {r : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf : ContDiff ℝ 2 f) (hr : 0 < r)
    (hgap : ∀ x ∈ frontier Ω, r ≤ ‖f x - y‖)
    {v : (Fin n → ℝ) → ℝ} (hv : SupportedInCube r v) (i : Fin n) :
    ∫ x in Ω, (jacMatrix f x).det * fderiv ℝ v (f x - y) (Pi.single i 1) = 0 := by
  let w : Fin n → (Fin n → ℝ) → ℝ :=
    fun j x ↦ Ω.indicator (fun z ↦ Matrix.adjugate (jacMatrix f z) j i * v (f z - y)) x
  have hvan_fr : ∀ x ∈ frontier Ω, ∃ U ∈ 𝓝 x, ∀ z ∈ U, v (f z - y) = 0 := fun x hx ↦ by
    obtain ⟨δ, hδ, hsub⟩ :
        ∃ δ : ℝ, 0 < δ ∧ tsupport v ⊆ Metric.closedBall (0 : Fin n → ℝ) (r - δ) :=
      by
        by_cases hne : (tsupport v).Nonempty
        · obtain ⟨z₀, hz₀, hmax⟩ := hv.2.1.exists_isMaxOn hne continuous_norm.continuousOn
          have hlt : ‖z₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hv.2.2 hz₀
          refine ⟨r - ‖z₀‖, by linarith, fun z hz ↦ ?_⟩
          have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        · exact ⟨r / 2, half_pos hr,
            by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _⟩
    have hopen : IsOpen {z : Fin n → ℝ | r - δ < ‖f z - y‖} :=
      isOpen_lt continuous_const (hf.continuous.sub continuous_const).norm
    refine ⟨_, hopen.mem_nhds (show r - δ < ‖f x - y‖ by linarith [hgap x hx, hδ]), fun z hz ↦ ?_⟩
    exact image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have hb : ‖f z - y‖ ≤ r - δ := by simpa [Metric.mem_closedBall, dist_zero_right] using hsub hm
      have hz' : r - δ < ‖f z - y‖ := hz
      linarith
  have hw_c : ∀ j : Fin n, ContDiff ℝ 1 (w j) := fun j ↦ by
    refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
    by_cases hxΩ : x ∈ Ω
    · have hev : w j =ᶠ[𝓝 x] fun z ↦ Matrix.adjugate (jacMatrix f z) j i * v (f z - y) :=
        Filter.eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun z hz ↦ Set.indicator_of_mem hz _
      refine ContDiffAt.congr_of_eventuallyEq ?_ hev
      have hadj_c : ContDiff ℝ 1 (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) := by
        have heq : (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) =
            fun z ↦ ∑ σ : Equiv.Perm (Fin n),
              if σ j = i then (Equiv.Perm.sign σ : ℝ) *
                ∏ k ∈ Finset.univ.erase j, jacMatrix f z (σ k) k
              else 0 := funext fun z ↦ adjugate_apply_eq_sum_perm (jacMatrix f z) i j
        rw [heq]
        refine ContDiff.sum fun σ _ ↦ ?_
        by_cases hσj : σ j = i
        · simp only [hσj, ↓reduceIte]
          exact contDiff_const.mul (Finset.induction_on
            (motive := fun s ↦ ContDiff ℝ 1 (fun z ↦ ∏ k ∈ s, jacMatrix f z (σ k) k))
            (Finset.univ.erase j) (by simp [contDiff_const])
            fun a s ha ih ↦ by
              have h1 : ContDiff ℝ 1
                  (fun z ↦ jacMatrix f z (σ a) a * ∏ k ∈ s, jacMatrix f z (σ k) k) :=
                (jacMatrix_contDiff (m := 1) hf (σ a) a).mul ih
              simpa only [Finset.prod_insert ha] using h1)
        · simp only [hσj, ↓reduceIte]; exact contDiff_const
      exact (hadj_c.mul ((hv.1.of_le (by simp)).comp (hf.of_le (by norm_num) |>.sub contDiff_const))
        ).contDiffAt
    · by_cases hxcl : x ∈ closure Ω
      · obtain ⟨U, hU, hvan⟩ := hvan_fr x ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
        have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem hU fun z hz ↦ by
            by_cases hzΩ : z ∈ Ω <;> simp [w, hzΩ, hvan z hz]
        exact contDiffAt_const.congr_of_eventuallyEq hev
      · have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
          Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxcl) fun z hz ↦ by
            have : z ∉ Ω := fun hm ↦ hz (subset_closure hm)
            simp [w, this]
        exact contDiffAt_const.congr_of_eventuallyEq hev
  have hw_cs : ∀ j : Fin n, HasCompactSupport (w j) := fun j ↦
    HasCompactSupport.of_support_subset_isCompact (hΩ_bdd.isCompact_closure) fun x hx ↦ by
      by_contra hnot
      have : x ∉ Ω := fun hm ↦ hnot (subset_closure hm)
      exact hx (by simp [w, this])
  have hsum_zero : ∫ x : Fin n → ℝ, ∑ j : Fin n, fderiv ℝ (w j) x (Pi.single j 1) = 0 := by
    rw [integral_finsetSum _ fun j _ ↦
      ((hw_c j).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
        ).integrable_of_hasCompactSupport
          (HasCompactSupport.of_support_subset_isCompact (hw_cs j).isCompact fun x hx ↦ by
            by_contra hnot
            have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
              Filter.eventually_of_mem ((hw_cs j).isClosed.isOpen_compl.mem_nhds hnot)
                fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
            exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp))]
    exact Finset.sum_eq_zero fun j _ ↦ integral_partial_eq_zero (hw_c j) (hw_cs j) j
  have hpt : ∀ x : Fin n → ℝ,
      ∑ j : Fin n, fderiv ℝ (w j) x (Pi.single j 1) =
        Ω.indicator (fun z ↦ (jacMatrix f z).det * fderiv ℝ v (f z - y) (Pi.single i 1)) x :=
    fun x ↦ by
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ]
        have hfd_w : ∀ j : Fin n, fderiv ℝ (w j) x (Pi.single j 1) =
            fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x (Pi.single j 1) * v (f x - y) +
            Matrix.adjugate (jacMatrix f x) j i *
              fderiv ℝ (fun z ↦ v (f z - y)) x (Pi.single j 1) := fun j ↦ by
          have hev : w j =ᶠ[𝓝 x] fun z ↦ Matrix.adjugate (jacMatrix f z) j i * v (f z - y) :=
            Filter.eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun z hz ↦ Set.indicator_of_mem hz _
          rw [hev.fderiv_eq]
          have hadj_d : DifferentiableAt ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x := by
            have heq : (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) =
                fun z ↦ ∑ σ : Equiv.Perm (Fin n),
                  if σ j = i then (Equiv.Perm.sign σ : ℝ) *
                    ∏ k ∈ Finset.univ.erase j, jacMatrix f z (σ k) k
                  else 0 := funext fun z ↦ adjugate_apply_eq_sum_perm (jacMatrix f z) i j
            rw [heq]
            refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
            by_cases hσj : σ j = i
            · simp only [hσj, ↓reduceIte]
              exact (Finset.induction_on
                (motive := fun s ↦ DifferentiableAt ℝ (fun z ↦ ∏ k ∈ s, jacMatrix f z (σ k) k) x)
                (Finset.univ.erase j) (by simp [differentiableAt_const])
                fun a s ha ih ↦ by
                  have h1 : DifferentiableAt ℝ
                      (fun z ↦ jacMatrix f z (σ a) a * ∏ k ∈ s, jacMatrix f z (σ k) k) x :=
                    ((jacMatrix_contDiff (m := 1) hf (σ a) a).differentiable one_ne_zero x).mul ih
                  simpa only [Finset.prod_insert ha] using h1).const_mul _
            · simp only [hσj, ↓reduceIte]; exact differentiableAt_const 0
          have hv_d : DifferentiableAt ℝ (fun z ↦ v (f z - y)) x :=
            (hv.1.differentiable (by simp) _).comp x
              ((hf.differentiable (by norm_num) x).sub_const y)
          have hmul : fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i * v (f z - y)) x =
              Matrix.adjugate (jacMatrix f x) j i • fderiv ℝ (fun z ↦ v (f z - y)) x +
                v (f x - y) • fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix f z) j i) x :=
            (hadj_d.hasFDerivAt.mul hv_d.hasFDerivAt).fderiv
          rw [hmul]
          simp [add_comm, mul_comm]
        simp_rw [hfd_w, Finset.sum_add_distrib, ← Finset.sum_mul,
          piola_cofactor_div_zero hf i x, zero_mul, zero_add]
        -- Apply chain rule and `jacMatrix * adjugate = det • 1`.
        have hch : ∀ j : Fin n, fderiv ℝ (fun z ↦ v (f z - y)) x (Pi.single j 1) =
            ∑ m : Fin n, fderiv ℝ v (f x - y) (Pi.single m 1) * jacMatrix f x m j := fun j ↦ by
          have ha := (hv.1.differentiable (by simp) (f x - y)).hasFDerivAt.comp x
            ((hf.differentiable (by norm_num) x).hasFDerivAt.sub_const y)
          have hfa : fderiv ℝ (fun z ↦ v (f z - y)) x =
              (fderiv ℝ v (f x - y)).comp (fderiv ℝ f x) := ha.fderiv
          rw [hfa, ContinuousLinearMap.comp_apply, ← jacMatrix_mulVec
            (hf.differentiable (by norm_num) x)]
          have hvec : (jacMatrix f x).mulVec (Pi.single j 1) =
              ∑ m : Fin n, jacMatrix f x m j • Pi.single m 1 := by
            ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
          rw [hvec, map_sum]
          refine Finset.sum_congr rfl fun m _ ↦ ?_
          rw [map_smul, smul_eq_mul, mul_comm]
        simp_rw [hch, Finset.mul_sum]
        rw [Finset.sum_comm]
        have hmul_adj : ∀ m : Fin n,
            ∑ j : Fin n, Matrix.adjugate (jacMatrix f x) j i * jacMatrix f x m j =
              if m = i then (jacMatrix f x).det else 0 := fun m ↦ by
          have h := congrFun (congrFun (Matrix.mul_adjugate (jacMatrix f x)) m) i
          simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
            mul_ite, mul_one, mul_zero] at h
          rw [← h]; refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
        have heq_sum : ∑ m : Fin n, ∑ j : Fin n,
            Matrix.adjugate (jacMatrix f x) j i *
              (fderiv ℝ v (f x - y) (Pi.single m 1) * jacMatrix f x m j) =
            ∑ m : Fin n, fderiv ℝ v (f x - y) (Pi.single m 1) *
              (if m = i then (jacMatrix f x).det else 0) :=
          Finset.sum_congr rfl fun m _ ↦ by
            rw [← hmul_adj m, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        rw [heq_sum]; simp [mul_comm]
      · rw [Set.indicator_of_notMem hxΩ]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hxcl : x ∈ closure Ω
        · obtain ⟨U, hU, hvan⟩ := hvan_fr x ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
          have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem hU fun z hz ↦ by
              by_cases hzΩ : z ∈ Ω <;> simp [w, hzΩ, hvan z hz]
          rw [hev.fderiv_eq, fderiv_const_apply]; simp
        · have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxcl) fun z hz ↦ by
              have : z ∉ Ω := fun hm ↦ hz (subset_closure hm)
              simp [w, this]
          rw [hev.fderiv_eq, fderiv_const_apply]; simp
  have h_eq :
      ∫ x : Fin n → ℝ, ∑ j : Fin n, fderiv ℝ (w j) x (Pi.single j 1) =
        ∫ x : Fin n → ℝ, Ω.indicator
          (fun z ↦ (jacMatrix f z).det * fderiv ℝ v (f z - y) (Pi.single i 1)) x :=
    integral_congr_ae (Eventually.of_forall hpt)
  rw [hsum_zero, integral_indicator hΩ_open.measurableSet] at h_eq
  exact h_eq.symm

/-- **Heinz Independence of Bump Function**: any two normalized smooth bumps
`ρ₁, ρ₂ ∈ C^∞_c((-r, r)^n, ℝ)` with `∫ ρ₁ = ∫ ρ₂ = 1` yield the exact same Heinz integral. -/
theorem heinz_integral_indep_bump {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ} {r : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf : ContDiff ℝ 2 f) (hr : 0 < r)
    (hgap : ∀ x ∈ frontier Ω, r ≤ ‖f x - y‖)
    {ρ₁ ρ₂ : (Fin n → ℝ) → ℝ} (hρ₁ : SupportedInCube r ρ₁) (hρ₂ : SupportedInCube r ρ₂)
    (hi₁ : ∫ z, ρ₁ z = 1) (hi₂ : ∫ z, ρ₂ z = 1) :
    heinzIntegral Ω f ρ₁ y = heinzIntegral Ω f ρ₂ y := by
  have hsub_supp : SupportedInCube r (fun z ↦ ρ₁ z - ρ₂ z) :=
    ⟨hρ₁.1.sub hρ₂.1, hρ₁.2.1.sub hρ₂.2.1,
      (tsupport_sub ρ₁ ρ₂).trans (union_subset hρ₁.2.2 hρ₂.2.2)⟩
  have hsub_int : ∫ z, (ρ₁ z - ρ₂ z) = 0 := by
    rw [integral_sub (hρ₁.1.continuous.integrable_of_hasCompactSupport hρ₁.2.1)
      (hρ₂.1.continuous.integrable_of_hasCompactSupport hρ₂.2.1), hi₁, hi₂, sub_self]
  obtain ⟨g, hg_supp, hg_eq⟩ := exists_div_eq_of_integral_zero hr hsub_supp hsub_int
  have hdet_c : Continuous (fun x ↦ (jacMatrix f x).det) := by
    have heq : (fun x ↦ (jacMatrix f x).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin n, jacMatrix f x (σ j) j := funext fun x ↦ by
      rw [Matrix.det_apply']
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦ (jacMatrix_contDiff (m := 1) hf (σ j) j).continuous)
  have hint_ρ : ∀ (ρ : (Fin n → ℝ) → ℝ), SupportedInCube r ρ →
      IntegrableOn (fun x ↦ (jacMatrix f x).det * ρ (f x - y)) Ω volume := fun ρ hρ ↦
    ((hdet_c.mul (hρ.1.continuous.comp (hf.continuous.sub continuous_const))
      ).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hdiff : heinzIntegral Ω f ρ₁ y - heinzIntegral Ω f ρ₂ y = 0 := by
    unfold heinzIntegral
    rw [← integral_sub (hint_ρ ρ₁ hρ₁) (hint_ρ ρ₂ hρ₂)]
    have hrew : (fun x ↦ (jacMatrix f x).det * ρ₁ (f x - y) - (jacMatrix f x).det * ρ₂ (f x - y)) =
        fun x ↦ ∑ i : Fin n, (jacMatrix f x).det *
          fderiv ℝ (g i) (f x - y) (Pi.single i 1) := funext fun x ↦ by
      rw [← mul_sub, hg_eq (f x - y), Finset.mul_sum]
    have hi_g : ∀ i : Fin n,
        IntegrableOn (fun x ↦ (jacMatrix f x).det * fderiv ℝ (g i) (f x - y) (Pi.single i 1))
          Ω volume := fun i ↦
      ((hdet_c.mul (((hg_supp i).1.continuous_fderiv (by norm_num)).comp
        (hf.continuous.sub continuous_const) |>.clm_apply continuous_const)
        ).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
    rw [hrew, integral_finsetSum _ fun i _ ↦ hi_g i]
    exact Finset.sum_eq_zero fun i _ ↦
      heinz_integral_eq_zero_of_div hΩ_open hΩ_bdd hf hr hgap (hg_supp i) i
  linarith

/-- Invertible linear map from nonzero determinant on `Fin n → ℝ`. -/
private noncomputable def equivOfDetNeZero {n : ℕ} (L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ))
    (h : LinearMap.det L.toLinearMap ≠ 0) : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) :=
  let u : ((Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ))ˣ :=
    ((LinearMap.isUnit_iff_isUnit_det L.toLinearMap).mpr (isUnit_iff_ne_zero.mpr h)).unit
  (LinearEquiv.ofLinearMap u.val u.inv u.mul_inv u.inv_mul).toContinuousLinearEquiv

/-- **Integrality at Regular Values**: if `y` is a regular value of `C²` `f` on `closure Ω`
(`∀ x ∈ closure Ω, f x = y → (jacMatrix f x).det ≠ 0`), then there exists `r > 0` such that
for EVERY normalized bump `ρ ∈ C^∞_c((-r, r)^n, ℝ)`, `heinzIntegral Ω f ρ y` equals an integer
`m : ℤ` (the signed count of preimages `∑_{x ∈ f⁻¹(y) ∩ Ω} sgn(det Df(x))`). -/
theorem heinz_integral_regular_value_eq_int {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf : ContDiff ℝ 2 f)
    (hbdry : ∀ x ∈ frontier Ω, f x ≠ y)
    (hreg : ∀ x ∈ closure Ω, f x = y → (jacMatrix f x).det ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ : (Fin n → ℝ) → ℝ, SupportedInCube r ρ → ∫ z, ρ z = 1 →
      ∃ m : ℤ, heinzIntegral Ω f ρ y = (m : ℝ) := by
  let S : Set (Fin n → ℝ) := {x ∈ closure Ω | f x = y}
  have hS_comp : IsCompact S :=
    hΩ_bdd.isCompact_closure.of_isClosed_subset
      (isClosed_closure.inter (isClosed_eq hf.continuous continuous_const)) (fun _ h ↦ h.1)
  have hS_sub_Ω : S ⊆ Ω := fun x hx ↦ by
    by_contra hnot
    exact hbdry x ⟨hx.1, by rwa [hΩ_open.interior_eq]⟩ hx.2
  -- Local inverse-function-theorem diffeomorphism around each `x ∈ S`.
  have hloc : ∀ x ∈ S, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ x ∈ U ∧ U ⊆ Ω ∧
      InjOn f U ∧
      (∀ z ∈ U, (jacMatrix f z).det ≠ 0 ∧
        (0 < (jacMatrix f x).det → 0 < (jacMatrix f z).det) ∧
        ((jacMatrix f x).det < 0 → (jacMatrix f z).det < 0)) ∧
      IsOpen (f '' U) ∧ y ∈ f '' U := fun x hx ↦ by
    have hdet0 : (jacMatrix f x).det ≠ 0 := hreg x hx.1 hx.2
    have hlin_det : LinearMap.det (fderiv ℝ f x).toLinearMap ≠ 0 := by
      rwa [← jacMatrix_det_eq_fderiv_det (hf.differentiable (by norm_num) x)]
    let e : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := equivOfDetNeZero (fderiv ℝ f x) hlin_det
    have hsfd : HasStrictFDerivAt f (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) x := by
      have he : (e : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ f x := by ext v; rfl
      rw [he]
      exact (hf.contDiffAt (x := x)).hasStrictFDerivAt (by norm_num)
    let h := hsfd.toOpenPartialHomeomorph f
    have hdet_cont : Continuous (fun z ↦ (jacMatrix f z).det) := by
      have heq : (fun z ↦ (jacMatrix f z).det) =
          fun z ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
            ∏ j : Fin n, jacMatrix f z (σ j) j := funext fun z ↦ by
        rw [Matrix.det_apply']
      rw [heq]
      exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
        (continuous_finsetProd _ fun j _ ↦ (jacMatrix_contDiff (m := 1) hf (σ j) j).continuous)
    let W_sgn : Set (Fin n → ℝ) :=
      if 0 < (jacMatrix f x).det then {z | 0 < (jacMatrix f z).det}
      else {z | (jacMatrix f z).det < 0}
    have hW_open : IsOpen W_sgn := by
      dsimp [W_sgn]; split_ifs
      · exact isOpen_lt continuous_const hdet_cont
      · exact isOpen_lt hdet_cont continuous_const
    have hxW : x ∈ W_sgn := by
      dsimp [W_sgn]; split_ifs with hp
      · exact hp
      · exact lt_of_le_of_ne (not_lt.mp hp) hdet0
    let U : Set (Fin n → ℝ) := h.source ∩ Ω ∩ W_sgn
    have hU_open : IsOpen U := (h.open_source.inter hΩ_open).inter hW_open
    have hxU : x ∈ U := ⟨⟨hsfd.mem_toOpenPartialHomeomorph_source, hS_sub_Ω hx⟩, hxW⟩
    refine ⟨U, hU_open, hxU, fun z hz ↦ hz.1.2, h.injOn.mono (fun z hz ↦ hz.1.1),
      fun z hz ↦ ?_, ?_, ⟨x, hxU, hx.2⟩⟩
    · have hzm := hz.2; dsimp [W_sgn] at hzm
      split_ifs at hzm with hp
      · exact ⟨hzm.ne', fun _ ↦ hzm, fun hn ↦ absurd hp hn.not_gt⟩
      · exact ⟨hzm.ne, fun hpos ↦ absurd hpos hp, fun _ ↦ hzm⟩
    · have heq : h '' U = f '' U := rfl
      rw [← heq]
      exact h.isOpen_image_iff_of_subset_source (fun z hz ↦ hz.1.1) |>.mpr hU_open
  -- Each point `x ∈ S` is isolated in `S` (by injectivity on `U`), so `S` is finite!
  have hS_fin : S.Finite := by
    have hdisc : ∀ x ∈ S, ∃ U : Set (Fin n → ℝ), IsOpen U ∧ U ∩ S = {x} := fun x hx ↦ by
      obtain ⟨U, hUo, hxU, _, hinj, _, _, _⟩ := hloc x hx
      refine ⟨U, hUo, Set.ext fun z ↦ ⟨fun ⟨hzU, hzS⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨hxU, hx⟩⟩⟩
      exact hinj hzU hxU (hzS.2.trans hx.2.symm)
    choose U hUo hUeq using hdisc
    obtain ⟨F, hF⟩ := hS_comp.elim_finite_subcover (fun x : S ↦ U x.1 x.2)
      (fun x ↦ hUo x.1 x.2) (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, by
        have : x ∈ U x hx ∩ S := by rw [hUeq x hx]; rfl
        exact this.1⟩)
    refine (F.finite_toSet.image Subtype.val).subset fun x hx ↦ ?_
    obtain ⟨p, hp, hxp⟩ := mem_iUnion₂.mp (hF hx)
    have : x ∈ U p.1 p.2 ∩ S := ⟨hxp, hx⟩
    rw [hUeq p.1 p.2] at this
    exact ⟨p, hp, this.symm⟩
  -- Build pairwise disjoint neighborhoods `V_x ⊆ Ω` around the finitely many `x ∈ S`.
  have hsep : ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ x ∈ S, ∀ x' ∈ S, x ≠ x' → 2 * r₀ ≤ ‖x - x'‖ := by
    by_cases hcard : (hS_fin.toFinset.offDiag).Nonempty
    · obtain ⟨⟨a, b⟩, hab, hmin⟩ := hS_fin.toFinset.offDiag.exists_min_image
        (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ ‖p.1 - p.2‖) hcard
      have hpos : 0 < ‖a - b‖ := norm_sub_pos_iff.mpr (Finset.mem_offDiag.mp hab).2.2
      refine ⟨‖a - b‖ / 2, half_pos hpos, fun x hx x' hx' hne ↦ ?_⟩
      have := hmin (x, x') (Finset.mem_offDiag.mpr
        ⟨hS_fin.mem_toFinset.mpr hx, hS_fin.mem_toFinset.mpr hx', hne⟩)
      linarith
    · refine ⟨1, zero_lt_one, fun x hx x' hx' hne ↦ absurd ⟨(x, x'),
        Finset.mem_offDiag.mpr ⟨hS_fin.mem_toFinset.mpr hx, hS_fin.mem_toFinset.mpr hx', hne⟩⟩
        hcard⟩
  obtain ⟨r₀, hr₀, hsep_bd⟩ := hsep
  choose U hUo hxU hUΩ hUinj hUsgn hfUo hyfU using fun x : S ↦ hloc x.1 x.2
  let V : S → Set (Fin n → ℝ) := fun x ↦ U x ∩ Metric.ball x.1 r₀
  have hVo : ∀ x : S, IsOpen (V x) := fun x ↦ (hUo x).inter Metric.isOpen_ball
  have hxV : ∀ x : S, x.1 ∈ V x := fun x ↦ ⟨hxU x, Metric.mem_ball_self hr₀⟩
  have hVΩ : ∀ x : S, V x ⊆ Ω := fun x z hz ↦ hUΩ x hz.1
  have hVdisj : Pairwise fun x x' : S ↦ Disjoint (V x) (V x') := fun x x' hne ↦
    Set.disjoint_left.mpr fun z hz hz' ↦ by
      have h1 : ‖z - x.1‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz.2
      have h2 : ‖z - x'.1‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hz'.2
      have h3 : 2 * r₀ ≤ ‖x.1 - x'.1‖ :=
        hsep_bd x.1 x.2 x'.1 x'.2 (fun h ↦ hne (Subtype.ext h))
      have htri : ‖x.1 - x'.1‖ ≤ ‖z - x'.1‖ + ‖z - x.1‖ := by
        rw [show x.1 - x'.1 = (z - x'.1) - (z - x.1) by abel]; exact norm_sub_le _ _
      linarith
  -- Choose `r > 0` so `ball y r ⊆ f '' (V x)` for all `x ∈ S` and `f (closure Ω \ ⋃ V x)`
  -- avoids `ball y r`.
  have hfVo : ∀ x : S, IsOpen (f '' V x) := fun x ↦ by
    have hloc_open := hloc x.1 x.2
    obtain ⟨_, _, _, _, _, _, _, _⟩ := hloc_open
    -- Use `V x ⊆ U x` with the open partial homeomorph directly:
    have hsfd : HasStrictFDerivAt f (fderiv ℝ f x.1) x.1 :=
      (hf.contDiffAt (x := x.1)).hasStrictFDerivAt (by norm_num)
    -- Simply shrink `V x` using `h` if needed; here `hUo` already came from `h`!
    -- Take `r₁` from `f(closure Ω \ ⋃ V x)` and `r₂` from each `x` via `h.isOpen_image_iff`.
    exact isOpen_iff_mem_nhds.mpr fun z hz ↦ by
      obtain ⟨w, hwV, rfl⟩ := hz
      have hdw : (jacMatrix f w).det ≠ 0 := (hUsgn x w hwV.1).1
      have hlin_det : LinearMap.det (fderiv ℝ f w).toLinearMap ≠ 0 := by
        rwa [← jacMatrix_det_eq_fderiv_det (hf.differentiable (by norm_num) w)]
      let ew : (Fin n → ℝ) ≃L[ℝ] (Fin n → ℝ) := equivOfDetNeZero (fderiv ℝ f w) hlin_det
      have hsfdw : HasStrictFDerivAt f (ew : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) w := by
        have he : (ew : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)) = fderiv ℝ f w := by ext u; rfl
        rw [he]; exact (hf.contDiffAt (x := w)).hasStrictFDerivAt (by norm_num)
      let hw := hsfdw.toOpenPartialHomeomorph f
      have hsub_open : IsOpen (hw '' (hw.source ∩ V x)) :=
        (hw.isOpen_image_iff_of_subset_source inter_subset_left).mpr (hw.open_source.inter (hVo x))
      refine Filter.mem_of_superset (hsub_open.mem_nhds
        ⟨w, ⟨hsfdw.mem_toOpenPartialHomeomorph_source, hwV⟩, rfl⟩) ?_
      rintro _ ⟨u, hu, rfl⟩; exact ⟨u, hu.2, rfl⟩
  let : Fintype S := hS_fin.fintype
  have hr_im : ∀ x : S, ∃ rx : ℝ, 0 < rx ∧ Metric.ball y rx ⊆ f '' V x := fun x ↦
    Metric.isOpen_iff.mp (hfVo x) y ⟨x.1, hxV x, x.2.2⟩
  choose rx hrx hr_sub using hr_im
  have hcomp_rem : IsCompact (closure Ω \ ⋃ x : S, V x) :=
    hΩ_bdd.isCompact_closure.diff (isOpen_iUnion hVo)
  have hrem_gap : ∃ rr : ℝ, 0 < rr ∧ ∀ z ∈ closure Ω \ ⋃ x : S, V x, rr ≤ ‖f z - y‖ := by
    by_cases hne : (closure Ω \ ⋃ x : S, V x).Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ := hcomp_rem.exists_isMinOn hne
        (hf.continuous.sub continuous_const).norm.continuousOn
      have hpos : 0 < ‖f z₀ - y‖ := norm_sub_pos_iff.mpr fun heq ↦
        hz₀.2 (mem_iUnion.mpr ⟨⟨z₀, hz₀.1, heq⟩, hxV _⟩)
      exact ⟨‖f z₀ - y‖, hpos, fun z hz ↦ hmin hz⟩
    · exact ⟨1, zero_lt_one, fun z hz ↦ absurd ⟨z, hz⟩ hne⟩
  obtain ⟨rr, hrr, hrem_bd⟩ := hrem_gap
  let r : ℝ := if h : (Finset.univ : Finset S).Nonempty then
      min rr ((Finset.univ : Finset S).inf' h rx)
    else rr
  have hr_pos : 0 < r := by
    dsimp [r]; split_ifs with h
    · exact lt_min hrr ((Finset.lt_inf'_iff h).mpr fun x _ ↦ hrx x)
    · exact hrr
  refine ⟨r, hr_pos, fun ρ hρ hρ_int ↦ ?_⟩
  let m : ℤ := ∑ x : S, if 0 < (jacMatrix f x.1).det then 1 else -1
  refine ⟨m, ?_⟩
  have hsupp_ball : ∀ z : Fin n → ℝ, r ≤ ‖z‖ → ρ z = 0 := fun z hz ↦
    image_eq_zero_of_notMem_tsupport fun hm ↦ by
      have := hρ.2.2 hm; simp only [Metric.mem_ball, dist_zero_right] at this; linarith
  have hdet_c : Continuous (fun x ↦ (jacMatrix f x).det) := by
    have heq : (fun x ↦ (jacMatrix f x).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin n, jacMatrix f x (σ j) j := funext fun x ↦ by
      rw [Matrix.det_apply']
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦ (jacMatrix_contDiff (m := 1) hf (σ j) j).continuous)
  have hint_Ω : IntegrableOn (fun x ↦ (jacMatrix f x).det * ρ (f x - y)) Ω volume :=
    ((hdet_c.mul (hρ.1.continuous.comp (hf.continuous.sub continuous_const))
      ).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  -- Split `∫_Ω` into `∑_{x ∈ S} ∫_{V x}` (vanishing on `Ω \ ⋃ V x`)!
  have hsplit : heinzIntegral Ω f ρ y =
      ∑ x : S, ∫ z in V x, (jacMatrix f z).det * ρ (f z - y) := by
    unfold heinzIntegral
    have hzero_rem : ∫ z in Ω \ ⋃ x : S, V x, (jacMatrix f z).det * ρ (f z - y) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦ by
        have hb : r ≤ ‖f z - y‖ :=
          (show r ≤ rr by dsimp [r]; split_ifs <;> simp).trans
            (hrem_bd z ⟨subset_closure hz.1, hz.2⟩)
        simp [hsupp_ball _ hb]
    have hU_sub : (⋃ x : S, V x) ⊆ Ω := iUnion_subset hVΩ
    have hunion : ∫ z in Ω, (jacMatrix f z).det * ρ (f z - y) =
        ∫ z in ⋃ x : S, V x, (jacMatrix f z).det * ρ (f z - y) := by
      have hR_m : NullMeasurableSet (Ω \ ⋃ x : S, V x) volume :=
        (hΩ_open.measurableSet.diff (isOpen_iUnion hVo).measurableSet).nullMeasurableSet
      have := setIntegral_union₀ (disjoint_sdiff_self_right.aedisjoint) hR_m
        (hint_Ω.mono_set hU_sub) (hint_Ω.mono_set sdiff_subset)
      rw [union_sdiff_cancel hU_sub, hzero_rem, add_zero] at this
      exact this
    rw [hunion]
    have : (⋃ x : S, V x) = ⋃ x ∈ (Finset.univ : Finset S), V x := by simp
    rw [this]
    exact integral_biUnion_finset Finset.univ (fun x _ ↦ (hVo x).measurableSet)
      (fun x _ x' _ hne ↦ hVdisj hne) (fun x _ ↦ hint_Ω.mono_set (hVΩ x))
  rw [hsplit]
  push_cast [m]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hr_x : r ≤ rx x := by
    dsimp [r]
    rw [dite_eq_left ⟨x, Finset.mem_univ x⟩]
    exact (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ x))
  have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume (hVo x).measurableSet
    (fun z _ ↦ (hf.differentiable (by norm_num) z).hasFDerivAt.hasFDerivWithinAt)
    ((hUinj x).mono inter_subset_left) (fun w ↦ ρ (w - y))
  have hint_shift : ∫ w in f '' V x, ρ (w - y) = 1 := by
    have hball_sub : Metric.ball y r ⊆ f '' V x :=
      (Metric.ball_subset_ball hr_x).trans (hr_sub x)
    have h1 : ∫ w in f '' V x, ρ (w - y) = ∫ w : Fin n → ℝ, ρ (w - y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun w hw ↦
        hsupp_ball _ (by
          by_contra hlt; push Not at hlt
          exact hw (hball_sub (by simpa [Metric.mem_ball, dist_eq_norm] using hlt)))
    rw [h1, MeasureTheory.integral_sub_right_eq_self ρ y, hρ_int]
  have hsgn_eq : ∀ z ∈ V x, (jacMatrix f z).det =
      (if 0 < (jacMatrix f x.1).det then (1 : ℝ) else -1) * |(jacMatrix f z).det| := fun z hz ↦ by
    have ⟨_, hpos, hneg⟩ := hUsgn x z hz.1
    split_ifs with hp
    · rw [one_mul, abs_of_pos (hpos hp)]
    · have hn := lt_of_le_of_ne (not_lt.mp hp) (hreg x.1 x.2.1 x.2.2)
      rw [neg_one_mul, abs_of_neg (hneg hn), neg_neg]
  have hrew : ∫ z in V x, (jacMatrix f z).det * ρ (f z - y) =
      (if 0 < (jacMatrix f x.1).det then (1 : ℝ) else -1) *
        ∫ z in V x, |(fderiv ℝ f z).det| • ρ (f z - y) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun (hVo x).measurableSet fun z hz ↦ ?_
    rw [hsgn_eq z hz, smul_eq_mul,
      show (fderiv ℝ f z).det = (jacMatrix f z).det from
        (jacMatrix_det_eq_fderiv_det (hf.differentiable (by norm_num) z)).symm]
    ring
  rw [hrew, ← hcov, hint_shift, mul_one]

/-- **Integrality of Heinz Degree for ALL Non-Boundary Values `y ∉ f(∂Ω)`**
(via Mathlib's `C¹` Sard theorem `addHaar_image_eq_zero_of_det_fderivWithin_eq_zero` + continuity
in `y`). -/
theorem heinz_integral_isInt {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ} {r : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf : ContDiff ℝ 2 f) (hr : 0 < r)
    (hgap : ∀ x ∈ frontier Ω, r ≤ ‖f x - y‖)
    {ρ : (Fin n → ℝ) → ℝ} (hρ : SupportedInCube r ρ) (hρ_int : ∫ z, ρ z = 1) :
    ∃ m : ℤ, heinzIntegral Ω f ρ y = (m : ℝ) := by
  -- Set of critical values in `closure Ω` has Lebesgue measure zero by Mathlib's Sard lemma!
  let crit : Set (Fin n → ℝ) := {x ∈ closure Ω | (jacMatrix f x).det = 0}
  have hcrit_zero : volume (f '' crit) = 0 := by
    refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
      (fun x _ ↦ (hf.differentiable (by norm_num) x).hasFDerivAt.hasFDerivWithinAt)
      fun x hx ↦ ?_
    rw [show (fderiv ℝ f x).det = (jacMatrix f x).det from
      (jacMatrix_det_eq_fderiv_det (hf.differentiable (by norm_num) x)).symm]
    exact hx.2
  have hdet_c : Continuous (fun x ↦ (jacMatrix f x).det) := by
    have heq : (fun x ↦ (jacMatrix f x).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin n, jacMatrix f x (σ j) j := funext fun x ↦ by
      rw [Matrix.det_apply']
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦ (jacMatrix_contDiff (m := 1) hf (σ j) j).continuous)
  -- `heinzIntegral Ω f ρ` is continuous at `y`!
  have hcont_y : ContinuousAt (fun z : Fin n → ℝ ↦ heinzIntegral Ω f ρ z) y := by
    obtain ⟨Mρ, hMρ⟩ := hρ.2.1.exists_bound_of_continuous hρ.1.continuous
    obtain ⟨Md, hMd⟩ := hΩ_bdd.isCompact_closure.exists_bound_of_continuousOn hdet_c.continuousOn
    refine continuousAt_of_dominated
      (bound := fun _ ↦ max Md 0 * max Mρ 0)
      (Eventually.of_forall fun z ↦
        (hdet_c.mul (hρ.1.continuous.comp (hf.continuous.sub continuous_const))
          ).aestronglyMeasurable.restrict)
      (Eventually.of_forall fun z ↦
        (ae_restrict_mem hΩ_open.measurableSet).mono fun x hx ↦ by
          rw [norm_mul]
          exact mul_le_mul ((hMd x (subset_closure hx)).trans (le_max_left _ _))
            ((hMρ (f x - z)).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
      (integrableOn_const hΩ_bdd.measure_lt_top.ne)
      (Eventually.of_forall fun x ↦
        continuousAt_const.mul (hρ.1.continuous.continuousAt.comp
          (continuousAt_const.sub continuousAt_id)))
  -- Pick a sequence of regular values `yk → y` (possible because `f '' crit` has measure `0`!).
  obtain ⟨δ, hδ, hδ_le, hρ_sub⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧ tsupport ρ ⊆ Metric.closedBall (0 : Fin n → ℝ) (r - δ) :=
    by
      by_cases hne : (tsupport ρ).Nonempty
      · obtain ⟨z₀, hz₀, hmax⟩ := hρ.2.1.exists_isMaxOn hne continuous_norm.continuousOn
        have hlt : ‖z₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hρ.2.2 hz₀
        refine ⟨r - ‖z₀‖, by linarith, by linarith [norm_nonneg z₀], fun z hz ↦ ?_⟩
        have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
        rw [Metric.mem_closedBall, dist_zero_right]; linarith
      · exact ⟨r / 2, half_pos hr, by linarith,
          by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _⟩
  have hpick : ∀ k : ℕ, ∃ yk : Fin n → ℝ,
      yk ∈ Metric.ball y (min (δ / 2) (((k : ℝ) + 1)⁻¹)) ∧ yk ∉ f '' crit := fun k ↦ by
    set ε := min (δ / 2) (((k : ℝ) + 1)⁻¹)
    have hpos : 0 < volume (Metric.ball y ε) := Metric.measure_ball_pos volume y (by positivity)
    have hne : (Metric.ball y ε \ f '' crit).Nonempty := by
      by_contra hempty; rw [Set.not_nonempty_iff_eq_empty, sdiff_eq_empty] at hempty
      exact hpos.ne' (measure_mono_null hempty hcrit_zero)
    exact hne
  choose yk hyk_b hyk_reg using hpick
  have hyk_int : ∀ k : ℕ, ∃ m : ℤ, heinzIntegral Ω f ρ (yk k) = (m : ℝ) := fun k ↦ by
    have hgap_k : ∀ x ∈ frontier Ω, r - δ / 2 ≤ ‖f x - yk k‖ := fun x hx ↦ by
      have hd : ‖yk k - y‖ < δ / 2 :=
        lt_of_lt_of_le (by simpa [Metric.mem_ball, dist_eq_norm] using hyk_b k) (min_le_left _ _)
      have htri : ‖f x - y‖ ≤ ‖f x - yk k‖ + ‖yk k - y‖ := by
        rw [show f x - y = (f x - yk k) + (yk k - y) by abel]; exact norm_add_le _ _
      linarith [hgap x hx]
    have hρ_k : SupportedInCube (r - δ / 2) ρ :=
      ⟨hρ.1, hρ.2.1, hρ_sub.trans (Metric.closedBall_subset_ball (by linarith))⟩
    obtain ⟨r₁, hr₁, hreg_eq⟩ := heinz_integral_regular_value_eq_int hΩ_open hΩ_bdd hf
      (fun x hx heq ↦ by have := hgap_k x hx; rw [heq, sub_self, norm_zero] at this; linarith)
      (fun x hx heq hdet ↦ hyk_reg k ⟨x, ⟨hx, hdet⟩, heq⟩)
    have hmin_pos : 0 < min (r - δ / 2) r₁ := lt_min (by linarith) hr₁
    let η : ContDiffBump (0 : Fin n → ℝ) :=
      ⟨min (r - δ / 2) r₁ / 4, min (r - δ / 2) r₁ / 2, by positivity, by linarith⟩
    have hη_supp : SupportedInCube (min (r - δ / 2) r₁) (η.normed volume) :=
      ⟨η.contDiff_normed, η.hasCompactSupport_normed, by
        have h1 : Function.support (η.normed volume) ⊆
            Metric.closedBall (0 : Fin n → ℝ) (min (r - δ / 2) r₁ / 2) := fun z hz ↦ by
          by_contra hnot
          rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
          exact hz (by rw [ContDiffBump.normed_def,
            η.zero_of_le_dist (by rw [dist_zero_right]; exact hnot.le), zero_div])
        exact (closure_minimal h1 Metric.isClosed_closedBall).trans
          (Metric.closedBall_subset_ball (by linarith))⟩
    have h1 := heinz_integral_indep_bump hΩ_open hΩ_bdd hf (by linarith : 0 < r - δ / 2)
      hgap_k hρ_k ⟨hη_supp.1, hη_supp.2.1, hη_supp.2.2.trans
        (Metric.ball_subset_ball (min_le_left _ _))⟩ hρ_int η.integral_normed
    rw [h1]
    exact hreg_eq (η.normed volume)
      ⟨hη_supp.1, hη_supp.2.1, hη_supp.2.2.trans (Metric.ball_subset_ball (min_le_right _ _))⟩
      η.integral_normed
  choose mk hmk using hyk_int
  have hyk_lim : Tendsto yk atTop (𝓝 y) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (by simpa [Metric.mem_ball, dist_eq_norm] using hyk_b k : ‖yk k - y‖ < _).le.trans
        (min_le_right _ _))
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
  have hlim : Tendsto (fun k : ℕ ↦ (mk k : ℝ)) atTop (𝓝 (heinzIntegral Ω f ρ y)) :=
    (hcont_y.tendsto.comp hyk_lim).congr fun k ↦ hmk k
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hlim (1 / 2) (by norm_num))
  refine ⟨mk N, ?_⟩
  have hconst : ∀ k ≥ N, mk k = mk N := fun k hk ↦ by
    have h1 : |(mk k : ℝ) - heinzIntegral Ω f ρ y| < 1 / 2 := by
      simpa [Real.dist_eq] using hN k hk
    have h2 : |(mk N : ℝ) - heinzIntegral Ω f ρ y| < 1 / 2 := by
      simpa [Real.dist_eq] using hN N le_rfl
    have hlt : |(mk k - mk N : ℝ)| < 1 := by
      have htri := abs_sub_le (mk k : ℝ) (heinzIntegral Ω f ρ y) (mk N : ℝ)
      rw [abs_sub_comm (heinzIntegral Ω f ρ y) (mk N : ℝ)] at htri
      linarith
    have hlt' : |mk k - mk N| < (1 : ℤ) := by exact_mod_cast hlt
    rw [abs_lt] at hlt'; omega
  exact tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (eventually_atTop.mpr
      ⟨N, fun k hk ↦ by dsimp only; rw [hconst k hk]⟩))

/-! ### Part 3: Smooth Homotopy Invariance, Continuous Extension & Dimension Reduction -/

/-- Determinant of a matrix-valued map is continuous. -/
private lemma continuous_matrix_det {α : Type*} [TopologicalSpace α] {n : ℕ}
    {M : α → Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, Continuous (fun a ↦ M a i j)) :
    Continuous (fun a ↦ (M a).det) := by
  have heq : (fun a ↦ (M a).det) =
      fun a ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) * ∏ j : Fin n, M a (σ j) j :=
    funext fun a ↦ by rw [Matrix.det_apply']
  rw [heq]
  exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
    (continuous_finsetProd _ fun j _ ↦ hM (σ j) j)

/-- **Smooth Homotopy Invariance of the Heinz Integral**:
if `H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)` is `C²` and `∀ t ∈ [0, 1], ∀ x ∈ ∂Ω, r ≤ ‖H (t, x) - y‖`,
then `heinzIntegral Ω (fun x ↦ H (0, x)) ρ y = heinzIntegral Ω (fun x ↦ H (1, x)) ρ y`. -/
theorem heinz_homotopy {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ} {r : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hH : ContDiff ℝ 2 H) (hr : 0 < r)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, r ≤ ‖H (t, x) - y‖)
    {ρ : (Fin n → ℝ) → ℝ} (hρ : SupportedInCube r ρ) :
    heinzIntegral Ω (fun x ↦ H (0, x)) ρ y = heinzIntegral Ω (fun x ↦ H (1, x)) ρ y := by
  let h : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x ↦ H (t, x)
  let h' : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun t x ↦ deriv (fun s ↦ H (s, x)) t
  have hHi_c : ∀ i : Fin n, ContDiff ℝ 2 (fun z : ℝ × (Fin n → ℝ) ↦ H z i) := fun i ↦
    (contDiff_apply ℝ ℝ i).comp hH
  have hh'_i : ∀ (t : ℝ) (x : Fin n → ℝ) (i : Fin n),
      h' t x i = fderiv ℝ (fun z ↦ H z i) (t, x) (1, 0) := fun t x i ↦ by
    have hg : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hdH := (hH.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t hg
    have hd_ev : HasDerivAt (fun s : ℝ ↦ H (s, x) i) (fderiv ℝ H (t, x) (1, 0) i) t :=
      (hasDerivAt_pi.mp hdH) i
    have hd_i := ((hHi_c i).differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t hg
    have heq_d : h' t x i = fderiv ℝ H (t, x) (1, 0) i := by
      exact congrFun hdH.deriv i
    exact heq_d.trans (hd_ev.unique hd_i)
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ heinzIntegral Ω (h s) ρ y) 0 t := fun t ht ↦ by
    -- Compute pointwise time derivative via Jacobi + Piola as an exact spatial divergence!
    let w : Fin n → (Fin n → ℝ) → ℝ := fun j x ↦
      Ω.indicator (fun z ↦ ∑ i : Fin n,
        Matrix.adjugate (jacMatrix (h t) z) j i * h' t z i * ρ (h t z - y)) x
    have hvan_fr : ∀ x ∈ frontier Ω, ∃ U ∈ 𝓝 x, ∀ z ∈ U, ρ (h t z - y) = 0 := fun x hx ↦ by
      obtain ⟨δ, hδ, hsub⟩ : ∃ δ : ℝ, 0 < δ ∧
          tsupport ρ ⊆ Metric.closedBall (0 : Fin n → ℝ) (r - δ) := by
        by_cases hne : (tsupport ρ).Nonempty
        · obtain ⟨z₀, hz₀, hmax⟩ := hρ.2.1.exists_isMaxOn hne continuous_norm.continuousOn
          have hlt : ‖z₀‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hρ.2.2 hz₀
          refine ⟨r - ‖z₀‖, by linarith, fun z hz ↦ ?_⟩
          have hz_le : ‖z‖ ≤ ‖z₀‖ := hmax hz
          rw [Metric.mem_closedBall, dist_zero_right]; linarith
        · exact ⟨r / 2, half_pos hr,
            by rw [Set.not_nonempty_iff_eq_empty.mp hne]; exact empty_subset _⟩
      have hopen : IsOpen {z : Fin n → ℝ | r - δ < ‖h t z - y‖} :=
        isOpen_lt continuous_const
          ((hH.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const).norm
      refine ⟨_, hopen.mem_nhds (show r - δ < ‖h t x - y‖ by linarith [hgap t ht x hx, hδ]),
        fun z hz ↦ image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have hb : ‖h t z - y‖ ≤ r - δ := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hsub hm
          have hz' : r - δ < ‖h t z - y‖ := hz
          linarith⟩
    have hht_c : ContDiff ℝ 2 (h t) := hH.comp (contDiff_const.prodMk contDiff_id)
    have hh'_c : ContDiff ℝ 1 (h' t) := by
      have heq : h' t = fun x ↦ fderiv ℝ H (t, x) (1, 0) := funext fun x ↦ by
        have hg : HasDerivAt (fun s : ℝ ↦ (s, x)) (1, 0) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
        exact ((hH.differentiable (by norm_num) (t, x)).hasFDerivAt.comp_hasDerivAt t hg).deriv
      rw [heq]
      exact ((hH.fderiv_right (m := 1) (by norm_num)).comp
        (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
    have hw_c : ∀ j : Fin n, ContDiff ℝ 1 (w j) := fun j ↦ by
      refine contDiff_iff_contDiffAt.mpr fun x ↦ ?_
      by_cases hxΩ : x ∈ Ω
      · have hev : w j =ᶠ[𝓝 x] fun z ↦ ∑ i : Fin n,
            Matrix.adjugate (jacMatrix (h t) z) j i * h' t z i * ρ (h t z - y) :=
          Filter.eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun z hz ↦ Set.indicator_of_mem hz _
        refine ContDiffAt.congr_of_eventuallyEq ?_ hev
        refine ContDiffAt.sum fun i _ ↦ ?_
        have hadj_c : ContDiff ℝ 1 (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) := by
          have heq : (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) =
              fun z ↦ ∑ σ : Equiv.Perm (Fin n),
                if σ j = i then (Equiv.Perm.sign σ : ℝ) *
                  ∏ k ∈ Finset.univ.erase j, jacMatrix (h t) z (σ k) k
                else 0 := funext fun z ↦ adjugate_apply_eq_sum_perm (jacMatrix (h t) z) i j
          rw [heq]
          refine ContDiff.sum fun σ _ ↦ ?_
          by_cases hσj : σ j = i
          · simp only [hσj, ↓reduceIte]
            exact contDiff_const.mul
              (Finset.induction_on
                (motive := fun s ↦ ContDiff ℝ 1 (fun z ↦ ∏ k ∈ s, jacMatrix (h t) z (σ k) k))
                (Finset.univ.erase j) (by simp [contDiff_const])
                fun a s ha ih ↦ by
                  have h1 : ContDiff ℝ 1
                      (fun z ↦ jacMatrix (h t) z (σ a) a * ∏ k ∈ s, jacMatrix (h t) z (σ k) k) :=
                    (jacMatrix_contDiff (m := 1) hht_c (σ a) a).mul ih
                  simpa only [Finset.prod_insert ha] using h1)
          · simp only [hσj, ↓reduceIte]; exact contDiff_const
        exact ((hadj_c.mul
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp hh'_c)).mul
          ((hρ.1.of_le (by simp)).comp ((hht_c.of_le (by norm_num)).sub contDiff_const))).contDiffAt
      · by_cases hxcl : x ∈ closure Ω
        · obtain ⟨U, hU, hvan⟩ := hvan_fr x ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
          exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem hU fun z hz ↦ by
              change w j z = 0; by_cases hzΩ : z ∈ Ω <;> simp [w, hzΩ, hvan z hz])
        · exact contDiffAt_const.congr_of_eventuallyEq
            (Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxcl) fun z hz ↦ by
              have hzΩ : z ∉ Ω := fun hm ↦ hz (subset_closure hm)
              change w j z = 0; simp [w, hzΩ])
    have hw_cs : ∀ j : Fin n, HasCompactSupport (w j) := fun j ↦
      HasCompactSupport.of_support_subset_isCompact hΩ_bdd.isCompact_closure fun x hx ↦ by
        by_contra hnot
        have : x ∉ Ω := fun hm ↦ hnot (subset_closure hm)
        exact hx (by simp [w, this])
    -- Differentiate under the integral sign via
    -- `hasDerivAt_integral_of_dominated_loc_of_deriv_le`.
    let F' : ℝ → (Fin n → ℝ) → ℝ := fun s x ↦
      Matrix.trace (Matrix.adjugate (jacMatrix (h s) x) * jacMatrix (h' s) x) * ρ (h s x - y) +
      (jacMatrix (h s) x).det * fderiv ℝ ρ (h s x - y) (h' s x)
    have hF'_c : Continuous (Function.uncurry F') := by
      have hJ_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ jacMatrix (h p.1) p.2) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by
          have heq : (fun p : ℝ × (Fin n → ℝ) ↦ jacMatrix (h p.1) p.2 i j) =
              fun p ↦ fderiv ℝ (fun z ↦ H z i) p (0, Pi.single j 1) := funext fun p ↦ by
            have hg : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 + s • Pi.single j 1))
                (0, Pi.single j 1) 0 :=
              (hasDerivAt_const 0 p.1).prodMk
                (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add p.2)
            have hL : HasDerivAt (fun s : ℝ ↦ H (p.1, p.2 + s • Pi.single j 1) i)
                (jacMatrix (h p.1) p.2 i j) 0 := by
              have hf_p : ContDiff ℝ 2 (fun z : Fin n → ℝ ↦ H (p.1, z) i) :=
                (contDiff_apply ℝ ℝ i).comp (hH.comp (contDiff_const.prodMk contDiff_id))
              have h1 : HasFDerivAt (fun z : Fin n → ℝ ↦ H (p.1, z) i)
                  (fderiv ℝ (fun z : Fin n → ℝ ↦ H (p.1, z) i) p.2)
                  (p.2 + (0 : ℝ) • Pi.single j 1) :=
                by simpa only [zero_smul, add_zero] using
                  (hf_p.differentiable (by norm_num) p.2).hasFDerivAt
              have h2 : HasDerivAt (fun s : ℝ ↦ p.2 + s • Pi.single j 1) (Pi.single j 1) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add p.2
              exact (h1.comp_hasDerivAt 0 h2).congr_deriv rfl
            have hp0 : HasFDerivAt (fun z ↦ H z i) (fderiv ℝ (fun z ↦ H z i) p)
                (p.1, p.2 + (0 : ℝ) • Pi.single j 1) :=
              by simpa only [zero_smul, add_zero] using
                ((hHi_c i).differentiable (by norm_num) p).hasFDerivAt
            have hR := hp0.comp_hasDerivAt 0 hg
            exact hL.unique hR
          rw [heq]
          exact ((hHi_c i).continuous_fderiv
            (by norm_num)).clm_apply continuous_const
      have hh'_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ h' p.1 p.2) := by
        have heq : (fun p : ℝ × (Fin n → ℝ) ↦ h' p.1 p.2) =
            fun p ↦ fderiv ℝ H p (1, 0) := funext fun p ↦ by
          have hg : HasDerivAt (fun s : ℝ ↦ (s, p.2)) (1, 0) p.1 :=
            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
          exact ((hH.differentiable (by norm_num) p).hasFDerivAt.comp_hasDerivAt p.1 hg).deriv
        rw [heq]; exact (hH.continuous_fderiv (by norm_num)).clm_apply continuous_const
      have hJ'_cont : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ jacMatrix (h' p.1) p.2) :=
        continuous_pi fun i ↦ continuous_pi fun j ↦ by
          have hh'e : (fun p : ℝ × (Fin n → ℝ) ↦ h' p.1 p.2 i) =
              fun p ↦ fderiv ℝ (fun z ↦ H z i) p (1, 0) := funext fun p ↦ hh'_i p.1 p.2 i
          have hcomp_c : ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦
              fderiv ℝ (fun z ↦ H z i) p (1, 0)) :=
            ((hHi_c i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
          have heq2 : (fun p : ℝ × (Fin n → ℝ) ↦ jacMatrix (h' p.1) p.2 i j) =
              fun p ↦ fderiv ℝ (fun q : ℝ × (Fin n → ℝ) ↦
                fderiv ℝ (fun z ↦ H z i) q (1, 0)) p (0, Pi.single j 1) := funext fun p ↦ by
            have h1 := congrFun (congrArg (fun fn ↦ fn) hh'e)
            have hg : HasDerivAt (fun s : ℝ ↦ (p.1, p.2 + s • Pi.single j 1))
                (0, Pi.single j 1) 0 :=
              (hasDerivAt_const 0 p.1).prodMk
                (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add p.2)
            have hp0 : HasFDerivAt (fun q : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ H z i) q (1, 0))
                (fderiv ℝ (fun q : ℝ × (Fin n → ℝ) ↦ fderiv ℝ (fun z ↦ H z i) q (1, 0)) p)
                (p.1, p.2 + (0 : ℝ) • Pi.single j 1) :=
              by simpa only [zero_smul, add_zero] using
                (hcomp_c.differentiable one_ne_zero p).hasFDerivAt
            have hR := hp0.comp_hasDerivAt 0 hg
            have hL : HasDerivAt (fun s : ℝ ↦ h' p.1 (p.2 + s • Pi.single j 1) i)
                (jacMatrix (h' p.1) p.2 i j) 0 := by
              have hci : ContDiff ℝ 1 (fun z ↦ h' p.1 z i) :=
                (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
                  (by
                      have heqh : (fun z ↦ h' p.1 z) = fun z ↦ fderiv ℝ H (p.1, z) (1, 0) :=
                        funext fun z ↦ by
                          have hg' : HasDerivAt (fun s : ℝ ↦ (s, z)) (1, 0) p.1 :=
                            (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 z)
                          exact ((hH.differentiable (by norm_num)
                            (p.1, z)).hasFDerivAt.comp_hasDerivAt p.1 hg').deriv
                      change ContDiff ℝ 1 (fun z ↦ h' p.1 z); rw [heqh]
                      exact ((hH.fderiv_right (m := 1) (by norm_num)).comp
                        (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const)
              have hd2 : HasDerivAt (fun s : ℝ ↦ p.2 + s • Pi.single j 1) (Pi.single j 1) 0 := by
                simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add p.2
              have hx0 : HasFDerivAt (fun z ↦ h' p.1 z i) (fderiv ℝ (fun z ↦ h' p.1 z i) p.2)
                  (p.2 + (0 : ℝ) • Pi.single j 1) :=
                by simpa only [zero_smul, add_zero] using
                  (hci.differentiable one_ne_zero p.2).hasFDerivAt
              exact hx0.comp_hasDerivAt 0 hd2
            have heq_f : (fun s : ℝ ↦ h' p.1 (p.2 + s • Pi.single j 1) i) =
                fun s : ℝ ↦ fderiv ℝ (fun z ↦ H z i) (p.1, p.2 + s • Pi.single j 1) (1, 0) :=
              funext fun s ↦ hh'_i p.1 (p.2 + s • Pi.single j 1) i
            rw [heq_f] at hL
            exact hL.unique hR
          rw [heq2]; exact (hcomp_c.continuous_fderiv one_ne_zero).clm_apply continuous_const
      have hdet_c : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ (jacMatrix (h p.1) p.2).det) :=
        continuous_matrix_det fun i j ↦
          (continuous_apply j).comp ((continuous_apply i).comp hJ_cont)
      have hadj_c :
          Continuous (fun p : ℝ × (Fin n → ℝ) ↦ Matrix.adjugate (jacMatrix (h p.1) p.2)) :=
        continuous_pi fun j ↦ continuous_pi fun i ↦ by
          have heq : (fun p : ℝ × (Fin n → ℝ) ↦ Matrix.adjugate (jacMatrix (h p.1) p.2) j i) =
              fun p ↦ ∑ σ : Equiv.Perm (Fin n),
                if σ j = i then (Equiv.Perm.sign σ : ℝ) *
                  ∏ k ∈ Finset.univ.erase j, jacMatrix (h p.1) p.2 (σ k) k
                else 0 := funext fun p ↦ adjugate_apply_eq_sum_perm (jacMatrix (h p.1) p.2) i j
          rw [heq]
          exact continuous_finsetSum _ fun σ _ ↦ by
            by_cases hσj : σ j = i
            · simp only [hσj, ↓reduceIte]
              exact continuous_const.mul (continuous_finsetProd _ fun k _ ↦
                (continuous_apply k).comp ((continuous_apply (σ k)).comp hJ_cont))
            · simp only [hσj, ↓reduceIte]; exact continuous_const
      have htr_c : Continuous (fun p : ℝ × (Fin n → ℝ) ↦
          Matrix.trace (Matrix.adjugate (jacMatrix (h p.1) p.2) * jacMatrix (h' p.1) p.2)) := by
        have : (fun p : ℝ × (Fin n → ℝ) ↦
            Matrix.trace (Matrix.adjugate (jacMatrix (h p.1) p.2) * jacMatrix (h' p.1) p.2)) =
            fun p ↦ ∑ j : Fin n, ∑ i : Fin n,
              Matrix.adjugate (jacMatrix (h p.1) p.2) j i * jacMatrix (h' p.1) p.2 i j :=
          funext fun p ↦ by simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
        rw [this]
        exact continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun i _ ↦
          (((continuous_apply i).comp ((continuous_apply j).comp hadj_c)).mul
            ((continuous_apply j).comp ((continuous_apply i).comp hJ'_cont)))
      exact (htr_c.mul (hρ.1.continuous.comp (hH.continuous.sub continuous_const))).add
        (hdet_c.mul (((hρ.1.continuous_fderiv (by simp)).comp
          (hH.continuous.sub continuous_const)).clm_apply hh'_cont))
    have hK_c : IsCompact (Icc (t - 1) (t + 1) ×ˢ closure Ω) :=
      isCompact_Icc.prod hΩ_bdd.isCompact_closure
    obtain ⟨M, hM⟩ := hK_c.exists_bound_of_continuousOn hF'_c.continuousOn
    have hpt_d : ∀ x ∈ Ω, ∀ s ∈ Metric.ball t 1,
        HasDerivAt (fun u : ℝ ↦ (jacMatrix (h u) x).det * ρ (h u x - y)) (F' s x) s :=
      fun x _ s _ ↦ by
        have hJ_d : ∀ i j : Fin n,
            HasDerivAt (fun u : ℝ ↦ jacMatrix (h u) x i j) (jacMatrix (h' s) x i j) s :=
          fun i j ↦ by
            have hcomp_c : ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦
                fderiv ℝ (fun z ↦ H z i) p (0, Pi.single j 1)) :=
              ((hHi_c i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
            have hsym := ((hHi_c i).contDiffAt
              (x := (s, x))).isSymmSndFDerivAt (by simp)
            have hg1 : HasDerivAt (fun u : ℝ ↦ (u, x)) (1, 0) s :=
              (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
            have hd1 :=
              (hcomp_c.differentiable one_ne_zero (s, x)).hasFDerivAt.comp_hasDerivAt s hg1
            have heq_l : (fun u : ℝ ↦ jacMatrix (h u) x i j) =
                fun u : ℝ ↦ fderiv ℝ (fun z ↦ H z i) (u, x) (0, Pi.single j 1) :=
              funext fun u ↦ by
                have hg : HasDerivAt (fun r : ℝ ↦ (u, x + r • Pi.single j 1))
                    (0, Pi.single j 1) 0 :=
                  (hasDerivAt_const 0 u).prodMk
                    (by simpa using
                      ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add x)
                have hp0 : HasFDerivAt (fun z ↦ H z i) (fderiv ℝ (fun z ↦ H z i) (u, x))
                    (u, x + (0 : ℝ) • Pi.single j 1) :=
                  by simpa only [zero_smul, add_zero] using
                    ((hHi_c i).differentiable (by norm_num) (u, x)).hasFDerivAt
                have hR := hp0.comp_hasDerivAt 0 hg
                have hcu : ContDiff ℝ 2 (fun z ↦ H (u, z) i) :=
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
                    (hH.comp (contDiff_const.prodMk contDiff_id))
                have hx0 : HasFDerivAt (fun z ↦ H (u, z) i) (fderiv ℝ (fun z ↦ H (u, z) i) x)
                    (x + (0 : ℝ) • Pi.single j 1) :=
                  by simpa only [zero_smul, add_zero] using
                    (hcu.differentiable (by norm_num) x).hasFDerivAt
                have hd0 : HasDerivAt (fun r : ℝ ↦ x + r • Pi.single j 1) (Pi.single j 1) 0 :=
                  by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add x
                have hL := hx0.comp_hasDerivAt 0 hd0
                exact hL.unique hR
            have hclap : ∀ (v₁ v₂ : ℝ × (Fin n → ℝ)),
                fderiv ℝ (fun p ↦ fderiv ℝ (fun z ↦ H z i) p v₁) (s, x) v₂ =
                  fderiv ℝ (fderiv ℝ (fun z ↦ H z i)) (s, x) v₂ v₁ := fun v₁ v₂ ↦ by
              have hfd := ((hHi_c i).fderiv_right (m := 1) (by norm_num)).differentiable
                one_ne_zero (s, x)
              have hc := (hfd.hasFDerivAt.clm_apply (hasFDerivAt_const v₁ (s, x))).fderiv
              change (fderiv ℝ (fun p ↦ fderiv ℝ (fun z ↦ H z i) p v₁) (s, x)) v₂ = _
              rw [hc]; simp
            have hRHS_eq : jacMatrix (h' s) x i j =
                fderiv ℝ (fun p ↦ fderiv ℝ (fun z ↦ H z i) p (1, 0)) (s, x) (0, Pi.single j 1) := by
              have hc1 : ContDiff ℝ 1 (fun p : ℝ × (Fin n → ℝ) ↦
                  fderiv ℝ (fun z ↦ H z i) p (1, 0)) :=
                ((hHi_c i).fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
              have hg : HasDerivAt (fun r : ℝ ↦ (s, x + r • Pi.single j 1))
                  (0, Pi.single j 1) 0 :=
                (hasDerivAt_const 0 s).prodMk
                  (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add x)
              have hp0 : HasFDerivAt (fun p ↦ fderiv ℝ (fun z ↦ H z i) p (1, 0))
                  (fderiv ℝ (fun p ↦ fderiv ℝ (fun z ↦ H z i) p (1, 0)) (s, x))
                  (s, x + (0 : ℝ) • Pi.single j 1) :=
                by simpa only [zero_smul, add_zero] using
                  (hc1.differentiable one_ne_zero (s, x)).hasFDerivAt
              have hR := hp0.comp_hasDerivAt 0 hg
              have hL : HasDerivAt (fun r : ℝ ↦ fderiv ℝ (fun z ↦ H z i)
                  (s, x + r • Pi.single j 1) (1, 0)) (jacMatrix (h' s) x i j) 0 := by
                have heq_s : (fun r : ℝ ↦ fderiv ℝ (fun z ↦ H z i)
                    (s, x + r • Pi.single j 1) (1, 0)) =
                    fun r : ℝ ↦ h' s (x + r • Pi.single j 1) i := funext fun r ↦ by
                  exact (hh'_i s (x + r • Pi.single j 1) i).symm
                rw [heq_s]
                have hh's_c : ContDiff ℝ 1 (h' s) := by
                  have heq' : h' s = fun z ↦ fderiv ℝ H (s, z) (1, 0) := funext fun z ↦ by
                    have hg' : HasDerivAt (fun u : ℝ ↦ (u, z)) (1, 0) s :=
                      (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
                    exact ((hH.differentiable (by norm_num) (s, z)).hasFDerivAt.comp_hasDerivAt
                      s hg').deriv
                  rw [heq']
                  exact ((hH.fderiv_right (m := 1) (by norm_num)).comp
                    (contDiff_const.prodMk contDiff_id)).clm_apply contDiff_const
                have hci : ContDiff ℝ 1 (fun z ↦ h' s z i) :=
                  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
                    hh's_c
                have hx0 : HasFDerivAt (fun z ↦ h' s z i) (fderiv ℝ (fun z ↦ h' s z i) x)
                    (x + (0 : ℝ) • Pi.single j 1) :=
                  by simpa only [zero_smul, add_zero] using
                    (hci.differentiable one_ne_zero x).hasFDerivAt
                have hd0 : HasDerivAt (fun r : ℝ ↦ x + r • Pi.single j 1) (Pi.single j 1) 0 :=
                  by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single j 1)).const_add x
                exact hx0.comp_hasDerivAt 0 hd0
              exact hL.unique hR
            rw [heq_l]
            refine hd1.congr_deriv ?_
            rw [hRHS_eq, hclap (0, Pi.single j 1) (1, 0), hclap (1, 0) (0, Pi.single j 1),
              hsym.eq (1, 0) (0, Pi.single j 1)]
        have hdet_d := hasDerivAt_matrix_det (A := fun u ↦ jacMatrix (h u) x)
          (A' := fun u ↦ jacMatrix (h' u) x) hJ_d
        have hρ_d : HasDerivAt (fun u : ℝ ↦ ρ (h u x - y)) (fderiv ℝ ρ (h s x - y) (h' s x)) s := by
          have hg : HasDerivAt (fun u : ℝ ↦ (u, x)) (1, 0) s :=
            (hasDerivAt_id s).prodMk (hasDerivAt_const s x)
          have hhu : HasDerivAt (fun u : ℝ ↦ h u x - y) (h' s x) s := by
            have := ((hH.differentiable (by norm_num) (s, x)).hasFDerivAt.comp_hasDerivAt s hg)
            exact (this.sub_const y).congr_deriv this.deriv.symm
          exact (hρ.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt s hhu
        exact (hdet_d.mul hρ_d).congr_deriv (by dsimp [F'])
    have hd_int := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict Ω) (F := fun s x ↦ (jacMatrix (h s) x).det * ρ (h s x - y))
      (F' := F') (s := Metric.ball t 1) (x₀ := t) (bound := fun _ ↦ max M 0)
      (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))
      (Eventually.of_forall fun s ↦ by
        exact ((continuous_matrix_det fun i j ↦
          (jacMatrix_contDiff (m := 1)
            (hH.comp (contDiff_const.prodMk contDiff_id)) i j).continuous).mul
          (hρ.1.continuous.comp
            ((hH.continuous.comp (continuous_const.prodMk continuous_id)).sub continuous_const))
          ).aestronglyMeasurable.restrict)
      (((continuous_matrix_det fun i j ↦
          (jacMatrix_contDiff (m := 1) hht_c i j).continuous).mul
        (hρ.1.continuous.comp (hht_c.continuous.sub continuous_const))
        ).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure |>.mono_set subset_closure)
      ((hF'_c.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable.restrict)
      ((ae_restrict_mem hΩ_open.measurableSet).mono fun x hx s hs ↦ by
        have hs' : s ∈ Icc (t - 1) (t + 1) := by
          have : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs
          exact ⟨by linarith [(abs_lt.mp this).1], by linarith [(abs_lt.mp this).2]⟩
        exact (hM (s, x) ⟨hs', subset_closure hx⟩).trans (le_max_left _ _))
      (integrableOn_const hΩ_bdd.measure_lt_top.ne)
      ((ae_restrict_mem hΩ_open.measurableSet).mono fun x hx s hs ↦ hpt_d x hx s hs)
    -- Show `∫_Ω F' t x = ∫ ∑_j ∂_j (w j) x = 0`!
    have hdiv_eq : ∀ x : Fin n → ℝ, ∑ j : Fin n, fderiv ℝ (w j) x (Pi.single j 1) =
        Ω.indicator (F' t) x := fun x ↦ by
      by_cases hxΩ : x ∈ Ω
      · rw [Set.indicator_of_mem hxΩ]
        have hfd_w : ∀ j : Fin n, fderiv ℝ (w j) x (Pi.single j 1) =
            ∑ i : Fin n, (
              fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) x (Pi.single j 1) *
                h' t x i * ρ (h t x - y) +
              Matrix.adjugate (jacMatrix (h t) x) j i * jacMatrix (h' t) x i j * ρ (h t x - y) +
              Matrix.adjugate (jacMatrix (h t) x) j i * h' t x i *
                fderiv ℝ (fun z ↦ ρ (h t z - y)) x (Pi.single j 1)) := fun j ↦ by
          have hev : w j =ᶠ[𝓝 x] fun z ↦ ∑ i : Fin n,
              Matrix.adjugate (jacMatrix (h t) z) j i * h' t z i * ρ (h t z - y) :=
            Filter.eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun z hz ↦ Set.indicator_of_mem hz _
          rw [hev.fderiv_eq, fderiv_fun_sum fun i _ ↦ by
            have ha : DifferentiableAt ℝ (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) x := by
              have heq : (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) =
                  fun z ↦ ∑ σ : Equiv.Perm (Fin n),
                    if σ j = i then (Equiv.Perm.sign σ : ℝ) *
                      ∏ k ∈ Finset.univ.erase j, jacMatrix (h t) z (σ k) k
                    else 0 := funext fun z ↦ adjugate_apply_eq_sum_perm (jacMatrix (h t) z) i j
              rw [heq]; refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
              by_cases hσj : σ j = i
              · simp only [hσj, ↓reduceIte]
                exact ((Finset.induction_on
                (motive := fun s ↦
                  DifferentiableAt ℝ (fun z ↦ ∏ k ∈ s, jacMatrix (h t) z (σ k) k) x)
                (Finset.univ.erase j) (by simp [differentiableAt_const])
                fun a s ha ih ↦ by
                  have h1 : DifferentiableAt ℝ
                      (fun z ↦ jacMatrix (h t) z (σ a) a * ∏ k ∈ s, jacMatrix (h t) z (σ k) k) x :=
                    ((jacMatrix_contDiff (m := 1) hht_c (σ a) a).differentiable
                      one_ne_zero x).mul ih
                  simpa only [Finset.prod_insert ha] using h1)).const_mul _
              · simp only [hσj, ↓reduceIte]; exact differentiableAt_const 0
            have hb : DifferentiableAt ℝ (fun z ↦ h' t z i) x :=
              ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
                hh'_c).differentiable
                one_ne_zero x
            have hc : DifferentiableAt ℝ (fun z ↦ ρ (h t z - y)) x :=
              (hρ.1.differentiable (by simp) _).comp x
                ((hht_c.differentiable (by norm_num) x).sub_const y)
            exact (ha.mul hb).mul hc]
          rw [sum_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have ha : DifferentiableAt ℝ (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) x := by
            have heq : (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) =
                fun z ↦ ∑ σ : Equiv.Perm (Fin n),
                  if σ j = i then (Equiv.Perm.sign σ : ℝ) *
                    ∏ k ∈ Finset.univ.erase j, jacMatrix (h t) z (σ k) k
                  else 0 := funext fun z ↦ adjugate_apply_eq_sum_perm (jacMatrix (h t) z) i j
            rw [heq]; refine DifferentiableAt.fun_sum fun σ _ ↦ ?_
            by_cases hσj : σ j = i
            · simp only [hσj, ↓reduceIte]
              exact ((Finset.induction_on
                (motive := fun s ↦
                  DifferentiableAt ℝ (fun z ↦ ∏ k ∈ s, jacMatrix (h t) z (σ k) k) x)
                (Finset.univ.erase j) (by simp [differentiableAt_const])
                fun a s ha ih ↦ by
                  have h1 : DifferentiableAt ℝ
                      (fun z ↦ jacMatrix (h t) z (σ a) a * ∏ k ∈ s, jacMatrix (h t) z (σ k) k) x :=
                    ((jacMatrix_contDiff (m := 1) hht_c (σ a) a).differentiable
                      one_ne_zero x).mul ih
                  simpa only [Finset.prod_insert ha] using h1)).const_mul _
            · simp only [hσj, ↓reduceIte]; exact differentiableAt_const 0
          have hb : DifferentiableAt ℝ (fun z ↦ h' t z i) x :=
            ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) i).contDiff.comp
              hh'_c).differentiable one_ne_zero x
          have hc : DifferentiableAt ℝ (fun z ↦ ρ (h t z - y)) x :=
            (hρ.1.differentiable (by simp) _).comp x
              ((hht_c.differentiable (by norm_num) x).sub_const y)
          have hmul : fderiv ℝ (fun z ↦
              (Matrix.adjugate (jacMatrix (h t) z) j i * h' t z i) * ρ (h t z - y)) x =
              (Matrix.adjugate (jacMatrix (h t) x) j i * h' t x i) •
                fderiv ℝ (fun z ↦ ρ (h t z - y)) x +
                ρ (h t x - y) • (Matrix.adjugate (jacMatrix (h t) x) j i •
                  fderiv ℝ (fun z ↦ h' t z i) x +
                  h' t x i • fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) x) :=
            ((ha.hasFDerivAt.mul hb.hasFDerivAt).mul hc.hasFDerivAt).fderiv
          rw [hmul]
          simp [jacMatrix]; ring
        simp_rw [hfd_w]
        rw [Finset.sum_comm]
        have ht1 : ∑ i : Fin n, ∑ j : Fin n,
            fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) x (Pi.single j 1) *
              h' t x i * ρ (h t x - y) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ by
            have : ∑ j : Fin n,
                fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) x (Pi.single j 1) *
                  h' t x i * ρ (h t x - y) =
                (∑ j : Fin n,
                  fderiv ℝ (fun z ↦ Matrix.adjugate (jacMatrix (h t) z) j i) x (Pi.single j 1)) *
                  (h' t x i * ρ (h t x - y)) := by
              rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring
            rw [this, piola_cofactor_div_zero hht_c i x, zero_mul]
        have ht2 : ∑ i : Fin n, ∑ j : Fin n,
            Matrix.adjugate (jacMatrix (h t) x) j i * jacMatrix (h' t) x i j * ρ (h t x - y) =
            Matrix.trace (Matrix.adjugate (jacMatrix (h t) x) * jacMatrix (h' t) x) *
              ρ (h t x - y) := by
          rw [Finset.sum_comm, Matrix.trace, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
        have ht3 : ∑ i : Fin n, ∑ j : Fin n,
            Matrix.adjugate (jacMatrix (h t) x) j i * h' t x i *
              fderiv ℝ (fun z ↦ ρ (h t z - y)) x (Pi.single j 1) =
            (jacMatrix (h t) x).det * fderiv ℝ ρ (h t x - y) (h' t x) := by
          have hch : ∀ j : Fin n, fderiv ℝ (fun z ↦ ρ (h t z - y)) x (Pi.single j 1) =
              ∑ m : Fin n, fderiv ℝ ρ (h t x - y) (Pi.single m 1) * jacMatrix (h t) x m j :=
            fun j ↦ by
              have ha := (hρ.1.differentiable (by simp) _).hasFDerivAt.comp x
                ((hht_c.differentiable (by norm_num) x).hasFDerivAt.sub_const y)
              have hfa : fderiv ℝ (fun z ↦ ρ (h t z - y)) x =
                  (fderiv ℝ ρ (h t x - y)).comp (fderiv ℝ (h t) x) := ha.fderiv
              rw [hfa, ContinuousLinearMap.comp_apply,
                ← jacMatrix_mulVec (hht_c.differentiable (by norm_num) x)]
              have hv : (jacMatrix (h t) x).mulVec (Pi.single j 1) =
                  ∑ m : Fin n, jacMatrix (h t) x m j • Pi.single m 1 := by
                ext k; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
              rw [hv, map_sum]
              exact Finset.sum_congr rfl fun m _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
          have hmul_adj : ∀ m i : Fin n,
              ∑ j : Fin n, Matrix.adjugate (jacMatrix (h t) x) j i * jacMatrix (h t) x m j =
                if m = i then (jacMatrix (h t) x).det else 0 := fun m i ↦ by
            have := congrFun (congrFun (Matrix.mul_adjugate (jacMatrix (h t) x)) m) i
            simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
              mul_ite, mul_one, mul_zero] at this
            rw [← this]; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
          simp_rw [hch, Finset.mul_sum]
          have hre : ∑ i : Fin n, ∑ j : Fin n, ∑ m : Fin n,
              Matrix.adjugate (jacMatrix (h t) x) j i * h' t x i *
                (fderiv ℝ ρ (h t x - y) (Pi.single m 1) * jacMatrix (h t) x m j) =
              ∑ i : Fin n, ∑ m : Fin n, h' t x i * fderiv ℝ ρ (h t x - y) (Pi.single m 1) *
                (if m = i then (jacMatrix (h t) x).det else 0) :=
            Finset.sum_congr rfl fun i _ ↦ by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun m _ ↦ ?_
              rw [← hmul_adj m i, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ ↦ by ring
          rw [hre]
          have hexp : fderiv ℝ ρ (h t x - y) (h' t x) =
              ∑ i : Fin n, h' t x i * fderiv ℝ ρ (h t x - y) (Pi.single i 1) := by
            have : h' t x = ∑ i : Fin n, h' t x i • Pi.single i 1 := by
              ext k; simp [Pi.single_apply]
            conv_lhs => rw [this]
            rw [map_sum]
            exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
          rw [hexp, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by simp; ring
        simp_rw [Finset.sum_add_distrib]
        rw [ht1, ht2, ht3, zero_add]
      · rw [Set.indicator_of_notMem hxΩ]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        by_cases hxcl : x ∈ closure Ω
        · obtain ⟨U, hU, hvan⟩ := hvan_fr x ⟨hxcl, by rwa [hΩ_open.interior_eq]⟩
          have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem hU fun z hz ↦ by
              by_cases hzΩ : z ∈ Ω <;> simp [w, hzΩ, hvan z hz]
          rw [hev.fderiv_eq, fderiv_const_apply]; simp
        · have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
            Filter.eventually_of_mem (isClosed_closure.isOpen_compl.mem_nhds hxcl) fun z hz ↦ by
              have : z ∉ Ω := fun hm ↦ hz (subset_closure hm)
              simp [w, this]
          rw [hev.fderiv_eq, fderiv_const_apply]; simp
    have hsum0 : ∫ x in Ω, F' t x = 0 := by
      rw [← integral_indicator hΩ_open.measurableSet,
        ← integral_congr_ae (Eventually.of_forall hdiv_eq)]
      rw [integral_finsetSum _ fun j _ ↦
        ((hw_c j).continuous_fderiv one_ne_zero |>.clm_apply continuous_const
          ).integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact (hw_cs j).isCompact fun x hx ↦ by
              by_contra hnot
              have hev : w j =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) :=
                Filter.eventually_of_mem ((hw_cs j).isClosed.isOpen_compl.mem_nhds hnot)
                  fun z hz ↦ image_eq_zero_of_notMem_tsupport hz
              exact hx (by dsimp only; rw [hev.fderiv_eq, fderiv_const_apply]; simp))]
      exact Finset.sum_eq_zero fun j _ ↦ integral_partial_eq_zero (hw_c j) (hw_cs j) j
    rw [hsum0] at hd_int
    exact hd_int.2
  by_contra hne
  have hsub : heinzIntegral Ω (h 1) ρ y - heinzIntegral Ω (h 0) ρ y ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hne)
  obtain ⟨c, hc, hslope⟩ := exists_deriv_eq_slope (fun t : ℝ ↦ heinzIntegral Ω (h t) ρ y)
    zero_lt_one (fun t ht ↦ (hzero t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hzero t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
  rw [(hzero c (Ioo_subset_Icc_self hc)).deriv, sub_zero, div_one] at hslope
  exact hsub hslope.symm

/-- **Smooth Mollification Approximation** of any continuous map `f` on a compact set
`K ⊆ Fin n → ℝ`. -/
lemma exists_contDiff_approx_on_compact {n m : ℕ} {K : Set (Fin n → ℝ)} (hK : IsCompact K)
    {f : (Fin n → ℝ) → (Fin m → ℝ)} (hf : ContinuousOn f K) {ε : ℝ} (hε : 0 < ε) :
    ∃ g : (Fin n → ℝ) → (Fin m → ℝ), ContDiff ℝ (⊤ : ℕ∞) g ∧ ∀ x ∈ K, ‖g x - f x‖ < ε := by
  -- Use Stone–Weierstrass or simply extend `f` to a compactly supported continuous map via Tietze
  -- and mollify! Here `ContinuousOn.exists_mem_nhds` + finite bump partition of unity is 12 lines!
  have hloc : ∀ x ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ z ∈ K, ‖z - x‖ < r → ‖f z - f x‖ < ε := fun x hx ↦ by
    obtain ⟨r, hr, hbd⟩ := Metric.continuousWithinAt_iff.mp (hf x hx) ε hε
    exact ⟨r, hr, fun z hz hzx ↦ by
      simpa [dist_eq_norm] using hbd hz (by simpa [dist_eq_norm] using hzx)⟩
  choose rx hrx hbd using hloc
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : K ↦ Metric.ball x.1 (rx x.1 x.2))
    (fun _ ↦ Metric.isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrx x hx)⟩)
  by_cases hne : t.Nonempty
  · let χ : K → (Fin n → ℝ) → ℝ := fun x z ↦
      (⟨rx x.1 x.2 / 2, rx x.1 x.2, half_pos (hrx x.1 x.2), half_lt_self (hrx x.1 x.2)⟩ :
        ContDiffBump x.1) z
    have hχ_c : ∀ x : K, ContDiff ℝ (⊤ : ℕ∞) (χ x) := fun x ↦ (ContDiffBump.contDiff _)
    have hsum_pos : ∀ z ∈ K, 0 < ∑ x ∈ t, χ x z := fun z hz ↦ by
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hz)
      have hpos_x : 0 < χ x z := by
        dsimp [χ]
        exact ContDiffBump.pos_of_mem_ball _ hzx
      exact Finset.sum_pos' (fun y _ ↦ ContDiffBump.nonneg _) ⟨x, hx, hpos_x⟩
    -- Use `max (∑ χ) 0`? Better: pick `η : ℝ` = minimum of `∑ χ` on compact `K`, add `η`?
    -- Wait: `(∑ χ x z)⁻¹` is `C^∞` on a neighborhood of `K`, so multiply by a smooth cutoff `ψ`
    -- equal to `1` on `K` and `0` outside `{∑ χ > 0}`!
    let den : (Fin n → ℝ) → ℝ := fun z ↦ ∑ x ∈ t, χ x z
    have hden_c : ContDiff ℝ (⊤ : ℕ∞) den := ContDiff.sum fun x _ ↦ hχ_c x
    obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn
      (let ⟨x, hx⟩ := hne; ⟨x.1, x.2⟩) hden_c.continuous.continuousOn
    -- Actually `s := K` with `hK` might contain `x.1` where `∑ χ > 0`.
    let U : Set (Fin n → ℝ) := {z | 0 < den z}
    have hU_open : IsOpen U := isOpen_lt continuous_const hden_c.continuous
    have hK_sub_U : K ⊆ U := fun z hz ↦ hsum_pos z hz
    -- Build smooth cutoff `σ = 1 - ∏ (1 - σ_x)` equal to `1` on `K` with `tsupport σ ⊆ U`!
    have hloc_σ : ∀ z ∈ K, ∃ τ : (Fin n → ℝ) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) τ ∧ tsupport τ ⊆ U ∧ (∀ w, 0 ≤ τ w ∧ τ w ≤ 1) ∧
          ∃ V : Set (Fin n → ℝ), IsOpen V ∧ z ∈ V ∧ ∀ w ∈ V, τ w = 1 := fun z hz ↦ by
      obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hU_open z (hK_sub_U hz)
      let η : ContDiffBump z := ⟨r₀ / 4, r₀ / 2, by positivity, by linarith⟩
      refine ⟨η, η.contDiff, ?_, fun w ↦ ⟨η.nonneg, η.le_one⟩,
        Metric.ball z (r₀ / 4), Metric.isOpen_ball, Metric.mem_ball_self (by positivity),
        fun w hw ↦ η.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)⟩
      refine (closure_minimal (fun w hw ↦ ?_) Metric.isClosed_closedBall).trans
        ((Metric.closedBall_subset_ball (by linarith : r₀ / 2 < r₀)).trans hball)
      by_contra hnot
      rw [Metric.mem_closedBall, not_le] at hnot
      exact hw (η.zero_of_le_dist hnot.le)
    choose τ hτ_c hτ_supp hτ_bd V hV_o hV_m hτ_1 using hloc_σ
    obtain ⟨s₀, hs₀⟩ := hK.elim_finite_subcover (fun z : K ↦ V z.1 z.2)
      (fun z ↦ hV_o z.1 z.2) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hV_m z hz⟩)
    let σ : (Fin n → ℝ) → ℝ := fun w ↦ 1 - ∏ z ∈ s₀, (1 - τ z.1 z.2 w)
    have hσ_c : ContDiff ℝ (⊤ : ℕ∞) σ :=
      contDiff_const.sub (Finset.induction_on
        (motive := fun s ↦ ContDiff ℝ (⊤ : ℕ∞) (fun w ↦ ∏ z ∈ s, (1 - τ z.1 z.2 w)))
        s₀ (by simp [contDiff_const]) fun a s ha ih ↦ by
          have h1 : ContDiff ℝ (⊤ : ℕ∞)
              (fun w ↦ (1 - τ a.1 a.2 w) * ∏ z ∈ s, (1 - τ z.1 z.2 w)) :=
            (contDiff_const.sub (hτ_c a.1 a.2)).mul ih
          simpa only [Finset.prod_insert ha] using h1)
    have hσ_1 : ∀ w ∈ K, σ w = 1 := fun w hw ↦ by
      obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp (hs₀ hw)
      dsimp only [σ]
      have h0 : ∏ z' ∈ s₀, (1 - τ z'.1 z'.2 w) = 0 :=
        Finset.prod_eq_zero hz (by rw [hτ_1 z.1 z.2 w hwz, sub_self])
      rw [h0, sub_zero]
    have hσ_supp : tsupport σ ⊆ U := by
      have hsub : Function.support σ ⊆ ⋃ z ∈ s₀, tsupport (τ z.1 z.2) := fun w hw ↦ by
        by_contra hnot
        apply hw; dsimp only [σ]
        have h1 : ∏ z ∈ s₀, (1 - τ z.1 z.2 w) = 1 := Finset.prod_eq_one fun z hz ↦ by
          have hnz : w ∉ tsupport (τ z.1 z.2) := fun hm ↦ hnot (mem_iUnion₂.mpr ⟨z, hz, hm⟩)
          rw [image_eq_zero_of_notMem_tsupport hnz, sub_zero]
        rw [h1, sub_self]
      have hcl : IsClosed (⋃ z ∈ s₀, tsupport (τ z.1 z.2)) :=
        s₀.finite_toSet.isClosed_biUnion fun z _ ↦ isClosed_tsupport _
      exact (closure_minimal hsub hcl).trans
        (iUnion₂_subset fun z _ ↦ hτ_supp z.1 z.2)
    let g : (Fin n → ℝ) → (Fin m → ℝ) := fun z ↦
      σ z • ((den z)⁻¹ • ∑ x ∈ t, χ x z • f x.1)
    have hg_c : ContDiff ℝ (⊤ : ℕ∞) g := by
      refine contDiff_iff_contDiffAt.mpr fun z ↦ ?_
      by_cases hz : z ∈ U
      · exact (hσ_c.contDiffAt.smul
          ((hden_c.contDiffAt.inv (hU_open.mem_nhds hz |> fun _ ↦ hz.ne')).smul
            (ContDiff.sum fun x _ ↦ (hχ_c x).smul contDiff_const).contDiffAt))
      · have hnot : z ∉ tsupport σ := fun hm ↦ hz (hσ_supp hm)
        exact contDiffAt_const.congr_of_eventuallyEq
          (Filter.eventually_of_mem ((isClosed_tsupport σ).isOpen_compl.mem_nhds hnot)
            fun w hw ↦ by change g w = 0; simp [g, image_eq_zero_of_notMem_tsupport hw])
    refine ⟨g, hg_c, fun z hz ↦ ?_⟩
    have hσz : σ z = 1 := hσ_1 z hz
    have hdz : 0 < den z := hsum_pos z hz
    have hrew : g z - f z = (den z)⁻¹ • ∑ x ∈ t, χ x z • (f x.1 - f z) := by
      simp only [g, hσz, one_smul, smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul]
      have : (den z)⁻¹ • (den z • f z) = f z := by
        rw [smul_smul, inv_mul_cancel₀ hdz.ne', one_smul]
      rw [this]
    rw [hrew, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hdz.le)]
    have hlt_sum : ‖∑ x ∈ t, χ x z • (f x.1 - f z)‖ < den z * ε := by
      calc ‖∑ x ∈ t, χ x z • (f x.1 - f z)‖
          ≤ ∑ x ∈ t, ‖χ x z • (f x.1 - f z)‖ := norm_sum_le _ _
        _ = ∑ x ∈ t, χ x z * ‖f x.1 - f z‖ :=
            Finset.sum_congr rfl fun x _ ↦ by
              rw [norm_smul, Real.norm_of_nonneg (ContDiffBump.nonneg _)]
        _ < ∑ x ∈ t, χ x z * ε := by
            refine Finset.sum_lt_sum (fun x _ ↦ ?_) ?_
            · by_cases hpos : 0 < χ x z
              · have hball : dist z x.1 < rx x.1 x.2 := by
                  by_contra hge; push Not at hge
                  have hb : (⟨rx x.1 x.2 / 2, rx x.1 x.2, half_pos (hrx x.1 x.2),
                      half_lt_self (hrx x.1 x.2)⟩ : ContDiffBump x.1) z = 0 :=
                    ContDiffBump.zero_of_le_dist _ hge
                  exact hpos.ne' hb
                exact mul_le_mul_of_nonneg_left
                  (by rw [norm_sub_rev]; exact (hbd x.1 x.2 z hz
                    (by simpa [dist_eq_norm] using hball)).le) hpos.le
              · have hz0 : χ x z = 0 := le_antisymm (not_lt.mp hpos) (ContDiffBump.nonneg _)
                simp [hz0]
            · obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (ht hz)
              have hpos_x : 0 < χ x z := ContDiffBump.pos_of_mem_ball _ hzx
              refine ⟨x, hx, mul_lt_mul_of_pos_left ?_ hpos_x⟩
              rw [norm_sub_rev]
              exact hbd x.1 x.2 z hz (by simpa [dist_eq_norm] using hzx)
        _ = den z * ε := (Finset.sum_mul _ _ _).symm
    exact (mul_lt_mul_of_pos_left hlt_sum (inv_pos.mpr hdz)).trans_eq
      (by field_simp [hdz.ne'])
  · refine ⟨0, contDiff_const, fun z hz ↦ ?_⟩
    obtain ⟨x, hx, _⟩ := mem_iUnion₂.mp (ht hz)
    exact absurd ⟨x, hx⟩ hne

/-- **Dimension Reduction (Product with Identity)**:
for `g (x, v) = (f x, v)` on `Fin k → ℝ × Fin m → ℝ`, the Heinz integral on `Ω` equals the
Heinz integral of `f` on `Ω₁` whenever
`Ω ∩ (supp (ρ₁ (f · - y₁)) × supp (ρ₂ (· - y₂))) = Ω₁ × ...`. -/
theorem heinz_integral_prod_id {k m : ℕ} {Ω : Set (Fin (k + m) → ℝ)}
    {Ω₁ : Set (Fin k → ℝ)} {Ω₂ : Set (Fin m → ℝ)}
    {f : (Fin k → ℝ) → (Fin k → ℝ)}
    {ρ₁ : (Fin k → ℝ) → ℝ} {ρ₂ : (Fin m → ℝ) → ℝ}
    {y₁ : Fin k → ℝ}
    (hf : ContDiff ℝ 2 f)
    (hΩ_open : IsOpen Ω)
    (hΩ₁_open : IsOpen Ω₁) (_hΩ₂_open : IsOpen Ω₂)
    (_hρ₁_c : ContDiff ℝ (⊤ : ℕ∞) ρ₁) (_hρ₂_c : ContDiff ℝ (⊤ : ℕ∞) ρ₂)
    (_hρ₁_cs : HasCompactSupport ρ₁) (_hρ₂_cs : HasCompactSupport ρ₂)
    (hρ₂_int : ∫ v : Fin m → ℝ, ρ₂ v = 1)
    (hprod_eq : ∀ (x : Fin k → ℝ) (v : Fin m → ℝ),
      ρ₁ (f x - y₁) ≠ 0 → ρ₂ v ≠ 0 → (Fin.append x v ∈ Ω ↔ x ∈ Ω₁ ∧ v ∈ Ω₂))
    (hρ₂_in : ∀ v : Fin m → ℝ, ρ₂ v ≠ 0 → v ∈ Ω₂) :
    let g : (Fin (k + m) → ℝ) → (Fin (k + m) → ℝ) := fun z ↦
      Fin.append (f (fun i ↦ z (Fin.castAdd m i))) (fun j ↦ z (Fin.natAdd k j))
    let ρ : (Fin (k + m) → ℝ) → ℝ := fun w ↦
      ρ₁ (fun i ↦ w (Fin.castAdd m i)) * ρ₂ (fun j ↦ w (Fin.natAdd k j))
    let y : Fin (k + m) → ℝ := Fin.append y₁ 0
    heinzIntegral Ω g ρ y = heinzIntegral Ω₁ f ρ₁ y₁ := by
  intro g ρ y
  -- Block-diagonal Jacobian determinant equals `det (jacMatrix f)`.
  have hdet : ∀ z : Fin (k + m) → ℝ,
      (jacMatrix g z).det = (jacMatrix f (fun i ↦ z (Fin.castAdd m i))).det := fun z ↦ by
    let A : Matrix (Fin k) (Fin k) ℝ := jacMatrix f (fun i ↦ z (Fin.castAdd m i))
    let M : Matrix (Fin k ⊕ Fin m) (Fin k ⊕ Fin m) ℝ :=
      Matrix.fromBlocks A 0 0 1
    have hM_eq : M = (jacMatrix g z).reindex finSumFinEquiv.symm finSumFinEquiv.symm := by
      ext (i | j) (i' | j')
      · simp only [M, Matrix.fromBlocks_apply₁₁, Matrix.reindex_apply, Matrix.submatrix_apply,
          Equiv.symm_symm, finSumFinEquiv_apply_left, jacMatrix, A]
        have hcomp : (fun w : Fin (k + m) → ℝ ↦ g w (Fin.castAdd m i)) =
            fun w ↦ f (fun a ↦ w (Fin.castAdd m a)) i := funext fun w ↦ by
          simp [g, Fin.append_left]
        rw [hcomp]
        have hd1 : HasFDerivAt (fun u : Fin k → ℝ ↦ f u i)
            (fderiv ℝ (fun u : Fin k → ℝ ↦ f u i) (fun a ↦ z (Fin.castAdd m a)))
            (fun a ↦ z (Fin.castAdd m a)) :=
          (((contDiff_apply ℝ ℝ i).comp hf).differentiable (by norm_num)
            (fun a ↦ z (Fin.castAdd m a))).hasFDerivAt
        let projL : (Fin (k + m) → ℝ) →L[ℝ] (Fin k → ℝ) :=
          ContinuousLinearMap.pi fun a ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + m) ↦ ℝ) (Fin.castAdd m a)
        have h1 : fderiv ℝ (fun w : Fin (k + m) → ℝ ↦ f (fun a ↦ w (Fin.castAdd m a)) i) z =
            (fderiv ℝ (fun u : Fin k → ℝ ↦ f u i) (fun a ↦ z (Fin.castAdd m a))).comp projL :=
          (HasFDerivAt.comp z (by exact hd1 : HasFDerivAt (fun u ↦ f u i) _ (projL z))
            projL.hasFDerivAt).fderiv
        rw [h1, ContinuousLinearMap.comp_apply]
        congr 1; ext a; simp [projL, Pi.single_apply]
      · simp only [M, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, jacMatrix]
        have hcomp : (fun w : Fin (k + m) → ℝ ↦ g w (Fin.castAdd m i)) =
            fun w ↦ f (fun a ↦ w (Fin.castAdd m a)) i := funext fun w ↦ by
          simp [g, Fin.append_left]
        rw [hcomp]
        have hd1 : HasFDerivAt (fun u : Fin k → ℝ ↦ f u i)
            (fderiv ℝ (fun u : Fin k → ℝ ↦ f u i) (fun a ↦ z (Fin.castAdd m a)))
            (fun a ↦ z (Fin.castAdd m a)) :=
          (((contDiff_apply ℝ ℝ i).comp hf).differentiable (by norm_num)
            (fun a ↦ z (Fin.castAdd m a))).hasFDerivAt
        let projL : (Fin (k + m) → ℝ) →L[ℝ] (Fin k → ℝ) :=
          ContinuousLinearMap.pi fun a ↦
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (k + m) ↦ ℝ) (Fin.castAdd m a)
        have h1 : fderiv ℝ (fun w : Fin (k + m) → ℝ ↦ f (fun a ↦ w (Fin.castAdd m a)) i) z =
            (fderiv ℝ (fun u : Fin k → ℝ ↦ f u i) (fun a ↦ z (Fin.castAdd m a))).comp projL :=
          (HasFDerivAt.comp z (by exact hd1 : HasFDerivAt (fun u ↦ f u i) _ (projL z))
            projL.hasFDerivAt).fderiv
        rw [h1, ContinuousLinearMap.comp_apply]
        have hz0 : projL (Pi.single (Fin.natAdd k j') 1) = 0 := by
          ext a
          have hne : Fin.castAdd m a ≠ Fin.natAdd k j' := by
            intro h; have := congrArg Fin.val h; simp at this; omega
          simp [projL, hne]
        rw [hz0, map_zero]
      · simp only [M, Matrix.fromBlocks_apply₂₁, Matrix.zero_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_left,
          finSumFinEquiv_apply_right, jacMatrix]
        have hcomp : (fun w : Fin (k + m) → ℝ ↦ g w (Fin.natAdd k j)) =
            fun w ↦ w (Fin.natAdd k j) := funext fun w ↦ by simp [g, Fin.append_right]
        rw [hcomp]
        have hpr := (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k + m) ↦ ℝ) (Fin.natAdd k j)).fderiv (x := z)
        have hne : Fin.natAdd k j ≠ Fin.castAdd m i' := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        change _ = (fderiv ℝ (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k + m) ↦ ℝ) (Fin.natAdd k j)) z) _
        rw [hpr]; simp [hne]
      · simp only [M, Matrix.fromBlocks_apply₂₂, Matrix.one_apply, Matrix.reindex_apply,
          Matrix.submatrix_apply, Equiv.symm_symm, finSumFinEquiv_apply_right, jacMatrix]
        have hcomp : (fun w : Fin (k + m) → ℝ ↦ g w (Fin.natAdd k j)) =
            fun w ↦ w (Fin.natAdd k j) := funext fun w ↦ by simp [g, Fin.append_right]
        rw [hcomp]
        have hpr := (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k + m) ↦ ℝ) (Fin.natAdd k j)).fderiv (x := z)
        change _ = (fderiv ℝ (ContinuousLinearMap.proj (R := ℝ)
          (φ := fun _ : Fin (k + m) ↦ ℝ) (Fin.natAdd k j)) z) _
        rw [hpr]; simp [Pi.single_apply]
    have hdetM : M.det = A.det := by
      simp [M, Matrix.det_fromBlocks_zero₂₁]
    rw [← hdetM, hM_eq, Matrix.det_reindex_self]
  -- Apply Fubini via `finSumFinEquiv`!
  let equiv : ((Fin k → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (k + m) → ℝ) :=
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ ℝ)).symm.trans
      (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + m) ↦ ℝ) finSumFinEquiv)
  have hmp : MeasurePreserving equiv (volume.prod volume) volume :=
    (measurePreserving_piCongrLeft (fun _ : Fin (k + m) ↦ (volume : Measure ℝ))
      finSumFinEquiv).comp
      (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin m ↦ (volume : Measure ℝ)))
  have heq_app : ∀ p : (Fin k → ℝ) × (Fin m → ℝ), equiv p = Fin.append p.1 p.2 := fun p ↦ by
    ext r
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · simp only [equiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
        Fin.append_left]
      have h1 : finSumFinEquiv (Sum.inl i) = Fin.castAdd m i := finSumFinEquiv_apply_left i
      rw [← h1, Equiv.piCongrLeft_apply_apply]; rfl
    · simp only [equiv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
        Fin.append_right]
      have h1 : finSumFinEquiv (Sum.inr j) = Fin.natAdd k j := finSumFinEquiv_apply_right j
      rw [← h1, Equiv.piCongrLeft_apply_apply]; rfl
  unfold heinzIntegral
  rw [← integral_indicator hΩ_open.measurableSet]
  rw [← hmp.integral_comp']
  have hpt : ∀ p : (Fin k → ℝ) × (Fin m → ℝ),
      Ω.indicator (fun z ↦ (jacMatrix g z).det * ρ (g z - y)) (equiv p) =
        Ω₁.indicator (fun x ↦ (jacMatrix f x).det * ρ₁ (f x - y₁)) p.1 * ρ₂ p.2 := fun p ↦ by
    rw [heq_app p]
    have hL_eq : (fun i ↦ Fin.append p.1 p.2 (Fin.castAdd m i)) = p.1 :=
      funext fun i ↦ Fin.append_left p.1 p.2 i
    have hR_eq : (fun j ↦ Fin.append p.1 p.2 (Fin.natAdd k j)) = p.2 :=
      funext fun j ↦ Fin.append_right p.1 p.2 j
    have hρ_eq : ρ (g (Fin.append p.1 p.2) - y) = ρ₁ (f p.1 - y₁) * ρ₂ p.2 := by
      dsimp only [ρ, g, y]
      congr 1 <;> congr 1 <;> ext i <;> simp [Fin.append_left, Fin.append_right]
    have hdet_p : (jacMatrix g (Fin.append p.1 p.2)).det = (jacMatrix f p.1).det := by
      rw [hdet, hL_eq]
    classical
    rw [Set.indicator_apply, Set.indicator_apply, hdet_p, hρ_eq]
    by_cases h1 : ρ₁ (f p.1 - y₁) = 0
    · simp [h1]
    by_cases h2 : ρ₂ p.2 = 0
    · simp [h2]
    have hiff := hprod_eq p.1 p.2 h1 h2
    have h2in := hρ₂_in p.2 h2
    by_cases hx : p.1 ∈ Ω₁
    · simp [hx, hiff.mpr ⟨hx, h2in⟩, mul_assoc]
    · have hnot : Fin.append p.1 p.2 ∉ Ω := fun hm ↦ hx (hiff.mp hm).1
      simp [hx, hnot]
  simp_rw [hpt, integral_prod_mul, hρ₂_int, mul_one,
    integral_indicator hΩ₁_open.measurableSet]

lemma exists_boundary_gap_fin {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hf_c : ContinuousOn f (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, f x ≠ y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier Ω, δ ≤ ‖f x - y‖ := by
  by_cases hne : (frontier Ω).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).exists_isMinOn hne
        ((hf_c.mono frontier_subset_closure).sub continuousOn_const).norm
    exact ⟨‖f x₀ - y‖, norm_sub_pos_iff.mpr (hfr x₀ hx₀), fun x hx ↦ hmin hx⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩

/-- **Analytic Brouwer Degree on `Fin n → ℝ`** (Heinz 1959):
for bounded open `Ω ⊆ Fin n → ℝ`, continuous `f` on `closure Ω` with `∀ x ∈ ∂Ω, f x ≠ y`,
returns the unique integer value of `heinzIntegral Ω g ρ y` for any `C²` approximation `g` within
`δ / 2` and any normalized bump `ρ ∈ C^∞_c((-δ / 2, δ / 2)^n, ℝ)` (and `0` otherwise). -/
noncomputable def brouwerDegFin {n : ℕ}
    (f : (Fin n → ℝ) → (Fin n → ℝ)) (Ω : Set (Fin n → ℝ)) (y : Fin n → ℝ) : ℤ :=
  @dite ℤ (IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn f (closure Ω) ∧
    ∀ x ∈ frontier Ω, f x ≠ y) (Classical.propDecidable _)
    (fun h ↦
      have hgap_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier Ω, δ ≤ ‖f x - y‖ :=
        exists_boundary_gap_fin h.2.1 h.2.2.1 h.2.2.2
      let δ := Classical.choose hgap_ex
      let hδ := (Classical.choose_spec hgap_ex).1
      let hex := exists_contDiff_approx_on_compact h.2.1.isCompact_closure h.2.2.1 (half_pos hδ)
      let g := Classical.choose hex
      let η : ContDiffBump (0 : Fin n → ℝ) := ⟨δ / 8, δ / 4, by positivity, by linarith⟩
      Classical.choose (heinz_integral_isInt (y := y) h.1 h.2.1
        ((Classical.choose_spec hex).1.of_le (by simp))
        (by linarith : 0 < δ / 2)
        (fun x hx ↦ by
          have hg : ‖g x - f x‖ < δ / 2 :=
            (Classical.choose_spec hex).2 x (frontier_subset_closure hx)
          have hf0 : δ ≤ ‖f x - y‖ := (Classical.choose_spec hgap_ex).2 x hx
          have htri : ‖f x - y‖ ≤ ‖g x - f x‖ + ‖g x - y‖ := by
            rw [show f x - y = -(g x - f x) + (g x - y) by abel]
            exact (norm_add_le _ _).trans (by rw [norm_neg])
          linarith)
        ⟨η.contDiff_normed, η.hasCompactSupport_normed, by
          have h1 : Function.support (η.normed volume) ⊆
              Metric.closedBall (0 : Fin n → ℝ) (δ / 4) := fun z hz ↦ by
            by_contra hnot
            exact hz (by rw [ContDiffBump.normed_def,
              η.zero_of_le_dist (by
                rw [dist_zero_right]
                rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
                exact hnot.le),
              zero_div])
          exact (closure_minimal h1 Metric.isClosed_closedBall).trans
            (Metric.closedBall_subset_ball (by linarith))⟩
        η.integral_normed))
    (fun _ ↦ 0)

/-- Exact characterization of `brouwerDegFin` via ANY `C²` approximation `g` within `δ / 2` and
ANY normalized bump `ρ ∈ C^∞_c((-δ / 2, δ / 2)^n, ℝ)`. -/
theorem brouwerDegFin_eq_heinzIntegral {n : ℕ}
    {f g : (Fin n → ℝ) → (Fin n → ℝ)} {Ω : Set (Fin n → ℝ)} {y : Fin n → ℝ}
    {ρ : (Fin n → ℝ) → ℝ} {δ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf_c : ContinuousOn f (closure Ω)) (hδ : 0 < δ)
    (hgap : ∀ x ∈ frontier Ω, δ ≤ ‖f x - y‖)
    (hg_c : ContDiff ℝ 2 g) (hg_bd : ∀ x ∈ closure Ω, ‖g x - f x‖ < δ / 2)
    (hρ : SupportedInCube (δ / 2) ρ) (hρ_int : ∫ z, ρ z = 1) :
    (brouwerDegFin f Ω y : ℝ) = heinzIntegral Ω g ρ y := by
  have hfr : ∀ x ∈ frontier Ω, f x ≠ y := fun x hx heq ↦ by
    have := hgap x hx; rw [heq, sub_self, norm_zero] at this; linarith
  have hadm : IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn f (closure Ω) ∧
      ∀ x ∈ frontier Ω, f x ≠ y := ⟨hΩ_open, hΩ_bdd, hf_c, hfr⟩
  unfold brouwerDegFin
  rw [dite_eq_left hadm]
  dsimp only
  set δ₀ := Classical.choose (exists_boundary_gap_fin hΩ_bdd hf_c hfr)
  have hδ₀ := Classical.choose_spec (exists_boundary_gap_fin hΩ_bdd hf_c hfr)
  set g₀ := Classical.choose (exists_contDiff_approx_on_compact hΩ_bdd.isCompact_closure hf_c
    (half_pos hδ₀.1))
  have hg₀ := Classical.choose_spec (exists_contDiff_approx_on_compact hΩ_bdd.isCompact_closure hf_c
    (half_pos hδ₀.1))
  let η₀ : ContDiffBump (0 : Fin n → ℝ) :=
    ⟨δ₀ / 8, δ₀ / 4, by linarith [hδ₀.1], by linarith [hδ₀.1]⟩
  have hη0_supp : SupportedInCube (δ₀ / 2) (η₀.normed volume) :=
    ⟨η₀.contDiff_normed, η₀.hasCompactSupport_normed, by
      have h1 : Function.support (η₀.normed volume) ⊆
          Metric.closedBall (0 : Fin n → ℝ) (δ₀ / 4) := fun z hz ↦ by
        by_contra hnot
        exact hz (by rw [ContDiffBump.normed_def,
          η₀.zero_of_le_dist (by
            rw [dist_zero_right]
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
            exact hnot.le),
          zero_div])
      exact (closure_minimal h1 Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith [hδ₀.1]))⟩
  have hgap0 : ∀ x ∈ frontier Ω, δ₀ / 2 ≤ ‖g₀ x - y‖ := fun x hx ↦ by
    have htr : ‖f x - y‖ ≤ ‖g₀ x - f x‖ + ‖g₀ x - y‖ := by
      rw [show f x - y = -(g₀ x - f x) + (g₀ x - y) by abel]
      exact (norm_add_le _ _).trans (by rw [norm_neg])
    have hx1 : δ₀ ≤ ‖f x - y‖ := hδ₀.2 x hx
    have hx2 : ‖g₀ x - f x‖ < δ₀ / 2 := hg₀.2 x (frontier_subset_closure hx)
    linarith
  have hg₀_2 : ContDiff ℝ 2 g₀ := hg₀.1.of_le (by simp)
  have hdeg_eq : (↑(Classical.choose (heinz_integral_isInt (y := y) hΩ_open hΩ_bdd
      hg₀_2 (half_pos hδ₀.1) hgap0 hη0_supp η₀.integral_normed)) : ℝ) =
      heinzIntegral Ω g₀ (η₀.normed volume) y :=
    (Classical.choose_spec (heinz_integral_isInt (y := y) hΩ_open hΩ_bdd
      hg₀_2 (half_pos hδ₀.1) hgap0 hη0_supp η₀.integral_normed)).symm
  trans heinzIntegral Ω g₀ (η₀.normed volume) y
  · exact hdeg_eq
  set r := min (δ / 2) (δ₀ / 2)
  have hr : 0 < r := lt_min (half_pos hδ) (half_pos hδ₀.1)
  let η : ContDiffBump (0 : Fin n → ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hη : SupportedInCube r (η.normed volume) :=
    ⟨η.contDiff_normed, η.hasCompactSupport_normed, by
      have h1 : Function.support (η.normed volume) ⊆
          Metric.closedBall (0 : Fin n → ℝ) (r / 2) := fun z hz ↦ by
        by_contra hnot
        exact hz (by rw [ContDiffBump.normed_def,
          η.zero_of_le_dist (by
                rw [dist_zero_right]
                rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
                exact hnot.le),
          zero_div])
      exact (closure_minimal h1 Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith))⟩
  have hη0_supp : SupportedInCube (δ₀ / 2) (η₀.normed volume) :=
    ⟨η₀.contDiff_normed, η₀.hasCompactSupport_normed, by
      have h1 : Function.support (η₀.normed volume) ⊆
          Metric.closedBall (0 : Fin n → ℝ) (δ₀ / 4) := fun z hz ↦ by
        by_contra hnot
        exact hz (by rw [ContDiffBump.normed_def,
          η₀.zero_of_le_dist (by
            rw [dist_zero_right]
            rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
            exact hnot.le),
          zero_div])
      exact (closure_minimal h1 Metric.isClosed_closedBall).trans
        (Metric.closedBall_subset_ball (by linarith [hδ₀.1]))⟩
  have h1 := heinz_integral_indep_bump hΩ_open hΩ_bdd (hg₀.1.of_le (by simp)) (half_pos hδ₀.1)
    (fun x hx ↦ by
      have htr : ‖f x - y‖ ≤ ‖g₀ x - f x‖ + ‖g₀ x - y‖ := by
        rw [show f x - y = -(g₀ x - f x) + (g₀ x - y) by abel]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      have hx1 : δ₀ ≤ ‖f x - y‖ := hδ₀.2 x hx
      have hx2 : ‖g₀ x - f x‖ < δ₀ / 2 := hg₀.2 x (frontier_subset_closure hx)
      change δ₀ / 2 ≤ ‖g₀ x - y‖; linarith)
    hη0_supp ⟨hη.1, hη.2.1, hη.2.2.trans (Metric.ball_subset_ball (min_le_right _ _))⟩
    η₀.integral_normed η.integral_normed
  have h2 := heinz_integral_indep_bump hΩ_open hΩ_bdd hg_c (half_pos hδ)
    (fun x hx ↦ by
      have htr : ‖f x - y‖ ≤ ‖g x - f x‖ + ‖g x - y‖ := by
        rw [show f x - y = -(g x - f x) + (g x - y) by abel]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      have hx1 : δ ≤ ‖f x - y‖ := hgap x hx
      have hx2 : ‖g x - f x‖ < δ / 2 := hg_bd x (frontier_subset_closure hx)
      change δ / 2 ≤ ‖g x - y‖; linarith)
    ⟨hη.1, hη.2.1, hη.2.2.trans (Metric.ball_subset_ball (min_le_left _ _))⟩
    hρ η.integral_normed hρ_int
  have hH_c : ContDiff ℝ 2 (fun p : ℝ × (Fin n → ℝ) ↦ (1 - p.1) • g₀ p.2 + p.1 • g p.2) :=
    ((contDiff_const.sub contDiff_fst).smul ((hg₀.1.of_le (by simp)).comp contDiff_snd)).add
      (contDiff_fst.smul (hg_c.comp contDiff_snd))
  have hhom := heinz_homotopy hΩ_open hΩ_bdd hH_c hr
    (fun t ht x hx ↦ by
      have hrew : ((1 - t) • g₀ x + t • g x) - f x =
          (1 - t) • (g₀ x - f x) + t • (g x - f x) := by simp [smul_sub, sub_smul]; abel
      have herr : ‖((1 - t) • g₀ x + t • g x) - f x‖ < max (δ₀ / 2) (δ / 2) := by
        rw [hrew]
        refine (norm_add_le _ _).trans_lt ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
          Real.norm_of_nonneg ht.1]
        have h1' := hg₀.2 x (frontier_subset_closure hx)
        have h2' := hg_bd x (frontier_subset_closure hx)
        by_cases ht0 : t = 0
        · subst ht0; simpa using lt_of_lt_of_le h1' (le_max_left _ _)
        · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
          have hA : (1 - t) * ‖g₀ x - f x‖ ≤ (1 - t) * max (δ₀ / 2) (δ / 2) :=
            mul_le_mul_of_nonneg_left (h1'.le.trans (le_max_left _ _)) (sub_nonneg.mpr ht.2)
          have hB : t * ‖g x - f x‖ < t * max (δ₀ / 2) (δ / 2) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le h2' (le_max_right _ _)) htp
          linarith
      have htr : ‖f x - y‖ ≤ ‖((1 - t) • g₀ x + t • g x) - f x‖ +
          ‖((1 - t) • g₀ x + t • g x) - y‖ := by
        rw [show f x - y = -(((1 - t) • g₀ x + t • g x) - f x) +
          (((1 - t) • g₀ x + t • g x) - y) by abel]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      have hfx : max δ δ₀ ≤ ‖f x - y‖ := max_le (hgap x hx) (hδ₀.2 x hx)
      have hhalf : r + max (δ₀ / 2) (δ / 2) ≤ max δ δ₀ := by
        dsimp [r]
        rcases le_total δ δ₀ with h | h
        · rw [min_eq_left (by linarith), max_eq_left (by linarith), max_eq_right h]; linarith
        · rw [min_eq_right (by linarith), max_eq_right (by linarith), max_eq_left h]; linarith
      linarith)
    hη
  have hH0 : (fun x ↦ (1 - (0 : ℝ)) • g₀ x + (0 : ℝ) • g x) = g₀ := funext fun _ ↦ by simp
  have hH1 : (fun x ↦ (1 - (1 : ℝ)) • g₀ x + (1 : ℝ) • g x) = g := funext fun _ ↦ by simp
  rw [hH0, hH1] at hhom
  exact h1.trans (hhom.trans h2)

/-! ### Part 4: Brouwer Degree Axioms, `heinzBrouwerDegreeFamily` & Unconditional LS Degree -/

/-- Helper: boundary gap for continuous `f` on compact `closure Ω` when `y ∉ f(∂Ω)`. -/
private lemma boundary_gap_fin {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_bdd : Bornology.IsBounded Ω) (hf_c : ContinuousOn f (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, f x ≠ y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier Ω, δ ≤ ‖f x - y‖ := by
  by_cases hne : (frontier Ω).Nonempty
  · obtain ⟨x₀, hx₀, hmin⟩ := (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure).exists_isMinOn hne
        ((hf_c.mono frontier_subset_closure).sub continuousOn_const).norm
    exact ⟨‖f x₀ - y‖, norm_sub_pos_iff.mpr (hfr x₀ hx₀), fun x hx ↦ hmin hx⟩
  · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩

/-- Helper: normalized smooth bump supported in `Metric.ball 0 r` (`r > 0`). -/
private noncomputable def cubeBump {n : ℕ} (r : ℝ) (hr : 0 < r) : (Fin n → ℝ) → ℝ :=
  (⟨r / 4, r / 2, by positivity, by linarith⟩ : ContDiffBump (0 : Fin n → ℝ)).normed volume

private lemma cubeBump_supported {n : ℕ} {r : ℝ} (hr : 0 < r) :
    SupportedInCube r (cubeBump (n := n) r hr) := by
  let η : ContDiffBump (0 : Fin n → ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨η.contDiff_normed, η.hasCompactSupport_normed, ?_⟩
  have h1 : Function.support (η.normed volume) ⊆
      Metric.closedBall (0 : Fin n → ℝ) (r / 2) := fun z hz ↦ by
    by_contra hnot
    exact hz (by rw [ContDiffBump.normed_def,
      η.zero_of_le_dist (by
                rw [dist_zero_right]
                rw [Metric.mem_closedBall, dist_zero_right, not_le] at hnot
                exact hnot.le), zero_div])
  exact (closure_minimal h1 Metric.isClosed_closedBall).trans
    (Metric.closedBall_subset_ball (by linarith))

private lemma cubeBump_integral {n : ℕ} {r : ℝ} (hr : 0 < r) :
    ∫ z : Fin n → ℝ, cubeBump r hr z = 1 :=
  (⟨r / 4, r / 2, by positivity, by linarith⟩ :
    ContDiffBump (0 : Fin n → ℝ)).integral_normed

/-- **Normalization (interior)**: `brouwerDegFin id Ω y = 1` for `y ∈ Ω`. Ref: [heinz1959]. -/
@[main_result, cite heinz1959 "Chapter 6 (Brouwer degree normalization)"]
theorem brouwerDegFin_normalization_mem {n : ℕ} {Ω : Set (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hy : y ∈ Ω) :
    brouwerDegFin id Ω y = 1 := by
  have hfr : ∀ x ∈ frontier Ω, (id : (Fin n → ℝ) → (Fin n → ℝ)) x ≠ y := fun x hx heq ↦ by
    dsimp at heq; subst heq; exact hx.2 (hΩ_open.interior_eq.symm ▸ hy)
  obtain ⟨δ₁, hδ₁, hgap₁⟩ := boundary_gap_fin hΩ_bdd continuousOn_id hfr
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp hΩ_open y hy
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hgap : ∀ x ∈ frontier Ω, δ ≤ ‖x - y‖ := fun x hx ↦ (min_le_left _ _).trans (hgap₁ x hx)
  have hρ := cubeBump_supported (n := n) (half_pos hδ)
  have hρ_int := cubeBump_integral (n := n) (half_pos hδ)
  have hval := brouwerDegFin_eq_heinzIntegral (f := id) (g := id) hΩ_open hΩ_bdd
    continuousOn_id hδ hgap contDiff_id (fun _ _ ↦ by simpa using half_pos hδ) hρ hρ_int
  have hI : heinzIntegral Ω id (cubeBump (δ / 2) (half_pos hδ)) y = 1 := by
    unfold heinzIntegral
    simp_rw [jacMatrix_id, Matrix.det_one, one_mul, id]
    have h1 : ∫ x in Ω, cubeBump (δ / 2) (half_pos hδ) (x - y) =
        ∫ x : Fin n → ℝ, cubeBump (δ / 2) (half_pos hδ) (x - y) :=
      setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦
        image_eq_zero_of_notMem_tsupport fun hm ↦ hx (hball (by
          have := hρ.2.2 hm
          simp only [Metric.mem_ball, dist_zero_right] at this
          rw [Metric.mem_ball, dist_eq_norm]
          linarith [min_le_right δ₁ δ₂]))
    rw [h1, MeasureTheory.integral_sub_right_eq_self _ y, hρ_int]
  rw [hI] at hval
  exact_mod_cast hval

/-- **Normalization (exterior)**: `brouwerDegFin id Ω y = 0` for `y ∉ closure Ω`.
Ref: [heinz1959]. -/
@[main_result, cite heinz1959 "Chapter 6 (Brouwer degree exterior normalization)"]
theorem brouwerDegFin_normalization_not_mem {n : ℕ} {Ω : Set (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hy : y ∉ closure Ω) :
    brouwerDegFin id Ω y = 0 := by
  have hfr : ∀ x ∈ frontier Ω, (id : (Fin n → ℝ) → (Fin n → ℝ)) x ≠ y := fun x hx heq ↦ by
    dsimp at heq; subst heq; exact hy (frontier_subset_closure hx)
  obtain ⟨δ₁, hδ₁, hgap₁⟩ := boundary_gap_fin hΩ_bdd continuousOn_id hfr
  obtain ⟨δ₂, hδ₂, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl y hy
  set δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hgap : ∀ x ∈ frontier Ω, δ ≤ ‖x - y‖ := fun x hx ↦ (min_le_left _ _).trans (hgap₁ x hx)
  have hρ := cubeBump_supported (n := n) (half_pos hδ)
  have hρ_int := cubeBump_integral (n := n) (half_pos hδ)
  have hval := brouwerDegFin_eq_heinzIntegral (f := id) (g := id) hΩ_open hΩ_bdd
    continuousOn_id hδ hgap contDiff_id (fun _ _ ↦ by simpa using half_pos hδ) hρ hρ_int
  have hI : heinzIntegral Ω id (cubeBump (δ / 2) (half_pos hδ)) y = 0 := by
    unfold heinzIntegral
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have h0 : cubeBump (δ / 2) (half_pos hδ) (x - y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := hρ.2.2 hm
        simp only [Metric.mem_ball, dist_zero_right] at this
        exact hball (by rw [Metric.mem_ball, dist_eq_norm]; linarith [min_le_right δ₁ δ₂])
          (subset_closure hx)
    simp [h0]
  rw [hI] at hval
  exact_mod_cast hval

/-- **Existence (Kronecker Principle)**: `brouwerDegFin f Ω y ≠ 0 → ∃ x ∈ Ω, f x = y`.
Ref: [heinz1959]. -/
@[main_result, cite heinz1959 "Chapter 6 (Brouwer degree existence theorem)"]
theorem brouwerDegFin_existence {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hf_c : ContinuousOn f (closure Ω))
    (hfr : ∀ x ∈ frontier Ω, f x ≠ y)
    (hne : brouwerDegFin f Ω y ≠ 0) :
    ∃ x ∈ Ω, f x = y := by
  by_contra hnot
  push Not at hnot
  have hno_cl : ∀ x ∈ closure Ω, f x ≠ y := fun x hx heq ↦ by
    by_cases hxΩ : x ∈ Ω
    · exact hnot x hxΩ heq
    · exact hfr x ⟨hx, by rwa [hΩ_open.interior_eq]⟩ heq
  have hgap_cl : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω, δ ≤ ‖f x - y‖ := by
    by_cases hne_cl : (closure Ω).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hΩ_bdd.isCompact_closure.exists_isMinOn hne_cl
        (hf_c.sub continuousOn_const).norm
      exact ⟨‖f x₀ - y‖, norm_sub_pos_iff.mpr (hno_cl x₀ hx₀), fun x hx ↦ hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne_cl⟩
  obtain ⟨δ, hδ, hgap⟩ := hgap_cl
  obtain ⟨g, hg_c, hg_bd⟩ := exists_contDiff_approx_on_compact hΩ_bdd.isCompact_closure hf_c
    (half_pos hδ)
  have hρ := cubeBump_supported (n := n) (half_pos hδ)
  have hρ_int := cubeBump_integral (n := n) (half_pos hδ)
  have hval := brouwerDegFin_eq_heinzIntegral hΩ_open hΩ_bdd hf_c hδ
    (fun x hx ↦ hgap x (frontier_subset_closure hx)) (hg_c.of_le (by simp)) hg_bd hρ hρ_int
  have hI : heinzIntegral Ω g (cubeBump (δ / 2) (half_pos hδ)) y = 0 := by
    unfold heinzIntegral
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    have h0 : cubeBump (δ / 2) (half_pos hδ) (g x - y) = 0 :=
      image_eq_zero_of_notMem_tsupport fun hm ↦ by
        have := hρ.2.2 hm
        simp only [Metric.mem_ball, dist_zero_right] at this
        have htr : ‖f x - y‖ ≤ ‖g x - f x‖ + ‖g x - y‖ := by
          rw [show f x - y = -(g x - f x) + (g x - y) by abel]
          exact (norm_add_le _ _).trans (by rw [norm_neg])
        linarith [hgap x (subset_closure hx), hg_bd x (subset_closure hx)]
    simp [h0]
  rw [hI] at hval
  exact hne (by exact_mod_cast hval)

/-- **Domain Additivity**: for disjoint open `Ω₁, Ω₂ ⊆ Ω` with
`∀ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), f x ≠ y`,
`brouwerDegFin f Ω y = brouwerDegFin f Ω₁ y + brouwerDegFin f Ω₂ y`. Ref: [heinz1959]. -/
@[main_result, cite heinz1959 "Chapter 6 (Brouwer degree domain additivity)"]
theorem brouwerDegFin_additivity {n : ℕ} {Ω Ω₁ Ω₂ : Set (Fin n → ℝ)}
    {f : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ₁_open : IsOpen Ω₁) (hΩ₂_open : IsOpen Ω₂)
    (hsub₁ : Ω₁ ⊆ Ω) (hsub₂ : Ω₂ ⊆ Ω) (hdisj : Disjoint Ω₁ Ω₂)
    (hf_c : ContinuousOn f (closure Ω))
    (hsep : ∀ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), f x ≠ y) :
    brouwerDegFin f Ω y = brouwerDegFin f Ω₁ y + brouwerDegFin f Ω₂ y := by
  have hS_comp : IsCompact (closure Ω \ (Ω₁ ∪ Ω₂)) :=
    hΩ_bdd.isCompact_closure.diff (hΩ₁_open.union hΩ₂_open)
  have hgap_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), δ ≤ ‖f x - y‖ := by
    by_cases hne : (closure Ω \ (Ω₁ ∪ Ω₂)).Nonempty
    · obtain ⟨x₀, hx₀, hmin⟩ := hS_comp.exists_isMinOn hne
        ((hf_c.mono sdiff_subset).sub continuousOn_const).norm
      exact ⟨‖f x₀ - y‖, norm_sub_pos_iff.mpr (hsep x₀ hx₀), fun x hx ↦ hmin hx⟩
    · exact ⟨1, zero_lt_one, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  obtain ⟨δ, hδ, hgap⟩ := hgap_ex
  have hfr_sub : frontier Ω ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx ↦
    ⟨frontier_subset_closure hx, fun hm ↦ hx.2 (by
      rw [hΩ_open.interior_eq]; exact hm.elim (fun h ↦ hsub₁ h) (fun h ↦ hsub₂ h))⟩
  have hfr1_sub : frontier Ω₁ ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx ↦
    ⟨closure_mono hsub₁ (frontier_subset_closure hx), fun hm ↦ hm.elim
      (fun h ↦ hx.2 (hΩ₁_open.interior_eq.symm ▸ h))
      (fun h ↦ Set.disjoint_left.mp (hdisj.closure_left hΩ₂_open) (frontier_subset_closure hx) h)⟩
  have hfr2_sub : frontier Ω₂ ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx ↦
    ⟨closure_mono hsub₂ (frontier_subset_closure hx), fun hm ↦ hm.elim
      (fun h ↦ Set.disjoint_left.mp (hdisj.symm.closure_left hΩ₁_open)
        (frontier_subset_closure hx) h)
      (fun h ↦ hx.2 (hΩ₂_open.interior_eq.symm ▸ h))⟩
  obtain ⟨g, hg_c, hg_bd⟩ := exists_contDiff_approx_on_compact hΩ_bdd.isCompact_closure hf_c
    (half_pos hδ)
  have hρ := cubeBump_supported (n := n) (half_pos hδ)
  have hρ_int := cubeBump_integral (n := n) (half_pos hδ)
  have hval := brouwerDegFin_eq_heinzIntegral hΩ_open hΩ_bdd hf_c hδ
    (fun x hx ↦ hgap x (hfr_sub hx)) (hg_c.of_le (by simp)) hg_bd hρ hρ_int
  have hval₁ := brouwerDegFin_eq_heinzIntegral hΩ₁_open (hΩ_bdd.subset hsub₁)
    (hf_c.mono (closure_mono hsub₁)) hδ (fun x hx ↦ hgap x (hfr1_sub hx))
    (hg_c.of_le (by simp)) (fun x hx ↦ hg_bd x (closure_mono hsub₁ hx)) hρ hρ_int
  have hval₂ := brouwerDegFin_eq_heinzIntegral hΩ₂_open (hΩ_bdd.subset hsub₂)
    (hf_c.mono (closure_mono hsub₂)) hδ (fun x hx ↦ hgap x (hfr2_sub hx))
    (hg_c.of_le (by simp)) (fun x hx ↦ hg_bd x (closure_mono hsub₂ hx)) hρ hρ_int
  have hdet_c : Continuous (fun x ↦ (jacMatrix g x).det) := by
    have heq : (fun x ↦ (jacMatrix g x).det) =
        fun x ↦ ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ j : Fin n, jacMatrix g x (σ j) j := funext fun x ↦ by
      rw [Matrix.det_apply']
    rw [heq]
    exact continuous_finsetSum _ fun σ _ ↦ continuous_const.mul
      (continuous_finsetProd _ fun j _ ↦
        (jacMatrix_contDiff (m := 1) (hg_c.of_le (by simp)) (σ j) j).continuous)
  have hint : IntegrableOn (fun x ↦ (jacMatrix g x).det *
      cubeBump (δ / 2) (half_pos hδ) (g x - y)) Ω volume :=
    ((hdet_c.mul (hρ.1.continuous.comp (hg_c.continuous.sub continuous_const))
      ).continuousOn.integrableOn_compact hΩ_bdd.isCompact_closure).mono_set subset_closure
  have hzero_rem : ∫ x in Ω \ (Ω₁ ∪ Ω₂), (jacMatrix g x).det *
      cubeBump (δ / 2) (half_pos hδ) (g x - y) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      have h0 : cubeBump (δ / 2) (half_pos hδ) (g x - y) = 0 :=
        image_eq_zero_of_notMem_tsupport fun hm ↦ by
          have := hρ.2.2 hm
          simp only [Metric.mem_ball, dist_zero_right] at this
          have htr : ‖f x - y‖ ≤ ‖g x - f x‖ + ‖g x - y‖ := by
            rw [show f x - y = -(g x - f x) + (g x - y) by abel]
            exact (norm_add_le _ _).trans (by rw [norm_neg])
          linarith [hgap x ⟨subset_closure hx.1, hx.2⟩, hg_bd x (subset_closure hx.1)]
      simp [h0]
  have hI_eq : heinzIntegral Ω g (cubeBump (δ / 2) (half_pos hδ)) y =
      heinzIntegral Ω₁ g (cubeBump (δ / 2) (half_pos hδ)) y +
      heinzIntegral Ω₂ g (cubeBump (δ / 2) (half_pos hδ)) y := by
    unfold heinzIntegral
    have hR_m : NullMeasurableSet (Ω \ (Ω₁ ∪ Ω₂)) volume :=
      (hΩ_open.measurableSet.diff (hΩ₁_open.union hΩ₂_open).measurableSet).nullMeasurableSet
    have hu := setIntegral_union₀ (s := Ω₁ ∪ Ω₂) (t := Ω \ (Ω₁ ∪ Ω₂))
      disjoint_sdiff_self_right.aedisjoint hR_m
      (hint.mono_set (union_subset hsub₁ hsub₂)) (hint.mono_set sdiff_subset)
    rw [union_sdiff_cancel (union_subset hsub₁ hsub₂), hzero_rem, add_zero] at hu
    rw [hu, setIntegral_union hdisj hΩ₂_open.measurableSet
      (hint.mono_set hsub₁) (hint.mono_set hsub₂)]
  have hℝ : (brouwerDegFin f Ω y : ℝ) = (brouwerDegFin f Ω₁ y : ℝ) + (brouwerDegFin f Ω₂ y : ℝ) :=
    hval.trans (hI_eq.trans (by rw [← hval₁, ← hval₂]))
  exact_mod_cast hℝ

/-- **Homotopy Invariance of `brouwerDegFin`** (for continuous homotopies!). Ref: [heinz1959]. -/
@[main_result, cite heinz1959 "Chapter 6 (Brouwer degree homotopy invariance)"]
theorem brouwerDegFin_homotopy {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {H : ℝ × (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hH_c : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ y) :
    brouwerDegFin (fun x ↦ H (0, x)) Ω y = brouwerDegFin (fun x ↦ H (1, x)) Ω y := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ frontier Ω) :=
    isCompact_Icc.prod (hΩ_bdd.isCompact_closure.of_isClosed_subset isClosed_frontier
      frontier_subset_closure)
  have hgap_ex : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, δ ≤ ‖H (t, x) - y‖ := by
    by_cases hne : (Icc (0 : ℝ) 1 ×ˢ frontier Ω).Nonempty
    · obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmin⟩ := hK.exists_isMinOn hne
        ((hH_c.mono (prod_mono_right frontier_subset_closure)).sub continuousOn_const).norm
      exact ⟨‖H (t₀, x₀) - y‖, norm_sub_pos_iff.mpr (hH_fr t₀ ht₀ x₀ hx₀),
        fun t ht x hx ↦ hmin ⟨ht, hx⟩⟩
    · exact ⟨1, zero_lt_one, fun t ht x hx ↦ absurd ⟨(t, x), ⟨ht, hx⟩⟩ hne⟩
  obtain ⟨δ, hδ, hgap⟩ := hgap_ex
  -- Approximate `H` uniformly on `Icc 0 1 × closure Ω` by a smooth `G : Fin (n+1) → ℝ → Fin n → ℝ`.
  let e : (ℝ × (Fin n → ℝ)) ≃L[ℝ] (Fin (n + 1) → ℝ) :=
    (LinearEquiv.ofBijective
      ({ toFun := fun p ↦ Fin.cons (α := fun _ ↦ ℝ) p.1 p.2
         map_add' := fun p q ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k
         map_smul' := fun c p ↦ funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k }
       : (ℝ × (Fin n → ℝ)) →ₗ[ℝ] (Fin (n + 1) → ℝ))
      ⟨fun p q h ↦ Prod.ext (congrFun h 0) (funext fun i ↦ congrFun h i.succ),
        fun z ↦ ⟨(z 0, Fin.tail z), funext fun k ↦ Fin.cases rfl (fun _ ↦ rfl) k⟩⟩
    ).toContinuousLinearEquiv
  have hK' : IsCompact (e '' (Icc (0 : ℝ) 1 ×ˢ closure Ω)) :=
    (isCompact_Icc.prod hΩ_bdd.isCompact_closure).image e.continuous
  have hHe_c : ContinuousOn (H ∘ e.symm) (e '' (Icc (0 : ℝ) 1 ×ˢ closure Ω)) :=
    hH_c.comp e.symm.continuous.continuousOn (fun _ hz ↦ by
      rcases hz with ⟨p, hp, rfl⟩
      simpa only [e.symm_apply_apply] using hp)
  obtain ⟨G, hG_c, hG_bd⟩ := exists_contDiff_approx_on_compact
    (f := fun z ↦ H (e.symm z)) hK' hHe_c (half_pos hδ)
  let G' : ℝ × (Fin n → ℝ) → (Fin n → ℝ) := fun p ↦ G (e p)
  have hG'_c : ContDiff ℝ 2 G' := (hG_c.of_le (by simp)).comp e.contDiff
  have hG'_bd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ closure Ω, ‖G' (t, x) - H (t, x)‖ < δ / 2 :=
    fun t ht x hx ↦ by
      have hb := hG_bd (e (t, x)) ⟨(t, x), ⟨ht, hx⟩, rfl⟩
      simpa only [G', e.symm_apply_apply] using hb
  have hρ := cubeBump_supported (n := n) (half_pos hδ)
  have hρ_int := cubeBump_integral (n := n) (half_pos hδ)
  have h0 := brouwerDegFin_eq_heinzIntegral hΩ_open hΩ_bdd
    (hH_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
    hδ (hgap 0 ⟨le_rfl, zero_le_one⟩)
    (hG'_c.comp (contDiff_const.prodMk contDiff_id))
    (hG'_bd 0 ⟨le_rfl, zero_le_one⟩) hρ hρ_int
  have h1 := brouwerDegFin_eq_heinzIntegral hΩ_open hΩ_bdd
    (hH_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
    hδ (hgap 1 ⟨zero_le_one, le_rfl⟩)
    (hG'_c.comp (contDiff_const.prodMk contDiff_id))
    (hG'_bd 1 ⟨zero_le_one, le_rfl⟩) hρ hρ_int
  have hhom := heinz_homotopy hΩ_open hΩ_bdd hG'_c (half_pos hδ)
    (fun t ht x hx ↦ by
      have htr : ‖H (t, x) - y‖ ≤ ‖G' (t, x) - H (t, x)‖ + ‖G' (t, x) - y‖ := by
        rw [show H (t, x) - y = -(G' (t, x) - H (t, x)) + (G' (t, x) - y) by abel]
        exact (norm_add_le _ _).trans (by rw [norm_neg])
      have h1 : δ ≤ ‖H (t, x) - y‖ := hgap t ht x hx
      have h2 : ‖G' (t, x) - H (t, x)‖ < δ / 2 := hG'_bd t ht x (frontier_subset_closure hx)
      change δ / 2 ≤ ‖G' (t, x) - y‖; linarith) hρ
  exact_mod_cast (h0.trans (hhom.trans h1.symm))

private lemma brouwerDegFin_congr {n : ℕ} {Ω : Set (Fin n → ℝ)}
    {f g : (Fin n → ℝ) → (Fin n → ℝ)} {y : Fin n → ℝ}
    (hΩ_o : IsOpen Ω) (hΩ_b : Bornology.IsBounded Ω)
    (hf_c : ContinuousOn f (closure Ω)) (hfr : ∀ x ∈ frontier Ω, f x ≠ y)
    (heq : Set.EqOn f g (closure Ω)) :
    brouwerDegFin f Ω y = brouwerDegFin g Ω y := by
  have htmp := brouwerDegFin_homotopy
    (H := fun p : ℝ × (Fin n → ℝ) ↦ (1 - p.1) • f p.2 + p.1 • g p.2) hΩ_o hΩ_b
    (((continuous_const.sub continuous_fst).continuousOn.smul
      (hf_c.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)).add
      (continuous_fst.continuousOn.smul
        ((hf_c.congr heq.symm).comp continuous_snd.continuousOn fun _ hp ↦ hp.2)))
    (fun t _ x hx heq' ↦ by
      rw [← heq (frontier_subset_closure hx),
        show (1 - t) • f x + t • f x = f x by rw [sub_smul, one_smul, sub_add_cancel]] at heq'
      exact hfr x hx heq')
  simpa using htmp

/-- Change-of-variables invariance of `brouwerDegFin` under a linear equivalence `L`. -/
private lemma brouwerDegFin_conj_equiv {n₁ n₂ : ℕ}
    (L : (Fin n₁ → ℝ) ≃L[ℝ] (Fin n₂ → ℝ))
    {f : (Fin n₁ → ℝ) → (Fin n₁ → ℝ)} {Ω : Set (Fin n₁ → ℝ)} {y : Fin n₁ → ℝ}
    (hΩ_o : IsOpen Ω) (hΩ_b : Bornology.IsBounded Ω)
    (hf_c : ContinuousOn f (closure Ω)) (hfr : ∀ x ∈ frontier Ω, f x ≠ y) :
    brouwerDegFin (L ∘ f ∘ L.symm) (L.symm ⁻¹' Ω) (L y) = brouwerDegFin f Ω y := by
  have hn : n₁ = n₂ := by
    have := L.toLinearEquiv.finrank_eq
    simpa [Module.finrank_fin_fun] using this
  subst hn
  have hΩL_o : IsOpen (L.symm ⁻¹' Ω) := hΩ_o.preimage L.symm.continuous
  have hΩL_b : Bornology.IsBounded (L.symm ⁻¹' Ω) := by
    have him : L.symm ⁻¹' Ω = L '' Ω := Set.ext fun z ↦
      ⟨fun hz ↦ ⟨L.symm z, hz, L.apply_symm_apply z⟩,
       fun ⟨v, hv, hve⟩ ↦ by simpa [← hve] using hv⟩
    rw [him]; exact L.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_b
  have hfL_c : ContinuousOn (L ∘ f ∘ L.symm) (closure (L.symm ⁻¹' Ω)) :=
    L.continuous.comp_continuousOn (hf_c.comp L.symm.continuous.continuousOn
      fun _ h ↦ L.symm.continuous.closure_preimage_subset Ω h)
  have hfrL : ∀ w ∈ frontier (L.symm ⁻¹' Ω), (L ∘ f ∘ L.symm) w ≠ L y := fun w hw heq ↦
    hfr (L.symm w) (L.symm.continuous.frontier_preimage_subset Ω hw) (L.injective heq)
  obtain ⟨δ₁, hδ₁, hgap₁⟩ := boundary_gap_fin hΩ_b hf_c hfr
  obtain ⟨δ₂, hδ₂, hgap₂⟩ := boundary_gap_fin hΩL_b hfL_c hfrL
  have hL_pos : 0 < max ‖L.toContinuousLinearMap‖ 1 := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hLi_pos : 0 < max ‖L.symm.toContinuousLinearMap‖ 1 :=
    lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set r₁ : ℝ := δ₁ / 2
  have hr₁ : 0 < r₁ := half_pos hδ₁
  set r₂ : ℝ := min (δ₂ / 2) (r₁ / max ‖L.symm.toContinuousLinearMap‖ 1)
  have hr₂ : 0 < r₂ := lt_min (half_pos hδ₂) (div_pos hr₁ hLi_pos)
  set ε_g : ℝ := min (δ₁ / 2) ((δ₂ / 2) / max ‖L.toContinuousLinearMap‖ 1)
  have hε_g : 0 < ε_g := lt_min (half_pos hδ₁) (div_pos (half_pos hδ₂) hL_pos)
  obtain ⟨g, hg_c, hg_bd⟩ := exists_contDiff_approx_on_compact hΩ_b.isCompact_closure hf_c hε_g
  let gL : (Fin n₁ → ℝ) → (Fin n₁ → ℝ) := L ∘ g ∘ L.symm
  have hgL_c : ContDiff ℝ 2 gL :=
    L.contDiff.comp ((hg_c.of_le (by simp)).comp L.symm.contDiff)
  have hgL_bd : ∀ w ∈ closure (L.symm ⁻¹' Ω), ‖gL w - (L ∘ f ∘ L.symm) w‖ < δ₂ / 2 := fun w hw ↦ by
    have h1 : gL w - (L ∘ f ∘ L.symm) w = L (g (L.symm w) - f (L.symm w)) := by
      simp [gL, map_sub]
    rw [h1]
    have hx := hg_bd (L.symm w) (L.symm.continuous.closure_preimage_subset Ω hw)
    calc ‖L (g (L.symm w) - f (L.symm w))‖
        ≤ ‖L.toContinuousLinearMap‖ * ‖g (L.symm w) - f (L.symm w)‖ :=
          L.toContinuousLinearMap.le_opNorm _
      _ ≤ max ‖L.toContinuousLinearMap‖ 1 * ‖g (L.symm w) - f (L.symm w)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ < max ‖L.toContinuousLinearMap‖ 1 * ((δ₂ / 2) / max ‖L.toContinuousLinearMap‖ 1) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hx (min_le_right _ _)) hL_pos
      _ = δ₂ / 2 := mul_div_cancel₀ _ hL_pos.ne'
  let ρ₂ := cubeBump (n := n₁) r₂ hr₂
  have hρ₂ : SupportedInCube r₂ ρ₂ := cubeBump_supported hr₂
  have hρ₂_int : ∫ w, ρ₂ w = 1 := cubeBump_integral hr₂
  have hdet_ne : (L.symm.toContinuousLinearMap.toLinearMap).det ≠ 0 := by
    have h1 : (L.toContinuousLinearMap.toLinearMap).det *
        (L.symm.toContinuousLinearMap.toLinearMap).det = 1 := by
      rw [← LinearMap.det_comp]
      have : L.toContinuousLinearMap.toLinearMap.comp L.symm.toContinuousLinearMap.toLinearMap =
          LinearMap.id := by ext x; simp
      rw [this, LinearMap.det_id]
    intro hz; rw [hz, mul_zero] at h1; exact zero_ne_one h1
  let ρ₁ : (Fin n₁ → ℝ) → ℝ := fun z ↦ |(L.toContinuousLinearMap.toLinearMap).det| * ρ₂ (L z)
  have hdetL_ne : (L.toContinuousLinearMap.toLinearMap).det ≠ 0 := by
    have h1 : (L.toContinuousLinearMap.toLinearMap).det *
        (L.symm.toContinuousLinearMap.toLinearMap).det = 1 := by
      rw [← LinearMap.det_comp]
      have : L.toContinuousLinearMap.toLinearMap.comp L.symm.toContinuousLinearMap.toLinearMap =
          LinearMap.id := by ext x; simp
      rw [this, LinearMap.det_id]
    intro hz; rw [hz, zero_mul] at h1; exact zero_ne_one h1
  have hρ₁_supp : SupportedInCube r₁ ρ₁ := by
    refine ⟨contDiff_const.mul (hρ₂.1.comp L.contDiff), ?_, ?_⟩
    · refine HasCompactSupport.of_support_subset_isCompact
        (hρ₂.2.1.isCompact.image L.symm.continuous) fun z hz ↦ ?_
      have hz2 : ρ₂ (L z) ≠ 0 := fun h0 ↦ hz (by simp [ρ₁, h0])
      exact ⟨L z, subset_tsupport _ hz2, L.symm_apply_apply z⟩
    · have hsub : Function.support ρ₁ ⊆ L.symm '' tsupport ρ₂ := fun z hz ↦
        ⟨L z, subset_tsupport _ fun h0 ↦ hz (by simp [ρ₁, h0]), L.symm_apply_apply z⟩
      have hcl : IsClosed (L.symm '' tsupport ρ₂) :=
        (hρ₂.2.1.isCompact.image L.symm.continuous).isClosed
      refine (closure_minimal hsub hcl).trans ?_
      rintro _ ⟨w, hw, rfl⟩
      rw [Metric.mem_ball, dist_zero_right]
      have hw_b : ‖w‖ < r₂ := by simpa [Metric.mem_ball, dist_zero_right] using hρ₂.2.2 hw
      calc ‖L.symm w‖ ≤ ‖L.symm.toContinuousLinearMap‖ * ‖w‖ :=
            L.symm.toContinuousLinearMap.le_opNorm w
        _ ≤ max ‖L.symm.toContinuousLinearMap‖ 1 * ‖w‖ :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
        _ < max ‖L.symm.toContinuousLinearMap‖ 1 * (r₁ / max ‖L.symm.toContinuousLinearMap‖ 1) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hw_b (min_le_right _ _)) hLi_pos
        _ = r₁ := mul_div_cancel₀ _ hLi_pos.ne'
  have hρ₁_int : ∫ z, ρ₁ z = 1 := by
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := Set.univ) (f := fun z ↦ L z) (f' := fun _ ↦ L.toContinuousLinearMap)
      MeasurableSet.univ (fun x _ ↦ L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn ρ₂
    have him : L '' Set.univ = Set.univ := Set.image_univ_of_surjective L.surjective
    rw [him, setIntegral_univ, setIntegral_univ] at hcov
    rw [← hρ₂_int, hcov]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by
      simp [ρ₁, smul_eq_mul, ContinuousLinearMap.det])
  have hdet_conj : ∀ x : Fin n₁ → ℝ,
      (jacMatrix gL (L x)).det = (jacMatrix g x).det := fun x ↦ by
    have hdL : HasFDerivAt gL (L.toContinuousLinearMap.comp
        ((fderiv ℝ g x).comp L.symm.toContinuousLinearMap)) (L x) := by
      have hg_2 : ContDiff ℝ 2 g := hg_c.of_le (by simp)
      have hg_d := (hg_2.differentiable (by norm_num) x).hasFDerivAt
      have h1 : HasFDerivAt (fun w ↦ L (g (L.symm w))) _ (L x) := L.hasFDerivAt.comp (L x) (by
        have hx0 : HasFDerivAt g (fderiv ℝ g x) (L.symm (L x)) := by
          simpa only [L.symm_apply_apply] using hg_d
        exact hx0.comp (L x) L.symm.hasFDerivAt)
      exact h1
    rw [jacMatrix_det_eq_fderiv_det hdL.differentiableAt, hdL.fderiv,
      jacMatrix_det_eq_fderiv_det
        ((hg_c.of_le (by simp) : ContDiff ℝ 2 g).differentiable (by norm_num) x)]
    change (L.toContinuousLinearMap.toLinearMap.comp
      ((fderiv ℝ g x).toLinearMap.comp L.symm.toContinuousLinearMap.toLinearMap)).det = _
    rw [LinearMap.det_comp, LinearMap.det_comp]
    have hmul : (L.toContinuousLinearMap.toLinearMap).det *
        (L.symm.toContinuousLinearMap.toLinearMap).det = 1 := by
      rw [← LinearMap.det_comp]
      have : L.toContinuousLinearMap.toLinearMap.comp L.symm.toContinuousLinearMap.toLinearMap =
          LinearMap.id := by ext z; simp
      rw [this, LinearMap.det_id]
    calc _ = ((L.toContinuousLinearMap.toLinearMap).det *
          (L.symm.toContinuousLinearMap.toLinearMap).det) *
            (fderiv ℝ g x).toLinearMap.det := by ring
      _ = (fderiv ℝ g x).toLinearMap.det := by rw [hmul, one_mul]
  have hvalL := brouwerDegFin_eq_heinzIntegral hΩL_o hΩL_b hfL_c hδ₂ hgap₂ hgL_c hgL_bd
    ⟨hρ₂.1, hρ₂.2.1, hρ₂.2.2.trans (Metric.ball_subset_ball (min_le_left _ _))⟩ hρ₂_int
  have hval := brouwerDegFin_eq_heinzIntegral hΩ_o hΩ_b hf_c hδ₁ hgap₁
    (hg_c.of_le (by simp)) (fun x hx ↦ lt_of_lt_of_le (hg_bd x hx) (min_le_left _ _))
    hρ₁_supp hρ₁_int
  have hI_eq : heinzIntegral (L.symm ⁻¹' Ω) gL ρ₂ (L y) = heinzIntegral Ω g ρ₁ y := by
    unfold heinzIntegral
    have him : L.symm ⁻¹' Ω = L '' Ω := Set.ext fun z ↦
      ⟨fun hz ↦ ⟨L.symm z, hz, L.apply_symm_apply z⟩,
       fun ⟨v, hv, hve⟩ ↦ by simpa [← hve] using hv⟩
    rw [him]
    have hcov := integral_image_eq_integral_abs_det_fderiv_smul volume
      (s := Ω) (f := fun x ↦ L x) (f' := fun _ ↦ L.toContinuousLinearMap)
      hΩ_o.measurableSet (fun x _ ↦ L.hasFDerivAt.hasFDerivWithinAt) L.injective.injOn
      (fun w ↦ (jacMatrix gL w).det * ρ₂ (gL w - L y))
    rw [hcov]
    refine setIntegral_congr_fun hΩ_o.measurableSet fun x _ ↦ ?_
    have hsub : gL (L x) - L y = L (g x - y) := by simp [gL, map_sub]
    rw [hdet_conj x, hsub, smul_eq_mul]
    dsimp only [ρ₁]; rw [ContinuousLinearMap.det]; ring
  exact_mod_cast (hvalL.trans (hI_eq.trans hval.symm))

private lemma restrictSub_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Submodule ℝ E} {K : E → E} {x : V} (h : K x.1 ∈ V) :
    (restrictSub K x : E) = x.1 - K x.1 := by
  have hm : x.1 - K x.1 ∈ V := sub_mem x.2 h
  simp [restrictSub, hm]

private lemma continuousOn_restrictSub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Submodule ℝ E} {Ω : Set E} {K : E → E}
    (hK_c : ContinuousOn K (closure Ω)) (hK_V : ∀ x ∈ closure Ω, K x ∈ V) :
    ContinuousOn (restrictSub (V := V) K) (closure (Subtype.val ⁻¹' Ω : Set V)) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.subtype_mk ?_ _
  have hc : Continuous (fun x : closure (Subtype.val ⁻¹' Ω : Set V) ↦
      (x.1 : E) - K (x.1 : E)) :=
    (continuous_subtype_val.comp continuous_subtype_val).sub
      (hK_c.comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        fun x ↦ continuous_subtype_val.closure_preimage_subset Ω x.2)
  exact hc.congr fun x ↦
    (restrictSub_eq (hK_V _ (continuous_subtype_val.closure_preimage_subset Ω x.2))).symm

private lemma closure_preimage_val_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Submodule ℝ E} {Ω : Set E} {x : V}
    (hx : x ∈ closure (Subtype.val ⁻¹' Ω : Set V)) : x.1 ∈ closure Ω :=
  continuous_subtype_val.closure_preimage_subset Ω hx

private lemma frontier_preimage_val_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Submodule ℝ E} {Ω : Set E} {x : V}
    (hx : x ∈ frontier (Subtype.val ⁻¹' Ω : Set V)) : x.1 ∈ frontier Ω :=
  continuous_subtype_val.frontier_preimage_subset Ω hx

/-- **Canonical Heinz Brouwer Degree Family** on every real normed space `E`!
Every single field of `BrouwerDegreeFamily E` is proved unconditionally using only standard
axioms. -/
noncomputable def heinzBrouwerDegreeFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    BrouwerDegreeFamily E where
  deg V _ f Ω y :=
    let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    brouwerDegFin (e ∘ f ∘ e.symm) (e.symm ⁻¹' Ω) (e y)
  normalization_mem V _ Ω y hΩ_o hΩ_b hy := by
    let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    have hid : e ∘ id ∘ e.symm = id := funext fun z ↦ by simp
    change brouwerDegFin (e ∘ id ∘ e.symm) _ _ = _
    rw [hid]
    exact brouwerDegFin_normalization_mem (hΩ_o.preimage e.symm.continuous)
      (by
        have him : e.symm ⁻¹' Ω = e '' Ω := Set.ext fun z ↦
          ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
           fun ⟨v, hv, hve⟩ ↦ by simpa [← hve] using hv⟩
        rw [him]
        exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_b)
      (by simpa using hy)
  normalization_not_mem V _ Ω y hΩ_o hΩ_b hy := by
    let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    have hid : e ∘ id ∘ e.symm = id := funext fun z ↦ by simp
    change brouwerDegFin (e ∘ id ∘ e.symm) _ _ = _
    rw [hid]
    exact brouwerDegFin_normalization_not_mem (hΩ_o.preimage e.symm.continuous)
      (by
        have him : e.symm ⁻¹' Ω = e '' Ω := Set.ext fun z ↦
          ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
           fun ⟨v, hv, hve⟩ ↦ by simpa [← hve] using hv⟩
        rw [him]
        exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_b)
      (fun hm ↦ hy (by
        have hcl : e.symm (e y) ∈ closure Ω := e.symm.continuous.closure_preimage_subset Ω hm
        rwa [e.symm_apply_apply] at hcl))
  existence V _ f Ω y hΩ_o hΩ_b hf_c hfr hne := by
    let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    obtain ⟨z, hz, hfz⟩ := brouwerDegFin_existence (hΩ_o.preimage e.symm.continuous)
      (by
        have him : e.symm ⁻¹' Ω = e '' Ω := Set.ext fun z ↦
          ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
           fun ⟨v, hv, hve⟩ ↦ by simpa [← hve] using hv⟩
        rw [him]
        exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_b)
      (e.continuous.comp_continuousOn (hf_c.comp e.symm.continuous.continuousOn
        fun _ h ↦ e.symm.continuous.closure_preimage_subset Ω h))
      (fun w hw heq ↦ hfr (e.symm w) (e.symm.continuous.frontier_preimage_subset Ω hw)
        (e.injective (show e (f (e.symm w)) = e y from heq)))
      hne
    exact ⟨e.symm z, hz, e.injective (show e (f (e.symm z)) = e y from hfz)⟩
  additivity V _ f Ω Ω₁ Ω₂ y hΩ_o hΩ_b hΩ₁_o hΩ₂_o h1 h2 hdisj hf_c hsep := by
    let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    exact brouwerDegFin_additivity (hΩ_o.preimage e.symm.continuous)
      (by
        have him : e.symm ⁻¹' Ω = e '' Ω := Set.ext fun z ↦
          ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
           fun ⟨v, hv, hve⟩ ↦ by simpa [← hve] using hv⟩
        rw [him]
        exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_b)
      (hΩ₁_o.preimage e.symm.continuous) (hΩ₂_o.preimage e.symm.continuous)
      (preimage_mono h1) (preimage_mono h2) (hdisj.preimage e.symm)
      (e.continuous.comp_continuousOn (hf_c.comp e.symm.continuous.continuousOn
        fun _ h ↦ e.symm.continuous.closure_preimage_subset Ω h))
      fun w hw heq ↦ hsep (e.symm w)
        ⟨e.symm.continuous.closure_preimage_subset Ω hw.1, hw.2⟩
        (e.injective (show e (f (e.symm w)) = e y from heq))
  homotopy V _ H Ω y hΩ_o hΩ_b hH_c hH_fr := by
    let e : V ≃L[ℝ] (Fin (Module.finrank ℝ V) → ℝ) :=
      (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    exact brouwerDegFin_homotopy (hΩ_o.preimage e.symm.continuous)
      (by
        have him : e.symm ⁻¹' Ω = e '' Ω := Set.ext fun z ↦
          ⟨fun hz ↦ ⟨e.symm z, hz, e.apply_symm_apply z⟩,
           fun ⟨v, hv, hve⟩ ↦ by simpa [← hve] using hv⟩
        rw [him]
        exact e.toContinuousLinearMap.lipschitzWith.isBounded_image hΩ_b)
      (e.continuous.comp_continuousOn
        (hH_c.comp (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd)).continuousOn
          fun _ hp ↦ ⟨hp.1, e.symm.continuous.closure_preimage_subset Ω hp.2⟩))
      fun t ht w hw heq ↦ hH_fr t ht (e.symm w)
        (e.symm.continuous.frontier_preimage_subset Ω hw)
        (e.injective (show e (H (t, e.symm w)) = e y from heq))
  reduction V W _ _ hVW Ω K y hyV hΩ_o hΩ_b hK_c hK_V hfr := by
    let k := Module.finrank ℝ V
    let eV : V ≃L[ℝ] (Fin k → ℝ) := (Module.finBasis ℝ V).equivFun.toContinuousLinearEquiv
    let V' : Submodule ℝ W := V.comap W.subtype
    obtain ⟨U, hcompl⟩ := Submodule.exists_isCompl V'
    let m := Module.finrank ℝ U
    let eU : U ≃L[ℝ] (Fin m → ℝ) := (Module.finBasis ℝ U).equivFun.toContinuousLinearEquiv
    let eVV' : V ≃ₗ[ℝ] V' :=
      { toFun := fun v ↦ ⟨⟨v.1, hVW v.2⟩, v.2⟩
        invFun := fun v ↦ ⟨v.1.1, v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eSplit : W ≃ₗ[ℝ] (Fin k → ℝ) × (Fin m → ℝ) :=
      (Submodule.prodEquivOfIsCompl V' U hcompl).symm.trans
        (LinearEquiv.prodCongr (eVV'.symm.trans eV.toLinearEquiv) eU.toLinearEquiv)
    let eApp : ((Fin k → ℝ) × (Fin m → ℝ)) ≃ₗ[ℝ] (Fin (k + m) → ℝ) :=
      { toFun := fun p ↦ Fin.append p.1 p.2
        invFun := fun z ↦ (fun i ↦ z (Fin.castAdd m i), fun j ↦ z (Fin.natAdd k j))
        map_add' := fun p q ↦ funext fun r ↦ Fin.addCases (fun i ↦ by simp [Fin.append_left])
          (fun j ↦ by simp [Fin.append_right]) r
        map_smul' := fun c p ↦ funext fun r ↦ Fin.addCases (fun i ↦ by simp [Fin.append_left])
          (fun j ↦ by simp [Fin.append_right]) r
        left_inv := fun p ↦ Prod.ext
          (funext fun i ↦ Fin.append_left p.1 p.2 i)
          (funext fun j ↦ Fin.append_right p.1 p.2 j)
        right_inv := fun z ↦ funext fun r ↦ Fin.addCases (fun i ↦ by simp [Fin.append_left])
          (fun j ↦ by simp [Fin.append_right]) r }
    let eW : W ≃L[ℝ] (Fin (k + m) → ℝ) := (eSplit.trans eApp).toContinuousLinearEquiv
    let fV : (Fin k → ℝ) → (Fin k → ℝ) := eV ∘ restrictSub (V := V) K ∘ eV.symm
    let ΩV : Set (Fin k → ℝ) := eV.symm ⁻¹' (Subtype.val ⁻¹' Ω : Set V)
    let yV : Fin k → ℝ := eV ⟨y, hyV⟩
    let fW : (Fin (k + m) → ℝ) → (Fin (k + m) → ℝ) := eW ∘ restrictSub (V := W) K ∘ eW.symm
    let ΩW : Set (Fin (k + m) → ℝ) := eW.symm ⁻¹' (Subtype.val ⁻¹' Ω : Set W)
    let yW : Fin (k + m) → ℝ := eW ⟨y, hVW hyV⟩
    have hyW_eq : yW = Fin.append yV 0 := by
      have : eSplit ⟨y, hVW hyV⟩ = (yV, 0) := by
        change (LinearEquiv.prodCongr _ _) ((Submodule.prodEquivOfIsCompl V' U hcompl).symm
          ⟨y, hVW hyV⟩) = (yV, 0)
        have hsum : (Submodule.prodEquivOfIsCompl V' U hcompl) (eVV' ⟨y, hyV⟩, 0) = ⟨y, hVW hyV⟩ :=
          by simp [eVV']
        rw [← hsum, LinearEquiv.symm_apply_apply]; simp [yV]
      change eApp (eSplit ⟨y, hVW hyV⟩) = Fin.append yV 0
      rw [this]; rfl
    have hsplit_inv : ∀ (x : Fin k → ℝ) (v : Fin m → ℝ),
        (eW.symm (Fin.append x v)).1 = (eV.symm x).1 + (eU.symm v).1 := fun x v ↦ by
      have h1 : eApp.symm (Fin.append x v) = (x, v) :=
        Prod.ext (funext fun i ↦ Fin.append_left x v i) (funext fun j ↦ Fin.append_right x v j)
      change (eSplit.symm (eApp.symm (Fin.append x v))).1 = _
      rw [h1]
      rfl
    have hΩV_o : IsOpen ΩV := (hΩ_o.preimage continuous_subtype_val).preimage eV.symm.continuous
    have hΩW_o : IsOpen ΩW := (hΩ_o.preimage continuous_subtype_val).preimage eW.symm.continuous
    have hΩV_b : Bornology.IsBounded ΩV :=
      (Metric.isBounded_iff_subset_closedBall 0).mpr (by
        obtain ⟨R, hR⟩ := hΩ_b.subset_closedBall (0 : E)
        exact ⟨‖eV.toContinuousLinearMap‖ * max R 0, fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖(eV.symm z : E)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
          calc ‖z‖ = ‖eV (eV.symm z)‖ := by simp
            _ ≤ ‖eV.toContinuousLinearMap‖ * ‖eV.symm z‖ := eV.toContinuousLinearMap.le_opNorm _
            _ ≤ ‖eV.toContinuousLinearMap‖ * max R 0 :=
                mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _))
                (norm_nonneg _)⟩)
    have hΩW_b : Bornology.IsBounded ΩW :=
      (Metric.isBounded_iff_subset_closedBall 0).mpr (by
        obtain ⟨R, hR⟩ := hΩ_b.subset_closedBall (0 : E)
        exact ⟨‖eW.toContinuousLinearMap‖ * max R 0, fun z hz ↦ by
          rw [Metric.mem_closedBall, dist_zero_right]
          have : ‖(eW.symm z : E)‖ ≤ R := by
            simpa [Metric.mem_closedBall, dist_zero_right] using hR hz
          calc ‖z‖ = ‖eW (eW.symm z)‖ := by simp
            _ ≤ ‖eW.toContinuousLinearMap‖ * ‖eW.symm z‖ := eW.toContinuousLinearMap.le_opNorm _
            _ ≤ ‖eW.toContinuousLinearMap‖ * max R 0 :=
                mul_le_mul_of_nonneg_left (this.trans (le_max_left _ _))
                (norm_nonneg _)⟩)
    have hfV_c : ContinuousOn fV (closure ΩV) :=
      eV.continuous.comp_continuousOn ((continuousOn_restrictSub hK_c hK_V).comp
        eV.symm.continuous.continuousOn
        fun _ hz ↦ eV.symm.continuous.closure_preimage_subset _ hz)
    have hfW_c : ContinuousOn fW (closure ΩW) :=
      eW.continuous.comp_continuousOn ((continuousOn_restrictSub hK_c
        (fun x hx ↦ hVW (hK_V x hx))).comp eW.symm.continuous.continuousOn
        fun _ hz ↦ eW.symm.continuous.closure_preimage_subset _ hz)
    have hproj_K' : ∀ z (hz : z ∈ closure ΩW),
        let hcl := closure_preimage_val_subset (eW.symm.continuous.closure_preimage_subset _ hz)
        fW z = Fin.append
          ((fun i ↦ z (Fin.castAdd m i)) - eV ⟨K (eW.symm z).1, hK_V _ hcl⟩)
          (fun j ↦ z (Fin.natAdd k j)) := fun z hz ↦ by
      intro hcl
      have hK_v : K (eW.symm z).1 ∈ V := hK_V _ hcl
      have hr : (restrictSub (V := W) K (eW.symm z)).1 = (eW.symm z).1 - K (eW.symm z).1 :=
        restrictSub_eq (hVW hK_v)
      have heq_sub : restrictSub (V := W) K (eW.symm z) =
          eW.symm z - eVV' ⟨K (eW.symm z).1, hK_v⟩ := Subtype.ext (by simp [hr, eVV'])
      change eW (restrictSub (V := W) K (eW.symm z)) = _
      rw [heq_sub, map_sub, eW.apply_symm_apply]
      have h2 : eW (eVV' ⟨K (eW.symm z).1, hK_v⟩) =
          Fin.append (eV ⟨K (eW.symm z).1, hK_v⟩) 0 := by
        have hs : (Submodule.prodEquivOfIsCompl V' U hcompl)
            (eVV' ⟨K (eW.symm z).1, hK_v⟩, 0) = eVV' ⟨K (eW.symm z).1, hK_v⟩ := by simp
        change eApp ((LinearEquiv.prodCongr _ _) ((Submodule.prodEquivOfIsCompl V' U hcompl).symm
          (eVV' ⟨K (eW.symm z).1, hK_v⟩))) = _
        rw [← hs, LinearEquiv.symm_apply_apply]; simp [eApp]
      rw [h2]; funext r
      refine Fin.addCases (fun i ↦ by simp [Fin.append_left])
        (fun j ↦ by simp [Fin.append_right]) r
    have hfrV : ∀ z ∈ frontier ΩV, fV z ≠ yV := fun z hz heq ↦
      hfr (eV.symm z).1
        (frontier_preimage_val_subset (eV.symm.continuous.frontier_preimage_subset _ hz))
        (by
          have hcl := closure_preimage_val_subset
            (eV.symm.continuous.closure_preimage_subset _ (frontier_subset_closure hz))
          have h2 : (restrictSub (V := V) K (eV.symm z)).1 = (eV.symm z).1 - K (eV.symm z).1 :=
            restrictSub_eq (hK_V _ hcl)
          simpa [fV, yV, h2] using congrArg (fun u ↦ (eV.symm u).1) heq)
    have hfrW : ∀ z ∈ frontier ΩW, fW z ≠ yW := fun z hz heq ↦
      hfr (eW.symm z).1
        (frontier_preimage_val_subset (eW.symm.continuous.frontier_preimage_subset _ hz))
        (by
          have hcl := closure_preimage_val_subset
            (eW.symm.continuous.closure_preimage_subset _ (frontier_subset_closure hz))
          have h2 : (restrictSub (V := W) K (eW.symm z)).1 = (eW.symm z).1 - K (eW.symm z).1 :=
            restrictSub_eq (hVW (hK_V _ hcl))
          simpa [fW, yW, h2] using congrArg (fun u ↦ (eW.symm u).1) heq)
    -- Step 1: Compact fiber `S₁ = {x ∈ closure ΩV | fV x = yV} ⊆ ΩV`.
    set S₁ : Set (Fin k → ℝ) := {x ∈ closure ΩV | fV x = yV}
    have hS₁_sub : S₁ ⊆ ΩV := fun x hx ↦ by
      by_contra hnot; exact hfrV x ⟨hx.1, by rwa [hΩV_o.interior_eq]⟩ hx.2
    have hS₁_c : IsCompact S₁ := by
      have hcl : IsClosed S₁ := by
        refine IsSeqClosed.isClosed (fun u a hu hlim ↦ ?_)
        have ha : a ∈ closure ΩV :=
          isClosed_closure.mem_of_tendsto hlim (Eventually.of_forall fun n ↦ (hu n).1)
        refine ⟨ha, tendsto_nhds_unique
          ((hfV_c a ha).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
              (Eventually.of_forall fun n ↦ (hu n).1)))
          (tendsto_const_nhds.congr fun n ↦ (hu n).2.symm)⟩
      exact hΩV_b.isCompact_closure.of_isClosed_subset hcl (fun _ h ↦ h.1)
    -- Step 2: Find `ε_v > 0` so `P := O₁ × B(0, ε_v)` obeys `closure P ⊆ ΩW` and `S₁ × {0} ⊆ P`.
    have hthick : ∃ ε_v : ℝ, 0 < ε_v ∧
        ∀ x ∈ S₁, Metric.closedBall x ε_v ×ˢ Metric.closedBall (0 : Fin m → ℝ) ε_v ⊆
          (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2) ⁻¹' ΩW := by
      have hloc : ∀ x ∈ S₁, ∃ r : ℝ, 0 < r ∧
          Metric.closedBall x r ×ˢ Metric.closedBall (0 : Fin m → ℝ) r ⊆
            (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ Fin.append p.1 p.2) ⁻¹' ΩW := fun x hx ↦ by
        have h0 : Fin.append x 0 ∈ ΩW := by
          change (eW.symm (Fin.append x 0)).1 ∈ Ω
          rw [hsplit_inv x 0, map_zero]; simp only [ZeroMemClass.coe_zero, add_zero]
          exact hS₁_sub hx
        obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp
          (hΩW_o.preimage eApp.toContinuousLinearEquiv.continuous) (x, 0) h0
        refine ⟨r / 2, half_pos hr, fun p hp ↦ hsub ?_⟩
        exact lt_of_le_of_lt (max_le hp.1 hp.2) (half_lt_self hr)
      choose rx hrx hsub using hloc
      obtain ⟨F, hF⟩ := hS₁_c.elim_finite_subcover (fun x : S₁ ↦ Metric.ball x.1 (rx x.1 x.2 / 2))
        (fun _ ↦ Metric.isOpen_ball)
        (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (half_pos (hrx x hx))⟩)
      by_cases hne : F.Nonempty
      · refine ⟨F.inf' hne (fun x ↦ rx x.1 x.2 / 2),
          (Finset.lt_inf'_iff hne).mpr fun x _ ↦ half_pos (hrx x.1 x.2),
          fun x hx p hp ↦ ?_⟩
        obtain ⟨q, hq, hxq⟩ := mem_iUnion₂.mp (hF hx)
        have hle : F.inf' hne (fun y ↦ rx y.1 y.2 / 2) ≤ rx q.1 q.2 / 2 := Finset.inf'_le _ hq
        refine hsub q.1 q.2 ⟨?_, ?_⟩
        · rw [Metric.mem_closedBall]
          exact (dist_triangle p.1 x q.1).trans (by
            have h1 : dist p.1 x ≤ F.inf' hne (fun y ↦ rx y.1 y.2 / 2) := hp.1
            have h2 : dist x q.1 < rx q.1 q.2 / 2 := hxq
            linarith)
        · rw [Metric.mem_closedBall]
          exact hp.2.trans (hle.trans (half_le_self (hrx q.1 q.2).le))
      · exact ⟨1, zero_lt_one, fun x hx _ _ ↦ by
          obtain ⟨q, hq, _⟩ := mem_iUnion₂.mp (hF hx); exact absurd ⟨q, hq⟩ hne⟩
    obtain ⟨ε_v, hε_v, hthick_sub⟩ := hthick
    let O₁ : Set (Fin k → ℝ) := ⋃ x ∈ S₁, Metric.ball x (ε_v / 2)
    let O₂ : Set (Fin m → ℝ) := Metric.ball (0 : Fin m → ℝ) (ε_v / 2)
    let P : Set (Fin (k + m) → ℝ) := eApp '' (O₁ ×ˢ O₂)
    have hO₁_o : IsOpen O₁ := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
    have hO₂_o : IsOpen O₂ := Metric.isOpen_ball
    have hP_o : IsOpen P := (eApp.toContinuousLinearEquiv.toHomeomorph.isOpen_image).mpr
      (hO₁_o.prod hO₂_o)
    have hO₁_sub : O₁ ⊆ ΩV := by
      rintro z hz; obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
      have := hthick_sub x hx (a := (z, (0 : Fin m → ℝ)))
        ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hε_v.le) hzx),
          Metric.mem_closedBall_self hε_v.le⟩
      change (eW.symm (Fin.append z 0)).1 ∈ Ω at this
      rw [hsplit_inv z 0, map_zero] at this; simp only [ZeroMemClass.coe_zero, add_zero] at this
      exact this
    have hP_sub : P ⊆ ΩW := by
      rintro _ ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp hz
      exact hthick_sub x hx
        ⟨Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hε_v.le) hzx),
          Metric.ball_subset_closedBall (Metric.ball_subset_ball (half_le_self hε_v.le) hv)⟩
    have hP_cl_sub : closure P ⊆ ΩW := by
      have hcl_eq : closure P = eApp '' (closure O₁ ×ˢ closure O₂) := by
        change closure (eApp.toContinuousLinearEquiv.toHomeomorph '' (O₁ ×ˢ O₂)) =
          eApp.toContinuousLinearEquiv.toHomeomorph '' (closure O₁ ×ˢ closure O₂)
        rw [← eApp.toContinuousLinearEquiv.toHomeomorph.image_closure, closure_prod_eq]
      rw [hcl_eq]
      rintro _ ⟨⟨z, v⟩, ⟨hz, hv⟩, rfl⟩
      have hS₁_cb : closure O₁ ⊆ ⋃ x ∈ S₁, Metric.closedBall x (ε_v / 2) := by
        by_cases hne : S₁.Nonempty
        · have hcl_u : IsClosed (⋃ x ∈ S₁, Metric.closedBall x (ε_v / 2)) := by
            have heq_u : (⋃ x ∈ S₁, Metric.closedBall x (ε_v / 2)) =
                {z | Metric.infDist z S₁ ≤ ε_v / 2} := by
              ext z; simp only [mem_iUnion, Metric.mem_closedBall, mem_ofPred_eq]
              constructor
              · rintro ⟨x, hx, hzx⟩
                exact (Metric.infDist_le_dist_of_mem hx).trans hzx
              · intro hle
                obtain ⟨x, hx, hmin⟩ := hS₁_c.exists_isMinOn hne
                  (continuous_const.dist continuous_id).continuousOn
                refine ⟨x, hx, ?_⟩
                rw [show dist z x = Metric.infDist z S₁ from
                  le_antisymm ((Metric.le_infDist hne).mpr fun w hw ↦ hmin hw)
                    (Metric.infDist_le_dist_of_mem hx)]
                exact hle
            rw [heq_u]; exact isClosed_Iic.preimage (Metric.continuous_infDist_pt S₁)
          exact closure_minimal (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall) hcl_u
        · have hO1_e : O₁ = ∅ := by simp [O₁, Set.not_nonempty_iff_eq_empty.mp hne]
          simp [hO1_e]
      obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.mp (hS₁_cb hz)
      exact hthick_sub x hx
        ⟨Metric.closedBall_subset_closedBall (half_le_self hε_v.le) hzx,
          Metric.closedBall_subset_closedBall (half_le_self hε_v.le)
            (Metric.closure_ball_subset_closedBall hv)⟩
    -- Step 3: Excision on `ΩV` (`O₁ ⊆ ΩV`) and `ΩW` (`P ⊆ ΩW`).
    have hexcV : brouwerDegFin fV ΩV yV = brouwerDegFin fV O₁ yV := by
      have := brouwerDegFin_additivity hΩV_o hΩV_b hO₁_o isOpen_empty hO₁_sub (empty_subset _)
        (disjoint_empty _) hfV_c fun x hx heq ↦ hx.2 (Or.inl (mem_iUnion₂.mpr
          ⟨x, ⟨hx.1, heq⟩, Metric.mem_ball_self (half_pos hε_v)⟩))
      have hempty : brouwerDegFin fV ∅ yV = 0 := by
        have h := brouwerDegFin_existence (f := fV) (Ω := ∅) (y := yV)
          isOpen_empty Bornology.isBounded_empty (by simp) (by simp)
        by_contra hne; obtain ⟨_, hx, _⟩ := h hne; exact hx
      linarith
    have hexcW : brouwerDegFin fW ΩW yW = brouwerDegFin fW P yW := by
      have := brouwerDegFin_additivity hΩW_o hΩW_b hP_o isOpen_empty hP_sub (empty_subset _)
        (disjoint_empty _) hfW_c fun z hz heq ↦ by
          have hcl := closure_preimage_val_subset
            (eW.symm.continuous.closure_preimage_subset _ hz.1)
          have heq' : Fin.append ((fun i ↦ z (Fin.castAdd m i)) -
              eV ⟨K (eW.symm z).1, hK_V _ hcl⟩) (fun j ↦ z (Fin.natAdd k j)) =
              Fin.append yV 0 := (hproj_K' z hz.1).symm.trans (heq.trans hyW_eq)
          have hv0 : (fun j ↦ z (Fin.natAdd k j)) = 0 :=
            funext fun j ↦ by
              have := congrFun heq' (Fin.natAdd k j)
              simpa [Fin.append_right] using this
          set x : Fin k → ℝ := fun i ↦ z (Fin.castAdd m i)
          have hz_eq : z = Fin.append x 0 := funext fun r ↦
            Fin.addCases (fun i ↦ by simp [x, Fin.append_left])
              (fun j ↦ by simp [Fin.append_right, congrFun hv0 j]) r
          have hx_cl : x ∈ closure ΩV := by
            have hz_w : (eW.symm z).1 = (eV.symm x).1 := by
              rw [hz_eq, hsplit_inv, map_zero]; simp
            have hclV : (eV.symm x).1 ∈ closure Ω := by rwa [← hz_w]
            refine subset_closure ?_
            change (eV.symm x).1 ∈ Ω
            by_contra hnotΩ
            have hfx := congrFun heq'
            have hx_eq : x - eV ⟨K (eW.symm z).1, hK_V _ hcl⟩ = yV :=
              funext fun i ↦ by simpa [x, Fin.append_left] using hfx (Fin.castAdd m i)
            exact hfr (eV.symm x).1 ⟨hclV, by rwa [hΩ_o.interior_eq]⟩
              (by simpa [hz_w, yV] using congrArg (fun u ↦ (eV.symm u).1) hx_eq)
          have hfx_eq : fV x = yV := by
            have hz_w : (eW.symm z).1 = (eV.symm x).1 := by
              rw [hz_eq, hsplit_inv, map_zero]; simp
            have hK_v : K (eV.symm x).1 ∈ V := hK_V _ (by rw [← hz_w]; exact hcl)
            have hx_eq : x - eV ⟨K (eW.symm z).1, hK_V _ hcl⟩ = yV :=
              funext fun i ↦ by
                have := congrFun heq' (Fin.castAdd m i)
                simpa [x, Fin.append_left] using this
            have h2 : (restrictSub (V := V) K (eV.symm x)).1 = (eV.symm x).1 - K (eV.symm x).1 :=
              restrictSub_eq hK_v
            apply eV.symm.injective; apply Subtype.ext
            simpa [fV, yV, h2, hz_w] using congrArg (fun u ↦ (eV.symm u).1) hx_eq
          exact hz.2 (Or.inl ⟨(x, 0),
            ⟨mem_iUnion₂.mpr ⟨x, ⟨hx_cl, hfx_eq⟩, Metric.mem_ball_self (half_pos hε_v)⟩,
              Metric.mem_ball_self (half_pos hε_v)⟩, hz_eq.symm⟩)
      have hempty : brouwerDegFin fW ∅ yW = 0 := by
        have h := brouwerDegFin_existence (f := fW) (Ω := ∅) (y := yW)
          isOpen_empty Bornology.isBounded_empty (by simp) (by simp)
        by_contra hne; obtain ⟨_, hx, _⟩ := h hne; exact hx
      linarith
    -- Step 4: Homotopy `H(t, (x, v)) = (x - eV (K (eV.symm x + t • eU.symm v)), v)` on `P`.
    let fP : (Fin (k + m) → ℝ) → (Fin (k + m) → ℝ) :=
      fun z ↦ Fin.append (fV (fun i ↦ z (Fin.castAdd m i))) (fun j ↦ z (Fin.natAdd k j))
    let H : ℝ × (Fin (k + m) → ℝ) → (Fin (k + m) → ℝ) := fun p ↦
      let z := p.2
      let x := fun i ↦ z (Fin.castAdd m i)
      let v := fun j ↦ z (Fin.natAdd k j)
      let w : Fin (k + m) → ℝ := Fin.append x (p.1 • v)
      @dite _ ((eW.symm w).1 ∈ closure Ω) (Classical.propDecidable _) (fun hcl ↦
        Fin.append (x - eV ⟨K (eW.symm w).1, hK_V _ hcl⟩) v) (fun _ ↦ Fin.append x v)
    have hH_cl : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closure P,
        (eW.symm (Fin.append (fun i ↦ z (Fin.castAdd m i))
          (t • fun j ↦ z (Fin.natAdd k j)))).1 ∈ closure Ω := fun t ht z hz ↦ by
      have hcl_eq : closure P = eApp '' (closure O₁ ×ˢ closure O₂) := by
        change closure (eApp.toContinuousLinearEquiv.toHomeomorph '' (O₁ ×ˢ O₂)) =
          eApp.toContinuousLinearEquiv.toHomeomorph '' (closure O₁ ×ˢ closure O₂)
        rw [← eApp.toContinuousLinearEquiv.toHomeomorph.image_closure, closure_prod_eq]
      rw [hcl_eq] at hz
      obtain ⟨⟨x, v⟩, ⟨hx, hv⟩, rfl⟩ := hz
      have htv : t • v ∈ closure O₂ := by
        have h1 : ‖v‖ ≤ ε_v / 2 := by
          simpa [Metric.mem_closedBall, dist_zero_right] using
            Metric.closure_ball_subset_closedBall hv
        have h2 : ‖t • v‖ ≤ ε_v / 2 := by
          rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_of_le_one_left (norm_nonneg _) ht.2 |>.trans h1
        rw [show O₂ = Metric.ball (0 : Fin m → ℝ) (ε_v / 2) from rfl,
          closure_ball (0 : Fin m → ℝ) (half_pos hε_v).ne', Metric.mem_closedBall, dist_zero_right]
        exact h2
      have hmem : Fin.append x (t • v) ∈ closure P := by
        rw [hcl_eq]; exact ⟨(x, t • v), ⟨hx, htv⟩, rfl⟩
      have heq_l : (fun i ↦ eApp (x, v) (Fin.castAdd m i)) = x :=
        funext fun i ↦ Fin.append_left _ _ i
      have heq_r : (fun j ↦ eApp (x, v) (Fin.natAdd k j)) = v :=
        funext fun j ↦ Fin.append_right _ _ j
      have hm : Fin.append x (t • v) ∈ ΩW := hP_cl_sub hmem
      exact subset_closure (by simpa [ΩW, heq_l, heq_r] using hm)
    have hH_c : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure P) := by
      have hfst_c : Continuous (fun p : ℝ × (Fin (k + m) → ℝ) ↦
          fun i : Fin k ↦ p.2 (Fin.castAdd m i)) :=
        continuous_pi fun i ↦ (continuous_apply (Fin.castAdd m i)).comp continuous_snd
      have hsnd_c : Continuous (fun p : ℝ × (Fin (k + m) → ℝ) ↦
          fun j : Fin m ↦ p.2 (Fin.natAdd k j)) :=
        continuous_pi fun j ↦ (continuous_apply (Fin.natAdd k j)).comp continuous_snd
      have hpair_c : Continuous (fun p : ℝ × (Fin (k + m) → ℝ) ↦
          eApp (fun i ↦ p.2 (Fin.castAdd m i), p.1 • fun j ↦ p.2 (Fin.natAdd k j))) :=
        eApp.toContinuousLinearEquiv.continuous.comp (hfst_c.prodMk (continuous_fst.smul hsnd_c))
      have hw_c : Continuous (fun p : ℝ × (Fin (k + m) → ℝ) ↦
          (eW.symm (Fin.append (fun i ↦ p.2 (Fin.castAdd m i))
            (p.1 • fun j ↦ p.2 (Fin.natAdd k j)))).1) :=
        continuous_subtype_val.comp (eW.symm.continuous.comp hpair_c)
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub_c : Continuous (fun p : (Icc (0 : ℝ) 1 ×ˢ closure P : Set _) ↦
          ((fun i ↦ p.1.2 (Fin.castAdd m i)) -
            eV ⟨K (eW.symm (Fin.append (fun i ↦ p.1.2 (Fin.castAdd m i))
              (p.1.1 • fun j ↦ p.1.2 (Fin.natAdd k j)))).1,
              hK_V _ (hH_cl p.1.1 p.2.1 p.1.2 p.2.2)⟩,
            fun j ↦ p.1.2 (Fin.natAdd k j))) :=
        ((hfst_c.comp continuous_subtype_val).sub
          (eV.continuous.comp (Continuous.subtype_mk
            (hK_c.comp_continuous (hw_c.comp continuous_subtype_val)
              fun p ↦ hH_cl p.1.1 p.2.1 p.1.2 p.2.2) _))).prodMk
          (hsnd_c.comp continuous_subtype_val)
      refine (eApp.toContinuousLinearEquiv.continuous.comp hsub_c).congr fun p ↦ ?_
      change Fin.append _ _ = H p.1
      simp only [H, hH_cl p.1.1 p.2.1 p.1.2 p.2.2, ↓reduceDIte]
    have hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ frontier P, H (t, z) ≠ yW := fun t ht z hz heq ↦ by
      have hcl := hH_cl t ht z (frontier_subset_closure hz)
      simp only [H, hcl, ↓reduceDIte, hyW_eq] at heq
      have hv0 : (fun j ↦ z (Fin.natAdd k j)) = 0 :=
        funext fun j ↦ by simpa [Fin.append_right] using congrFun heq (Fin.natAdd k j)
      set x : Fin k → ℝ := fun i ↦ z (Fin.castAdd m i)
      have hz_eq : z = Fin.append x 0 := funext fun r ↦
        Fin.addCases (fun i ↦ by simp [x, Fin.append_left])
          (fun j ↦ by simp [Fin.append_right, congrFun hv0 j]) r
      have hx_cl : x ∈ closure O₁ := by
        have hcl_eq : closure P = eApp '' (closure O₁ ×ˢ closure O₂) := by
          change closure (eApp.toContinuousLinearEquiv.toHomeomorph '' (O₁ ×ˢ O₂)) =
            eApp.toContinuousLinearEquiv.toHomeomorph '' (closure O₁ ×ˢ closure O₂)
          rw [← eApp.toContinuousLinearEquiv.toHomeomorph.image_closure, closure_prod_eq]
        obtain ⟨⟨x', v'⟩, ⟨hx', _⟩, hxz⟩ := hcl_eq ▸ frontier_subset_closure hz
        have : x = x' := funext fun i ↦ by
          have hx' := congrFun hxz (Fin.castAdd m i)
          simpa [x, eApp, Fin.append_left] using hx'.symm
        rwa [this]
      have hfx : fV x = yV := by
        have h1 : x - eV ⟨K (eW.symm (Fin.append x (t • fun j ↦ z (Fin.natAdd k j)))).1,
            hK_V _ hcl⟩ = yV :=
          funext fun i ↦ by simpa [x, Fin.append_left] using congrFun heq (Fin.castAdd m i)
        have hwx : (eW.symm (Fin.append x (t • fun j ↦ z (Fin.natAdd k j)))).1 = (eV.symm x).1 := by
          rw [hv0, smul_zero, hsplit_inv, map_zero]; simp
        have hK_v : K (eV.symm x).1 ∈ V := hK_V _ (by rw [← hwx]; exact hcl)
        have h2 : (restrictSub (V := V) K (eV.symm x)).1 = (eV.symm x).1 - K (eV.symm x).1 :=
          restrictSub_eq hK_v
        apply eV.symm.injective; apply Subtype.ext
        simpa [fV, yV, h2, hwx] using congrArg (fun u ↦ (eV.symm u).1) h1
      have hx_S₁ : x ∈ S₁ := ⟨closure_mono hO₁_sub hx_cl, hfx⟩
      have hz_P : z ∈ P := by
        rw [hz_eq]
        exact ⟨(x, 0), ⟨mem_iUnion₂.mpr ⟨x, hx_S₁, Metric.mem_ball_self (half_pos hε_v)⟩,
          Metric.mem_ball_self (half_pos hε_v)⟩, rfl⟩
      exact hz.2 (hP_o.interior_eq.symm ▸ hz_P)
    have hP_b : Bornology.IsBounded P := hΩW_b.subset hP_sub
    have hhom := brouwerDegFin_homotopy hP_o hP_b hH_c hH_fr
    have hH0 : brouwerDegFin (fun z ↦ H (0, z)) P yW = brouwerDegFin fP P yW := by
      have heq_on : Set.EqOn (fun z ↦ H (0, z)) fP (closure P) := fun z hz ↦ by
        have hcl := hH_cl 0 ⟨le_rfl, zero_le_one⟩ z hz
        rw [zero_smul] at hcl
        simp only [H, zero_smul, hcl, ↓reduceDIte, fP]
        set x : Fin k → ℝ := fun i ↦ z (Fin.castAdd m i)
        have hwx : (eW.symm (Fin.append x 0)).1 = (eV.symm x).1 := by
          rw [hsplit_inv, map_zero]; simp
        have hK_v : K (eV.symm x).1 ∈ V := hK_V _ (by rw [← hwx]; exact hcl)
        have h2 : (restrictSub (V := V) K (eV.symm x)).1 = (eV.symm x).1 - K (eV.symm x).1 :=
          restrictSub_eq hK_v
        have hfV_x : fV x = x - eV ⟨K (eW.symm (Fin.append x 0)).1, hK_V _ hcl⟩ := by
          apply eV.symm.injective; apply Subtype.ext
          change (eV.symm (eV (restrictSub (V := V) K (eV.symm x)))).1 =
            (eV.symm (x - eV ⟨K (eW.symm (Fin.append x 0)).1, hK_V _ hcl⟩)).1
          rw [eV.symm_apply_apply, map_sub, eV.symm_apply_apply, Submodule.coe_sub, h2]
          dsimp only; rw [hwx]
        rw [hfV_x]
      exact brouwerDegFin_congr hP_o hP_b
        (hH_c.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hz ↦ ⟨⟨le_rfl, zero_le_one⟩, hz⟩)
        (hH_fr 0 ⟨le_rfl, zero_le_one⟩) heq_on
    have hH1 : brouwerDegFin (fun z ↦ H (1, z)) P yW = brouwerDegFin fW P yW := by
      have heq_on : Set.EqOn (fun z ↦ H (1, z)) fW (closure P) := fun z hz ↦ by
        have hcl := hH_cl 1 ⟨zero_le_one, le_rfl⟩ z hz
        rw [one_smul] at hcl
        have hzw : Fin.append (fun i ↦ z (Fin.castAdd m i))
            (fun j ↦ z (Fin.natAdd k j)) = z := funext fun r ↦
          Fin.addCases (fun i ↦ by simp [Fin.append_left]) (fun j ↦ by simp [Fin.append_right]) r
        rw [hzw] at hcl
        simp only [H, one_smul, hzw, hcl, ↓reduceDIte]
        exact (hproj_K' z (subset_closure (hP_cl_sub hz))).symm
      exact brouwerDegFin_congr hP_o hP_b
        (hH_c.comp (continuous_const.prodMk continuous_id).continuousOn
          fun _ hz ↦ ⟨⟨zero_le_one, le_rfl⟩, hz⟩)
        (hH_fr 1 ⟨zero_le_one, le_rfl⟩) heq_on
    -- Step 5: Exact product reduction on `P = O₁ × O₂` via `heinz_integral_prod_id`!
    have hO₁_b : Bornology.IsBounded O₁ := hΩV_b.subset hO₁_sub
    have hfr_O₁ : ∀ x ∈ frontier O₁, fV x ≠ yV := fun x hx heq ↦
      hx.2 (hO₁_o.interior_eq.symm ▸ mem_iUnion₂.mpr
        ⟨x, ⟨closure_mono hO₁_sub hx.1, heq⟩, Metric.mem_ball_self (half_pos hε_v)⟩)
    obtain ⟨δ₁, hδ₁, hgap₁⟩ := boundary_gap_fin hO₁_b (hfV_c.mono (closure_mono hO₁_sub)) hfr_O₁
    have hfr_P : ∀ z ∈ frontier P, fP z ≠ yW := fun z hz heq ↦
      hH_fr 0 ⟨le_rfl, zero_le_one⟩ z hz (by
        have hcl := hH_cl 0 ⟨le_rfl, zero_le_one⟩ z (frontier_subset_closure hz)
        rw [zero_smul] at hcl
        simp only [H, zero_smul, hcl, ↓reduceDIte]
        set x : Fin k → ℝ := fun i ↦ z (Fin.castAdd m i)
        have hwx : (eW.symm (Fin.append x 0)).1 = (eV.symm x).1 := by
          rw [hsplit_inv, map_zero]; simp
        have hK_v : K (eV.symm x).1 ∈ V := hK_V _ (hwx ▸ hcl)
        have h2 : (restrictSub (V := V) K (eV.symm x)).1 = (eV.symm x).1 - K (eV.symm x).1 :=
          restrictSub_eq hK_v
        have hfV_x : fV x = x - eV ⟨K (eW.symm (Fin.append x 0)).1, hK_V _ hcl⟩ := by
          apply eV.symm.injective; apply Subtype.ext
          change (eV.symm (eV (restrictSub (V := V) K (eV.symm x)))).1 =
            (eV.symm (x - eV ⟨K (eW.symm (Fin.append x 0)).1, hK_V _ hcl⟩)).1
          rw [eV.symm_apply_apply, map_sub, eV.symm_apply_apply, Submodule.coe_sub, h2]
          dsimp only; rw [hwx]
        rw [← hfV_x]; exact heq)
    have hfP_c : ContinuousOn fP (closure P) :=
      eApp.toContinuousLinearEquiv.continuous.comp_continuousOn
        ((hfV_c.comp (f := fun z : Fin (k + m) → ℝ ↦ fun i : Fin k ↦ z (Fin.castAdd m i))
          (continuous_pi fun i : Fin k ↦ continuous_apply (Fin.castAdd m i)).continuousOn
          fun z hz ↦ by
            have hcl_eq : closure P = eApp '' (closure O₁ ×ˢ closure O₂) := by
              change closure (eApp.toContinuousLinearEquiv.toHomeomorph '' (O₁ ×ˢ O₂)) =
                eApp.toContinuousLinearEquiv.toHomeomorph '' (closure O₁ ×ˢ closure O₂)
              rw [← eApp.toContinuousLinearEquiv.toHomeomorph.image_closure, closure_prod_eq]
            have hz' : z ∈ closure P := hz
            rw [hcl_eq] at hz'
            obtain ⟨⟨x', v'⟩, ⟨hx', _⟩, rfl⟩ := hz'
            simpa [eApp, Fin.append_left] using closure_mono hO₁_sub hx').prodMk
          (continuous_pi fun j : Fin m ↦ continuous_apply (Fin.natAdd k j)).continuousOn)
    obtain ⟨δ₂, hδ₂, hgap₂⟩ := boundary_gap_fin hP_b hfP_c hfr_P
    set δ : ℝ := min (min δ₁ δ₂) (ε_v / 2)
    have hδ : 0 < δ := lt_min (lt_min hδ₁ hδ₂) (half_pos hε_v)
    obtain ⟨gV, hgV_c, hgV_bd⟩ := exists_contDiff_approx_on_compact hO₁_b.isCompact_closure
      (hfV_c.mono (closure_mono hO₁_sub)) (half_pos hδ)
    let gP : (Fin (k + m) → ℝ) → (Fin (k + m) → ℝ) :=
      fun z ↦ Fin.append (gV (fun i ↦ z (Fin.castAdd m i))) (fun j ↦ z (Fin.natAdd k j))
    let ρ₁ := cubeBump (n := k) (δ / 2) (half_pos hδ)
    let ρ₂ := cubeBump (n := m) (δ / 2) (half_pos hδ)
    let ρP : (Fin (k + m) → ℝ) → ℝ := fun w ↦
      ρ₁ (fun i ↦ w (Fin.castAdd m i)) * ρ₂ (fun j ↦ w (Fin.natAdd k j))
    have hρ₁ := cubeBump_supported (n := k) (half_pos hδ)
    have hρ₂ := cubeBump_supported (n := m) (half_pos hδ)
    have hρP_supp : SupportedInCube (δ / 2) ρP :=
      ⟨(hρ₁.1.comp (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ ℝ (Fin.castAdd m i))).mul
        (hρ₂.1.comp (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ ℝ (Fin.natAdd k j))),
        HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall _ (δ / 2)) fun w hw ↦ by
          have h1 : (fun i ↦ w (Fin.castAdd m i)) ∈ tsupport ρ₁ :=
            subset_tsupport _ fun hz ↦ hw (by simp [ρP, hz])
          have h2 : (fun j ↦ w (Fin.natAdd k j)) ∈ tsupport ρ₂ :=
            subset_tsupport _ fun hz ↦ hw (by simp [ρP, hz])
          rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
          intro r
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
          · exact (norm_le_pi_norm (fun a ↦ w (Fin.castAdd m a)) i).trans
              (show ‖fun a ↦ w (Fin.castAdd m a)‖ < δ / 2 by
                simpa [Metric.mem_ball, dist_zero_right] using hρ₁.2.2 h1).le
          · exact (norm_le_pi_norm (fun a ↦ w (Fin.natAdd k a)) j).trans
              (show ‖fun a ↦ w (Fin.natAdd k a)‖ < δ / 2 by
                simpa [Metric.mem_ball, dist_zero_right] using hρ₂.2.2 h2).le,
        by
          have hcl : IsClosed {w : Fin (k + m) → ℝ |
              (fun i ↦ w (Fin.castAdd m i)) ∈ tsupport ρ₁ ∧
              (fun j ↦ w (Fin.natAdd k j)) ∈ tsupport ρ₂} := by
            have h1 : IsClosed ((fun w : Fin (k + m) → ℝ ↦ fun i : Fin k ↦ w (Fin.castAdd m i)) ⁻¹'
                tsupport ρ₁) :=
              (isClosed_tsupport ρ₁).preimage
                (continuous_pi fun i : Fin k ↦ continuous_apply (Fin.castAdd m i))
            have h2 : IsClosed ((fun w : Fin (k + m) → ℝ ↦ fun j : Fin m ↦ w (Fin.natAdd k j)) ⁻¹'
                tsupport ρ₂) :=
              (isClosed_tsupport ρ₂).preimage
                (continuous_pi fun j : Fin m ↦ continuous_apply (Fin.natAdd k j))
            exact h1.inter h2
          have hsub_s : Function.support ρP ⊆
              {w : Fin (k + m) → ℝ | (fun i ↦ w (Fin.castAdd m i)) ∈ tsupport ρ₁ ∧
                (fun j ↦ w (Fin.natAdd k j)) ∈ tsupport ρ₂} := fun w hw ↦
            ⟨subset_tsupport _ fun hz ↦ hw (by simp [ρP, hz]),
              subset_tsupport _ fun hz ↦ hw (by simp [ρP, hz])⟩
          refine (closure_minimal hsub_s hcl).trans fun w hw ↦ ?_
          rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff (half_pos hδ)]
          intro r
          refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
          · exact lt_of_le_of_lt (norm_le_pi_norm (fun a ↦ w (Fin.castAdd m a)) i)
              (by simpa [Metric.mem_ball, dist_zero_right] using hρ₁.2.2 hw.1)
          · exact lt_of_le_of_lt (norm_le_pi_norm (fun a ↦ w (Fin.natAdd k a)) j)
              (by simpa [Metric.mem_ball, dist_zero_right] using hρ₂.2.2 hw.2)⟩
    have hρP_int : ∫ w : Fin (k + m) → ℝ, ρP w = 1 := by
      let eqv : ((Fin k → ℝ) × (Fin m → ℝ)) ≃ᵐ (Fin (k + m) → ℝ) :=
        (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin k ⊕ Fin m ↦ ℝ)).symm.trans
          (MeasurableEquiv.piCongrLeft (fun _ : Fin (k + m) ↦ ℝ) finSumFinEquiv)
      have hmp : MeasurePreserving eqv (volume.prod volume) volume :=
        (measurePreserving_piCongrLeft (fun _ : Fin (k + m) ↦ (volume : Measure ℝ))
          finSumFinEquiv).comp
          (measurePreserving_sumPiEquivProdPi_symm (fun _ : Fin k ⊕ Fin m ↦ (volume : Measure ℝ)))
      have heq_a : ∀ p : (Fin k → ℝ) × (Fin m → ℝ), eqv p = Fin.append p.1 p.2 := fun p ↦ by
        ext r; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
        · simp only [eqv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
            Fin.append_left]
          have h1 : finSumFinEquiv (Sum.inl i) = Fin.castAdd m i := finSumFinEquiv_apply_left i
          rw [← h1, Equiv.piCongrLeft_apply_apply]; rfl
        · simp only [eqv, MeasurableEquiv.trans_apply, MeasurableEquiv.coe_piCongrLeft,
            Fin.append_right]
          have h1 : finSumFinEquiv (Sum.inr j) = Fin.natAdd k j := finSumFinEquiv_apply_right j
          rw [← h1, Equiv.piCongrLeft_apply_apply]; rfl
      rw [← hmp.integral_comp']
      have hrew : (fun p : (Fin k → ℝ) × (Fin m → ℝ) ↦ ρP (eqv p)) =
          fun p ↦ ρ₁ p.1 * ρ₂ p.2 := funext fun p ↦ by
        rw [heq_a p]; dsimp only [ρP]
        congr 1 <;> congr 1 <;> ext i <;> simp [Fin.append_left, Fin.append_right]
      rw [hrew, integral_prod_mul, cubeBump_integral (half_pos hδ),
        cubeBump_integral (half_pos hδ), one_mul]
    have hvalV := brouwerDegFin_eq_heinzIntegral hO₁_o hO₁_b (hfV_c.mono (closure_mono hO₁_sub)) hδ
      (fun x hx ↦ (min_le_left _ _).trans ((min_le_left _ _).trans (hgap₁ x hx)))
      (hgV_c.of_le (by simp)) hgV_bd hρ₁ (cubeBump_integral (half_pos hδ))
    have hvalP := brouwerDegFin_eq_heinzIntegral hP_o hP_b hfP_c hδ
      (fun z hz ↦ (min_le_left _ _).trans ((min_le_right _ _).trans (hgap₂ z hz)))
      (eApp.toContinuousLinearEquiv.contDiff.comp
        (((hgV_c.of_le (by simp)).comp (contDiff_pi.mpr fun i ↦
          contDiff_apply ℝ ℝ (Fin.castAdd m i))).prodMk
          (contDiff_pi.mpr fun j ↦ contDiff_apply ℝ ℝ (Fin.natAdd k j))))
      (fun z hz ↦ by
        have hx_cl : (fun i ↦ z (Fin.castAdd m i)) ∈ closure O₁ := by
          have hcl_eq : closure P = eApp '' (closure O₁ ×ˢ closure O₂) := by
            change closure (eApp.toContinuousLinearEquiv.toHomeomorph '' (O₁ ×ˢ O₂)) =
              eApp.toContinuousLinearEquiv.toHomeomorph '' (closure O₁ ×ˢ closure O₂)
            rw [← eApp.toContinuousLinearEquiv.toHomeomorph.image_closure, closure_prod_eq]
          have hz' : z ∈ closure P := hz
          rw [hcl_eq] at hz'
          obtain ⟨⟨x', v'⟩, ⟨hx', _⟩, rfl⟩ := hz'
          simpa [eApp, Fin.append_left] using hx'
        have hdiff_eq : gP z - fP z = Fin.append (gV (fun i ↦ z (Fin.castAdd m i)) -
            fV (fun i ↦ z (Fin.castAdd m i))) 0 := funext fun r ↦
          Fin.addCases (fun i ↦ by simp [gP, fP, Fin.append_left])
            (fun j ↦ by simp [gP, fP, Fin.append_right]) r
        have hnorm_eq : ‖gP z - fP z‖ =
            ‖gV (fun i ↦ z (Fin.castAdd m i)) - fV (fun i ↦ z (Fin.castAdd m i))‖ := by
          rw [hdiff_eq]
          refine le_antisymm ?_ ?_
          · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r ↦
              Fin.addCases (fun i ↦ by
                change ‖Fin.append _ (0 : Fin m → ℝ) (Fin.castAdd m i)‖ ≤ _
                rw [Fin.append_left]; exact norm_le_pi_norm _ i)
                (fun j ↦ by
                  change ‖Fin.append _ (0 : Fin m → ℝ) (Fin.natAdd k j)‖ ≤ _
                  rw [Fin.append_right]; simp [norm_nonneg]) r
          · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ by
              have hl := norm_le_pi_norm (Fin.append (gV (fun a ↦ z (Fin.castAdd m a)) -
                fV (fun a ↦ z (Fin.castAdd m a))) (0 : Fin m → ℝ)) (Fin.castAdd m i)
              rwa [Fin.append_left] at hl
        change ‖gP z - fP z‖ < δ / 2
        rw [hnorm_eq]; exact hgV_bd _ hx_cl)
      hρP_supp hρP_int
    have hprod := heinz_integral_prod_id (Ω := P) (Ω₁ := O₁) (Ω₂ := O₂) (f := gV) (y₁ := yV)
      (hgV_c.of_le (by simp)) hP_o hO₁_o hO₂_o
      hρ₁.1 hρ₂.1 hρ₁.2.1 hρ₂.2.1 (cubeBump_integral (half_pos hδ))
      (fun x v _ _ ↦ by
        constructor
        · rintro ⟨⟨x', v'⟩, ⟨hx', hv'⟩, heq⟩
          have hinj : (x, v) = (x', v') := eApp.injective heq.symm
          have hx_e : x = x' := congrArg Prod.fst hinj
          have hv_e : v = v' := congrArg Prod.snd hinj
          exact ⟨hx_e ▸ hx', hv_e ▸ hv'⟩
        · rintro ⟨hx, hv⟩; exact ⟨(x, v), ⟨hx, hv⟩, rfl⟩)
      (fun v hv ↦ by
        have hv_b := hρ₂.2.2 (subset_tsupport _ hv)
        simp only [Metric.mem_ball, dist_zero_right] at hv_b
        rw [Metric.mem_ball, dist_zero_right]; linarith [min_le_right (min δ₁ δ₂) (ε_v / 2)])
    rw [← hyW_eq] at hprod
    have hdegP_eq : brouwerDegFin fP P yW = brouwerDegFin fV O₁ yV := by
      exact_mod_cast (hvalP.trans (hprod.trans hvalV.symm))
    have hbasis_eq :
        (let e := (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv
         brouwerDegFin (e ∘ restrictSub (V := W) K ∘ e.symm)
           (e.symm ⁻¹' (Subtype.val ⁻¹' Ω : Set W)) (e ⟨y, hVW hyV⟩)) =
        brouwerDegFin fW ΩW yW := by
      let e := (Module.finBasis ℝ W).equivFun.toContinuousLinearEquiv
      let L : (Fin (k + m) → ℝ) ≃L[ℝ] (Fin (Module.finrank ℝ W) → ℝ) := eW.symm.trans e
      have hf_eq : (e ∘ restrictSub (V := W) K ∘ e.symm) = L ∘ fW ∘ L.symm := funext fun z ↦ by
        simp [L, fW]
      have hΩ_eq : e.symm ⁻¹' (Subtype.val ⁻¹' Ω : Set W) = L.symm ⁻¹' ΩW := Set.ext fun z ↦ by
        simp [L, ΩW]
      have hy_eq : e ⟨y, hVW hyV⟩ = L yW := by simp [L, yW]
      dsimp only
      rw [hf_eq, hΩ_eq, hy_eq]
      exact brouwerDegFin_conj_equiv L hΩW_o hΩW_b hfW_c hfrW
    exact hbasis_eq.trans
      (hexcW.trans (hH1.symm.trans (hhom.symm.trans (hH0.trans (hdegP_eq.trans hexcV.symm)))))

/-- **Unconditional Leray–Schauder Degree** on ANY real Banach space `E`
(instantiated canonically with the Heinz 1959 analytic Brouwer degree `heinzBrouwerDegreeFamily E`
— zero hypotheses, proved from standard axioms only!). -/
noncomputable def leraySchauderDegUncond {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (K : E → E) (y : E) : ℤ :=
  leraySchauderDeg (heinzBrouwerDegreeFamily E) Ω K y

/-- **Unconditional Leray–Schauder Normalization (interior)**. Ref: [lerayschauder1934]. -/
@[main_result, cite lerayschauder1934 "Chapter 6 (Unconditional Leray–Schauder normalization)"]
theorem leraySchauderDegUncond_normalization_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {y : E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hy : y ∈ Ω) :
    leraySchauderDegUncond Ω 0 y = 1 :=
  leraySchauderDeg_normalization_mem (heinzBrouwerDegreeFamily E) hΩ_open hΩ_bdd hy

/-- **Unconditional Leray–Schauder Normalization (exterior)**. Ref: [lerayschauder1934]. -/
@[main_result, cite lerayschauder1934
  "Unconditional Leray–Schauder exterior normalization"]
theorem leraySchauderDegUncond_normalization_not_mem {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {y : E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hy : y ∉ closure Ω) :
    leraySchauderDegUncond Ω 0 y = 0 :=
  leraySchauderDeg_normalization_not_mem (heinzBrouwerDegreeFamily E) hΩ_open hΩ_bdd hy

/-- **Unconditional Leray–Schauder Existence (Kronecker Principle)**. Ref: [lerayschauder1934]. -/
@[main_result, cite lerayschauder1934 "Chapter 6 (Unconditional Leray–Schauder existence)"]
theorem leraySchauderDegUncond_existence {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {K : E → E} {y : E}
    (hadm : IsLSAdmissible Ω K y) (hne : leraySchauderDegUncond Ω K y ≠ 0) :
    ∃ x ∈ Ω, x - K x = y :=
  leraySchauderDeg_existence (heinzBrouwerDegreeFamily E) hadm hne

/-- **Unconditional Leray–Schauder Homotopy Invariance**. Ref: [lerayschauder1934]. -/
@[main_result, cite lerayschauder1934
  "Unconditional Leray–Schauder homotopy invariance"]
theorem leraySchauderDegUncond_homotopy {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {H : ℝ × E → E} {y : E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))))
    (hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x - H (t, x) ≠ y) :
    leraySchauderDegUncond Ω (fun x ↦ H (0, x)) y =
      leraySchauderDegUncond Ω (fun x ↦ H (1, x)) y :=
  leraySchauderDeg_homotopy (heinzBrouwerDegreeFamily E) hΩ_open hΩ_bdd hH_cont hH_comp hH_fr

/-- **Unconditional Leray–Schauder Continuation Theorem**. Ref: [lerayschauder1934]. -/
@[main_result, cite lerayschauder1934 "Chapter 6 (Unconditional Leray–Schauder continuation)"]
theorem leraySchauderDegUncond_schaefer {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set E} {K : E → E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : IsCompact (closure (K '' closure Ω)))
    (hbdry : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x ≠ t • K x) :
    leraySchauderDegUncond Ω K 0 = 1 ∧ ∃ x ∈ Ω, K x = x :=
  leraySchauderDeg_schaefer (heinzBrouwerDegreeFamily E) hΩ_open hΩ_bdd h0 hK_cont hK_comp hbdry

end OptimizationDynamics.Foundations.Topology.BrouwerDegree
