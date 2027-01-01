/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.AlexandrovCrandallIshii
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.MeasureTheory.Function.Jacobian
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.MeanInequalities
import Mathlib.Topology.Compactness.Compact

/-!
# Alexandrov–Bakelman–Pucci (ABP) Maximum Principle on `ℝⁿ`

This module proves the **full, unconditional `n`-dimensional Alexandrov–Bakelman–Pucci (ABP)
maximum principle** (Gilbarg–Trudinger Thm. 9.1; Caffarelli–Cabré Thm. 3.2) for `C²(Ω) ∩ C⁰(Ω̄)`
functions on any bounded open domain `Ω ⊂ Fin n → ℝ` (arbitrary `n ≥ 1`, zero convexity
assumption on `Ω`, zero `hCI` assumption!):

1. **Euclidean ball & exact `n`-D scaling:**
   - `euclBall x₀ r := { x | euclNorm (x - x₀) < r }`,
     `unitBallVol n := (volume (euclBall 0 1)).toReal`.
   - `unitBallVol_pos`, `volume_euclBall_eq` (`volume (euclBall 0 r) = ofReal (r^n) * ω_n`).
2. **Upper concave envelope `upperConcaveEnv` & upper contact set `upperContactSet`:**
   - `upperConcaveEnv Ω u x := sInf { b + p ⬝ᵥ x | ∀ y ∈ Ω, max (u y) 0 ≤ b + p ⬝ᵥ y }`.
   - `upperContactSet Ω u := { x ∈ Ω | ∃ p, ∀ y ∈ Ω, u y ≤ u x + p ⬝ᵥ (y - x) }`.
   - Exact first- and second-order optimality on open `Ω` proved directly from `HasFDerivAt`
     of `u` and `g` (zero redundant `hhess` hypothesis!): at every `x ∈ upperContactSet Ω u`,
     `p = g x` and `(-H x).PosSemidef`.
3. **Geometric cone inclusion & volume bound:**
   - `abp_cone_subset_grad_image`: for `M = u x₀ - s > 0` (`x₀ ∈ Ω`, `u ≤ s` on `∂Ω`,
     `diam(Ω̄) ≤ D`), `euclBall 0 (M / D) ⊆ (fun x ↦ g x) '' upperContactSet Ω u`.
4. **Exact matrix AM–GM Hessian-determinant bound (`matrix_am_gm_det_le`):**
   - For any symmetric positive-definite `A` and symmetric positive-semidefinite `B`:
     `det B ≤ (trace (A * B) / n)^n / det A` (via `Matrix.IsHermitian.spectral_theorem` +
     `Real.geom_mean_le_arith_mean_weighted`).
5. **Unconditional ABP estimates:**
   - `abp_maximum_principle_ennreal`: **zero** integrability or measurability hypotheses on
     `A`, `f`, or `H`.
   - `abp_maximum_principle`: exact real ABP inequality under finite `L^n` integral on `Γ⁺(u)`.
   - `abp_weak_maximum_principle`: `trace (A x * H x) ≥ 0 ⇒ ∀ x ∈ closure Ω, u x ≤ s`.

## References

* [evans2010], Chapters 6 and 9 (Maximum principles and fully nonlinear elliptic PDE).
* [crandallishii1992], Section 3.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix MeasureTheory Finset
open scoped BigOperators ENNReal Pointwise

section EuclideanBall

variable {n : ℕ}

/-- Open Euclidean ball `{ x : Fin n → ℝ | euclNorm (x - x₀) < r }`. -/
def euclBall (x₀ : Fin n → ℝ) (r : ℝ) : Set (Fin n → ℝ) :=
  { x | euclNorm (x - x₀) < r }

/-- Lebesgue volume `ω_n` of the unit Euclidean ball in `Fin n → ℝ`. -/
noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (euclBall (0 : Fin n → ℝ) 1)).toReal

theorem continuous_euclNorm : Continuous (euclNorm : (Fin n → ℝ) → ℝ) := by
  unfold euclNorm euclSq dotProduct; fun_prop

theorem isOpen_euclBall (x₀ : Fin n → ℝ) (r : ℝ) : IsOpen (euclBall x₀ r) :=
  isOpen_lt (continuous_euclNorm.comp (continuous_id.sub continuous_const)) continuous_const

theorem measurableSet_euclBall (x₀ : Fin n → ℝ) (r : ℝ) : MeasurableSet (euclBall x₀ r) :=
  (isOpen_euclBall x₀ r).measurableSet

theorem mem_euclBall_self {x₀ : Fin n → ℝ} {r : ℝ} (hr : 0 < r) : x₀ ∈ euclBall x₀ r := by
  change euclNorm (x₀ - x₀) < r; simp [euclNorm, euclSq, hr]

theorem euclNorm_smul_nonneg {r : ℝ} (hr : 0 ≤ r) (v : Fin n → ℝ) :
    euclNorm (r • v) = r * euclNorm v := by
  unfold euclNorm euclSq dotProduct
  have hs : ∑ i : Fin n, (r • v) i * (r • v) i = r ^ 2 * ∑ i : Fin n, v i * v i := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
  rw [hs, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]

theorem volume_euclBall_lt_top (r : ℝ) : volume (euclBall (0 : Fin n → ℝ) r) < ⊤ := by
  have hsub : euclBall (0 : Fin n → ℝ) r ⊆ Metric.ball (0 : Fin n → ℝ) r := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : euclNorm x < r := by simpa [euclBall] using hx
    exact (norm_le_euclNorm x).trans_lt h1
  exact (measure_mono hsub).trans_lt Metric.isBounded_ball.measure_lt_top

theorem unitBallVol_pos (n : ℕ) : 0 < unitBallVol n := by
  unfold unitBallVol
  refine ENNReal.toReal_pos ?_ (volume_euclBall_lt_top 1).ne
  exact ((isOpen_euclBall (0 : Fin n → ℝ) 1).measure_pos volume
    ⟨0, mem_euclBall_self one_pos⟩).ne'

theorem volume_euclBall_eq {r : ℝ} (hr : 0 < r) :
    volume (euclBall (0 : Fin n → ℝ) r) =
      ENNReal.ofReal (r ^ n) * volume (euclBall (0 : Fin n → ℝ) 1) := by
  have hset : euclBall (0 : Fin n → ℝ) r = r • euclBall (0 : Fin n → ℝ) 1 := by
    ext x
    simp only [euclBall, mem_ofPred_eq, sub_zero, mem_smul_set_iff_inv_smul_mem₀ hr.ne']
    rw [euclNorm_smul_nonneg (inv_nonneg.mpr hr.le), inv_mul_lt_iff₀ hr, mul_one]
  rw [hset, MeasureTheory.Measure.addHaar_smul volume r (euclBall (0 : Fin n → ℝ) 1),
    Module.finrank_fin_fun, abs_of_pos (pow_pos hr n)]

theorem volume_euclBall_toReal {r : ℝ} (hr : 0 < r) :
    (volume (euclBall (0 : Fin n → ℝ) r)).toReal = r ^ n * unitBallVol n := by
  rw [volume_euclBall_eq hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr.le n)]
  rfl

end EuclideanBall

section MatrixAMGM

variable {n : ℕ}

/-- Symmetric square root of a symmetric positive-semidefinite matrix via spectral theorem. -/
private noncomputable def symmSqrt {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix (Fin n) (Fin n) ℝ :=
  let U : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  U * Matrix.diagonal (fun i ↦ Real.sqrt (hA.eigenvalues i)) * Uᵀ

private theorem symmSqrt_isSymm {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    (symmSqrt hA).IsSymm := by
  unfold symmSqrt Matrix.IsSymm
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

private theorem symmSqrt_mul_self {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    symmSqrt hA.isHermitian * symmSqrt hA.isHermitian = A := by
  let U : Matrix (Fin n) (Fin n) ℝ :=
    (hA.isHermitian.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  have hUtU : Uᵀ * U = 1 := by
    have h := (hA.isHermitian.eigenvectorUnitary : Matrix.unitaryGroup (Fin n) ℝ).2.1
    simpa [U, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  have hdiag : Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
      Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) =
      Matrix.diagonal hA.isHermitian.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; funext i; exact Real.mul_self_sqrt (hA.eigenvalues_nonneg i)
  have hspec : A = U * Matrix.diagonal hA.isHermitian.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using
      hA.isHermitian.spectral_theorem
  calc symmSqrt hA.isHermitian * symmSqrt hA.isHermitian
      = U * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
          (Uᵀ * U) * Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) * Uᵀ := by
          unfold symmSqrt; simp only [U, Matrix.mul_assoc]
    _ = U * (Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i)) *
          Matrix.diagonal (fun i ↦ Real.sqrt (hA.isHermitian.eigenvalues i))) * Uᵀ := by
          rw [hUtU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = A := by rw [hdiag, ← hspec]

/-- **Exact Matrix AM–GM Inequality:** for any `n ≥ 1`, any symmetric positive-definite matrix
`A : Matrix (Fin n) (Fin n) ℝ`, and any symmetric positive-semidefinite matrix
`B : Matrix (Fin n) (Fin n) ℝ`,
`det B ≤ (trace (A * B) / n) ^ n / det A`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 6, Matrix AM–GM determinant inequality" (relation := adapted)]
theorem matrix_am_gm_det_le (hn : 0 < n) {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (hB : B.PosSemidef) :
    B.det ≤ (Matrix.trace (A * B) / (n : ℝ)) ^ n / A.det := by
  have hdetA_pos : 0 < A.det := hA.det_pos
  rw [le_div_iff₀ hdetA_pos]
  let S := symmSqrt hA.isHermitian
  have hS_symm : S.IsSymm := symmSqrt_isSymm hA.isHermitian
  have hS_sq : S * S = A := symmSqrt_mul_self hA.posSemidef
  let M : Matrix (Fin n) (Fin n) ℝ := S * B * S
  have hM_psd : M.PosSemidef := by
    have hconj : Sᴴ = S := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS_symm.eq
    have h := hB.mul_mul_conjTranspose_same S
    rwa [hconj] at h
  have hdetM : M.det = B.det * A.det := by
    dsimp [M]
    rw [Matrix.det_mul, Matrix.det_mul,
      show S.det * B.det * S.det = B.det * (S.det * S.det) by ring, ← Matrix.det_mul, hS_sq]
  have htrM : Matrix.trace M = Matrix.trace (A * B) := by
    dsimp [M]; rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS_sq]
  have hne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hsum_w : ∑ _i : Fin n, (1 / (n : ℝ)) = 1 := by simp [hne]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (univ : Finset (Fin n))
    (fun _ ↦ (1 / (n : ℝ))) hM_psd.isHermitian.eigenvalues
    (fun _ _ ↦ by positivity) hsum_w (fun i _ ↦ hM_psd.eigenvalues_nonneg i)
  have hpow := pow_le_pow_left₀
    (Finset.prod_nonneg fun i _ ↦ Real.rpow_nonneg (hM_psd.eigenvalues_nonneg i) _) hamgm n
  have hprod_eq : (∏ i : Fin n, hM_psd.isHermitian.eigenvalues i ^ (1 / (n : ℝ))) ^ n =
      ∏ i : Fin n, hM_psd.isHermitian.eigenvalues i := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hi : 0 ≤ hM_psd.isHermitian.eigenvalues i := hM_psd.eigenvalues_nonneg i
    calc (hM_psd.isHermitian.eigenvalues i ^ (1 / (n : ℝ))) ^ n
        = (hM_psd.isHermitian.eigenvalues i ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
          rw [Real.rpow_natCast]
      _ = hM_psd.isHermitian.eigenvalues i ^ ((1 / (n : ℝ)) * (n : ℝ)) :=
          (Real.rpow_mul hi _ _).symm
      _ = hM_psd.isHermitian.eigenvalues i := by rw [one_div_mul_cancel hne, Real.rpow_one]
  have hsum_eq : ∑ i : Fin n, (1 / (n : ℝ)) * hM_psd.isHermitian.eigenvalues i =
      Matrix.trace M / (n : ℝ) := by
    rw [← Finset.mul_sum]
    have htr : Matrix.trace M = ∑ i : Fin n, hM_psd.isHermitian.eigenvalues i := by
      simpa using hM_psd.isHermitian.trace_eq_sum_eigenvalues
    rw [htr]; ring
  rw [hprod_eq, hsum_eq] at hpow
  have hdet_eq : M.det = ∏ i : Fin n, hM_psd.isHermitian.eigenvalues i := by
    simpa using hM_psd.isHermitian.det_eq_prod_eigenvalues
  rw [hdetM, hdet_eq, ← htrM] at *; exact hpow

/-- Pointwise Hessian determinant bound on the upper contact set. -/
theorem abp_hessian_det_bound (hn : 0 < n) {A H : Matrix (Fin n) (Fin n) ℝ} {f : ℝ}
    (hA : A.PosDef) (hH_nsd : (-H).PosSemidef) (hpde : f ≤ Matrix.trace (A * H)) :
    |H.det| ≤ (max (-f) 0 / (n : ℝ)) ^ n / A.det := by
  have hdet_neg : (-H).det = (-1 : ℝ) ^ n * H.det := by
    simpa [Fintype.card_fin] using Matrix.det_neg H
  have habs_det : |H.det| = (-H).det := by
    have hnn : 0 ≤ (-H).det := hH_nsd.det_nonneg
    have h1 : |(-H).det| = |H.det| := by
      rw [hdet_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [← h1, abs_of_nonneg hnn]
  have htr_le : Matrix.trace (A * (-H)) ≤ max (-f) 0 := by
    rw [Matrix.mul_neg, Matrix.trace_neg]
    exact (by linarith : -Matrix.trace (A * H) ≤ -f).trans (le_max_left _ _)
  have htr_nn : 0 ≤ Matrix.trace (A * (-H)) := by
    let S := symmSqrt hA.isHermitian
    have hconj : Sᴴ = S := by
      simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using (symmSqrt_isSymm hA.isHermitian).eq
    have hM := hH_nsd.mul_mul_conjTranspose_same S
    rw [hconj] at hM
    rw [← symmSqrt_mul_self hA.posSemidef, Matrix.mul_assoc, Matrix.trace_mul_comm]
    exact hM.trace_nonneg
  rw [habs_det]
  refine (matrix_am_gm_det_le hn hA hH_nsd).trans ?_
  refine div_le_div_of_nonneg_right ?_ hA.det_pos.le
  exact pow_le_pow_left₀ (div_nonneg htr_nn (Nat.cast_nonneg n))
    (div_le_div_of_nonneg_right htr_le (Nat.cast_nonneg n)) n

end MatrixAMGM

section UpperConcaveEnvelopeAndABP

variable {n : ℕ}

/-- **Upper concave envelope** of `u⁺` on `Ω`: infimum of all affine upper bounds. -/
noncomputable def upperConcaveEnv (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ (b : ℝ) (p : Fin n → ℝ),
    (∀ y ∈ Ω, max (u y) 0 ≤ b + dotProduct p y) ∧ r = b + dotProduct p x }

/-- **Upper contact set `Γ⁺(u)`** on `Ω`: points where `u` admits a global supporting affine plane
from above on `Ω`. -/
def upperContactSet (Ω : Set (Fin n → ℝ)) (u : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  { x ∈ Ω | ∃ p : Fin n → ℝ, ∀ y ∈ Ω, u y ≤ u x + dotProduct p (y - x) }

theorem upperConcaveEnv_ge_posPart {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {x : Fin n → ℝ} (hx : x ∈ Ω) (hne : ∃ (b : ℝ) (p : Fin n → ℝ),
      ∀ y ∈ Ω, max (u y) 0 ≤ b + dotProduct p y) :
    max (u x) 0 ≤ upperConcaveEnv Ω u x := by
  obtain ⟨b, p, hp⟩ := hne
  refine le_csInf ⟨b + dotProduct p x, b, p, hp, rfl⟩ ?_
  rintro _ ⟨b', p', h', rfl⟩
  exact h' x hx

theorem upperConcaveEnv_concaveOn {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    (hΩ : Convex ℝ Ω)
    (hbd : ∀ x ∈ Ω, ∃ b p, ∀ y ∈ Ω, max (u y) 0 ≤ b + dotProduct p y) :
    ConcaveOn ℝ Ω (upperConcaveEnv Ω u) := by
  refine ⟨hΩ, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
  set S := { r : ℝ | ∃ (c : ℝ) (p : Fin n → ℝ),
    (∀ y ∈ Ω, max (u y) 0 ≤ c + dotProduct p y) ∧ r = c + dotProduct p (a • x₁ + b • x₂) }
  have hS_ne : S.Nonempty := by
    obtain ⟨c, p, hcp⟩ := hbd x₁ hx₁; exact ⟨_, c, p, hcp, rfl⟩
  have h1 : ∀ c p, (∀ y ∈ Ω, max (u y) 0 ≤ c + dotProduct p y) →
      a * upperConcaveEnv Ω u x₁ + b * upperConcaveEnv Ω u x₂ ≤
        c + dotProduct p (a • x₁ + b • x₂) := fun c p hcp ↦ by
    have hbd1 : BddBelow { r : ℝ | ∃ (c' : ℝ) (p' : Fin n → ℝ),
        (∀ y ∈ Ω, max (u y) 0 ≤ c' + dotProduct p' y) ∧ r = c' + dotProduct p' x₁ } :=
      ⟨0, by rintro _ ⟨c', p', h', rfl⟩; exact (le_max_right _ _).trans (h' x₁ hx₁)⟩
    have hbd2 : BddBelow { r : ℝ | ∃ (c' : ℝ) (p' : Fin n → ℝ),
        (∀ y ∈ Ω, max (u y) 0 ≤ c' + dotProduct p' y) ∧ r = c' + dotProduct p' x₂ } :=
      ⟨0, by rintro _ ⟨c', p', h', rfl⟩; exact (le_max_right _ _).trans (h' x₂ hx₂)⟩
    have hm1 := csInf_le hbd1 ⟨c, p, hcp, rfl⟩
    have hm2 := csInf_le hbd2 ⟨c, p, hcp, rfl⟩
    have hlin : c + dotProduct p (a • x₁ + b • x₂) =
        a * (c + dotProduct p x₁) + b * (c + dotProduct p x₂) := by
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
      linarith
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left hm1 ha) (mul_le_mul_of_nonneg_left hm2 hb)
  refine le_csInf hS_ne ?_
  rintro _ ⟨c, p, hcp, rfl⟩
  exact h1 c p hcp

/-- Helper: if `u y ≤ u x + p ⬝ᵥ (y - x)` near `x` and `HasFDerivAt u (dotCLM (g x)) x`,
then `p = g x`. -/
private theorem eq_grad_of_local_support {u : (Fin n → ℝ) → ℝ} {x p q : Fin n → ℝ}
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

/-- **Measurability of `upperContactSet Ω u`** when `Ω` is open and `u, g` are continuous on `Ω`. -/
theorem measurableSet_upperContactSet {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    (hΩ_open : IsOpen Ω)
    (hgrad : ∀ x ∈ Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g Ω)
    (hu_cont : ContinuousOn u Ω) :
    MeasurableSet (upperContactSet Ω u) := by
  have heq : upperContactSet Ω u =
      Ω ∩ { x : Fin n → ℝ | ∀ y ∈ Ω, u y ≤ u x + dotProduct (g x) (y - x) } := by
    ext x; constructor
    · rintro ⟨hx, p, hp⟩
      have hpg : p = g x := eq_grad_of_local_support (hgrad x hx)
        (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ hp y hy)
      subst hpg; exact ⟨hx, hp⟩
    · rintro ⟨hx, h⟩; exact ⟨hx, g x, h⟩
  rw [heq]
  set S : Set (Fin n → ℝ) :=
    Ωᶜ ∪ ⋂ y ∈ Ω, { x : Fin n → ℝ | x ∉ Ω ∨ u y ≤ u x + dotProduct (g x) (y - x) }
  have hcl : IsClosed S := by
    refine (isClosed_compl_iff.mpr hΩ_open).union (isClosed_biInter fun y _ ↦ ?_)
    have hc : ContinuousOn (fun x ↦ u x + dotProduct (g x) (y - x)) Ω := by
      refine hu_cont.add ?_
      unfold dotProduct
      exact continuousOn_finsetSum _ fun i _ ↦
        ((continuous_apply i).comp_continuousOn hg_cont).mul
          (continuous_const.sub (continuous_apply i)).continuousOn
    rw [← isOpen_compl_iff]
    have hcomp : ({ x : Fin n → ℝ | x ∉ Ω ∨ u y ≤ u x + dotProduct (g x) (y - x) })ᶜ =
        Ω ∩ { x : Fin n → ℝ | u x + dotProduct (g x) (y - x) < u y } := by
      ext x; simp only [mem_compl_iff, mem_ofPred_eq, mem_inter_iff, not_or, not_not, not_le]
    rw [hcomp]
    exact hc.isOpen_inter_preimage hΩ_open isOpen_Iio
  have hmeas_inter : Ω ∩ S =
      Ω ∩ { x : Fin n → ℝ | ∀ y ∈ Ω, u y ≤ u x + dotProduct (g x) (y - x) } := by
    ext x; simp only [S, mem_inter_iff, Set.mem_union, mem_compl_iff, mem_iInter, mem_ofPred_eq]
    constructor
    · rintro ⟨hx, hnot | hall⟩
      · exact absurd hx hnot
      · exact ⟨hx, fun y hy ↦ (hall y hy).resolve_left (not_not.mpr hx)⟩
    · rintro ⟨hx, hall⟩
      exact ⟨hx, Or.inr fun y hy ↦ Or.inr (hall y hy)⟩
  rw [← hmeas_inter]
  exact hΩ_open.measurableSet.inter hcl.measurableSet

/-- **Second-order optimality on `upperContactSet Ω u`** proved directly from `HasFDerivAt`
of `u` and `g` (zero `hhess` hypothesis!): `(-H x).PosSemidef`. -/
theorem neg_hessian_psd_on_upperContactSet {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x : Fin n → ℝ} (hΩ_open : IsOpen Ω)
    (hx : x ∈ upperContactSet Ω u)
    (hgrad : ∀ y ∈ Ω, HasFDerivAt u (dotCLM (g y)) y)
    (hH_symm : (H x).IsSymm)
    (hg_diff : HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x) :
    (-H x).PosSemidef := by
  obtain ⟨hxΩ, p, hp⟩ := hx
  have hpg : p = g x := eq_grad_of_local_support (hgrad x hxΩ)
    (Filter.eventually_of_mem (hΩ_open.mem_nhds hxΩ) fun y hy ↦ hp y hy)
  subst hpg
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hH_symm.neg, fun v ↦ ?_⟩
  rw [star_trivial, Matrix.neg_mulVec, dotProduct_neg]
  suffices h : dotProduct v ((H x).mulVec v) ≤ 0 by linarith
  by_contra hpos; push Not at hpos
  let γ : ℝ → Fin n → ℝ := fun s ↦ x + s • v
  let φ : ℝ → ℝ := fun s ↦ u (γ s) - dotProduct (g x) (γ s)
  let φ' : ℝ → ℝ := fun s ↦ dotProduct (g (γ s) - g x) v
  have hγ_d : ∀ s, HasDerivAt γ v s := fun s ↦ by
    have h1 : HasDerivAt (fun t : ℝ ↦ x + t • v) (0 + (1 : ℝ) • v) s :=
      (hasDerivAt_const s x).add ((hasDerivAt_id s).smul_const v)
    simpa [γ] using h1
  have hγ_0 : γ 0 = x := by simp [γ]
  have hγ_ev : ∀ᶠ s : ℝ in 𝓝 0, γ s ∈ Ω :=
    ((hγ_d 0).continuousAt.tendsto).eventually (hγ_0 ▸ hΩ_open.mem_nhds hxΩ)
  have hφ'_0 : φ' 0 = 0 := by simp [φ', hγ_0]
  have hφ''_0 : HasDerivAt φ' (dotProduct v ((H x).mulVec v)) 0 := by
    have hgd : HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap (γ 0) := by
      rwa [hγ_0]
    have hgγ : HasDerivAt (fun s ↦ g (γ s)) ((H x).mulVec v) 0 := by
      have hc := hgd.comp_hasDerivAt 0 (hγ_d 0)
      simpa [Function.comp_def, Matrix.toLin'_apply] using hc
    have hsub : HasDerivAt (fun s ↦ g (γ s) - g x) ((H x).mulVec v) 0 := by
      have h := hgγ.sub (hasDerivAt_const 0 (g x))
      rw [sub_zero] at h; exact h
    let Lv : (Fin n → ℝ) →L[ℝ] ℝ := dotCLM v
    have hlv := Lv.hasFDerivAt.comp_hasDerivAt 0 hsub
    have heq_f : (⇑Lv ∘ fun s ↦ g (γ s) - g x) = φ' := funext fun s ↦ by
      change dotProduct v (g (γ s) - g x) = dotProduct (g (γ s) - g x) v
      exact dotProduct_comm _ _
    have hlv_eq : Lv ((H x).mulVec v) = dotProduct v ((H x).mulVec v) := rfl
    rw [heq_f, hlv_eq] at hlv; exact hlv
  have hφ'_pos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < φ' s := by
    have hlim := (hasDerivAt_iff_tendsto_slope_zero.mp hφ''_0).mono_left
      (nhdsWithin_mono (0 : ℝ) (fun s (hs : 0 < s) ↦ ne_of_gt hs))
    have hpos_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s⁻¹ • (φ' (0 + s) - φ' 0) :=
      hlim.eventually (Ioi_mem_nhds hpos)
    filter_upwards [hpos_ev, self_mem_nhdsWithin] with s hs hspos
    rw [zero_add, hφ'_0, sub_zero, smul_eq_mul] at hs
    have : 0 < s * (s⁻¹ * φ' s) := mul_pos hspos hs
    rwa [← mul_assoc, mul_inv_cancel₀ hspos.ne', one_mul] at this
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hφ'_pos_ev
  obtain ⟨r₁, hr₁, hpos_r₁⟩ := hφ'_pos_ev
  rw [Metric.eventually_nhds_iff] at hγ_ev
  obtain ⟨r₂, hr₂, hΩ_r₂⟩ := hγ_ev
  set r := min r₁ r₂ / 2
  have hr : 0 < r := by positivity
  have hφ_d : ∀ s ∈ Icc 0 r, HasDerivAt φ (φ' s) s := fun s hs ↦ by
    have hmem : γ s ∈ Ω := hΩ_r₂ (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      dsimp [r] at hs ⊢; linarith [hs.2, min_le_right r₁ r₂])
    have hu_d := (hgrad (γ s) hmem).comp_hasDerivAt s (hγ_d s)
    have hl_d := (dotCLM (g x)).hasFDerivAt.comp_hasDerivAt s (hγ_d s)
    have hsub := hu_d.sub hl_d
    have hφ_eq : φ = u ∘ γ - ⇑(dotCLM (g x)) ∘ γ := rfl
    have hφ'_eq : φ' s = dotCLM (g (γ s)) v - dotCLM (g x) v := by
      change dotProduct (g (γ s) - g x) v = dotProduct (g (γ s)) v - dotProduct (g x) v
      exact sub_dotProduct _ _ _
    rw [hφ_eq, hφ'_eq]; exact hsub
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope φ φ' hr
    (fun s hs ↦ (hφ_d s hs).continuousAt.continuousWithinAt)
    (fun s hs ↦ hφ_d s ⟨hs.1.le, hs.2.le⟩)
  have hc_pos : 0 < φ' c := hpos_r₁ (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
    dsimp [r] at hc ⊢; linarith [hc.2, min_le_left r₁ r₂]) hc.1
  have hgt : φ 0 < φ r := by
    rw [sub_zero] at hslope
    have h := (lt_div_iff₀ hr).mp (hslope ▸ hc_pos)
    linarith
  have hle : φ r ≤ φ 0 := by
    have hmem : γ r ∈ Ω := hΩ_r₂ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos hr]
      dsimp [r]; linarith [min_le_right r₁ r₂])
    have h1 := hp (γ r) hmem
    have hd : dotProduct (g x) (γ r - x) = dotProduct (g x) (γ r) - dotProduct (g x) x :=
      dotProduct_sub _ _ _
    dsimp [φ]; rw [hγ_0]; linarith
  linarith

/-- **Geometric cone inclusion for ABP:**
if `u` is continuous on compact `closure Ω`, `u ≤ s` on `frontier Ω`, `x₀ ∈ Ω`, `M := u x₀ - s > 0`,
and `euclNorm (x - y) ≤ D` on `closure Ω` (`D > 0`), then every slope `p` with
`euclNorm p < M / D` lies in `(fun x ↦ g x) '' upperContactSet Ω u`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 6, Geometric cone inclusion for the ABP estimate"
  (relation := adapted)]
theorem abp_cone_subset_grad_image {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)} {x₀ : Fin n → ℝ} {s D : ℝ}
    (hΩ_open : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hcont : ContinuousOn u (closure Ω))
    (hgrad : ∀ x ∈ Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hx₀ : x₀ ∈ Ω) (hbdy : ∀ y ∈ frontier Ω, u y ≤ s)
    (hD : 0 < D) (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, euclNorm (x - y) ≤ D)
    (_hM : 0 < u x₀ - s) :
    euclBall 0 ((u x₀ - s) / D) ⊆ (fun x ↦ g x) '' upperContactSet Ω u := by
  intro p hp
  have hp_lt : euclNorm p < (u x₀ - s) / D := by simpa [euclBall] using hp
  have hcont_φ : ContinuousOn (fun y ↦ u y - dotProduct p y) (closure Ω) :=
    hcont.sub (by unfold dotProduct; fun_prop : Continuous fun y ↦ dotProduct p y).continuousOn
  obtain ⟨xp, hxp_cl, hxp_max⟩ := hK.exists_isMaxOn ⟨x₀, subset_closure hx₀⟩ hcont_φ
  have hxp_Ω : xp ∈ Ω := by
    by_contra hnot
    have hfr : xp ∈ frontier Ω := ⟨hxp_cl, by rwa [hΩ_open.interior_eq]⟩
    have h1 : u x₀ - dotProduct p x₀ ≤ u xp - dotProduct p xp := hxp_max (subset_closure hx₀)
    have h2 : u xp ≤ s := hbdy xp hfr
    have h3 : dotProduct p (x₀ - xp) ≤ euclNorm p * D :=
      ((le_abs_self _).trans (abs_dotProduct_le_euclNorm p (x₀ - xp))).trans
        (mul_le_mul_of_nonneg_left (hdiam x₀ (subset_closure hx₀) xp hxp_cl) (euclNorm_nonneg p))
    have h4 : dotProduct p (x₀ - xp) = dotProduct p x₀ - dotProduct p xp :=
      dotProduct_sub _ _ _
    have h5 : euclNorm p * D < u x₀ - s := (lt_div_iff₀ hD).mp hp_lt
    linarith
  have hsup : ∀ y ∈ Ω, u y ≤ u xp + dotProduct p (y - xp) := fun y hy ↦ by
    have h : u y - dotProduct p y ≤ u xp - dotProduct p xp := hxp_max (subset_closure hy)
    have hl : dotProduct p (y - xp) = dotProduct p y - dotProduct p xp := dotProduct_sub _ _ _
    linarith
  have hpg : p = g xp := eq_grad_of_local_support (hgrad xp hxp_Ω)
    (Filter.eventually_of_mem (hΩ_open.mem_nhds hxp_Ω) fun y hy ↦ hsup y hy)
  exact ⟨xp, ⟨hxp_Ω, p, hsup⟩, hpg.symm⟩

/-- **Unconditional `ENNReal` Alexandrov–Bakelman–Pucci (ABP) Volume Estimate:**
zero integrability, zero measurability on `A`, `f`, or `H`, and zero `hhess`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 6, Unconditional ENNReal Alexandrov–Bakelman–Pucci volume estimate"
  (relation := adapted)]
theorem abp_maximum_principle_ennreal (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    {s D : ℝ}
    (hΩ_open : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hcont : ContinuousOn u (closure Ω))
    (hgrad : ∀ x ∈ Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g Ω)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    (hg_diff : ∀ x ∈ Ω, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA : ∀ x ∈ Ω, (A x).PosDef)
    (hpde : ∀ x ∈ Ω, f x ≤ Matrix.trace (A x * H x))
    (hbdy : ∀ y ∈ frontier Ω, u y ≤ s)
    (hD : 0 < D) (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, euclNorm (x - y) ≤ D)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω) :
    ENNReal.ofReal ((n : ℝ) ^ n * (max (u x₀ - s) 0 / D) ^ n * unitBallVol n) ≤
      ∫⁻ x in upperContactSet Ω u, ENNReal.ofReal (max (-f x) 0 ^ n / (A x).det) := by
  by_cases hM : u x₀ - s ≤ 0
  · rw [max_eq_right hM, zero_div, zero_pow hn.ne', mul_zero, zero_mul, ENNReal.ofReal_zero]
    exact bot_le
  · push Not at hM
    set Γ := upperContactSet Ω u
    have hΓ_meas : MeasurableSet Γ :=
      measurableSet_upperContactSet hΩ_open hgrad hg_cont (hcont.mono subset_closure)
    have hcone := abp_cone_subset_grad_image hΩ_open hK hcont hgrad hx₀ hbdy hD hdiam hM
    have h1 := measure_mono hcone (μ := volume)
    have h2 := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv (μ := volume) hΓ_meas
      (f := g) (f' := fun x ↦ (Matrix.toLin' (H x)).toContinuousLinearMap)
      (fun x hx ↦ (hg_diff x hx.1).hasFDerivWithinAt)
    have hn_pow_pos : (0 : ℝ) < (n : ℝ) ^ n := pow_pos (Nat.cast_pos.mpr hn) n
    have hmul : ENNReal.ofReal ((n : ℝ) ^ n) * volume (euclBall (0 : Fin n → ℝ) ((u x₀ - s) / D)) ≤
        ∫⁻ x in Γ, ENNReal.ofReal (max (-f x) 0 ^ n / (A x).det) := by
      have h12 := mul_le_mul_of_nonneg_left (h1.trans h2)
        (bot_le : (0 : ℝ≥0∞) ≤ ENNReal.ofReal ((n : ℝ) ^ n))
      have hcm := (MeasureTheory.lintegral_const_mul' (μ := volume.restrict Γ)
        (ENNReal.ofReal ((n : ℝ) ^ n))
        (fun x ↦ ENNReal.ofReal |((Matrix.toLin' (H x)).toContinuousLinearMap).det|)
        ENNReal.ofReal_ne_top).symm
      rw [hcm] at h12
      refine h12.trans (lintegral_mono_ae ((ae_restrict_mem hΓ_meas).mono fun x hx ↦ ?_))
      have hnsd : (-H x).PosSemidef :=
        neg_hessian_psd_on_upperContactSet hΩ_open hx hgrad (hH_symm x hx.1) (hg_diff x hx.1)
      have hdet_eq : ((Matrix.toLin' (H x)).toContinuousLinearMap).det = (H x).det := by
        change LinearMap.det (Matrix.toLin' (H x)) = (H x).det
        exact LinearMap.det_toLin' (H x)
      rw [hdet_eq, ← ENNReal.ofReal_mul hn_pow_pos.le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := abp_hessian_det_bound hn (hA x hx.1) hnsd (hpde x hx.1)
      have hrew : (n : ℝ) ^ n * ((max (-f x) 0 / (n : ℝ)) ^ n / (A x).det) =
          max (-f x) 0 ^ n / (A x).det := by
        rw [div_pow]; field_simp [hn_pow_pos.ne']
      calc (n : ℝ) ^ n * |(H x).det|
          ≤ (n : ℝ) ^ n * ((max (-f x) 0 / (n : ℝ)) ^ n / (A x).det) :=
            mul_le_mul_of_nonneg_left hb hn_pow_pos.le
        _ = max (-f x) 0 ^ n / (A x).det := hrew
    have hvol_eq : ENNReal.ofReal ((n : ℝ) ^ n) *
        volume (euclBall (0 : Fin n → ℝ) ((u x₀ - s) / D)) =
        ENNReal.ofReal ((n : ℝ) ^ n * (max (u x₀ - s) 0 / D) ^ n * unitBallVol n) := by
      rw [max_eq_left hM.le, ← ENNReal.ofReal_toReal (volume_euclBall_lt_top _).ne,
        volume_euclBall_toReal (div_pos hM hD), ← ENNReal.ofReal_mul hn_pow_pos.le, mul_assoc]
    rwa [hvol_eq] at hmul

/-- **Full Alexandrov–Bakelman–Pucci (ABP) Maximum Principle on `ℝⁿ`
(Gilbarg–Trudinger Thm. 9.1 / Caffarelli–Cabré Thm. 3.2):**
for ANY `n ≥ 1`, ANY bounded open domain `Ω ⊂ Fin n → ℝ` (no convexity required!) with
`diam(Ω̄) ≤ D`, ANY `u ∈ C²(Ω) ∩ C⁰(Ω̄)` with `u ≤ s` on `∂Ω`, ANY field of symmetric
positive-definite coefficient matrices `A(x)` and forcing `f(x)` with
`trace (A x * H x) ≥ f x` on `Ω` and finite `L^n` integral on `Γ⁺(u)`:
`u x₀ ≤ s + (D / (n * ω_n^(1/n))) * (∫⁻ x in Γ⁺, ofReal ((f⁻ x)^n / det (A x))).toReal^(1/n)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 6, Alexandrov–Bakelman–Pucci (ABP) maximum principle on R^n"
  (relation := adapted)]
theorem abp_maximum_principle (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {f : (Fin n → ℝ) → ℝ}
    {s D : ℝ}
    (hΩ_open : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hcont : ContinuousOn u (closure Ω))
    (hgrad : ∀ x ∈ Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g Ω)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    (hg_diff : ∀ x ∈ Ω, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA : ∀ x ∈ Ω, (A x).PosDef)
    (hpde : ∀ x ∈ Ω, f x ≤ Matrix.trace (A x * H x))
    (hfin : (∫⁻ x in upperContactSet Ω u,
      ENNReal.ofReal (max (-f x) 0 ^ n / (A x).det)) ≠ ⊤)
    (hbdy : ∀ y ∈ frontier Ω, u y ≤ s)
    (hD : 0 < D) (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, euclNorm (x - y) ≤ D)
    {x₀ : Fin n → ℝ} (hx₀ : x₀ ∈ Ω) :
    u x₀ ≤ s + (D / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ)))) *
      ((∫⁻ x in upperContactSet Ω u,
        ENNReal.ofReal (max (-f x) 0 ^ n / (A x).det)).toReal) ^ (1 / (n : ℝ)) := by
  have henn := abp_maximum_principle_ennreal hn hΩ_open hK hcont hgrad hg_cont hH_symm hg_diff hA
    hpde hbdy hD hdiam hx₀
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hω_pos : 0 < unitBallVol n := unitBallVol_pos n
  set I := ∫⁻ x in upperContactSet Ω u, ENNReal.ofReal (max (-f x) 0 ^ n / (A x).det)
  set M := max (u x₀ - s) 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  have hpow_le : (n : ℝ) ^ n * (M / D) ^ n * unitBallVol n ≤ I.toReal := by
    have htr := ENNReal.toReal_mono hfin henn
    rwa [ENNReal.toReal_ofReal (by positivity)] at htr
  have hroot := Real.rpow_le_rpow (by positivity) hpow_le (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  have hlhs : ((n : ℝ) ^ n * (M / D) ^ n * unitBallVol n) ^ (1 / (n : ℝ)) =
      ((n : ℝ) * (M / D)) * unitBallVol n ^ (1 / (n : ℝ)) := by
    rw [← mul_pow, Real.mul_rpow (pow_nonneg (by positivity) n) hω_pos.le,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  rw [hlhs] at hroot
  have hm := mul_le_mul_of_nonneg_left hroot
    (by positivity : 0 ≤ D / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ))))
  have hl : D / ((n : ℝ) * unitBallVol n ^ (1 / (n : ℝ))) *
      ((n : ℝ) * (M / D) * unitBallVol n ^ (1 / (n : ℝ))) = M := by
    field_simp [hD.ne', hn_pos.ne', (Real.rpow_pos_of_pos hω_pos _).ne']
  linarith [le_max_left (u x₀ - s) 0]

/-- **Weak Maximum Principle Corollary** directly from `abp_maximum_principle` (`f ≥ 0`).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 6, Weak maximum principle as a corollary of the ABP estimate"
  (relation := adapted)]
theorem abp_weak_maximum_principle (hn : 0 < n)
    {Ω : Set (Fin n → ℝ)} {u : (Fin n → ℝ) → ℝ}
    {g : (Fin n → ℝ) → (Fin n → ℝ)}
    {H A : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {s D : ℝ}
    (hΩ_open : IsOpen Ω) (hK : IsCompact (closure Ω))
    (hcont : ContinuousOn u (closure Ω))
    (hgrad : ∀ x ∈ Ω, HasFDerivAt u (dotCLM (g x)) x)
    (hg_cont : ContinuousOn g Ω)
    (hH_symm : ∀ x ∈ Ω, (H x).IsSymm)
    (hg_diff : ∀ x ∈ Ω, HasFDerivAt g (Matrix.toLin' (H x)).toContinuousLinearMap x)
    (hA : ∀ x ∈ Ω, (A x).PosDef)
    (hpde : ∀ x ∈ Ω, 0 ≤ Matrix.trace (A x * H x))
    (hbdy : ∀ y ∈ frontier Ω, u y ≤ s)
    (hD : 0 < D) (hdiam : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, euclNorm (x - y) ≤ D) :
    ∀ x ∈ closure Ω, u x ≤ s := by
  intro x hx
  by_cases hxΩ : x ∈ Ω
  · have hzero : (∫⁻ y in upperContactSet Ω u,
        ENNReal.ofReal (max (-(0 : ℝ)) 0 ^ n / (A y).det)) = 0 := by
      simp [zero_pow hn.ne']
    have h := abp_maximum_principle hn hΩ_open hK hcont hgrad hg_cont hH_symm hg_diff hA
      (f := fun _ ↦ 0) hpde (by rw [hzero]; exact ENNReal.zero_ne_top) hbdy hD hdiam hxΩ
    rw [hzero, ENNReal.toReal_zero, Real.zero_rpow (one_div_ne_zero (Nat.cast_ne_zero.mpr hn.ne')),
      mul_zero, add_zero] at h
    exact h
  · exact hbdy x ⟨hx, by rwa [hΩ_open.interior_eq]⟩

end UpperConcaveEnvelopeAndABP

end OptimizationDynamics.PDE.Viscosity
