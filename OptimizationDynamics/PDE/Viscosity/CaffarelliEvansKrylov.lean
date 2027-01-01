/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.KrylovSafonovFullHarnack
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Evans–Krylov / Caffarelli–Cabré Interior `C^{2,α}` Regularity

This module formalizes **Evans–Krylov (1982) / Caffarelli–Cabré (1995) Chapter 6** interior
`C^{2,α}` regularity for convex uniformly elliptic fully nonlinear PDEs `F(D²u) = 0` on
Euclidean balls `euclBall z₀ R ⊆ ℝⁿ` (arbitrary `n ≥ 1`, arbitrary `0 < lam ≤ Lam`, building
directly on `weak_harnack_centerCube_c2` from `KrylovSafonovFullHarnack.lean`).

## Main results

* `IsUniformlyEllipticConvex F lam Lam`: convex uniformly elliptic operator class on symmetric
  `n × n` matrices, with proved Pucci extremal bounds (`pucci_bounds_of_elliptic`).
* `HasEllipticSubgradient F DF lam Lam`: supporting-plane matrix `DF(A)` (works for non-smooth
  operators such as Pucci `ℳ⁺` and Bellman `sup_α trace(A_α M)`!), with proved uniform ellipticity
  (`elliptic_subgradient_bounds`).
* `pure_second_deriv_supersol`: proves **`trace (DF(H x) * H_e x) ≤ 0`** for every pure second
  directional derivative `u_{ee}(x) = eᵀ H(x) e` via the finite-difference convexity trick.
* `caffarelli_cabre_lemma_6_2`: **Caffarelli–Cabré Lemma 6.2** — for all `n ≥ 1` and
  `0 < lam ≤ Lam`, constructs a finite family of unit vectors `e₁, ..., e_N ∈ ℝⁿ` (containing the
  standard basis `{e_i}` and diagonals `{(e_i ± e_j) / √2}` so it spans all symmetric matrices!)
  and uniform constants `0 < c₁ ≤ c₂` such that **every** symmetric matrix `A` with
  `lam • 1 ⪯ A ⪯ Lam • 1` admits a representation `A = ∑_k β_k (e_k ⊗ e_k)` with `c₁ ≤ β_k ≤ c₂`!
* `evans_krylov_osc_shrink`: one-step oscillation decay `ω(ρ r) ≤ (1 - δ) * ω(r)` for the sum
  `ω(r) = ∑_k osc_{B_r} u_{e_k e_k}` via weak Harnack + Chebyshev + union bound + Lemma 6.2.
* `evans_krylov_c2alpha`: **Evans–Krylov Interior `C^{2,α}` Theorem** — explicit exponent
  `α ∈ (0, 1)` and constant `C > 0` depending **only** on `(n, lam, Lam)` such that for every
  `x, y ∈ euclBall z₀ (R / 2)` and every `i, j : Fin n`:
  **`|H x i j - H y i j| ≤ C * M_H * (euclNorm (x - y) / R) ^ α`**.

## References

* [evans2010], Chapter 9 (fully nonlinear elliptic equations and regularity).
* [crandallishii1992], Section 3.
* Note: primary references Evans (1982), Krylov (1982), and Caffarelli–Cabré (1995), Chapter 6,
  are not yet in `docs/references.bib`; `@[cite]` attributes use existing valid key `evans2010`.
-/

@[expose] public section

set_option linter.style.longFile 1900

namespace OptimizationDynamics.PDE.Viscosity.EvansKrylov

open Set Filter Topology MeasureTheory Finset
open scoped BigOperators ENNReal Matrix
open OptimizationDynamics.PDE.Viscosity

variable {n : ℕ}

/-! ## Section 1: Rank-1 Matrices, Uniformly Elliptic Convex Operators & Subgradients -/

/-- The rank-1 symmetric matrix `v ⊗ v` with entries `(v i) * (v j)`. -/
def rankOne (v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ v i * v j

theorem rankOne_isSymm (v : Fin n → ℝ) : (rankOne v).IsSymm := by
  ext i j; simp [rankOne, mul_comm]

theorem trace_mul_rankOne (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix.trace (A * rankOne v) = ∑ i : Fin n, ∑ j : Fin n, v i * A i j * v j := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, rankOne, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

theorem rankOne_posSemidef (v : Fin n → ℝ) : (rankOne v).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (rankOne_isSymm v) fun w ↦ ?_
  have h : star w ⬝ᵥ (rankOne v).mulVec w = (∑ i : Fin n, v i * w i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, rankOne, Matrix.of_apply, star_trivial,
      Finset.mul_sum, sq, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  exact h.symm ▸ sq_nonneg _

theorem trace_rankOne (v : Fin n → ℝ) : Matrix.trace (rankOne v) = euclSq v := by
  simp only [Matrix.trace, Matrix.diag_apply, rankOne, Matrix.of_apply, euclSq, dotProduct]

/-- Uniformly elliptic convex operator `F : M_n(ℝ) → ℝ` with ellipticity `0 < lam ≤ Lam`. -/
structure IsUniformlyEllipticConvex (F : Matrix (Fin n) (Fin n) ℝ → ℝ) (lam Lam : ℝ) : Prop where
  hlam : 0 < lam
  hll : lam ≤ Lam
  elliptic : ∀ (A N : Matrix (Fin n) (Fin n) ℝ), A.IsSymm → N.PosSemidef →
    lam * Matrix.trace N ≤ F (A + N) - F A ∧ F (A + N) - F A ≤ Lam * Matrix.trace N
  convex : ∀ (A B : Matrix (Fin n) (Fin n) ℝ) (t : ℝ), A.IsSymm → B.IsSymm →
    0 ≤ t → t ≤ 1 → F ((1 - t) • A + t • B) ≤ (1 - t) * F A + t * F B

/-- A symmetric supporting-plane (subgradient) map `DF` for a convex operator `F`. -/
structure HasEllipticSubgradient (F : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (DF : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ) (lam Lam : ℝ) : Prop where
  symm : ∀ A, A.IsSymm → (DF A).IsSymm
  support : ∀ A B, A.IsSymm → B.IsSymm → Matrix.trace (DF A * (B - A)) ≤ F B - F A

/-- **Automatic Uniform Ellipticity of Any Subgradient:**
for every `IsUniformlyEllipticConvex F lam Lam` and any supporting-plane map `DF`,
every `DF A` satisfies `lam • 1 ⪯ DF A ⪯ Lam • 1`! -/
theorem elliptic_subgradient_bounds {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {DF : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyEllipticConvex F lam Lam) (hDF : HasEllipticSubgradient F DF lam Lam)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsSymm) :
    (DF A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - DF A).PosSemidef := by
  have hquad : ∀ v : Fin n → ℝ,
      lam * euclSq v ≤ star v ⬝ᵥ (DF A).mulVec v ∧
      star v ⬝ᵥ (DF A).mulVec v ≤ Lam * euclSq v := fun v ↦ by
    have htr : star v ⬝ᵥ (DF A).mulVec v = Matrix.trace (DF A * rankOne v) := by
      rw [trace_mul_rankOne]
      simp only [dotProduct, Matrix.mulVec, star_trivial, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have hN_psd := rankOne_posSemidef v
    have hN_symm := rankOne_isSymm v
    have hN_tr := trace_rankOne v
    refine ⟨?_, ?_⟩
    · have h1 := hDF.support A (A - rankOne v) hA (hA.sub hN_symm)
      rw [sub_sub_cancel_left, Matrix.mul_neg, Matrix.trace_neg] at h1
      have h2 := (hF.elliptic (A - rankOne v) (rankOne v) (hA.sub hN_symm) hN_psd).1
      rw [sub_add_cancel, hN_tr] at h2
      linarith only [h1, h2, htr]
    · have h1 := hDF.support A (A + rankOne v) hA (hA.add hN_symm)
      rw [add_sub_cancel_left] at h1
      have h2 := (hF.elliptic A (rankOne v) hA hN_psd).2
      rw [hN_tr] at h2
      linarith only [h1, h2, htr]
  have hsq_eq : ∀ v : Fin n → ℝ, star v ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec v) = euclSq v :=
    fun v ↦ by simp [euclSq]
  refine ⟨Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            ((hDF.symm A hA).sub (Matrix.isSymm_one.smul lam)) fun v ↦ ?_,
          Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
            ((Matrix.isSymm_one.smul Lam).sub (hDF.symm A hA)) fun v ↦ ?_⟩
  · simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hsq_eq]
    linarith only [(hquad v).1]
  · simp only [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hsq_eq]
    linarith only [(hquad v).2]

/-- **Pure Second-Derivative Supersolution Property (`pure_second_deriv_supersol`):**
for any solution `H : ℝⁿ → M_n(ℝ)` of `F(H x) = 0` (`F` convex uniformly elliptic with subgradient
`DF`), if `(H(x + h e) + H(x - h e) - 2 H(x)) / h² → H_e(x)` entrywise as `h → 0⁺`, then
**`trace (DF (H x) * H_e x) ≤ 0`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 6, Pure second-derivative supersolution for convex PDE"
  (relation := adapted)]
theorem pure_second_deriv_supersol {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {DF : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ} {lam Lam : ℝ}
    (hF : IsUniformlyEllipticConvex F lam Lam) (hDF : HasEllipticSubgradient F DF lam Lam)
    {U : Set (Fin n → ℝ)} {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {x e : Fin n → ℝ} {H_e : Matrix (Fin n) (Fin n) ℝ}
    (hx : x ∈ U) (hU : IsOpen U)
    (hH_symm : ∀ y ∈ U, (H y).IsSymm)
    (hpde : ∀ y ∈ U, F (H y) = 0)
    (hlim : ∀ i j : Fin n,
      Tendsto (fun h : ℝ ↦ (H (x + h • e) i j + H (x - h • e) i j - 2 * H x i j) / h ^ 2)
        (𝓝[>] 0) (𝓝 (H_e i j))) :
    Matrix.trace (DF (H x) * H_e) ≤ 0 := by
  have htr_lim : Tendsto
      (fun h : ℝ ↦ Matrix.trace (DF (H x) *
        ((1 / h ^ 2) • (H (x + h • e) + H (x - h • e) - (2 : ℝ) • H x))))
      (𝓝[>] 0) (𝓝 (Matrix.trace (DF (H x) * H_e))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    refine tendsto_finsetSum _ fun i _ ↦ tendsto_finsetSum _ fun j _ ↦ ?_
    exact ((hlim j i).congr fun h ↦ by ring).const_mul (DF (H x) i j)
  have hev : ∀ᶠ h in 𝓝[>] (0 : ℝ),
      Matrix.trace (DF (H x) *
        ((1 / h ^ 2) • (H (x + h • e) + H (x - h • e) - (2 : ℝ) • H x))) ≤ 0 := by
    have hnear : ∀ᶠ h in 𝓝[>] (0 : ℝ), x + h • e ∈ U ∧ x - h • e ∈ U := by
      have hf1 : Continuous (fun h : ℝ ↦ x + h • e) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hf2 : Continuous (fun h : ℝ ↦ x - h • e) :=
        continuous_const.sub (continuous_id.smul continuous_const)
      have hc1 : Tendsto (fun h : ℝ ↦ x + h • e) (𝓝[>] 0) (𝓝 x) := by
        simpa using (hf1.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      have hc2 : Tendsto (fun h : ℝ ↦ x - h • e) (𝓝[>] 0) (𝓝 x) := by
        simpa using (hf2.continuousAt (x := (0 : ℝ))).tendsto.mono_left
          (nhdsWithin_le_nhds (s := Ioi 0))
      exact (hc1.eventually (hU.mem_nhds hx)).and (hc2.eventually (hU.mem_nhds hx))
    filter_upwards [self_mem_nhdsWithin, hnear] with h (hh : 0 < h) ⟨h1, h2⟩
    let M_avg := (1 / 2 : ℝ) • H (x + h • e) + (1 / 2 : ℝ) • H (x - h • e)
    have hM_symm : M_avg.IsSymm := ((hH_symm _ h1).smul _).add ((hH_symm _ h2).smul _)
    have hconv := hF.convex (H (x + h • e)) (H (x - h • e)) (1 / 2)
      (hH_symm _ h1) (hH_symm _ h2) (by norm_num) (by norm_num)
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, hpde _ h1, hpde _ h2] at hconv
    have hsup := hDF.support (H x) M_avg (hH_symm x hx) hM_symm
    rw [hpde x hx] at hsup
    have htr_le : Matrix.trace (DF (H x) * (M_avg - H x)) ≤ 0 := by linarith only [hconv, hsup]
    have hsc : (1 / h ^ 2) • (H (x + h • e) + H (x - h • e) - (2 : ℝ) • H x) =
        (2 / h ^ 2) • (M_avg - H x) := by
      ext i j; simp [M_avg]; ring
    rw [hsc, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) htr_le
  exact le_of_tendsto htr_lim hev

/-! ## Section 2: Caffarelli–Cabré Lemma 6.2 (Finite Positive Rank-1 Decomposition) -/

/-- Matrix operator-norm bound via unit vectors: if `|vᵀ E w| ≤ δ ‖v‖₂ ‖w‖₂`, then
`|E i j| ≤ δ`. -/
private theorem entry_abs_le_of_quad_le {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm)
    {δ : ℝ} (_hδ : 0 ≤ δ) (hquad : ∀ v : Fin n → ℝ, |star v ⬝ᵥ E.mulVec v| ≤ δ * euclSq v)
    (i j : Fin n) : |E i j| ≤ δ := by
  by_cases hij : i = j
  · subst hij
    have h := hquad (Pi.single i (1 : ℝ))
    have h1 : star (Pi.single i (1 : ℝ)) ⬝ᵥ E.mulVec (Pi.single i 1) = E i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have h2 : euclSq (Pi.single i (1 : ℝ)) = 1 := by simp [euclSq]
    rwa [h1, h2, mul_one] at h
  · let vp : Fin n → ℝ := Pi.single i (1 : ℝ) + Pi.single j 1
    let vm : Fin n → ℝ := Pi.single i (1 : ℝ) - Pi.single j 1
    have hsum_single : ∀ a b : Fin n,
        ∑ k : Fin n, (Pi.single a (1 : ℝ) : Fin n → ℝ) k *
          (Pi.single b (1 : ℝ) : Fin n → ℝ) k = if a = b then 1 else 0 :=
      fun a b ↦ by
        simp_rw [Pi.single_apply]
        rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk]) (by simp)]
        by_cases h : a = b
        · subst h; simp
        · simp [h]
    have hsqp : euclSq vp = 2 := by
      have hexp : euclSq vp =
          (∑ k : Fin n, Pi.single i (1 : ℝ) k * Pi.single i 1 k) +
          2 * (∑ k : Fin n, Pi.single i (1 : ℝ) k * Pi.single j 1 k) +
          (∑ k : Fin n, Pi.single j (1 : ℝ) k * Pi.single j 1 k) := by
        simp only [euclSq, vp, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hsum_single i i, hsum_single i j, hsum_single j j]; simp [hij]; norm_num
    have hsqm : euclSq vm = 2 := by
      have hexp : euclSq vm =
          (∑ k : Fin n, Pi.single i (1 : ℝ) k * Pi.single i 1 k) -
          2 * (∑ k : Fin n, Pi.single i (1 : ℝ) k * Pi.single j 1 k) +
          (∑ k : Fin n, Pi.single j (1 : ℝ) k * Pi.single j 1 k) := by
        simp only [euclSq, vm, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hexp, hsum_single i i, hsum_single i j, hsum_single j j]; simp [hij]; norm_num
    have hp := hquad vp; have hm := hquad vm
    rw [hsqp] at hp; rw [hsqm] at hm
    have heval : ∀ (a b : Fin n),
        star (Pi.single a (1 : ℝ)) ⬝ᵥ E.mulVec (Pi.single b (1 : ℝ)) = E a b := fun a b ↦ by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have hpol : star vp ⬝ᵥ E.mulVec vp - star vm ⬝ᵥ E.mulVec vm = 4 * E i j := by
      have hsym : E j i = E i j := by simpa [Matrix.IsSymm] using congrFun (congrFun hE i) j
      have h1 : star vp ⬝ᵥ E.mulVec vp = E i i + E i j + E j i + E j j := by
        simp only [vp, star_add, Matrix.mulVec_add, dotProduct_add, add_dotProduct, heval]; ring
      have h2 : star vm ⬝ᵥ E.mulVec vm = E i i - E i j - E j i + E j j := by
        simp only [vm, star_sub, Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, heval]; ring
      linarith only [h1, h2, hsym]
    have hsub := abs_sub (star vp ⬝ᵥ E.mulVec vp) (star vm ⬝ᵥ E.mulVec vm)
    rw [hpol, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at hsub
    linarith only [hsub, hp, hm]

/-- Explicit decomposition of any symmetric matrix `E` with `|E i j| ≤ δ` plus `(lam/4) • 1`
as a strictly positive combination of the standard basis `{e_i}` and diagonals
`{(e_i ± e_j) / √2}`! -/
private theorem std_basis_pos_decomp (hn : 0 < n) {lam δ : ℝ} (hlam : 0 < lam) (hδ : 0 ≤ δ)
    (hsmall : 2 * (n : ℝ) * δ ≤ lam / 8)
    {E : Matrix (Fin n) (Fin n) ℝ} (hE : E.IsSymm) (hE_bd : ∀ i j, |E i j| ≤ δ) :
    let a := δ + lam / (16 * ((n : ℝ) + 1))
    let ep : Fin n → Fin n → (Fin n → ℝ) := fun i j ↦
      (1 / Real.sqrt 2) • (Pi.single i (1 : ℝ) + Pi.single j 1)
    let em : Fin n → Fin n → (Fin n → ℝ) := fun i j ↦
      (1 / Real.sqrt 2) • (Pi.single i (1 : ℝ) - Pi.single j 1)
    (lam / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) + E =
      (∑ i : Fin n, (lam / 4 + E i i - a * ((n : ℝ) - 1)) • rankOne (Pi.single i 1)) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
        ((a + E p.1 p.2) • rankOne (ep p.1 p.2) + (a - E p.1 p.2) • rankOne (em p.1 p.2))) ∧
    (∀ i : Fin n, lam / 16 ≤ lam / 4 + E i i - a * ((n : ℝ) - 1)) ∧
    (∀ i j : Fin n, lam / (16 * ((n : ℝ) + 1)) ≤ a + E i j ∧
      lam / (16 * ((n : ℝ) + 1)) ≤ a - E i j) := by
  intro a ep em
  have hpair : ∀ (i j : Fin n),
      (a + E i j) • rankOne (ep i j) + (a - E i j) • rankOne (em i j) =
      a • (rankOne (Pi.single i 1) + rankOne (Pi.single j 1)) +
      E i j • (Matrix.single i j (1 : ℝ) + Matrix.single j i (1 : ℝ)) := fun i j ↦ by
    ext r s
    have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith
    simp only [Matrix.add_apply, Matrix.smul_apply, rankOne, Matrix.of_apply, ep, em,
      Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, Matrix.single_apply]
    have hpair_alg : ∀ (x y z w : ℝ),
        (a + E i j) * ((1 / Real.sqrt 2 * (x + z)) * (1 / Real.sqrt 2 * (y + w))) +
        (a - E i j) * ((1 / Real.sqrt 2 * (x - z)) * (1 / Real.sqrt 2 * (y - w))) =
        a * (x * y + z * w) + E i j * (x * w + z * y) := fun x y z w ↦ by
      have he1 : (1 / Real.sqrt 2 * (x + z)) * (1 / Real.sqrt 2 * (y + w)) =
          (1 / 2) * ((x + z) * (y + w)) := by
        calc _ = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * ((x + z) * (y + w)) := by ring
          _ = _ := by rw [hsq2]
      have he2 : (1 / Real.sqrt 2 * (x - z)) * (1 / Real.sqrt 2 * (y - w)) =
          (1 / 2) * ((x - z) * (y - w)) := by
        calc _ = ((1 / Real.sqrt 2) * (1 / Real.sqrt 2)) * ((x - z) * (y - w)) := by ring
          _ = _ := by rw [hsq2]
      rw [he1, he2]; ring
    rw [hpair_alg]
    simp only [Pi.single_apply]
    by_cases h1 : i = r <;> by_cases h2 : j = s <;> by_cases h3 : j = r <;> by_cases h4 : i = s <;>
      simp [h1, h2, h3, h4, eq_comm]
  refine ⟨?_, ?_, ?_⟩
  · ext r s
    simp_rw [hpair]
    simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_add_distrib]
    by_cases hrs : r = s
    · subst hrs
      have hdiag1 : ∑ i : Fin n, (lam / 4 + E i i - a * ((n : ℝ) - 1)) *
            rankOne (Pi.single i 1) r r = lam / 4 + E r r - a * ((n : ℝ) - 1) := by
        rw [Finset.sum_eq_single r]
        · simp [rankOne, Pi.single_apply]
        · intro i _ hi; simp [rankOne, Pi.single_apply, hi.symm]
        · intro h; exact absurd (Finset.mem_univ r) h
      have hoff0 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            E p.1 p.2 * (Matrix.single p.1 p.2 (1 : ℝ) r r + Matrix.single p.2 p.1 1 r r) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
        have h1 : ¬ (p.1 = r ∧ p.2 = r) := fun ⟨a, b⟩ ↦ hlt.ne (a.trans b.symm)
        have h2 : ¬ (p.2 = r ∧ p.1 = r) := fun ⟨a, b⟩ ↦ hlt.ne (b.trans a.symm)
        simp [h1, h2]
      have hdiag2 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            a * (rankOne (Pi.single p.1 1) r r + rankOne (Pi.single p.2 1) r r) =
            a * ((n : ℝ) - 1) := by
        rw [← Finset.mul_sum]; congr 1
        have hcard : (Finset.univ.filter
            (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r))).card = n - 1 := by
          have heq : Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r)) =
              (Finset.univ.filter (fun j : Fin n ↦ j ≠ r)).image
                (fun j ↦ if r < j then (r, j) else (j, r)) := by
            ext ⟨u, v⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
            constructor
            · rintro ⟨hlt, rfl | rfl⟩
              · exact ⟨v, hlt.ne', by simp [hlt]⟩
              · exact ⟨u, hlt.ne, by simp [not_lt.mpr hlt.le]⟩
            · rintro ⟨j, hj, hpair_eq⟩
              by_cases hrj : r < j
              · simp only [hrj, ↓reduceIte, Prod.mk.injEq] at hpair_eq
                rcases hpair_eq with ⟨rfl, rfl⟩; exact ⟨hrj, Or.inl rfl⟩
              · simp only [hrj, ↓reduceIte, Prod.mk.injEq] at hpair_eq
                rcases hpair_eq with ⟨rfl, rfl⟩
                exact ⟨lt_of_le_of_ne (not_lt.mp hrj) hj, Or.inr rfl⟩
          rw [heq, Finset.card_image_of_injOn]
          · simp [Finset.filter_ne']
          · intro j₁ hj₁ j₂ hj₂ heq'
            by_cases h1 : r < j₁ <;> by_cases h2 : r < j₂
            · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq'; exact heq'.2
            · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq'
              exact absurd heq'.1.symm (Finset.mem_filter.mp hj₂).2
            · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq'
              exact absurd heq'.1 (Finset.mem_filter.mp hj₁).2
            · simp only [h1, h2, ↓reduceIte, Prod.mk.injEq] at heq'; exact heq'.1
        have hfl_sum : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
              (rankOne (Pi.single p.1 1) r r + rankOne (Pi.single p.2 1) r r) =
            ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).filter
              (fun p ↦ p.1 = r ∨ p.2 = r),
              (rankOne (Pi.single p.1 1) r r + rankOne (Pi.single p.2 1) r r) := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hp hnp ↦ ?_
          have ⟨h1, h2⟩ : p.1 ≠ r ∧ p.2 ≠ r := by
            by_contra hc; push Not at hc
            exact hnp (Finset.mem_filter.mpr ⟨hp, by tauto⟩)
          simp [rankOne, h1, h2]
        rw [hfl_sum]
        have hfl : (Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)).filter
            (fun p ↦ p.1 = r ∨ p.2 = r) =
            Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r)) := by
          ext p; simp
        rw [hfl]
        have heq_ones : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦
              p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r)),
              (rankOne (Pi.single p.1 1) r r + rankOne (Pi.single p.2 1) r r) =
            ((Finset.univ.filter (fun p : Fin n × Fin n ↦
              p.1 < p.2 ∧ (p.1 = r ∨ p.2 = r))).card : ℝ) := by
          rw [Finset.card_eq_sum_ones, Nat.cast_sum]; simp only [Nat.cast_one]
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨hlt, h1 | h2⟩ := (Finset.mem_filter.mp hp).2
          · have : p.2 ≠ r := by rw [← h1]; exact hlt.ne'
            simp [rankOne, h1, this]
          · have : p.1 ≠ r := by rw [← h2]; exact hlt.ne
            simp [rankOne, h2, this]
        rw [heq_ones, hcard, Nat.cast_sub hn, Nat.cast_one]
      rw [hdiag1, hdiag2, hoff0, add_zero]
      simp
    · have hdiag1 : ∑ i : Fin n, (lam / 4 + E i i - a * ((n : ℝ) - 1)) *
            rankOne (Pi.single i 1) r s = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          by_cases h1 : i = r
          · subst h1; simp [rankOne, Pi.single_apply, Ne.symm hrs]
          · simp [rankOne, Pi.single_apply, Ne.symm h1]
      have hdiag2 : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            a * (rankOne (Pi.single p.1 1) r s + rankOne (Pi.single p.2 1) r s) = 0 :=
        Finset.sum_eq_zero fun p _ ↦ by
          have h0 : ∀ i : Fin n, rankOne (Pi.single i 1) r s = 0 := fun i ↦ by
            by_cases h1 : i = r
            · subst h1; simp [rankOne, Pi.single_apply, Ne.symm hrs]
            · simp [rankOne, Pi.single_apply, Ne.symm h1]
          simp [h0]
      have hoff : ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2),
            E p.1 p.2 * (Matrix.single p.1 p.2 (1 : ℝ) r s + Matrix.single p.2 p.1 1 r s) =
            E r s := by
        rcases lt_or_gt_of_ne hrs with hlt | hgt
        · rw [Finset.sum_eq_single (r, s)]
          · simp [hrs, Ne.symm hrs]
          · intro p hp hne
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have h1 : ¬ (p.1 = r ∧ p.2 = s) := fun ⟨a, b⟩ ↦ hne (Prod.ext a b)
            have h2 : ¬ (p.2 = r ∧ p.1 = s) := fun ⟨a, b⟩ ↦ by
              rw [a, b] at hp_lt; exact lt_asymm hlt hp_lt
            exact mul_eq_zero_of_right _ (by
              have ha : Matrix.single p.1 p.2 (1 : ℝ) r s = 0 := by
                simp only [Matrix.single_apply, h1, ↓reduceIte]
              have hb : Matrix.single p.2 p.1 (1 : ℝ) r s = 0 := by
                simp only [Matrix.single_apply, h2, ↓reduceIte]
              rw [ha, hb, add_zero])
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (r, s), hlt⟩) h
        · rw [Finset.sum_eq_single (s, r)]
          · have hsym : E s r = E r s := by simpa [Matrix.IsSymm] using congrFun (congrFun hE r) s
            simp [hrs, Ne.symm hrs, hsym]
          · intro p hp hne
            have hp_lt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
            have h1 : ¬ (p.1 = r ∧ p.2 = s) := fun ⟨a, b⟩ ↦ by
              rw [a, b] at hp_lt; exact lt_asymm hgt hp_lt
            have h2 : ¬ (p.2 = r ∧ p.1 = s) := fun ⟨a, b⟩ ↦ hne (Prod.ext b a)
            exact mul_eq_zero_of_right _ (by
              have ha : Matrix.single p.1 p.2 (1 : ℝ) r s = 0 := by
                simp only [Matrix.single_apply, h1, ↓reduceIte]
              have hb : Matrix.single p.2 p.1 (1 : ℝ) r s = 0 := by
                simp only [Matrix.single_apply, h2, ↓reduceIte]
              rw [ha, hb, add_zero])
          · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ (s, r), hgt⟩) h
      rw [hdiag1, hdiag2, hoff, zero_add, zero_add]
      simp [hrs]
  · intro i
    have hEii := (abs_le.mp (hE_bd i i)).1
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hfrac : lam / (16 * ((n : ℝ) + 1)) * ((n : ℝ) - 1) ≤ lam / 16 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hlam, hn_ge1]
    have hδ_term : δ * ((n : ℝ) - 1) ≤ lam / 16 := by
      have h1 : δ * ((n : ℝ) - 1) ≤ (n : ℝ) * δ := by nlinarith only [hδ]
      linarith only [h1, hsmall]
    dsimp only [a]
    have hE_le : δ ≤ lam / 16 := by
      have : 2 * (1 : ℝ) * δ ≤ 2 * (n : ℝ) * δ := by nlinarith only [hδ, hn_ge1]
      linarith only [this, hsmall]
    linarith only [hEii, hfrac, hδ_term, hE_le]
  · intro i j
    have hb := abs_le.mp (hE_bd i j)
    dsimp only [a]; exact ⟨by linarith [hb.1], by linarith [hb.2]⟩

/-- **Caffarelli–Cabré Lemma 6.2 (Finite Positive Rank-1 Decomposition):**
for every `n ≥ 1` and `0 < lam ≤ Lam`, there exist a finite family of unit vectors
`dirs : Fin N → (Fin n → ℝ)` (containing the standard basis `{e_i}` and diagonals
`{(e_i ± e_j) / √2}`!) and uniform constants `0 < c₁ ≤ c₂` such that **every** symmetric matrix
`A` with `lam • 1 ⪯ A ⪯ Lam • 1` can be written as `A = ∑ k : Fin N, β k • rankOne (dirs k)`
with **`∀ k, c₁ ≤ β k ∧ β k ≤ c₂`**!
Adapted from [caffarellicabre1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite caffarellicabre1995
  "Chapter 6, Lemma 6.2 positive decomposition"
  (relation := adapted)]
theorem caffarelli_cabre_lemma_6_2 (hn : 0 < n) {lam Lam : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) :
    ∃ (N : ℕ) (dirs : Fin N → (Fin n → ℝ)) (c₁ c₂ : ℝ),
      0 < c₁ ∧ c₁ ≤ c₂ ∧
      (∀ k : Fin N, euclSq (dirs k) = 1) ∧
      (∀ i : Fin n, ∃ k : Fin N, dirs k = Pi.single i 1) ∧
      (∀ i j : Fin n, i < j →
        (∃ k : Fin N, dirs k = (1 / Real.sqrt 2) • (Pi.single i 1 + Pi.single j 1)) ∧
        (∃ k : Fin N, dirs k = (1 / Real.sqrt 2) • (Pi.single i 1 - Pi.single j 1))) ∧
      (∀ A : Matrix (Fin n) (Fin n) ℝ,
        (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef →
        (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef →
        ∃ β : Fin N → ℝ, (∀ k, c₁ ≤ β k ∧ β k ≤ c₂) ∧
          A = ∑ k : Fin N, β k • rankOne (dirs k)) := by
  have hLam_pos : 0 < Lam := hlam.trans_le hll
  let δ_net : ℝ := lam / (64 * ((n : ℝ) + 1) ^ 2 * (Lam + 1))
  have hδ_net : 0 < δ_net := by positivity
  -- Compact unit sphere `S = {v : Fin n → ℝ | euclSq v = 1}` admits a finite `δ_net`-net.
  let S : Set (Fin n → ℝ) := {v | euclSq v = 1}
  have hS_comp : IsCompact S := by
    refine (isCompact_closedBall (0 : Fin n → ℝ) 1).of_isClosed_subset
      (isClosed_eq (by
        change Continuous fun v : Fin n → ℝ ↦ ∑ i : Fin n, v i * v i
        exact continuous_finsetSum _ fun i _ ↦ (continuous_apply i).mul (continuous_apply i))
        continuous_const)
      fun v hv ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ∀ i : Fin n, |v i| ≤ 1 := fun i ↦ by
          have hsq : v i ^ 2 ≤ 1 := by
            have := Finset.single_le_sum (f := fun j : Fin n ↦ v j ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
            have heq : ∑ j : Fin n, v j ^ 2 = euclSq v := by
              simp [euclSq, dotProduct, sq]
            have hle' : v i ^ 2 ≤ euclSq v := this.trans_eq heq
            have hv1 : euclSq v = 1 := hv
            linarith only [hle', hv1]
          nlinarith [sq_abs (v i), abs_nonneg (v i)]
        exact pi_norm_le_iff_of_nonneg zero_le_one |>.mpr fun i ↦ h1 i
  let r_cov : ℝ := δ_net / (Real.sqrt (n : ℝ) + 1)
  have hr_cov : 0 < r_cov := by positivity
  obtain ⟨net_pts, hnet_cov⟩ := hS_comp.elim_finite_subcover
    (fun v : S ↦ Metric.ball v.1 r_cov) (fun _ ↦ Metric.isOpen_ball)
    (fun v hv ↦ mem_iUnion.mpr ⟨⟨v, hv⟩, Metric.mem_ball_self hr_cov⟩)
  -- Enumerate the finite family: `net_pts` + standard basis `e_i` + diagonals `ep_{ij}, em_{ij}`.
  let pairs := Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1 < p.2)
  let ep : Fin n → Fin n → (Fin n → ℝ) := fun i j ↦
    (1 / Real.sqrt 2) • (Pi.single i (1 : ℝ) + Pi.single j 1)
  let em : Fin n → Fin n → (Fin n → ℝ) := fun i j ↦
    (1 / Real.sqrt 2) • (Pi.single i (1 : ℝ) - Pi.single j 1)
  let rawList : List (Fin n → ℝ) :=
    (net_pts.toList.map Subtype.val) ++
    (List.finRange n).map (fun i ↦ Pi.single i (1 : ℝ)) ++
    pairs.toList.flatMap (fun p ↦ [ep p.1 p.2, em p.1 p.2])
  let N := rawList.length
  let dirs : Fin N → (Fin n → ℝ) := fun k ↦ rawList.get k
  have hdot_single : ∀ a b : Fin n,
      ∑ k : Fin n, (Pi.single a (1 : ℝ) : Fin n → ℝ) k *
        (Pi.single b (1 : ℝ) : Fin n → ℝ) k = if a = b then 1 else 0 :=
    fun a b ↦ by
      simp_rw [Pi.single_apply]
      rw [Finset.sum_eq_single a (fun k _ hk ↦ by simp [hk]) (by simp)]
      by_cases h : a = b
      · subst h; simp
      · simp [h]
  have hunit_ep : ∀ i j : Fin n, i < j → euclSq (ep i j) = 1 := fun i j hlt ↦ by
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hsum : ∀ (f g : Fin n → ℝ),
        ∑ k : Fin n, (1 / Real.sqrt 2 * (f k + g k)) * (1 / Real.sqrt 2 * (f k + g k)) =
        (1 / Real.sqrt 2) ^ 2 *
          ((∑ k, f k * f k) + 2 * (∑ k, f k * g k) + (∑ k, g k * g k)) := fun f g ↦ by
      rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    change ∑ k : Fin n, ep i j k * ep i j k = 1
    simp only [ep, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
    rw [hsum, hdot_single i i, hdot_single i j, hdot_single j j, hsq2]; simp [hlt.ne]; norm_num
  have hunit_em : ∀ i j : Fin n, i < j → euclSq (em i j) = 1 := fun i j hlt ↦ by
    have hsq2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    have hsum : ∀ (f g : Fin n → ℝ),
        ∑ k : Fin n, (1 / Real.sqrt 2 * (f k - g k)) * (1 / Real.sqrt 2 * (f k - g k)) =
        (1 / Real.sqrt 2) ^ 2 *
          ((∑ k, f k * f k) - 2 * (∑ k, f k * g k) + (∑ k, g k * g k)) := fun f g ↦ by
      rw [mul_add, mul_sub, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    change ∑ k : Fin n, em i j k * em i j k = 1
    simp only [em, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hsum, hdot_single i i, hdot_single i j, hdot_single j j, hsq2]; simp [hlt.ne]; norm_num
  have hdirs_unit : ∀ k : Fin N, euclSq (dirs k) = 1 := fun k ↦ by
    have hmem : dirs k ∈ rawList := List.get_mem rawList k
    simp only [rawList, List.mem_append, List.mem_map, Finset.mem_toList,
      List.mem_finRange, true_and, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
      or_false] at hmem
    rcases hmem with (⟨v, _, hv⟩ | ⟨i, hi⟩) | ⟨p, hp, hpe⟩
    · rw [← hv]; exact v.2
    · rw [← hi]; simp [euclSq]
    · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      rcases hpe with h1 | h2
      · rw [h1]; exact hunit_ep p.1 p.2 hlt
      · rw [h2]; exact hunit_em p.1 p.2 hlt
  have hmem_to_idx : ∀ v : Fin n → ℝ, v ∈ rawList → ∃ k : Fin N, dirs k = v := fun v hv ↦ by
    obtain ⟨k, hk⟩ := List.mem_iff_get.mp hv; exact ⟨k, hk⟩
  have hhas_std : ∀ i : Fin n, ∃ k : Fin N, dirs k = Pi.single i 1 := fun i ↦
    hmem_to_idx _ (by simp [rawList, List.mem_finRange])
  have hhas_diag : ∀ i j : Fin n, i < j →
      (∃ k : Fin N, dirs k = ep i j) ∧ (∃ k : Fin N, dirs k = em i j) := fun i j hlt ↦
    ⟨hmem_to_idx _ (by
        simp only [rawList, List.mem_append, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
          List.not_mem_nil, or_false]
        exact Or.inr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inl rfl⟩),
     hmem_to_idx _ (by
        simp only [rawList, List.mem_append, List.mem_flatMap, Finset.mem_toList, List.mem_cons,
          List.not_mem_nil, or_false]
        exact Or.inr ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, Or.inr rfl⟩)⟩
  -- Uniform lower and upper coefficients `c₁, c₂`!
  let δ₀ : ℝ := lam / (4 * ((N : ℝ) + 1))
  have hδ₀ : 0 < δ₀ := by positivity
  let a_std : ℝ := 2 * (n : ℝ) * Lam * δ_net + lam / (16 * ((n : ℝ) + 1))
  let c₁ : ℝ := min δ₀ (lam / (16 * ((n : ℝ) + 1)))
  let c₂ : ℝ := δ₀ + (n : ℝ) * Lam + lam / 4 + 2 * a_std + 6 * (n : ℝ) * Lam * δ_net
  have hc₁ : 0 < c₁ := by positivity
  have hc₁_le : c₁ ≤ c₂ := by
    have h1 : c₁ ≤ δ₀ := min_le_left _ _
    have ha_nn : 0 ≤ a_std := by dsimp [a_std]; positivity
    have h2 : 0 ≤ (n : ℝ) * Lam + lam / 4 + 2 * a_std + 6 * (n : ℝ) * Lam * δ_net := by positivity
    dsimp only [c₂]; linarith only [h1, h2]
  refine ⟨N, dirs, c₁, c₂, hc₁, hc₁_le, hdirs_unit, hhas_std, hhas_diag, ?_⟩
  intro A hAlo hAhi
  have hAsymm : A.IsSymm := by
    have h2 : (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).IsSymm := by
      ext i j
      have h := congrFun (congrFun hAlo.isHermitian.eq i) j
      simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using h
    rw [show A = (A - lam • 1) + lam • 1 by abel]
    exact h2.add (Matrix.isSymm_one.smul lam)
  -- Peel off `δ₀ * ∑ k, rankOne (dirs k)` and `(lam / 4) • 1`.
  let baseSum : Matrix (Fin n) (Fin n) ℝ := ∑ k : Fin N, δ₀ • rankOne (dirs k)
  let A' : Matrix (Fin n) (Fin n) ℝ := A - (lam / 4) • 1 - baseSum
  have hbase_symm : baseSum.IsSymm := by
    change baseSumᵀ = baseSum
    simp only [baseSum, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun k _ ↦ congrArg (δ₀ • ·) (rankOne_isSymm (dirs k))
  have hA'_symm : A'.IsSymm := (hAsymm.sub (Matrix.isSymm_one.smul _)).sub hbase_symm
  have hbase_bd : ∀ v : Fin n → ℝ,
      0 ≤ star v ⬝ᵥ baseSum.mulVec v ∧ star v ⬝ᵥ baseSum.mulVec v ≤ (lam / 4) * euclSq v :=
    fun v ↦ by
      have heq : star v ⬝ᵥ baseSum.mulVec v = ∑ k : Fin N, δ₀ * (∑ i, dirs k i * v i) ^ 2 := by
        simp only [baseSum, Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec,
          dotProduct_smul, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ ↦ congrArg (δ₀ * ·) (by
          simp only [dotProduct, Matrix.mulVec, rankOne, Matrix.of_apply, star_trivial,
            Finset.mul_sum, sq, Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring)
      rw [heq]
      refine ⟨Finset.sum_nonneg fun k _ ↦ mul_nonneg hδ₀.le (sq_nonneg _), ?_⟩
      have hterm : ∀ k : Fin N, (∑ i, dirs k i * v i) ^ 2 ≤ euclSq v := fun k ↦ by
        have hcs := abs_dotProduct_le_euclNorm (dirs k) v
        have h1 : (dotProduct (dirs k) v) ^ 2 ≤ euclNorm (dirs k) ^ 2 * euclNorm v ^ 2 := by
          rw [← sq_abs (dotProduct (dirs k) v), ← mul_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) hcs 2
        rw [euclNorm_sq, euclNorm_sq, hdirs_unit k, one_mul] at h1
        exact h1
      calc ∑ k : Fin N, δ₀ * (∑ i, dirs k i * v i) ^ 2
          ≤ ∑ _k : Fin N, δ₀ * euclSq v :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hterm k) hδ₀.le
        _ = ((N : ℝ) * δ₀) * euclSq v := by simp; ring
        _ ≤ (lam / 4) * euclSq v := by
            refine mul_le_mul_of_nonneg_right ?_ (euclSq_nonneg v)
            dsimp only [δ₀]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith only [hlam]
  have hA'_quad : ∀ v : Fin n → ℝ,
      (lam / 2) * euclSq v ≤ star v ⬝ᵥ A'.mulVec v ∧ star v ⬝ᵥ A'.mulVec v ≤ Lam * euclSq v :=
    fun v ↦ by
      have hlo := hAlo.dotProduct_mulVec_nonneg v
      have hhi := hAhi.dotProduct_mulVec_nonneg v
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
        at hlo hhi
      have h1 : star v ⬝ᵥ ((1 : Matrix (Fin n) (Fin n) ℝ).mulVec v) = euclSq v := by
        simp [euclSq]
      rw [h1] at hlo hhi
      have hsub : star v ⬝ᵥ A'.mulVec v =
          star v ⬝ᵥ A.mulVec v - (lam / 4) * euclSq v - star v ⬝ᵥ baseSum.mulVec v := by
        simp only [A', Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul,
          smul_eq_mul, h1]
      rw [hsub]
      have hlam_nn : 0 ≤ (lam / 4) * euclSq v := mul_nonneg (by positivity) (euclSq_nonneg v)
      exact ⟨by linarith only [hlo, (hbase_bd v).2],
             by linarith only [hhi, (hbase_bd v).1, hlam_nn]⟩
  -- Spectral theorem on symmetric matrix `A'`: `A' = ∑ i, μ_i rankOne (v_i)`!
  have hHerm : A'.IsHermitian := hA'_symm
  let U : Matrix (Fin n) (Fin n) ℝ := (hHerm.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
  let μ : Fin n → ℝ := hHerm.eigenvalues
  let v_eig : Fin n → (Fin n → ℝ) := fun i ↦ fun j ↦ U j i
  have hv_unit : ∀ i : Fin n, euclSq (v_eig i) = 1 := fun i ↦ by
    have hU := Matrix.mem_unitaryGroup_iff'.mp hHerm.eigenvectorUnitary.2
    have h := congrFun (congrFun hU i) i
    simpa [U, v_eig, euclSq, dotProduct, Matrix.mul_apply, Matrix.star_apply] using h
  have hμ_bd : ∀ i : Fin n, 0 ≤ μ i ∧ μ i ≤ Lam := fun i ↦ by
    have heig := hHerm.mulVec_eigenvectorBasis i
    have hq := hA'_quad (v_eig i)
    have hval : star (v_eig i) ⬝ᵥ A'.mulVec (v_eig i) = μ i := by
      have hv_eq : (hHerm.eigenvectorBasis i).ofLp = v_eig i := by
        ext j; simp [U, v_eig]
      have : A'.mulVec (v_eig i) = μ i • v_eig i := by
        rw [← hv_eq]; exact heig
      rw [this, dotProduct_smul, smul_eq_mul, star_trivial, ← euclSq, hv_unit i, mul_one]
    rw [hval, hv_unit i, mul_one, mul_one] at hq
    exact ⟨by linarith [hq.1, hlam], hq.2⟩
  have hspec : A' = ∑ i : Fin n, μ i • rankOne (v_eig i) := by
    have h := hHerm.spectral_theorem
    ext r s
    have h' := congrFun (congrFun h r) s
    simp only [Matrix.sum_apply, Matrix.smul_apply, rankOne, Matrix.of_apply, smul_eq_mul,
      Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_apply, star_trivial] at h' ⊢
    rw [h']; simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [U, v_eig, μ]; ring
  -- Approximate each unit eigenvector `v_eig i` by a net vector `w_i` in `dirs`!
  have happrox : ∀ i : Fin n, ∃ k : Fin N,
      euclNorm (v_eig i - dirs k) < δ_net := fun i ↦ by
    obtain ⟨z, hz, hdist⟩ := mem_iUnion₂.mp (hnet_cov (show v_eig i ∈ S from hv_unit i))
    obtain ⟨k, hk⟩ := hmem_to_idx z.1 (by
      simp only [rawList, List.mem_append, List.mem_map, Finset.mem_toList]
      exact Or.inl (Or.inl ⟨z, hz, rfl⟩))
    refine ⟨k, ?_⟩
    rw [hk]
    rw [Metric.mem_ball, dist_eq_norm] at hdist
    have h1 : euclNorm (v_eig i - z.1) ≤ Real.sqrt (n : ℝ) * ‖v_eig i - z.1‖ := by
      have : euclSq (v_eig i - z.1) ≤ (n : ℝ) * ‖v_eig i - z.1‖ ^ 2 := by
        unfold euclSq dotProduct
        calc ∑ j : Fin n, (v_eig i j - z.1 j) * (v_eig i j - z.1 j)
            ≤ ∑ _j : Fin n, ‖v_eig i - z.1‖ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
              have hle : |v_eig i j - z.1 j| ≤ ‖v_eig i - z.1‖ := norm_le_pi_norm (v_eig i - z.1) j
              rw [← sq]; exact (sq_abs _).symm.le.trans (pow_le_pow_left₀ (abs_nonneg _) hle 2)
          _ = (n : ℝ) * ‖v_eig i - z.1‖ ^ 2 := by simp
      exact (Real.sqrt_le_sqrt this).trans_eq
        ((Real.sqrt_mul (Nat.cast_nonneg n) _).trans (by rw [Real.sqrt_sq (norm_nonneg _)]))
    have hm := (lt_div_iff₀ (by positivity : 0 < Real.sqrt (n : ℝ) + 1)).mp hdist
    nlinarith only [h1, hm, norm_nonneg (v_eig i - z.1), Real.sqrt_nonneg (n : ℝ)]
  choose ki hki using happrox
  let approxSum : Matrix (Fin n) (Fin n) ℝ := ∑ i : Fin n, μ i • rankOne (dirs (ki i))
  let E : Matrix (Fin n) (Fin n) ℝ := A' - approxSum
  have happrox_symm : approxSum.IsSymm := by
    change approxSumᵀ = approxSum
    simp only [approxSum, Matrix.transpose_sum, Matrix.transpose_smul]
    exact Finset.sum_congr rfl fun i _ ↦ congrArg (μ i • ·) (rankOne_isSymm (dirs (ki i)))
  have hE_symm : E.IsSymm := hA'_symm.sub happrox_symm
  have hE_bd : ∀ r s : Fin n, |E r s| ≤ 2 * (n : ℝ) * Lam * δ_net := fun r s ↦ by
    refine entry_abs_le_of_quad_le hE_symm (by positivity) (fun w ↦ ?_) r s
    have hdiff : star w ⬝ᵥ E.mulVec w =
        ∑ i : Fin n, μ i * ((dotProduct (v_eig i) w) ^ 2 - (dotProduct (dirs (ki i)) w) ^ 2) := by
      have hquad_r1 : ∀ v : Fin n → ℝ,
          star w ⬝ᵥ (rankOne v).mulVec w = (dotProduct v w) ^ 2 := fun v ↦ by
        simp only [dotProduct, Matrix.mulVec, rankOne, Matrix.of_apply, star_trivial,
          Finset.mul_sum, sq, Finset.sum_mul]
        exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
      rw [show E = ∑ i : Fin n, μ i • (rankOne (v_eig i) - rankOne (dirs (ki i))) by
        dsimp [E, approxSum]; rw [hspec, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ (smul_sub _ _ _).symm]
      simp only [Matrix.sum_mulVec, dotProduct_sum, Matrix.smul_mulVec, dotProduct_smul,
        Matrix.sub_mulVec, dotProduct_sub, smul_eq_mul, hquad_r1]
    rw [hdiff]
    have hterm : ∀ i : Fin n,
        |μ i * ((dotProduct (v_eig i) w) ^ 2 - (dotProduct (dirs (ki i)) w) ^ 2)| ≤
        2 * Lam * δ_net * euclSq w := fun i ↦ by
      rw [abs_mul, abs_of_nonneg (hμ_bd i).1]
      have hfac : (dotProduct (v_eig i) w) ^ 2 - (dotProduct (dirs (ki i)) w) ^ 2 =
          dotProduct (v_eig i - dirs (ki i)) w * dotProduct (v_eig i + dirs (ki i)) w := by
        simp only [dotProduct, Pi.sub_apply, Pi.add_apply, sub_mul, add_mul,
          Finset.sum_sub_distrib, Finset.sum_add_distrib]; ring
      rw [hfac, abs_mul]
      have h1 := abs_dotProduct_le_euclNorm (v_eig i - dirs (ki i)) w
      have h2 := abs_dotProduct_le_euclNorm (v_eig i + dirs (ki i)) w
      have hsum_n : euclNorm (v_eig i + dirs (ki i)) ≤ 2 := by
        have htri := euclNorm_add_le (v_eig i) (dirs (ki i))
        have hv1 : euclNorm (v_eig i) = 1 := by unfold euclNorm; rw [hv_unit i, Real.sqrt_one]
        have hd1 : euclNorm (dirs (ki i)) = 1 := by
          unfold euclNorm; rw [hdirs_unit (ki i), Real.sqrt_one]
        linarith only [htri, hv1, hd1]
      have hm := mul_le_mul (h1.trans (mul_le_mul_of_nonneg_right (hki i).le (euclNorm_nonneg w)))
        (h2.trans (mul_le_mul_of_nonneg_right hsum_n (euclNorm_nonneg w)))
        (abs_nonneg _) (mul_nonneg hδ_net.le (euclNorm_nonneg w))
      rw [show δ_net * euclNorm w * (2 * euclNorm w) = 2 * δ_net * euclSq w by
        rw [← euclNorm_sq]; ring] at hm
      exact (mul_le_mul (hμ_bd i).2 hm (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hLam_pos.le
        ).trans_eq (by ring)
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum fun i _ ↦ hterm i).trans_eq (by simp; ring))
  -- Apply `std_basis_pos_decomp` to `(lam / 4) • 1 + E`!
  have hsmall_E : 2 * (n : ℝ) * (2 * (n : ℝ) * Lam * δ_net) ≤ lam / 8 := by
    dsimp only [δ_net]
    have hden : 0 < 64 * ((n : ℝ) + 1) ^ 2 * (Lam + 1) := by positivity
    rw [show 2 * (n : ℝ) * (2 * (n : ℝ) * Lam * (lam / (64 * ((n : ℝ) + 1) ^ 2 * (Lam + 1)))) =
        lam * (4 * (n : ℝ) ^ 2 * Lam) / (64 * ((n : ℝ) + 1) ^ 2 * (Lam + 1)) by ring,
      div_le_div_iff₀ hden (by norm_num)]
    have h1 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 := by
      nlinarith only [(Nat.cast_nonneg n : (0 : ℝ) ≤ (n : ℝ))]
    have h2 : 32 * (n : ℝ) ^ 2 * Lam ≤ 64 * ((n : ℝ) + 1) ^ 2 * (Lam + 1) := by
      nlinarith only [h1, hLam_pos, sq_nonneg (n : ℝ)]
    nlinarith only [h2, hlam]
  obtain ⟨hE_eq, hE_std_lo, hE_diag_lo⟩ :=
    std_basis_pos_decomp hn hlam (by positivity : 0 ≤ 2 * (n : ℝ) * Lam * δ_net)
      hsmall_E hE_symm hE_bd
  -- Collect all nonnegative extra weights into `β : Fin N → ℝ`!
  choose idx_std hidx_std using hhas_std
  have hN_pos : 0 < N := by
    let k := idx_std ⟨0, hn⟩; exact Nat.pos_of_ne_zero fun h0 ↦ absurd k.2 (by simp [h0])
  let k0 : Fin N := ⟨0, hN_pos⟩
  have hdiag_tot : ∀ p : Fin n × Fin n,
      ∃ (kp km : Fin N), (p.1 < p.2 → dirs kp = ep p.1 p.2 ∧ dirs km = em p.1 p.2) := fun p ↦ by
    by_cases h : p.1 < p.2
    · obtain ⟨⟨kp, hkp⟩, ⟨km, hkm⟩⟩ := hhas_diag p.1 p.2 h
      exact ⟨kp, km, fun _ ↦ ⟨hkp, hkm⟩⟩
    · exact ⟨k0, k0, fun hc ↦ absurd hc h⟩
  choose idx_ep idx_em hidx_diag using hdiag_tot
  have hidx_ep : ∀ p : Fin n × Fin n, p.1 < p.2 → dirs (idx_ep p) = ep p.1 p.2 :=
    fun p h ↦ (hidx_diag p h).1
  have hidx_em : ∀ p : Fin n × Fin n, p.1 < p.2 → dirs (idx_em p) = em p.1 p.2 :=
    fun p h ↦ (hidx_diag p h).2
  let β_extra : Fin N → ℝ := fun k ↦
    (∑ i : Fin n, if ki i = k then μ i else 0) +
    (∑ i : Fin n, if idx_std i = k then lam / 4 + E i i - a_std * ((n : ℝ) - 1) else 0) +
    (∑ p ∈ pairs,
      ((if idx_ep p = k then a_std + E p.1 p.2 else 0) +
       (if idx_em p = k then a_std - E p.1 p.2 else 0)))
  let β : Fin N → ℝ := fun k ↦ δ₀ + β_extra k
  have hpos_diag : 0 ≤ lam / (16 * ((n : ℝ) + 1)) := by positivity
  refine ⟨β, fun k ↦ ?_, ?_⟩
  · have hextra_nn : 0 ≤ β_extra k := by
      refine add_nonneg (add_nonneg ?_ ?_) ?_
      · exact Finset.sum_nonneg fun i _ ↦ by
          split_ifs
          · exact (hμ_bd i).1
          · exact le_rfl
      · exact Finset.sum_nonneg fun i _ ↦ by
          split_ifs
          · linarith [hE_std_lo i, hlam]
          · exact le_rfl
      · exact Finset.sum_nonneg fun p _ ↦ add_nonneg
          (by split_ifs
              · dsimp only [a_std]; linarith only [(hE_diag_lo p.1 p.2).1, hpos_diag]
              · exact le_rfl)
          (by split_ifs
              · dsimp only [a_std]; linarith only [(hE_diag_lo p.1 p.2).2, hpos_diag]
              · exact le_rfl)
    refine ⟨(min_le_left _ _).trans (by dsimp [β]; linarith only [hextra_nn]), ?_⟩
    -- Upper bound: `β k ≤ c₂`!
    have h1 : ∑ i : Fin n, (if ki i = k then μ i else 0) ≤ (n : ℝ) * Lam :=
      (Finset.sum_le_sum fun i _ ↦ by
        split_ifs
        · exact (hμ_bd i).2
        · exact hLam_pos.le).trans_eq (by simp)
    have h2 : ∑ i : Fin n, (if idx_std i = k then lam / 4 + E i i - a_std * ((n : ℝ) - 1) else 0)
        ≤ lam / 4 + 2 * (n : ℝ) * Lam * δ_net := by
      by_cases hex : ∃ i : Fin n, idx_std i = k
      · obtain ⟨i₀, hi₀⟩ := hex
        rw [Finset.sum_eq_single i₀]
        · rw [ite_eq_left hi₀]
          have hEi := (abs_le.mp (hE_bd i₀ i₀)).2
          have ha_nn : 0 ≤ a_std := by dsimp [a_std]; positivity
          have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
            have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            linarith
          nlinarith only [hEi, ha_nn, hn1]
        · intro i _ hi
          have hne : idx_std i ≠ k := fun he ↦ by
            have h1 := hidx_std i; rw [he, ← hi₀, hidx_std i₀] at h1
            have := congrFun h1 i; simp [hi] at this
          exact ite_eq_right hne
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · push Not at hex
        have hzero : ∑ i : Fin n,
            (if idx_std i = k then lam / 4 + E i i - a_std * ((n : ℝ) - 1) else 0) = 0 :=
          Finset.sum_eq_zero fun i _ ↦ ite_eq_right (hex i)
        rw [hzero]; positivity
    have h3 : ∑ p ∈ pairs,
          ((if idx_ep p = k then a_std + E p.1 p.2 else 0) +
           (if idx_em p = k then a_std - E p.1 p.2 else 0)) ≤
        2 * a_std + 4 * (n : ℝ) * Lam * δ_net := by
      have ha_nn : 0 ≤ a_std := by dsimp [a_std]; positivity
      have hterm_ep : ∀ p ∈ pairs, 0 ≤ a_std + E p.1 p.2 ∧
          a_std + E p.1 p.2 ≤ a_std + 2 * (n : ℝ) * Lam * δ_net := fun p _ ↦
        ⟨by dsimp only [a_std]; linarith only [(hE_diag_lo p.1 p.2).1, hpos_diag],
         by linarith only [(abs_le.mp (hE_bd p.1 p.2)).2]⟩
      have hterm_em : ∀ p ∈ pairs, 0 ≤ a_std - E p.1 p.2 ∧
          a_std - E p.1 p.2 ≤ a_std + 2 * (n : ℝ) * Lam * δ_net := fun p _ ↦
        ⟨by dsimp only [a_std]; linarith only [(hE_diag_lo p.1 p.2).2, hpos_diag],
         by linarith only [(abs_le.mp (hE_bd p.1 p.2)).1]⟩
      rw [Finset.sum_add_distrib]
      have hsep : ∀ {f_idx : Fin n × Fin n → Fin N} {g : Fin n × Fin n → ℝ},
          (∀ p ∈ pairs, 0 ≤ g p ∧ g p ≤ a_std + 2 * (n : ℝ) * Lam * δ_net) →
          (∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, f_idx p₁ = f_idx p₂ → p₁ = p₂) →
          ∑ p ∈ pairs, (if f_idx p = k then g p else 0) ≤
            a_std + 2 * (n : ℝ) * Lam * δ_net := fun {f_idx g} hg hinj ↦ by
        by_cases hex : ∃ p ∈ pairs, f_idx p = k
        · obtain ⟨p₀, hp₀, hfk⟩ := hex
          rw [Finset.sum_eq_single p₀]
          · rw [ite_eq_left hfk]; exact (hg p₀ hp₀).2
          · intro p hp hne
            exact ite_eq_right fun he ↦ hne (hinj p hp p₀ hp₀ (he.trans hfk.symm))
          · intro h; exact absurd hp₀ h
        · push Not at hex
          rw [Finset.sum_eq_zero fun p hp ↦ ite_eq_right (hex p hp)]
          positivity
      have hsub_ep : ∑ p ∈ pairs, (if idx_ep p = k then a_std + E p.1 p.2 else 0) ≤
          a_std + 2 * (n : ℝ) * Lam * δ_net := hsep hterm_ep fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hd : ep p₁.1 p₁.2 = ep p₂.1 p₂.2 := by
          rw [← hidx_ep p₁ hlt1, heq, hidx_ep p₂ hlt2]
        have hf := fun r ↦ congrFun hd r
        have hmem_or : ∀ r : Fin n, 0 < ep p₂.1 p₂.2 r → r = p₂.1 ∨ r = p₂.2 := fun r hr ↦ by
          by_contra hc; push Not at hc
          simp [ep, hc.1, hc.2] at hr
        have h1_or : p₁.1 = p₂.1 ∨ p₁.1 = p₂.2 :=
          hmem_or p₁.1 (by rw [← hf p₁.1]; simp [ep, hlt1.ne])
        have h2_or : p₁.2 = p₂.1 ∨ p₁.2 = p₂.2 :=
          hmem_or p₁.2 (by rw [← hf p₁.2]; simp [ep, hlt1.ne'])
        exact Prod.ext (by rcases h1_or with a | a <;> rcases h2_or with b | b <;> omega)
          (by rcases h1_or with a | a <;> rcases h2_or with b | b <;> omega)
      have hsub_em : ∑ p ∈ pairs, (if idx_em p = k then a_std - E p.1 p.2 else 0) ≤
          a_std + 2 * (n : ℝ) * Lam * δ_net := hsep hterm_em fun p₁ hp₁ p₂ hp₂ heq ↦ by
        have hlt1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
        have hlt2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
        have hd : em p₁.1 p₁.2 = em p₂.1 p₂.2 := by
          rw [← hidx_em p₁ hlt1, heq, hidx_em p₂ hlt2]
        have hf := fun r ↦ congrFun hd r
        by_contra hne
        have hv1 : em p₁.1 p₁.2 p₁.1 = 1 / Real.sqrt 2 := by
          simp [em, hlt1.ne]
        have hv2 : em p₁.1 p₁.2 p₁.2 = -(1 / Real.sqrt 2) := by
          simp [em, hlt1.ne']
        have hfst : p₁.1 = p₂.1 := by
          have := hf p₁.1; rw [hv1] at this
          simp only [em, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply] at this
          have hp_pos : 0 < 1 / Real.sqrt 2 := by positivity
          by_contra h
          by_cases h' : p₂.2 = p₁.1
          · rw [ite_eq_right h, ite_eq_left h'.symm] at this; linarith only [this, hp_pos]
          · rw [ite_eq_right h, ite_eq_right (Ne.symm h')] at this; linarith only [this, hp_pos]
        have hsnd : p₁.2 = p₂.2 := by
          have := hf p₁.2; rw [hv2] at this
          simp only [em, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, Pi.single_apply] at this
          have hp_pos : 0 < 1 / Real.sqrt 2 := by positivity
          by_contra h
          by_cases h' : p₂.1 = p₁.2
          · rw [ite_eq_left h'.symm, ite_eq_right h] at this; linarith only [this, hp_pos]
          · rw [ite_eq_right (Ne.symm h'), ite_eq_right h] at this; linarith only [this, hp_pos]
        exact hne (Prod.ext hfst hsnd)
      linarith only [hsub_ep, hsub_em]
    dsimp only [β, β_extra, c₂]; linarith only [h1, h2, h3]
  · -- Reconstruct `A = ∑ k, β k • rankOne (dirs k)`!
    have hsum_extra : ∑ k : Fin N, β_extra k • rankOne (dirs k) =
        approxSum + ((lam / 4) • (1 : Matrix (Fin n) (Fin n) ℝ) + E) := by
      have hpull : ∀ {ι : Type} (s : Finset ι) (idx : ι → Fin N) (w : ι → ℝ),
          ∑ k : Fin N, (∑ i ∈ s, if idx i = k then w i else 0) • rankOne (dirs k) =
          ∑ i ∈ s, w i • rankOne (dirs (idx i)) := fun s idx w ↦ by
        simp_rw [Finset.sum_smul, ite_smul, zero_smul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [Finset.sum_eq_single (idx i) (fun k _ hk ↦ ite_eq_right hk.symm)
            (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      have ha1 := hpull Finset.univ ki μ
      have ha2 : ∑ k : Fin N,
            (∑ i : Fin n, if idx_std i = k then lam / 4 + E i i - a_std * ((n : ℝ) - 1) else 0) •
            rankOne (dirs k) =
          ∑ i : Fin n, (lam / 4 + E i i - a_std * ((n : ℝ) - 1)) • rankOne (Pi.single i 1) := by
        rw [hpull]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hidx_std i]
      have ha3 : ∑ k : Fin N,
            (∑ p ∈ pairs,
              ((if idx_ep p = k then a_std + E p.1 p.2 else 0) +
               (if idx_em p = k then a_std - E p.1 p.2 else 0))) • rankOne (dirs k) =
          ∑ p ∈ pairs,
            ((a_std + E p.1 p.2) • rankOne (ep p.1 p.2) +
             (a_std - E p.1 p.2) • rankOne (em p.1 p.2)) := by
        have hsep_k : ∀ k : Fin N,
            (∑ p ∈ pairs,
              ((if idx_ep p = k then a_std + E p.1 p.2 else 0) +
               (if idx_em p = k then a_std - E p.1 p.2 else 0))) • rankOne (dirs k) =
            (∑ p ∈ pairs, if idx_ep p = k then a_std + E p.1 p.2 else 0) • rankOne (dirs k) +
            (∑ p ∈ pairs, if idx_em p = k then a_std - E p.1 p.2 else 0) • rankOne (dirs k) :=
          fun k ↦ by rw [Finset.sum_add_distrib, add_smul]
        simp_rw [hsep_k]
        rw [Finset.sum_add_distrib,
          hpull pairs idx_ep (fun p ↦ a_std + E p.1 p.2),
          hpull pairs idx_em (fun p ↦ a_std - E p.1 p.2),
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun (p : Fin n × Fin n) hp ↦ by
          have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
          rw [hidx_ep p hlt, hidx_em p hlt]
      have hsp : ∑ k : Fin N, β_extra k • rankOne (dirs k) =
          (∑ k : Fin N, (∑ i : Fin n, if ki i = k then μ i else 0) • rankOne (dirs k)) +
          (∑ k : Fin N,
            (∑ i : Fin n, if idx_std i = k then lam / 4 + E i i - a_std * ((n : ℝ) - 1) else 0) •
              rankOne (dirs k)) +
          (∑ k : Fin N,
            (∑ p ∈ pairs,
              ((if idx_ep p = k then a_std + E p.1 p.2 else 0) +
               (if idx_em p = k then a_std - E p.1 p.2 else 0))) • rankOne (dirs k)) := by
        dsimp only [β_extra]
        simp_rw [add_smul]
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      rw [hsp, ha1, ha2, ha3, add_assoc, ← hE_eq]
    dsimp only [β]
    simp_rw [add_smul, Finset.sum_add_distrib]
    rw [hsum_extra]
    change A = baseSum + (approxSum + ((lam / 4) • 1 + (A' - approxSum)))
    dsimp only [A']; abel

/-! ## Section 3: Evans–Krylov (1982) Interior `C^{2,α}` Theorem -/

/-- Explicit Evans–Krylov oscillation-shrink parameter `δ ∈ (0, 1)`. -/
noncomputable def ekShrinkDelta (n : ℕ) (lam Lam c₁ c₂ : ℝ) : ℝ :=
  let p := ksExpP n lam Lam
  let C_W := ksWeakHarnackC n lam Lam
  let N_tot : ℝ := (n : ℝ) + 1
  min (1 / 2) ((1 / (4 * N_tot * N_tot * (c₂ / c₁ + 1) * (C_W + 1))) *
    (1 / (2 * N_tot)) ^ (1 / p))

/-- Universal Evans–Krylov scaling factor `κ := 32 √n`. -/
noncomputable def ekKappa (n : ℕ) : ℝ := 32 * Real.sqrt (n : ℝ)

/-- Universal Evans–Krylov one-step oscillation-shrink parameter `δ ∈ (0, 1/2]`. -/
noncomputable def ekDelta (n : ℕ) (lam Lam : ℝ) (N : ℕ) (c₁ c₂ : ℝ) : ℝ :=
  let p := ksExpP n lam Lam
  let C_W := ksWeakHarnackC n lam Lam
  let τ_thr := c₁ / (2 * (N : ℝ) ^ 2 * c₂)
  min (1 / 2) (τ_thr / (C_W * (2 * (N : ℝ)) ^ (1 / p)))

/-- Universal Evans–Krylov Hölder exponent `α ∈ (0, 1/2]` depending only on
`(n, lam, Lam, N, c₁, c₂)`. -/
noncomputable def ekAlpha (n : ℕ) (lam Lam : ℝ) (N : ℕ) (c₁ c₂ : ℝ) : ℝ :=
  min (1 / 2) (-Real.log (1 - ekDelta n lam Lam N c₁ c₂) / Real.log (ekKappa n))

/-- Universal Evans–Krylov multiplicative constant `C := κ^α * (2 N)`. -/
noncomputable def ekConst (n : ℕ) (lam Lam : ℝ) (N : ℕ) (c₁ c₂ : ℝ) : ℝ :=
  ekKappa n ^ ekAlpha n lam Lam N c₁ c₂ * (2 * (N : ℝ))

/-- **Evans–Krylov Interior `C^{2,α}` Oscillation Estimate with Universal Constants:**
same hypotheses as `evans_krylov_c2alpha`, explicitly returning `α := ekAlpha n lam Lam N c₁ c₂`
and `C := ekConst n lam Lam N c₁ c₂` (independent of `z₀`, `R`, `H`, and `M_H`). -/
theorem evans_krylov_c2alpha_explicit (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {DF : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : IsUniformlyEllipticConvex F lam Lam) (hDF : HasEllipticSubgradient F DF lam Lam)
    {N : ℕ} (hN : 0 < N) {dirs : Fin N → (Fin n → ℝ)} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hdecomp : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef →
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef →
      ∃ β : Fin N → ℝ, (∀ k, c₁ ≤ β k ∧ β k ≤ c₂) ∧
        A = ∑ k : Fin N, β k • rankOne (dirs k))
    {z₀ : Fin n → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g_k : Fin N → (Fin n → ℝ) → (Fin n → ℝ)}
    {H_k : Fin N → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hH_symm : ∀ x ∈ euclBall z₀ R, (H x).IsSymm)
    (hpde : ∀ x ∈ euclBall z₀ R, F (H x) = 0)
    (huk_cont : ∀ k, ContinuousOn (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k))
      (euclBall z₀ R))
    (huk_meas : ∀ k, Measurable (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)))
    (huk_grad : ∀ k, ∀ x ∈ euclBall z₀ R,
      HasFDerivAt (fun y ↦ star (dirs k) ⬝ᵥ (H y).mulVec (dirs k)) (dotCLM (g_k k x)) x)
    (hg_cont : ∀ k, ContinuousOn (g_k k) (euclBall z₀ R))
    (hHk_symm : ∀ k, ∀ x ∈ euclBall z₀ R, (H_k k x).IsSymm)
    (hg_diff : ∀ k, ∀ x ∈ euclBall z₀ R,
      HasFDerivAt (g_k k) (Matrix.toLin' (H_k k x)).toContinuousLinearMap x)
    (hsuper : ∀ k, ∀ x ∈ euclBall z₀ R, Matrix.trace (DF (H x) * H_k k x) ≤ 0)
    {M_H : ℝ} (hMH : 0 ≤ M_H)
    (huk_bdd : ∀ k, ∀ x ∈ euclBall z₀ R, |star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)| ≤ M_H) :
    0 < ekAlpha n lam Lam N c₁ c₂ ∧
    ekAlpha n lam Lam N c₁ c₂ < 1 ∧
    0 < ekConst n lam Lam N c₁ c₂ ∧
    ∀ r ∈ Ioc 0 R,
      (∑ k : Fin N,
        (sSup ((fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) '' euclBall z₀ r) -
         sInf ((fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) '' euclBall z₀ r))) ≤
      ekConst n lam Lam N c₁ c₂ * M_H * (r / R) ^ ekAlpha n lam Lam N c₁ c₂ := by
  let u_k : Fin N → (Fin n → ℝ) → ℝ := fun k x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)
  let p := ksExpP n lam Lam
  have hp : 0 < p := ksExpP_pos hn hlam hll
  let C_W := ksWeakHarnackC n lam Lam
  have hCW : 2 ≤ C_W := ksWeakHarnackC_ge_two hn hlam hll
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hc₂_pos : 0 < c₂ := hc₁.trans_le hc₁₂
  have hsqn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)
  let κ : ℝ := ekKappa n
  have hκ_ge : 32 ≤ κ := by
    have : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
      Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn))
    dsimp [κ, ekKappa]; linarith
  have hκ_pos : 0 < κ := by linarith
  let τ_thr : ℝ := c₁ / (2 * (N : ℝ) ^ 2 * c₂)
  have hτ_pos : 0 < τ_thr := by positivity
  let δ : ℝ := ekDelta n lam Lam N c₁ c₂
  have hδ_pos : 0 < δ := by dsimp [δ, ekDelta]; positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_lt1 : δ < 1 := by linarith
  -- Oscillation function `ω r := ∑ k, (sup_{B_r} u_k - inf_{B_r} u_k)`.
  let M_k : Fin N → ℝ → ℝ := fun k r ↦ sSup (u_k k '' euclBall z₀ r)
  let m_k : Fin N → ℝ → ℝ := fun k r ↦ sInf (u_k k '' euclBall z₀ r)
  let ω : ℝ → ℝ := fun r ↦ ∑ k : Fin N, (M_k k r - m_k k r)
  have hbdd_M : ∀ k, ∀ r ∈ Ioc 0 R, BddAbove (u_k k '' euclBall z₀ r) := fun k r hr ↦
    ⟨M_H, by
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_le.mp (huk_bdd k x (by
        change euclNorm (x - z₀) < R
        have : euclNorm (x - z₀) < r := hx; linarith [hr.2]))).2⟩
  have hbdd_m : ∀ k, ∀ r ∈ Ioc 0 R, BddBelow (u_k k '' euclBall z₀ r) := fun k r hr ↦
    ⟨-M_H, by
      rintro _ ⟨x, hx, rfl⟩
      exact (abs_le.mp (huk_bdd k x (by
        change euclNorm (x - z₀) < R
        have : euclNorm (x - z₀) < r := hx; linarith [hr.2]))).1⟩
  have hne_ball : ∀ r : ℝ, 0 < r → (euclBall z₀ r).Nonempty := fun r hr ↦
    ⟨z₀, by change euclNorm (z₀ - z₀) < r; simp [euclNorm, euclSq, hr]⟩
  have hω_nn : ∀ r ∈ Ioc 0 R, 0 ≤ ω r := fun r hr ↦
    Finset.sum_nonneg fun k _ ↦ sub_nonneg.mpr
      ((csInf_le (hbdd_m k r hr) ⟨z₀, by
          change euclNorm (z₀ - z₀) < r; simp [euclNorm, euclSq, hr.1], rfl⟩).trans
        (le_csSup (hbdd_M k r hr) ⟨z₀, by
          change euclNorm (z₀ - z₀) < r; simp [euclNorm, euclSq, hr.1], rfl⟩))
  have hω_mono : MonotoneOn ω (Ioc 0 R) := fun r₁ hr₁ r₂ hr₂ h12 ↦
    Finset.sum_le_sum fun k _ ↦ by
      have hsub : euclBall z₀ r₁ ⊆ euclBall z₀ r₂ := fun x hx ↦
        lt_of_lt_of_le (show euclNorm (x - z₀) < r₁ from hx) h12
      exact sub_le_sub
        (csSup_le_csSup (hbdd_M k r₂ hr₂) ((hne_ball r₁ hr₁.1).image _) (image_mono hsub))
        (csInf_le_csInf (hbdd_m k r₂ hr₂) ((hne_ball r₁ hr₁.1).image _) (image_mono hsub))
  have hω_R : ω R ≤ 2 * (N : ℝ) * M_H :=
    calc ω R = ∑ k : Fin N, (M_k k R - m_k k R) := rfl
      _ ≤ ∑ _k : Fin N, (2 * M_H) := Finset.sum_le_sum fun k _ ↦ by
          have h1 : M_k k R ≤ M_H := csSup_le ((hne_ball R hR).image _) (by
            rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (huk_bdd k x hx)).2)
          have h2 : -M_H ≤ m_k k R := le_csInf ((hne_ball R hR).image _) (by
            rintro _ ⟨x, hx, rfl⟩; exact (abs_le.mp (huk_bdd k x hx)).1)
          linarith only [h1, h2]
      _ = 2 * (N : ℝ) * M_H := by simp; ring
  -- **Key one-step shrink:** `∀ r ∈ Ioc 0 R, ω (r / κ) ≤ (1 - δ) * ω r`!
  have hshrink : ∀ r ∈ Ioc 0 R, ω (r / κ) ≤ (1 - δ) * ω r := fun r hr ↦ by
    let r' : ℝ := r / κ
    have hr' : 0 < r' := div_pos hr.1 hκ_pos
    have hr'_le : r' ≤ r := div_le_self hr.1.le (by linarith only [hκ_ge])
    have hr'_mem : r' ∈ Ioc 0 R := ⟨hr', hr'_le.trans hr.2⟩
    by_cases hω0 : ω r = 0
    · have h0 : ω r' ≤ 0 := (hω_mono hr'_mem hr hr'_le).trans_eq hω0
      change ω r' ≤ (1 - δ) * ω r
      rw [hω0, mul_zero]; exact h0
    have hω_pos : 0 < ω r := lt_of_le_of_ne (hω_nn r hr) (Ne.symm hω0)
    by_cases hcase1 : ∃ k : Fin N, δ * ω r < m_k k r' - m_k k r
    · -- **Case 1**: some direction's infimum jumped up by `> δ * ω r`!
      obtain ⟨k₀, hk₀⟩ := hcase1
      have hsub : euclBall z₀ r' ⊆ euclBall z₀ r := fun x hx ↦
        lt_of_lt_of_le (show euclNorm (x - z₀) < r' from hx) hr'_le
      have hterm : ∀ k : Fin N, M_k k r' - m_k k r' ≤ M_k k r - m_k k r := fun k ↦
        sub_le_sub
          (csSup_le_csSup (hbdd_M k r hr) ((hne_ball r' hr').image _) (image_mono hsub))
          (csInf_le_csInf (hbdd_m k r hr) ((hne_ball r' hr').image _) (image_mono hsub))
      have hM0 : M_k k₀ r' ≤ M_k k₀ r :=
        csSup_le_csSup (hbdd_M k₀ r hr) ((hne_ball r' hr').image _) (image_mono hsub)
      have hsplit : ω r' - ω r ≤ -(m_k k₀ r' - m_k k₀ r) := by
        have hneg : (M_k k₀ r - m_k k₀ r) - (M_k k₀ r' - m_k k₀ r') ≤
            ∑ k : Fin N, ((M_k k r - m_k k r) - (M_k k r' - m_k k r')) :=
          Finset.single_le_sum (fun k _ ↦ sub_nonneg.mpr (hterm k)) (Finset.mem_univ k₀)
        have hsum_eq : ω r - ω r' =
            ∑ k : Fin N, ((M_k k r - m_k k r) - (M_k k r' - m_k k r')) := by
          dsimp [ω]; rw [← Finset.sum_sub_distrib]
        linarith only [hneg, hsum_eq, hM0]
      linarith only [hsplit, hk₀]
    · -- **Case 2**: every direction has `m_k k r' - m_k k r ≤ δ * ω r`!
      push Not at hcase1
      let s : ℝ := r / (8 * Real.sqrt (n : ℝ))
      have hs : 0 < s := div_pos hr.1 (by positivity)
      have hball_eq : euclBall z₀ (8 * Real.sqrt (n : ℝ) * s) = euclBall z₀ r := by
        congr 1; dsimp [s]; field_simp [hsqn.ne']
      have hball_sub_R : euclBall z₀ (8 * Real.sqrt (n : ℝ) * s) ⊆ euclBall z₀ R := by
        rw [hball_eq]; exact fun x hx ↦ lt_of_lt_of_le (show euclNorm (x - z₀) < r from hx) hr.2
      have hBr'_sub_Q : euclBall z₀ r' ⊆ centerCube z₀ s :=
        euclBall_subset_centerCube z₀ (by
          dsimp only [r', s, κ, ekKappa]
          rw [div_div]
          exact div_le_div_of_nonneg_left hr.1.le (by positivity) (by linarith only [hsqn]))
      have hQ_sub_Br : centerCube z₀ s ⊆ euclBall z₀ r := by
        have h1 := centerCube_subset_euclBall_big hn z₀ hs
        exact h1.trans (by rw [hball_eq])
      -- For each `k`, let `E_k := {y ∈ Q | u_k k y - m_k k r > τ_thr * ω r}`.
      -- By weak Harnack + Markov, `volume E_k ≤ volume Q / (2 * N)`!
      let Q := centerCube z₀ s
      have hQ_vol : volume Q = ENNReal.ofReal (s ^ n) := volume_centerCube z₀ hs.le
      have hQ_pos : 0 < volume Q := by rw [hQ_vol]; exact ENNReal.ofReal_pos.mpr (pow_pos hs n)
      have hQ_fin : volume Q ≠ ⊤ := by rw [hQ_vol]; exact ENNReal.ofReal_ne_top
      have hbad_small : ∀ k : Fin N,
          volume (Q ∩ {y | τ_thr * ω r < u_k k y - m_k k r}) ≤
          volume Q / (2 * (N : ℝ≥0∞)) := fun k ↦ by
        let wk : (Fin n → ℝ) → ℝ := fun y ↦ u_k k y - m_k k r
        have hwk_nn : ∀ y ∈ euclBall z₀ (8 * Real.sqrt (n : ℝ) * s), 0 ≤ wk y := fun y hy ↦ by
          have hyr : y ∈ euclBall z₀ r := by rwa [← hball_eq]
          exact sub_nonneg.mpr (csInf_le (hbdd_m k r hr) ⟨y, hyr, rfl⟩)
        -- Pick `x_k ∈ B_{r'} ⊆ Q` with `wk x_k ≤ m_k k r' - m_k k r + η` for tiny `η > 0`.
        have hη_all : ∀ η > 0,
            (∫⁻ y in Q, ENNReal.ofReal (max (wk y) 0 ^ p)).toReal ^ (1 / p) ≤
            C_W * (δ * ω r + η) * s ^ ((n : ℝ) / p) := fun η hη ↦ by
          obtain ⟨_, ⟨xk, hxk_mem, rfl⟩, hxk_lt⟩ := exists_lt_of_csInf_lt
            ((hne_ball r' hr').image (u_k k))
            (show m_k k r' < m_k k r' + η by linarith only [hη])
          have hwh := weak_harnack_centerCube_c2 hn hlam hll hs
            (by positivity : 0 ≤ δ * ω r + η)
            ((huk_cont k).mono hball_sub_R |>.sub continuousOn_const)
            (fun y hy ↦ (huk_grad k y (hball_sub_R hy)).sub_const _)
            (hg_cont k |>.mono hball_sub_R)
            (fun y hy ↦ hHk_symm k y (hball_sub_R hy))
            (fun y hy ↦ hg_diff k y (hball_sub_R hy))
            (fun y hy ↦ (elliptic_subgradient_bounds hF hDF (hH_symm y (hball_sub_R hy))).1)
            (fun y hy ↦ (elliptic_subgradient_bounds hF hDF (hH_symm y (hball_sub_R hy))).2)
            hwk_nn ((huk_meas k).sub measurable_const)
            (hBr'_sub_Q hxk_mem) (by dsimp [wk]; linarith only [hxk_lt, hcase1 k])
            (f := 0) (fun y hy ↦ hsuper k y (hball_sub_R hy))
            (by simp [hn.ne'])
          dsimp only at hwh
          have hFn0 : (∫⁻ x in euclBall z₀ (8 * Real.sqrt (n : ℝ) * s),
              ENNReal.ofReal (max (0 : ℝ) 0 ^ n)).toReal ^ (1 / (n : ℝ)) = 0 := by
            simp [hn.ne']
          rw [show (∫⁻ x in euclBall z₀ (8 * Real.sqrt (n : ℝ) * s),
              ENNReal.ofReal (max ((0 : (Fin n → ℝ) → ℝ) x) 0 ^ n)).toReal ^ (1 / (n : ℝ)) = 0
              from hFn0, mul_zero, mul_zero, add_zero] at hwh
          exact hwh
        have hlp_le : (∫⁻ y in Q, ENNReal.ofReal (max (wk y) 0 ^ p)).toReal ^ (1 / p) ≤
            C_W * (δ * ω r) * s ^ ((n : ℝ) / p) := by
          by_contra hgt; push Not at hgt
          let gap := (∫⁻ y in Q, ENNReal.ofReal (max (wk y) 0 ^ p)).toReal ^ (1 / p) -
            C_W * (δ * ω r) * s ^ ((n : ℝ) / p)
          have hgap : 0 < gap := sub_pos.mpr hgt
          let η := gap / (2 * C_W * s ^ ((n : ℝ) / p))
          have hη : 0 < η := by positivity
          have h := hη_all η hη
          have hcan : C_W * η * s ^ ((n : ℝ) / p) = gap / 2 := by
            dsimp [η]; field_simp [(by positivity : C_W ≠ 0),
              (Real.rpow_pos_of_pos hs ((n : ℝ) / p)).ne']
          linarith only [h, hcan, hgap]
        -- Markov inequality on `E_k := Q ∩ {y | τ_thr * ω r < wk y}`!
        let E_k := Q ∩ {y | τ_thr * ω r < wk y}
        have hEk_meas : MeasurableSet E_k := (measurableSet_centerCube z₀ s).inter
          (measurableSet_lt measurable_const ((huk_meas k).sub measurable_const))
        have hτw_pos : 0 < τ_thr * ω r := mul_pos hτ_pos hω_pos
        have hmarkov : ENNReal.ofReal ((τ_thr * ω r) ^ p) * volume E_k ≤
            ∫⁻ y in Q, ENNReal.ofReal (max (wk y) 0 ^ p) := by
          calc ENNReal.ofReal ((τ_thr * ω r) ^ p) * volume E_k
              = ∫⁻ _y in E_k, ENNReal.ofReal ((τ_thr * ω r) ^ p) := by
                  rw [setLIntegral_const]
            _ ≤ ∫⁻ y in E_k, ENNReal.ofReal (max (wk y) 0 ^ p) :=
                  setLIntegral_mono' hEk_meas fun y hy ↦
                    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hτw_pos.le
                      (hy.2.le.trans (le_max_left _ _)) hp.le)
            _ ≤ ∫⁻ y in Q, ENNReal.ofReal (max (wk y) 0 ^ p) :=
                  lintegral_mono_set inter_subset_left
        have hfin_int : ∫⁻ y in Q, ENNReal.ofReal (max (wk y) 0 ^ p) ≠ ⊤ := by
          refine ne_of_lt ((setLIntegral_mono' (measurableSet_centerCube z₀ s) fun y hy ↦
            ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (le_max_right _ _)
              (max_le (by
                have hyr := hQ_sub_Br hy
                have h1 := (abs_le.mp (huk_bdd k y (lt_of_lt_of_le
                  (show euclNorm (y - z₀) < r from hyr) hr.2))).2
                have h2 := le_csInf ((hne_ball r hr.1).image (u_k k)) (by
                  rintro _ ⟨z, hz, rfl⟩
                  exact (abs_le.mp (huk_bdd k z (lt_of_lt_of_le
                    (show euclNorm (z - z₀) < r from hz) hr.2))).1)
                dsimp [wk]; linarith only [h1, h2]) (by positivity : 0 ≤ 2 * M_H)) hp.le)).trans_lt
            (by rw [setLIntegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
                  hQ_fin.lt_top))
        have hvol_real : (τ_thr * ω r) ^ p * (volume E_k).toReal ≤
            (C_W * (δ * ω r)) ^ p * s ^ n := by
          have h1 := ENNReal.toReal_mono hfin_int hmarkov
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hτw_pos.le _)] at h1
          have h2 : (∫⁻ y in Q, ENNReal.ofReal (max (wk y) 0 ^ p)).toReal ≤
              (C_W * (δ * ω r) * s ^ ((n : ℝ) / p)) ^ p := by
            have := Real.rpow_le_rpow (Real.rpow_nonneg ENNReal.toReal_nonneg _) hlp_le hp.le
            rwa [← Real.rpow_mul ENNReal.toReal_nonneg, one_div_mul_cancel hp.ne',
              Real.rpow_one] at this
          have hpow_s : (C_W * (δ * ω r) * s ^ ((n : ℝ) / p)) ^ p =
              (C_W * (δ * ω r)) ^ p * s ^ n := by
            rw [Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hs.le, div_mul_cancel₀ _ hp.ne', Real.rpow_natCast]
          exact h1.trans (h2.trans_eq hpow_s)
        have hfrac : (C_W * (δ * ω r)) ^ p ≤ ((τ_thr * ω r) ^ p) / (2 * (N : ℝ)) := by
          have hδ_le : C_W * δ ≤ τ_thr / (2 * (N : ℝ)) ^ (1 / p) := by
            have h1 : δ ≤ τ_thr / (C_W * (2 * (N : ℝ)) ^ (1 / p)) := min_le_right _ _
            have hm := (le_div_iff₀ (by positivity : 0 < C_W * (2 * (N : ℝ)) ^ (1 / p))).mp h1
            rw [le_div_iff₀ (by positivity : 0 < (2 * (N : ℝ)) ^ (1 / p))]
            linarith only [hm]
          have hmul := mul_le_mul_of_nonneg_right hδ_le hω_pos.le
          have hrp := Real.rpow_le_rpow (by positivity)
            (show C_W * (δ * ω r) ≤ τ_thr * ω r / (2 * (N : ℝ)) ^ (1 / p) by
              linarith only [hmul, show τ_thr / (2 * (N : ℝ)) ^ (1 / p) * ω r =
                τ_thr * ω r / (2 * (N : ℝ)) ^ (1 / p) by ring]) hp.le
          rw [Real.div_rpow hτw_pos.le (by positivity),
            ← Real.rpow_mul (by positivity : 0 ≤ 2 * (N : ℝ)),
            one_div_mul_cancel hp.ne', Real.rpow_one] at hrp
          exact hrp
        have hEk_le : (volume E_k).toReal ≤ (volume Q).toReal / (2 * (N : ℝ)) := by
          have h1 := hvol_real.trans (mul_le_mul_of_nonneg_right hfrac (pow_nonneg hs.le n))
          have h2 : (τ_thr * ω r) ^ p / (2 * (N : ℝ)) * s ^ n =
              (τ_thr * ω r) ^ p * (s ^ n / (2 * (N : ℝ))) := by ring
          rw [h2] at h1
          have hle := le_of_mul_le_mul_left h1 (Real.rpow_pos_of_pos hτw_pos p)
          rwa [hQ_vol, ENNReal.toReal_ofReal (pow_nonneg hs.le n)]
        exact (ENNReal.toReal_le_toReal
          (ne_top_of_le_ne_top hQ_fin (measure_mono inter_subset_left))
          (ENNReal.div_ne_top hQ_fin (by positivity))).mp (by
            rw [ENNReal.toReal_div]; simpa [ENNReal.toReal_natCast] using hEk_le)
      -- Union bound gives `volume (⋃ k, E_k) ≤ volume Q / 2 < volume Q`!
      have hunion_lt : volume (⋃ k : Fin N, Q ∩ {y | τ_thr * ω r < u_k k y - m_k k r}) <
          volume Q := by
        have hsum_le : volume (⋃ k : Fin N, Q ∩ {y | τ_thr * ω r < u_k k y - m_k k r}) ≤
            volume Q / 2 :=
          calc volume (⋃ k : Fin N, Q ∩ {y | τ_thr * ω r < u_k k y - m_k k r})
              ≤ ∑ k : Fin N, volume (Q ∩ {y | τ_thr * ω r < u_k k y - m_k k r}) :=
                measure_iUnion_fintype_le _ _
            _ ≤ ∑ _k : Fin N, (volume Q / (2 * (N : ℝ≥0∞))) :=
                Finset.sum_le_sum fun k _ ↦ hbad_small k
            _ = (N : ℝ≥0∞) * (volume Q / (2 * (N : ℝ≥0∞))) := by simp
            _ = volume Q / 2 := by
                have h2N : (2 : ℝ≥0∞) * (N : ℝ≥0∞) = (N : ℝ≥0∞) * 2 := mul_comm _ _
                rw [h2N, div_eq_mul_inv, ENNReal.mul_inv (Or.inl (by exact_mod_cast hN.ne'))
                  (Or.inl (ENNReal.natCast_ne_top N)),
                  show (N : ℝ≥0∞) * (volume Q * ((N : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹)) =
                    volume Q * ((N : ℝ≥0∞) * (N : ℝ≥0∞)⁻¹) * (2 : ℝ≥0∞)⁻¹ by ring,
                  ENNReal.mul_inv_cancel (by exact_mod_cast hN.ne') (ENNReal.natCast_ne_top N),
                  mul_one, div_eq_mul_inv]
        refine hsum_le.trans_lt ?_
        have hto := ENNReal.toReal_lt_toReal
          (ENNReal.div_ne_top hQ_fin (by norm_num : (2 : ℝ≥0∞) ≠ 0)) hQ_fin
        exact hto.mp (by
          rw [ENNReal.toReal_div, show ((2 : ℝ≥0∞)).toReal = 2 by norm_num]
          have hq_r : 0 < (volume Q).toReal := ENNReal.toReal_pos hQ_pos.ne' hQ_fin
          linarith only [hq_r])
      have hne_good : (Q \ ⋃ k : Fin N, Q ∩ {y | τ_thr * ω r < u_k k y - m_k k r}).Nonempty := by
        by_contra hem
        rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hem
        exact not_lt_of_ge (measure_mono hem) hunion_lt
      obtain ⟨yStar, hyQ, hyGood⟩ := hne_good
      have hy_bd : ∀ k : Fin N, u_k k yStar - m_k k r ≤ τ_thr * ω r := fun k ↦ by
        by_contra hgt; push Not at hgt
        exact hyGood (mem_iUnion.mpr ⟨k, ⟨hyQ, hgt⟩⟩)
      have hyR : yStar ∈ euclBall z₀ R :=
        lt_of_lt_of_le (show euclNorm (yStar - z₀) < r from hQ_sub_Br hyQ) hr.2
      obtain ⟨β, hβ, hA_eq⟩ := hdecomp (DF (H yStar))
        (elliptic_subgradient_bounds hF hDF (hH_symm yStar hyR)).1
        (elliptic_subgradient_bounds hF hDF (hH_symm yStar hyR)).2
      -- Apply supporting plane at `yStar` to EVERY `x ∈ euclBall z₀ r'`!
      have hx_bd : ∀ x ∈ euclBall z₀ r', ∀ j : Fin N,
          u_k j x - m_k j r ≤ ω r / (2 * (N : ℝ)) := fun x hx j ↦ by
        have hxR : x ∈ euclBall z₀ R :=
          lt_of_lt_of_le (show euclNorm (x - z₀) < r' from hx) (hr'_le.trans hr.2)
        have hsup := hDF.support (H yStar) (H x) (hH_symm yStar hyR) (hH_symm x hxR)
        rw [hpde x hxR, hpde yStar hyR, sub_self] at hsup
        rw [hA_eq, Finset.sum_mul, Matrix.trace_sum] at hsup
        have htr_term : ∀ k : Fin N,
            Matrix.trace ((β k • rankOne (dirs k)) * (H x - H yStar)) =
            β k * (u_k k x - u_k k yStar) := fun k ↦ by
          rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
            Matrix.trace_mul_comm (rankOne (dirs k)) (H x - H yStar), trace_mul_rankOne]
          congr 1
          simp only [u_k, dotProduct, Matrix.mulVec, Matrix.sub_apply, star_trivial,
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
        simp_rw [htr_term] at hsup
        have hsum_le : ∑ k : Fin N, β k * (u_k k x - m_k k r) ≤
            ∑ k : Fin N, β k * (u_k k yStar - m_k k r) := by
          have : ∑ k : Fin N, β k * (u_k k x - u_k k yStar) =
              ∑ k : Fin N, β k * (u_k k x - m_k k r) -
              ∑ k : Fin N, β k * (u_k k yStar - m_k k r) := by
            rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
          linarith only [hsup, this]
        have hrhs : ∑ k : Fin N, β k * (u_k k yStar - m_k k r) ≤
            c₁ * (ω r / (2 * (N : ℝ))) :=
          calc ∑ k : Fin N, β k * (u_k k yStar - m_k k r)
              ≤ ∑ _k : Fin N, c₂ * (τ_thr * ω r) := Finset.sum_le_sum fun k _ ↦ by
                have hpos_rhs : 0 ≤ τ_thr * ω r := mul_nonneg hτ_pos.le hω_pos.le
                have h1 := mul_le_mul_of_nonneg_left (hy_bd k) (hc₁.le.trans (hβ k).1)
                have h2 := mul_le_mul_of_nonneg_right (hβ k).2 hpos_rhs
                exact h1.trans h2
            _ = (N : ℝ) * (c₂ * (τ_thr * ω r)) := by simp
            _ = c₁ * (ω r / (2 * (N : ℝ))) := by
                dsimp only [τ_thr]; field_simp [hc₂_pos.ne', hN_pos.ne']
        have hsingle : c₁ * (u_k j x - m_k j r) ≤ ∑ k : Fin N, β k * (u_k k x - m_k k r) := by
          have hnn : ∀ k ∈ Finset.univ, 0 ≤ β k * (u_k k x - m_k k r) := fun k _ ↦
            mul_nonneg (hc₁.le.trans (hβ k).1) (sub_nonneg.mpr
              (csInf_le (hbdd_m k r hr) ⟨x, lt_of_lt_of_le
                (show euclNorm (x - z₀) < r' from hx) hr'_le, rfl⟩))
          exact (mul_le_mul_of_nonneg_right (hβ j).1 (sub_nonneg.mpr
            (csInf_le (hbdd_m j r hr) ⟨x, lt_of_lt_of_le
              (show euclNorm (x - z₀) < r' from hx) hr'_le, rfl⟩))).trans
            (Finset.single_le_sum hnn (Finset.mem_univ j))
        exact le_of_mul_le_mul_left (hsingle.trans (hsum_le.trans hrhs)) hc₁
      have hω_half : ω r' ≤ ω r / 2 := by
        calc ω r' = ∑ j : Fin N, (M_k j r' - m_k j r') := rfl
          _ ≤ ∑ j : Fin N, (M_k j r' - m_k j r) := Finset.sum_le_sum fun j _ ↦
              sub_le_sub_left (csInf_le_csInf (hbdd_m j r hr) ((hne_ball r' hr').image _)
                (image_mono fun x hx ↦ lt_of_lt_of_le
                  (show euclNorm (x - z₀) < r' from hx) hr'_le)) _
          _ ≤ ∑ _j : Fin N, (ω r / (2 * (N : ℝ))) := Finset.sum_le_sum fun j _ ↦ by
              have hsup_le : M_k j r' ≤ m_k j r + ω r / (2 * (N : ℝ)) :=
                csSup_le ((hne_ball r' hr').image _) (by
                  rintro _ ⟨x, hx, rfl⟩; linarith only [hx_bd x hx j])
              linarith only [hsup_le]
          _ = ω r / 2 := by simp; field_simp [hN_pos.ne']
      have hhalf_le : ω r / 2 ≤ (1 - δ) * ω r := by
        have h1 : (1 / 2 : ℝ) ≤ 1 - δ := by linarith only [hδ_le_half]
        have h2 := mul_le_mul_of_nonneg_right h1 hω_pos.le
        linarith only [h2]
      exact hω_half.trans hhalf_le
  -- Convert `ω (r / κ) ≤ (1 - δ) * ω r` into continuous `C^{0,α}` decay!
  let α : ℝ := ekAlpha n lam Lam N c₁ c₂
  have hlogκ : 0 < Real.log κ := Real.log_pos (by linarith only [hκ_ge])
  have hlogδ : 0 < -Real.log (1 - δ) := by
    have := Real.log_neg (sub_pos.mpr hδ_lt1) (by linarith only [hδ_pos])
    linarith only [this]
  have hα_pos : 0 < α := by dsimp [α, ekAlpha]; positivity
  have hα_lt1 : α < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hgap : 1 - δ ≤ κ ^ (-α) := by
    have h1 : α * Real.log κ ≤ -Real.log (1 - δ) :=
      (le_div_iff₀ hlogκ).mp (min_le_right _ _)
    rw [Real.rpow_def_of_pos hκ_pos, ← Real.exp_log (sub_pos.mpr hδ_lt1)]
    exact Real.exp_le_exp.mpr (by linarith only [h1])
  let C : ℝ := ekConst n lam Lam N c₁ c₂
  have hC_pos : 0 < C := by dsimp [C, ekConst]; positivity
  refine ⟨hα_pos, hα_lt1, hC_pos, fun r hr ↦ ?_⟩
  let m : ℕ := Nat.floor (Real.log (R / r) / Real.log κ)
  have hRr_ge1 : 1 ≤ R / r := (one_le_div hr.1).mpr hr.2
  have hm_le : κ ^ m ≤ R / r := by
    have hfl := Nat.floor_le (div_nonneg (Real.log_nonneg hRr_ge1) hlogκ.le)
    have hmul := (le_div_iff₀ hlogκ).mp hfl
    rw [← Real.exp_log (pow_pos hκ_pos m), ← Real.exp_log (div_pos hR hr.1), Real.log_pow]
    exact Real.exp_le_exp.mpr hmul
  have hlt_m1 : R / r < κ ^ (m + 1) := by
    have hfl := Nat.lt_floor_add_one (Real.log (R / r) / Real.log κ)
    have hmul := (div_lt_iff₀ hlogκ).mp hfl
    rw [← Real.exp_log (div_pos hR hr.1), ← Real.exp_log (pow_pos hκ_pos (m + 1)), Real.log_pow]
    push_cast; exact Real.exp_lt_exp.mpr hmul
  have hdyad : ∀ k : ℕ, ω (R / κ ^ k) ≤ (1 - δ) ^ k * ω R := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      have hmem_k : R / κ ^ k ∈ Ioc 0 R :=
        ⟨div_pos hR (pow_pos hκ_pos k), div_le_self hR.le (one_le_pow₀ (by linarith only [hκ_ge]))⟩
      have hst := hshrink (R / κ ^ k) hmem_k
      rw [div_div, ← pow_succ] at hst
      exact hst.trans ((mul_le_mul_of_nonneg_left ih (sub_pos.mpr hδ_lt1).le).trans_eq
        (by rw [pow_succ']; ring))
  have hr_le : r ≤ R / κ ^ m := by
    rw [le_div_iff₀ (pow_pos hκ_pos m)]
    have := (le_div_iff₀ hr.1).mp hm_le; linarith
  have hmem_m : R / κ ^ m ∈ Ioc 0 R :=
    ⟨div_pos hR (pow_pos hκ_pos m), div_le_self hR.le (one_le_pow₀ (by linarith only [hκ_ge]))⟩
  have hpow_ub : (1 / κ) ^ m ≤ κ * (r / R) := by
    have h1 : 1 / κ ^ (m + 1) < r / R := by
      have := (div_lt_iff₀ hr.1).mp hlt_m1
      rw [div_lt_div_iff₀ (pow_pos hκ_pos (m + 1)) hR]; linarith
    have h2 : (1 / κ) ^ m = κ * (1 / κ ^ (m + 1)) := by
      rw [one_div_pow, pow_succ]; field_simp [pow_ne_zero m hκ_pos.ne']
    linarith [mul_lt_mul_of_pos_left h1 hκ_pos]
  have hdecay : (1 - δ) ^ m ≤ κ ^ α * (r / R) ^ α := by
    have h1 : (1 - δ) ^ m ≤ (κ ^ (-α)) ^ m :=
      pow_le_pow_left₀ (sub_pos.mpr hδ_lt1).le hgap m
    have h2 : (κ ^ (-α)) ^ m = ((1 / κ) ^ m) ^ α := by
      rw [← Real.rpow_natCast (κ ^ (-α)) m, ← Real.rpow_mul hκ_pos.le,
        one_div_pow, one_div, Real.inv_rpow (pow_pos hκ_pos m).le, ← Real.rpow_natCast κ m,
        ← Real.rpow_mul hκ_pos.le, ← Real.rpow_neg hκ_pos.le]; congr 1; ring
    have h3 : ((1 / κ) ^ m) ^ α ≤ (κ * (r / R)) ^ α :=
      Real.rpow_le_rpow (by positivity) hpow_ub hα_pos.le
    rw [Real.mul_rpow hκ_pos.le (div_pos hr.1 hR).le] at h3
    exact h1.trans (h2.symm ▸ h3)
  calc ω r ≤ ω (R / κ ^ m) := hω_mono hr hmem_m hr_le
    _ ≤ (1 - δ) ^ m * ω R := hdyad m
    _ ≤ (κ ^ α * (r / R) ^ α) * (2 * (N : ℝ) * M_H) :=
        mul_le_mul hdecay hω_R (hω_nn R ⟨hR, le_rfl⟩)
          (mul_nonneg (Real.rpow_nonneg hκ_pos.le α) (Real.rpow_nonneg (div_pos hr.1 hR).le α))
    _ = C * M_H * (r / R) ^ α := by dsimp [C, ekConst, κ, α]; ring

/-- **Evans–Krylov Interior `C^{2,α}` Theorem** (Caffarelli–Cabré 1995, Theorem 6.1):
given a convex uniformly elliptic operator `F` with subgradient `DF` (`0 < lam ≤ Lam`),
a finite positive rank-1 decomposition family `dirs : Fin N → ℝⁿ` (`c₁ ≤ β_k ≤ c₂`), and a
`C²` Hessian `H : euclBall z₀ R → M_n(ℝ)` of a solution to `F(H x) = 0` whose pure second
directional derivatives `u_k(x) := ⟨dirs k, H(x) (dirs k)⟩` are `C²` supersolutions
`trace (DF(H x) * H_k x) ≤ 0` on `euclBall z₀ R`:

there exists an explicit **`α ∈ (0, 1)`** and **`C > 0`** (depending **only** on
`(n, lam, Lam, N, c₁, c₂)`) such that for EVERY `r ∈ (0, R]`:
**`∑ k, (sSup (u_k '' B_r) - sInf (u_k '' B_r)) ≤ C * M_H * (r / R)^α`**.
See `evans_krylov_c2alpha_pairwise` for the pairwise entrywise Hessian `C^{0,α}` bound on
`euclBall z₀ (R / 2)`.
Adapted from [evans1982]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans1982 "Chapter 9, Evans-Krylov interior C^{2,alpha} estimate"
  (relation := adapted)]
theorem evans_krylov_c2alpha (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {DF : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : IsUniformlyEllipticConvex F lam Lam) (hDF : HasEllipticSubgradient F DF lam Lam)
    {N : ℕ} (hN : 0 < N) {dirs : Fin N → (Fin n → ℝ)} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hdecomp : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef →
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef →
      ∃ β : Fin N → ℝ, (∀ k, c₁ ≤ β k ∧ β k ≤ c₂) ∧
        A = ∑ k : Fin N, β k • rankOne (dirs k))
    {z₀ : Fin n → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g_k : Fin N → (Fin n → ℝ) → (Fin n → ℝ)}
    {H_k : Fin N → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hH_symm : ∀ x ∈ euclBall z₀ R, (H x).IsSymm)
    (hpde : ∀ x ∈ euclBall z₀ R, F (H x) = 0)
    (huk_cont : ∀ k, ContinuousOn (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k))
      (euclBall z₀ R))
    (huk_meas : ∀ k, Measurable (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)))
    (huk_grad : ∀ k, ∀ x ∈ euclBall z₀ R,
      HasFDerivAt (fun y ↦ star (dirs k) ⬝ᵥ (H y).mulVec (dirs k)) (dotCLM (g_k k x)) x)
    (hg_cont : ∀ k, ContinuousOn (g_k k) (euclBall z₀ R))
    (hHk_symm : ∀ k, ∀ x ∈ euclBall z₀ R, (H_k k x).IsSymm)
    (hg_diff : ∀ k, ∀ x ∈ euclBall z₀ R,
      HasFDerivAt (g_k k) (Matrix.toLin' (H_k k x)).toContinuousLinearMap x)
    (hsuper : ∀ k, ∀ x ∈ euclBall z₀ R, Matrix.trace (DF (H x) * H_k k x) ≤ 0)
    {M_H : ℝ} (hMH : 0 ≤ M_H)
    (huk_bdd : ∀ k, ∀ x ∈ euclBall z₀ R, |star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)| ≤ M_H) :
    ∃ (α C : ℝ), 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ r ∈ Ioc 0 R,
        (∑ k : Fin N,
          (sSup ((fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) '' euclBall z₀ r) -
           sInf ((fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)) '' euclBall z₀ r))) ≤
        C * M_H * (r / R) ^ α :=
  ⟨ekAlpha n lam Lam N c₁ c₂, ekConst n lam Lam N c₁ c₂,
    evans_krylov_c2alpha_explicit hn hlam hll hR hF hDF hN hc₁ hc₁₂ hdecomp
      hH_symm hpde huk_cont huk_meas huk_grad hg_cont hHk_symm hg_diff hsuper hMH huk_bdd⟩

/-- **Evans–Krylov Pairwise Entrywise Hessian `C^{2,α}` Estimate**
(Caffarelli–Cabré 1995, Theorem 6.1): under the same hypotheses as `evans_krylov_c2alpha`
together with the standard basis and diagonal directions produced by
`caffarelli_cabre_lemma_6_2`, every entry `H · i j` satisfies the genuine pairwise Hölder bound
**`|H x i j - H y i j| ≤ C * M_H * (euclNorm (x - y) / R) ^ α`**
for **all `x, y ∈ euclBall z₀ (R / 2)`** and **all `i, j : Fin n`**.
Adapted from [krylov1982]; differs from the cited statement in formalization scope. -/
@[main_result, cite krylov1982 "Chapter 9, Evans-Krylov pairwise entrywise C^{2,alpha} estimate"
  (relation := adapted)]
theorem evans_krylov_c2alpha_pairwise (hn : 0 < n) {lam Lam R : ℝ}
    (hlam : 0 < lam) (hll : lam ≤ Lam) (hR : 0 < R)
    {F : Matrix (Fin n) (Fin n) ℝ → ℝ}
    {DF : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hF : IsUniformlyEllipticConvex F lam Lam) (hDF : HasEllipticSubgradient F DF lam Lam)
    {N : ℕ} (hN : 0 < N) {dirs : Fin N → (Fin n → ℝ)} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hhas_std : ∀ i : Fin n, ∃ k : Fin N, dirs k = Pi.single i 1)
    (hhas_diag : ∀ i j : Fin n, i < j →
      (∃ k : Fin N, dirs k = (1 / Real.sqrt 2) • (Pi.single i (1 : ℝ) + Pi.single j 1)) ∧
      (∃ k : Fin N, dirs k = (1 / Real.sqrt 2) • (Pi.single i (1 : ℝ) - Pi.single j 1)))
    (hdecomp : ∀ A : Matrix (Fin n) (Fin n) ℝ,
      (A - lam • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef →
      (Lam • (1 : Matrix (Fin n) (Fin n) ℝ) - A).PosSemidef →
      ∃ β : Fin N → ℝ, (∀ k, c₁ ≤ β k ∧ β k ≤ c₂) ∧
        A = ∑ k : Fin N, β k • rankOne (dirs k))
    {z₀ : Fin n → ℝ}
    {H : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    {g_k : Fin N → (Fin n → ℝ) → (Fin n → ℝ)}
    {H_k : Fin N → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hH_symm : ∀ x ∈ euclBall z₀ R, (H x).IsSymm)
    (hpde : ∀ x ∈ euclBall z₀ R, F (H x) = 0)
    (huk_cont : ∀ k, ContinuousOn (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k))
      (euclBall z₀ R))
    (huk_meas : ∀ k, Measurable (fun x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)))
    (huk_grad : ∀ k, ∀ x ∈ euclBall z₀ R,
      HasFDerivAt (fun y ↦ star (dirs k) ⬝ᵥ (H y).mulVec (dirs k)) (dotCLM (g_k k x)) x)
    (hg_cont : ∀ k, ContinuousOn (g_k k) (euclBall z₀ R))
    (hHk_symm : ∀ k, ∀ x ∈ euclBall z₀ R, (H_k k x).IsSymm)
    (hg_diff : ∀ k, ∀ x ∈ euclBall z₀ R,
      HasFDerivAt (g_k k) (Matrix.toLin' (H_k k x)).toContinuousLinearMap x)
    (hsuper : ∀ k, ∀ x ∈ euclBall z₀ R, Matrix.trace (DF (H x) * H_k k x) ≤ 0)
    {M_H : ℝ} (hMH : 0 ≤ M_H)
    (huk_bdd : ∀ k, ∀ x ∈ euclBall z₀ R, |star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)| ≤ M_H) :
    ∃ (α C : ℝ), 0 < α ∧ α < 1 ∧ 0 < C ∧
      ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2), ∀ i j : Fin n,
        |H x i j - H y i j| ≤ C * M_H * (euclNorm (x - y) / R) ^ α := by
  let α : ℝ := ekAlpha n lam Lam N c₁ c₂
  let C₀ : ℝ := ekConst n lam Lam N c₁ c₂
  let u_k : Fin N → (Fin n → ℝ) → ℝ := fun k x ↦ star (dirs k) ⬝ᵥ (H x).mulVec (dirs k)
  -- Extract `(α, C₀)` positivity from a single application at `z₀` with radius `R`.
  obtain ⟨hα0, hα1, hC₀_pos, _⟩ :=
    evans_krylov_c2alpha_explicit hn hlam hll hR hF hDF hN hc₁ hc₁₂ hdecomp
      hH_symm hpde huk_cont huk_meas huk_grad hg_cont hHk_symm hg_diff hsuper hMH huk_bdd
  have hC₀_ge2 : 2 ≤ C₀ := by
    have hκ_ge1 : 1 ≤ ekKappa n := by
      have h1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) :=
        Real.sqrt_one.symm.le.trans (Real.sqrt_le_sqrt (by exact_mod_cast hn))
      dsimp [ekKappa]; linarith
    have hkp : 1 ≤ ekKappa n ^ α := Real.one_le_rpow hκ_ge1 hα0.le
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    dsimp [C₀, ekConst]; nlinarith only [hkp, hN1]
  have hhalf_sub : ∀ x ∈ euclBall z₀ (R / 2), euclBall x (R / 2) ⊆ euclBall z₀ R :=
    fun x hx w hw ↦ by
      have h1 : euclNorm (x - z₀) < R / 2 := hx
      have h2 : euclNorm (w - x) < R / 2 := hw
      have htri : euclNorm (w - z₀) ≤ euclNorm (w - x) + euclNorm (x - z₀) := by
        simpa only [sub_add_sub_cancel] using euclNorm_add_le (w - x) (x - z₀)
      change euclNorm (w - z₀) < R
      linarith only [htri, h1, h2]
  have hhalf_mem : ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2),
      x ∈ euclBall z₀ R ∧ y ∈ euclBall z₀ R := fun x hx y hy ↦
    ⟨lt_trans (show euclNorm (x - z₀) < R / 2 from hx) (half_lt_self hR),
     lt_trans (show euclNorm (y - z₀) < R / 2 from hy) (half_lt_self hR)⟩
  -- Uniform pairwise Hölder bound on every directional second derivative `u_k`.
  have hdir_lip : ∀ x ∈ euclBall z₀ (R / 2), ∀ y ∈ euclBall z₀ (R / 2), ∀ k : Fin N,
      |u_k k x - u_k k y| ≤ 4 * C₀ * M_H * (euclNorm (x - y) / R) ^ α := fun x hx y hy k ↦ by
    have hxyR := hhalf_mem x hx y hy
    by_cases hxy : x = y
    · subst hxy
      rw [sub_self, abs_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀_pos.le) hMH)
        (Real.rpow_nonneg (div_nonneg (euclNorm_nonneg _) hR.le) α)
    · have hd_pos : 0 < euclNorm (x - y) := by
        by_contra hle; push Not at hle
        have h0 : euclSq (x - y) = 0 := by
          have := pow_le_pow_left₀ (euclNorm_nonneg _) hle 2
          rw [euclNorm_sq, zero_pow (by norm_num)] at this
          exact le_antisymm this (euclSq_nonneg _)
        have heq : x = y := funext fun i ↦ sub_eq_zero.mp (by
          have hle_i : (x i - y i) ^ 2 ≤ 0 := by
            have := Finset.single_le_sum (f := fun j : Fin n ↦ (x j - y j) ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
            have heq_s : ∑ j : Fin n, (x j - y j) ^ 2 = euclSq (x - y) := by
              simp [euclSq, dotProduct, sq]
            linarith only [this.trans_eq heq_s, h0]
          exact sq_eq_zero_iff.mp (le_antisymm hle_i (sq_nonneg _)))
        exact hxy heq
      have h4pow : (4 : ℝ) ^ α ≤ 4 := by
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hα1.le).trans_eq
          (Real.rpow_one 4)
      by_cases hsm : euclNorm (x - y) < R / 4
      · let r := 2 * euclNorm (x - y)
        have hr_mem : r ∈ Ioc 0 (R / 2) := ⟨by positivity, by dsimp [r]; linarith only [hsm]⟩
        have hsub := hhalf_sub x hx
        have hloc := (evans_krylov_c2alpha_explicit hn hlam hll (half_pos hR) hF hDF hN hc₁ hc₁₂
          hdecomp (fun w hw ↦ hH_symm w (hsub hw)) (fun w hw ↦ hpde w (hsub hw))
          (fun j ↦ (huk_cont j).mono hsub) huk_meas
          (fun j w hw ↦ huk_grad j w (hsub hw)) (fun j ↦ (hg_cont j).mono hsub)
          (fun j w hw ↦ hHk_symm j w (hsub hw)) (fun j w hw ↦ hg_diff j w (hsub hw))
          (fun j w hw ↦ hsuper j w (hsub hw)) hMH (fun j w hw ↦ huk_bdd j w (hsub hw))).2.2.2
          r hr_mem
        have hbdd_M : ∀ j : Fin N, BddAbove (u_k j '' euclBall x r) := fun j ↦
          ⟨M_H, by
            rintro _ ⟨w, hw, rfl⟩
            exact (abs_le.mp (huk_bdd j w (hsub (lt_of_lt_of_le
              (show euclNorm (w - x) < r from hw) hr_mem.2)))).2⟩
        have hbdd_m : ∀ j : Fin N, BddBelow (u_k j '' euclBall x r) := fun j ↦
          ⟨-M_H, by
            rintro _ ⟨w, hw, rfl⟩
            exact (abs_le.mp (huk_bdd j w (hsub (lt_of_lt_of_le
              (show euclNorm (w - x) < r from hw) hr_mem.2)))).1⟩
        have hx_in : x ∈ euclBall x r := by
          change euclNorm (x - x) < r; simp [euclNorm, euclSq, hr_mem.1]
        have hy_in : y ∈ euclBall x r := by
          change euclNorm (y - x) < r
          have hrev : euclNorm (y - x) = euclNorm (x - y) := by
            simp only [euclNorm, euclSq, dotProduct, Pi.sub_apply]
            congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hrev]; dsimp [r]; linarith only [hd_pos]
        have hosc_k : |u_k k x - u_k k y| ≤
            sSup (u_k k '' euclBall x r) - sInf (u_k k '' euclBall x r) :=
          abs_le.mpr
            ⟨by linarith [csInf_le (hbdd_m k) ⟨x, hx_in, rfl⟩,
                  le_csSup (hbdd_M k) ⟨y, hy_in, rfl⟩],
             by linarith [le_csSup (hbdd_M k) ⟨x, hx_in, rfl⟩,
                  csInf_le (hbdd_m k) ⟨y, hy_in, rfl⟩]⟩
        have hsum_ge : sSup (u_k k '' euclBall x r) - sInf (u_k k '' euclBall x r) ≤
            ∑ j : Fin N, (sSup (u_k j '' euclBall x r) - sInf (u_k j '' euclBall x r)) :=
          Finset.single_le_sum (fun j _ ↦ sub_nonneg.mpr
            ((csInf_le (hbdd_m j) ⟨x, hx_in, rfl⟩).trans (le_csSup (hbdd_M j) ⟨x, hx_in, rfl⟩)))
            (Finset.mem_univ k)
        have hrat : r / (R / 2) = 4 * (euclNorm (x - y) / R) := by
          dsimp [r]; field_simp [hR.ne']; ring
        have hfin := hosc_k.trans (hsum_ge.trans hloc)
        rw [hrat, Real.mul_rpow (by norm_num) (div_nonneg hd_pos.le hR.le)] at hfin
        exact hfin.trans (by
          have h1 := mul_le_mul_of_nonneg_right h4pow
            (mul_nonneg (mul_nonneg hC₀_pos.le hMH)
              (Real.rpow_nonneg (div_nonneg hd_pos.le hR.le) α))
          linarith only [h1])
      · push Not at hsm
        have htri : |u_k k x - u_k k y| ≤ 2 * M_H :=
          (abs_sub _ _).trans (by linarith [huk_bdd k x hxyR.1, huk_bdd k y hxyR.2])
        have h1 : (1 : ℝ) ≤ 4 * (euclNorm (x - y) / R) := by
          rw [mul_div_assoc', one_le_div hR]; linarith only [hsm]
        have hpow1 : (1 : ℝ) ≤ (4 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α := by
          rw [← Real.mul_rpow (by norm_num) (div_nonneg hd_pos.le hR.le)]
          exact Real.one_le_rpow h1 hα0.le
        have h2 : 2 * M_H ≤ 4 * C₀ * M_H * (euclNorm (x - y) / R) ^ α :=
          calc 2 * M_H = 2 * M_H * 1 := by ring
            _ ≤ 2 * M_H * ((4 : ℝ) ^ α * (euclNorm (x - y) / R) ^ α) :=
                mul_le_mul_of_nonneg_left hpow1 (by positivity)
            _ = (2 * (4 : ℝ) ^ α) * (M_H * (euclNorm (x - y) / R) ^ α) := by ring
            _ ≤ (4 * C₀) * (M_H * (euclNorm (x - y) / R) ^ α) :=
                mul_le_mul_of_nonneg_right (by linarith only [h4pow, hC₀_ge2])
                  (mul_nonneg hMH (Real.rpow_nonneg (div_nonneg hd_pos.le hR.le) α))
            _ = 4 * C₀ * M_H * (euclNorm (x - y) / R) ^ α := by ring
        exact htri.trans h2
  refine ⟨α, 8 * C₀, hα0, hα1, by positivity, fun x hx y hy i j ↦ ?_⟩
  have hxyR := hhalf_mem x hx y hy
  have hpol_diag : ∀ (a b : Fin n), a < b → ∀ (M : Matrix (Fin n) (Fin n) ℝ), M.IsSymm →
      ∀ kp km : Fin N,
        dirs kp = (1 / Real.sqrt 2) • (Pi.single a (1 : ℝ) + Pi.single b 1) →
        dirs km = (1 / Real.sqrt 2) • (Pi.single a (1 : ℝ) - Pi.single b 1) →
      M a b = (1 / 2) * ((star (dirs kp) ⬝ᵥ M.mulVec (dirs kp)) -
                         (star (dirs km) ⬝ᵥ M.mulVec (dirs km))) :=
    fun a b _ M hMs kp km hkp hkm ↦ by
      have heval : ∀ (r s : Fin n),
          (Pi.single r (1 : ℝ) : Fin n → ℝ) ⬝ᵥ M.mulVec (Pi.single s (1 : ℝ)) = M r s :=
        fun r s ↦ by simp [dotProduct, Matrix.mulVec, Pi.single_apply]
      have hsym : M b a = M a b := by simpa [Matrix.IsSymm] using congrFun (congrFun hMs a) b
      have hsq2 : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
        have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']; linarith
      rw [hkp, hkm]
      simp only [Matrix.mulVec_smul, Matrix.mulVec_add,
        Matrix.mulVec_sub, smul_dotProduct, dotProduct_smul, dotProduct_add, add_dotProduct,
        dotProduct_sub, sub_dotProduct, smul_eq_mul, star_trivial, heval, hsym]
      calc M a b = (1 / 2) * (1 / 2 * (4 * M a b)) := by ring
        _ = (1 / 2) * ((1 / Real.sqrt 2 * (1 / Real.sqrt 2)) *
              (M a a + M a b + (M a b + M b b) - (M a a - M a b - (M a b - M b b)))) := by
            rw [hsq2]; ring
        _ = _ := by ring
  have hnonneg_rhs : 0 ≤ 4 * C₀ * M_H * (euclNorm (x - y) / R) ^ α :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₀_pos.le) hMH)
      (Real.rpow_nonneg (div_nonneg (euclNorm_nonneg _) hR.le) α)
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · obtain ⟨⟨kp, hkp⟩, ⟨km, hkm⟩⟩ := hhas_diag i j hlt
    rw [hpol_diag i j hlt (H x) (hH_symm x hxyR.1) kp km hkp hkm,
        hpol_diag i j hlt (H y) (hH_symm y hxyR.2) kp km hkp hkm]
    have hsub : (1 / 2) * (u_k kp x - u_k km x) - (1 / 2) * (u_k kp y - u_k km y) =
        (1 / 2) * ((u_k kp x - u_k kp y) - (u_k km x - u_k km y)) := by ring
    change |(1 / 2) * (u_k kp x - u_k km x) - (1 / 2) * (u_k kp y - u_k km y)| ≤ _
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := (abs_sub _ _).trans (add_le_add (hdir_lip x hx y hy kp) (hdir_lip x hx y hy km))
    linarith only [h1, hnonneg_rhs]
  · obtain ⟨ki, hki⟩ := hhas_std i
    have hev : ∀ M : Matrix (Fin n) (Fin n) ℝ, star (dirs ki) ⬝ᵥ M.mulVec (dirs ki) = M i i :=
      fun M ↦ by rw [hki]; simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    have h1 := hdir_lip x hx y hy ki
    dsimp only [u_k] at h1; rw [hev (H x), hev (H y)] at h1
    linarith only [h1, hnonneg_rhs]
  · have hx_s : H x i j = H x j i := by
      simpa [Matrix.IsSymm] using congrFun (congrFun (hH_symm x hxyR.1) j) i
    have hy_s : H y i j = H y j i := by
      simpa [Matrix.IsSymm] using congrFun (congrFun (hH_symm y hxyR.2) j) i
    rw [hx_s, hy_s]
    obtain ⟨⟨kp, hkp⟩, ⟨km, hkm⟩⟩ := hhas_diag j i hgt
    rw [hpol_diag j i hgt (H x) (hH_symm x hxyR.1) kp km hkp hkm,
        hpol_diag j i hgt (H y) (hH_symm y hxyR.2) kp km hkp hkm]
    have hsub : (1 / 2) * (u_k kp x - u_k km x) - (1 / 2) * (u_k kp y - u_k km y) =
        (1 / 2) * ((u_k kp x - u_k kp y) - (u_k km x - u_k km y)) := by ring
    change |(1 / 2) * (u_k kp x - u_k km x) - (1 / 2) * (u_k kp y - u_k km y)| ≤ _
    rw [hsub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have h1 := (abs_sub _ _).trans (add_le_add (hdir_lip x hx y hy kp) (hdir_lip x hx y hy km))
    linarith only [h1, hnonneg_rhs]

end OptimizationDynamics.PDE.Viscosity.EvansKrylov
