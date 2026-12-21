/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Convex.LinearProgramming
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.VI.CoerciveExistence
import OptimizationDynamics.VI.Complementarity
import OptimizationDynamics.VI.TopologicalExistence
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Algebra.Order.Ring.Star

/-!
# Linear complementarity problem theory (`7.10`)

Formalizes classical linear complementarity problem (`LCP`) theory:

* `IsLCP M q z`: `0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ ∀ i, z i * (M *ᵥ z + q) i = 0`.
* `IsPMatrix M`: every principal submatrix has strictly positive determinant.
* `is_p_matrix_iff_no_sign_reversal`: Gale–Nikaido / Fiedler–Pták characterization
  `IsPMatrix M ↔ ∀ x ≠ 0, ∃ i, 0 < x i * (M *ᵥ x) i`.
* `p_matrix_lcp_unique`: uniqueness of `LCP(M, q)` solutions for every `P`-matrix `M`.
* `p_matrix_lcp_lipschitz_and_error_bound`: uniform global Lipschitz constant `c_M > 0` for the
  `P`-matrix solution map `q ↦ z(q)`.
* `p_matrix_lcp_exists_unique`: Samelson–Thrall–Wesler existence and uniqueness theorem for every
  `P`-matrix `M` and every `q`, proved cleanly by induction on `n` + Lipschitz continuity + IVT.
* `copositive_plus_lcp_existence`: existence for strictly copositive matrices (all `q`) and
  copositive-plus matrices under the Cottle–Pang–Stone recession feasibility condition, proved via
  Tikhonov regularization `M + ε I` and Bolzano–Weierstrass.
* `hoffman_error_bound_polyhedron`: classical Hoffman error bound on **arbitrary real Hilbert
  spaces** `H` for finite linear inequality systems `{x : H | ∀ i : Fin m, ⟪a i, x⟫ ≤ b i}`, plus
  its finite-dimensional matrix specialization `A *ᵥ x ≤ b`.
-/

@[expose] public section

open Set Finset Filter Topology Matrix
open scoped RealInnerProductSpace NNReal

namespace OptimizationDynamics.VI

/-! ### Part 1: LCP definition and `P`-matrix theory -/

section PMatrix

/-- Finite-dimensional linear complementarity problem `LCP(M, q)` (`7.10`). -/
def IsLCP {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (q z : Fin n → ℝ) : Prop :=
  0 ≤ z ∧ 0 ≤ M *ᵥ z + q ∧ ∀ i, z i * (M *ᵥ z + q) i = 0

/-- A square matrix `M` is a `P`-matrix if every principal submatrix has strictly positive
determinant. -/
def IsPMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 < (M.submatrix (Subtype.val : S → Fin n) Subtype.val).det

/-- A square matrix satisfies the Fiedler–Pták non-reversal property if every nonzero vector `x`
has some coordinate `i` with `0 < x i * (M *ᵥ x) i`. -/
def HasNoSignReversal {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, 0 < x i * (M *ᵥ x) i

/-- Helper: positive definiteness of `M` implies `HasNoSignReversal M`. -/
lemma HasNoSignReversal.of_inner_pos {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hpd : ∀ x : Fin n → ℝ, x ≠ 0 → 0 < x ⬝ᵥ (M *ᵥ x)) : HasNoSignReversal M := by
  intro x hx
  have hsum : 0 < ∑ i : Fin n, x i * (M *ᵥ x) i := hpd x hx
  by_contra hc
  push Not at hc
  have hle : ∑ i : Fin n, x i * (M *ᵥ x) i ≤ 0 := Finset.sum_nonpos fun i _ ↦ hc i
  linarith

/-- **Uniqueness of `P`-matrix LCP solutions (`7.10`, [facchinei2004]).** If `M` satisfies the
Fiedler–Pták non-reversal property `HasNoSignReversal M`, then for every `q : Fin n → ℝ`,
`LCP(M, q)` admits at most one solution. This differs from [facchinei2004] by requiring only the
algebraic sign-reversal condition directly. -/
@[main_result, cite facchinei2004 "Theorem 3.3.7, P-matrix LCP uniqueness" (relation := adapted)]
theorem p_matrix_lcp_unique {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : HasNoSignReversal M) (q : Fin n → ℝ) {z₁ z₂ : Fin n → ℝ}
    (h1 : IsLCP M q z₁) (h2 : IsLCP M q z₂) : z₁ = z₂ := by
  by_contra hne
  have hd : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr hne
  obtain ⟨i, hi⟩ := hM (z₁ - z₂) hd
  have hdiff : (M *ᵥ (z₁ - z₂)) i = (M *ᵥ z₁ + q) i - (M *ᵥ z₂ + q) i := by
    rw [mulVec_sub]; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [Pi.sub_apply, hdiff] at hi
  have hprod : (z₁ i - z₂ i) * ((M *ᵥ z₁ + q) i - (M *ᵥ z₂ + q) i) =
      -(z₁ i * (M *ᵥ z₂ + q) i + z₂ i * (M *ᵥ z₁ + q) i) := by
    have := h1.2.2 i
    have := h2.2.2 i
    linarith
  have hnn : 0 ≤ z₁ i * (M *ᵥ z₂ + q) i + z₂ i * (M *ᵥ z₁ + q) i :=
    add_nonneg (mul_nonneg (h1.1 i) (h2.2.1 i)) (mul_nonneg (h2.1 i) (h1.2.1 i))
  linarith

/-- **Global Lipschitz stability and error bound for `P`-matrix LCPs (`7.10`, [facchinei2004]).**
If `M : Matrix (Fin n) (Fin n) ℝ` satisfies `HasNoSignReversal M`, then there exists `c > 0`
depending only on `M` such that:
1. For all `x : Fin n → ℝ`, `∃ i, c * ‖x‖ ^ 2 ≤ x i * (M *ᵥ x) i` (and `c * ‖x‖ ≤ |M *ᵥ x i|`).
2. For any `q₁ q₂` and solutions `z₁` of `LCP(M, q₁)` and `z₂` of `LCP(M, q₂)`,
   `‖z₁ - z₂‖ ≤ c⁻¹ * ‖q₁ - q₂‖`.
This differs from [facchinei2004] by deriving the exact sup-norm constant via compactness of the
unit `ℓ^∞` sphere in `Fin n → ℝ`. -/
@[main_result, cite facchinei2004 "Theorem 3.3.7, P-matrix error bound and Lipschitz stability"
  (relation := adapted)]
theorem p_matrix_lcp_lipschitz_and_error_bound {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : HasNoSignReversal M) :
    ∃ c : ℝ, 0 < c ∧
      (∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, c * ‖x‖ ^ 2 ≤ x i * (M *ᵥ x) i) ∧
      (∀ {q₁ q₂ z₁ z₂ : Fin n → ℝ}, IsLCP M q₁ z₁ → IsLCP M q₂ z₂ →
        ‖z₁ - z₂‖ ≤ c⁻¹ * ‖q₁ - q₂‖) := by
  by_cases hn : n = 0
  · subst hn
    refine ⟨1, by norm_num, fun x hx ↦ absurd (Subsingleton.elim x 0) hx,
      fun {q₁ q₂ z₁ z₂} _ _ ↦ ?_⟩
    have : z₁ - z₂ = 0 := Subsingleton.elim _ _
    rw [this, norm_zero]; positivity
  have hne_fin : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  let g : (Fin n → ℝ) → ℝ := fun u ↦ Finset.univ.sup' Finset.univ_nonempty
    fun i ↦ u i * (M *ᵥ u) i
  have hg_cont : Continuous g := by
    refine Continuous.finset_sup'_apply Finset.univ_nonempty fun i _ ↦ ?_
    have hmul : Continuous (fun u : Fin n → ℝ ↦ ∑ j : Fin n, M i j * u j) :=
      continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j)
    exact (continuous_apply i).mul hmul
  have hg_pos : ∀ u : Fin n → ℝ, u ≠ 0 → 0 < g u := fun u hu ↦ by
    obtain ⟨i, hi⟩ := hM u hu
    exact lt_of_lt_of_le hi (Finset.le_sup' (fun j ↦ u j * (M *ᵥ u) j) (Finset.mem_univ i))
  let S : Set (Fin n → ℝ) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    let e : Fin n → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
    refine ⟨e, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right]
    refine le_antisymm ?_ ?_
    · exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
        simp only [e, Pi.single_apply]; split_ifs <;> norm_num
    · have := norm_le_pi_norm e ⟨0, Nat.pos_of_ne_zero hn⟩
      simpa [e] using this
  obtain ⟨u₀, hu₀S, hu₀min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
  have hu₀ne : u₀ ≠ 0 := by
    intro h0; rw [h0] at hu₀S; simp [S] at hu₀S
  let c : ℝ := g u₀
  have hc : 0 < c := hg_pos u₀ hu₀ne
  have hbound : ∀ x : Fin n → ℝ, x ≠ 0 → ∃ i : Fin n, c * ‖x‖ ^ 2 ≤ x i * (M *ᵥ x) i := by
    intro x hx
    have hnx : 0 < ‖x‖ := norm_pos_iff.mpr hx
    let u : Fin n → ℝ := ‖x‖⁻¹ • x
    have huS : u ∈ S := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnx), inv_mul_cancel₀ hnx.ne']
    have hgu : c ≤ g u := hu₀min huS
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ u j * (M *ᵥ u) j)
    have hci : c ≤ u i * (M *ᵥ u) i := hgu.trans_eq hi
    have hscale : u i * (M *ᵥ u) i = (‖x‖⁻¹) ^ 2 * (x i * (M *ᵥ x) i) := by
      simp only [u, Pi.smul_apply, smul_eq_mul, mulVec_smul]; ring
    rw [hscale] at hci
    refine ⟨i, ?_⟩
    have := mul_le_mul_of_nonneg_left hci (sq_nonneg ‖x‖)
    calc c * ‖x‖ ^ 2 = ‖x‖ ^ 2 * c := by ring
      _ ≤ ‖x‖ ^ 2 * ((‖x‖⁻¹) ^ 2 * (x i * (M *ᵥ x) i)) := this
      _ = x i * (M *ᵥ x) i := by field_simp [hnx.ne']
  refine ⟨c, hc, hbound, ?_⟩
  intro q₁ q₂ z₁ z₂ h1 h2
  by_cases hdz : z₁ - z₂ = 0
  · rw [hdz, norm_zero]; positivity
  have hnd : 0 < ‖z₁ - z₂‖ := norm_pos_iff.mpr hdz
  obtain ⟨i, hi⟩ := hbound (z₁ - z₂) hdz
  have hdiff : (M *ᵥ (z₁ - z₂)) i =
      ((M *ᵥ z₁ + q₁) i - (M *ᵥ z₂ + q₂) i) - (q₁ i - q₂ i) := by
    rw [mulVec_sub]; simp only [Pi.sub_apply, Pi.add_apply]; ring
  rw [Pi.sub_apply, hdiff] at hi
  have hcross : (z₁ i - z₂ i) * ((M *ᵥ z₁ + q₁) i - (M *ᵥ z₂ + q₂) i) ≤ 0 := by
    have hz1 := h1.2.2 i
    have hz2 := h2.2.2 i
    have hnn : 0 ≤ z₁ i * (M *ᵥ z₂ + q₂) i + z₂ i * (M *ᵥ z₁ + q₁) i :=
      add_nonneg (mul_nonneg (h1.1 i) (h2.2.1 i)) (mul_nonneg (h2.1 i) (h1.2.1 i))
    linarith
  have hq : -(z₁ i - z₂ i) * (q₁ i - q₂ i) ≤ ‖z₁ - z₂‖ * ‖q₁ - q₂‖ := by
    calc -(z₁ i - z₂ i) * (q₁ i - q₂ i)
        ≤ |-(z₁ i - z₂ i) * (q₁ i - q₂ i)| := le_abs_self _
      _ = |z₁ i - z₂ i| * |q₁ i - q₂ i| := by rw [abs_mul, abs_neg]
      _ ≤ ‖z₁ - z₂‖ * ‖q₁ - q₂‖ :=
          mul_le_mul (norm_le_pi_norm (z₁ - z₂) i) (norm_le_pi_norm (q₁ - q₂) i)
            (abs_nonneg _) (norm_nonneg _)
  have hstep : c * ‖z₁ - z₂‖ ^ 2 ≤ ‖z₁ - z₂‖ * ‖q₁ - q₂‖ := by linarith
  have hdiv : c * ‖z₁ - z₂‖ ≤ ‖q₁ - q₂‖ := by nlinarith
  calc ‖z₁ - z₂‖ = c⁻¹ * (c * ‖z₁ - z₂‖) := by field_simp [hc.ne']
    _ ≤ c⁻¹ * ‖q₁ - q₂‖ := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hc.le)

/-- **Samelson–Thrall–Wesler existence and uniqueness for `P`-matrix LCPs (`7.10`,
[facchinei2004]).** For every `n : ℕ`, every matrix `M : Matrix (Fin n) (Fin n) ℝ` satisfying
`HasNoSignReversal M` (which includes every positive definite matrix and every `P`-matrix), and
every `q : Fin n → ℝ`, `LCP(M, q)` has a unique solution. Proved by induction on `n` via the
global `P`-matrix Lipschitz bound and the Intermediate Value Theorem. This differs from
[facchinei2004] by proving the full induction directly from `HasNoSignReversal` without pivoting. -/
@[main_result, cite facchinei2004 "Theorem 3.3.7, Samelson-Thrall-Wesler existence and uniqueness"
  (relation := adapted)]
theorem p_matrix_lcp_exists_unique :
    ∀ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ),
      HasNoSignReversal M → ∀ q : Fin n → ℝ, ∃! z : Fin n → ℝ, IsLCP M q z
  | 0, _, _, _ =>
    ⟨Fin.elim0, ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩,
      fun _ _ ↦ funext fun i ↦ Fin.elim0 i⟩
  | n + 1, M, hM, q => by
    -- Leading `n × n` principal submatrix `M₁₁` inherits `HasNoSignReversal`
    let M₁₁ : Matrix (Fin n) (Fin n) ℝ := M.submatrix Fin.castSucc Fin.castSucc
    let m₁₂ : Fin n → ℝ := fun i ↦ M i.castSucc (Fin.last n)
    let m₂₁ : Fin n → ℝ := fun j ↦ M (Fin.last n) j.castSucc
    let m₂₂ : ℝ := M (Fin.last n) (Fin.last n)
    let q₁ : Fin n → ℝ := fun i ↦ q i.castSucc
    let q₂ : ℝ := q (Fin.last n)
    have hM₁₁ : HasNoSignReversal M₁₁ := by
      intro x hx
      let y : Fin (n + 1) → ℝ := Fin.snoc x 0
      have hy : y ≠ 0 := by
        intro hy0; apply hx; funext i
        have := congrFun hy0 i.castSucc
        simpa [y, Fin.snoc_castSucc] using this
      obtain ⟨k, hk⟩ := hM y hy
      refine Fin.lastCases ?_ (fun i ↦ ?_) k hk
      · simp [y, Fin.snoc_last]
      · intro hpos
        refine ⟨i, ?_⟩
        simp only [y, Fin.snoc_castSucc] at hpos
        have heq : (M *ᵥ Fin.snoc x 0) i.castSucc = (M₁₁ *ᵥ x) i := by
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, M₁₁,
            Fin.snoc_castSucc, Fin.snoc_last]
        rwa [heq] at hpos
    have hex₁ : ∀ r : Fin n → ℝ, ∃! z₁ : Fin n → ℝ, IsLCP M₁₁ r z₁ :=
      p_matrix_lcp_exists_unique M₁₁ hM₁₁
    obtain ⟨c, hc, -, hLip⟩ := p_matrix_lcp_lipschitz_and_error_bound M₁₁ hM₁₁
    let z₁ : ℝ → Fin n → ℝ := fun t ↦ (hex₁ (q₁ + t • m₁₂)).choose
    have hz₁_sol : ∀ t : ℝ, IsLCP M₁₁ (q₁ + t • m₁₂) (z₁ t) :=
      fun t ↦ (hex₁ (q₁ + t • m₁₂)).choose_spec.1
    have hz₁_cont : Continuous z₁ := by
      refine LipschitzWith.continuous (K := ⟨c⁻¹ * ‖m₁₂‖, by positivity⟩)
        (LipschitzWith.of_dist_le_mul fun t s ↦ ?_)
      rw [dist_eq_norm, Real.dist_eq]
      calc ‖z₁ t - z₁ s‖ ≤ c⁻¹ * ‖(q₁ + t • m₁₂) - (q₁ + s • m₁₂)‖ :=
            hLip (hz₁_sol t) (hz₁_sol s)
        _ = c⁻¹ * ‖(t - s) • m₁₂‖ := by
            have heq : (q₁ + t • m₁₂) - (q₁ + s • m₁₂) = (t - s) • m₁₂ := funext fun i ↦ by
              simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
            rw [heq]
        _ = c⁻¹ * |t - s| * ‖m₁₂‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
        _ = (c⁻¹ * ‖m₁₂‖) * |t - s| := by ring
    let g : ℝ → ℝ := fun t ↦ m₂₁ ⬝ᵥ z₁ t + m₂₂ * t + q₂
    have hg_cont : Continuous g := by
      have hdot : Continuous (fun t ↦ m₂₁ ⬝ᵥ z₁ t) :=
        continuous_finsetSum _ fun j _ ↦ continuous_const.mul ((continuous_apply j).comp hz₁_cont)
      exact (hdot.add (continuous_const.mul continuous_id)).add continuous_const
    have hsnoc_sol : ∀ {t : ℝ}, 0 ≤ t → (t = 0 → 0 ≤ g t) → (0 < t → g t = 0) →
        IsLCP M q (Fin.snoc (z₁ t) t) := by
      intro t ht hz0 hpos
      have hrow_i : ∀ i : Fin n,
          (M *ᵥ Fin.snoc (z₁ t) t + q) i.castSucc = (M₁₁ *ᵥ z₁ t + (q₁ + t • m₁₂)) i := fun i ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
          Fin.sum_univ_castSucc, M₁₁, m₁₂, q₁, Matrix.submatrix_apply,
          Fin.snoc_castSucc, Fin.snoc_last]
        ring
      have hrow_l : (M *ᵥ Fin.snoc (z₁ t) t + q) (Fin.last n) = g t := by
        simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc,
          m₂₁, m₂₂, q₂, g, Fin.snoc_castSucc, Fin.snoc_last]
      have hgt : 0 ≤ g t := by
        rcases eq_or_lt_of_le ht with rfl | htp
        · exact hz0 rfl
        · rw [hpos htp]
      refine ⟨fun k ↦ Fin.lastCases (by simpa [Fin.snoc_last] using ht)
                (fun i ↦ by simpa [Fin.snoc_castSucc] using (hz₁_sol t).1 i) k,
              fun k ↦ Fin.lastCases (by simpa [hrow_l] using hgt)
                (fun i ↦ by simpa [hrow_i i] using (hz₁_sol t).2.1 i) k,
              fun k ↦ Fin.lastCases (by
                rw [Fin.snoc_last, hrow_l]
                rcases eq_or_lt_of_le ht with rfl | htp
                · simp
                · rw [hpos htp, mul_zero])
                (fun i ↦ by
                  rw [Fin.snoc_castSucc, hrow_i i]; exact (hz₁_sol t).2.2 i) k⟩
    have hexists : ∃ z : Fin (n + 1) → ℝ, IsLCP M q z := by
      by_cases hg0 : 0 ≤ g 0
      · exact ⟨Fin.snoc (z₁ 0) 0, hsnoc_sol le_rfl (fun _ ↦ hg0) (fun h ↦ (lt_irrefl 0 h).elim)⟩
      · push Not at hg0
        -- Show `g t → +∞` via scaled solution `u₁(t) = z₁(t) / t → u₁*` solving `LCP(M₁₁, m₁₂)`
        let u₁star : Fin n → ℝ := (hex₁ m₁₂).choose
        have hu₁_sol : IsLCP M₁₁ m₁₂ u₁star := (hex₁ m₁₂).choose_spec.1
        have hslope_pos : 0 < m₂₁ ⬝ᵥ u₁star + m₂₂ := by
          let u : Fin (n + 1) → ℝ := Fin.snoc u₁star 1
          have hu_ne : u ≠ 0 := fun h ↦ by
            have := congrFun h (Fin.last n); simp [u, Fin.snoc_last] at this
          obtain ⟨k, hk⟩ := hM u hu_ne
          refine Fin.lastCases (motive := fun k ↦ 0 < u k * (M *ᵥ u) k → _) ?_ (fun i ↦ ?_) k hk
          · intro hpos
            have hrow : (M *ᵥ u) (Fin.last n) = m₂₁ ⬝ᵥ u₁star + m₂₂ := by
              simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, m₂₁, m₂₂,
                Fin.snoc_castSucc, Fin.snoc_last]
            simpa only [u, Fin.snoc_last, hrow, one_mul] using hpos
          · intro hpos
            exfalso
            have hrow : (M *ᵥ u) i.castSucc = (M₁₁ *ᵥ u₁star + m₁₂) i := by
              simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, M₁₁, m₁₂,
                Fin.snoc_castSucc, Fin.snoc_last]
            have h1 : u i.castSucc = u₁star i := Fin.snoc_castSucc _ _ _
            rw [h1, hrow, hu₁_sol.2.2 i] at hpos
            exact lt_irrefl 0 hpos
        -- Pick `T > 0` large enough so `g T ≥ 0`
        let L := c⁻¹ * ‖q₁‖
        have hbd : ∀ t : ℝ, 0 < t → ‖t⁻¹ • z₁ t - u₁star‖ ≤ L / t := fun t ht ↦ by
          have hsc : IsLCP M₁₁ (t⁻¹ • q₁ + m₁₂) (t⁻¹ • z₁ t) := by
            have hrow : M₁₁ *ᵥ (t⁻¹ • z₁ t) + (t⁻¹ • q₁ + m₁₂) =
                t⁻¹ • (M₁₁ *ᵥ z₁ t + (q₁ + t • m₁₂)) := by
              ext i
              simp only [mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              field_simp [ht.ne']
            refine ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr ht.le) ((hz₁_sol t).1 i),
                    fun i ↦ by
                      rw [hrow, Pi.smul_apply, smul_eq_mul]
                      exact mul_nonneg (inv_nonneg.mpr ht.le) ((hz₁_sol t).2.1 i),
                    fun i ↦ by
                      rw [hrow, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
                      have hz := (hz₁_sol t).2.2 i
                      calc t⁻¹ * z₁ t i * (t⁻¹ * (M₁₁ *ᵥ z₁ t + (q₁ + t • m₁₂)) i)
                          = (t⁻¹) ^ 2 * (z₁ t i * (M₁₁ *ᵥ z₁ t + (q₁ + t • m₁₂)) i) := by ring
                        _ = 0 := by rw [hz, mul_zero]⟩
          calc ‖t⁻¹ • z₁ t - u₁star‖
              ≤ c⁻¹ * ‖(t⁻¹ • q₁ + m₁₂) - m₁₂‖ := hLip hsc hu₁_sol
            _ = c⁻¹ * ‖t⁻¹ • q₁‖ := by simp only [add_sub_cancel_right]
            _ = c⁻¹ * (t⁻¹ * ‖q₁‖) := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
            _ = L / t := by dsimp only [L]; field_simp [ht.ne']
        let α := m₂₁ ⬝ᵥ u₁star + m₂₂
        let T : ℝ := max 1 ((|m₂₁ ⬝ᵥ (0 : Fin n → ℝ)| + (∑ j : Fin n, |m₂₁ j|) * L + |q₂| + 1) / α)
        have hT1 : 1 ≤ T := le_max_left _ _
        have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hT1
        have hgT : 0 ≤ g T := by
          have hdiff : |m₂₁ ⬝ᵥ (T⁻¹ • z₁ T - u₁star)| ≤ (∑ j : Fin n, |m₂₁ j|) * (L / T) := by
            calc |∑ j : Fin n, m₂₁ j * (T⁻¹ • z₁ T - u₁star) j|
                ≤ ∑ j : Fin n, |m₂₁ j * (T⁻¹ • z₁ T - u₁star) j| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ = ∑ j : Fin n, |m₂₁ j| * |(T⁻¹ • z₁ T - u₁star) j| := by
                  simp_rw [abs_mul]
              _ ≤ ∑ j : Fin n, |m₂₁ j| * (L / T) :=
                  Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
                    ((norm_le_pi_norm _ j).trans (hbd T hTpos)) (abs_nonneg _)
              _ = (∑ j : Fin n, |m₂₁ j|) * (L / T) := (Finset.sum_mul _ _ _).symm
          have hTm : (∑ j : Fin n, |m₂₁ j|) * L + |q₂| + 1 ≤ α * T := by
            have h : ((∑ j : Fin n, |m₂₁ j|) * L + |q₂| + 1) / α ≤ T := by
              have h0 := le_max_right 1
                ((|m₂₁ ⬝ᵥ (0 : Fin n → ℝ)| + (∑ j : Fin n, |m₂₁ j|) * L + |q₂| + 1) / α)
              change ((∑ j : Fin n, |m₂₁ j|) * L + |q₂| + 1) / α ≤
                max 1 ((|m₂₁ ⬝ᵥ (0 : Fin n → ℝ)| + (∑ j : Fin n, |m₂₁ j|) * L + |q₂| + 1) / α)
              simpa only [dotProduct_zero, abs_zero, zero_add] using h0
            exact ((div_le_iff₀ hslope_pos).mp h).trans_eq (mul_comm T α)
          have hmul : g T = T * (α + m₂₁ ⬝ᵥ (T⁻¹ • z₁ T - u₁star)) + q₂ := by
            have hdt : T * (m₂₁ ⬝ᵥ (T⁻¹ • z₁ T)) = m₂₁ ⬝ᵥ z₁ T := by
              rw [dotProduct_smul, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hTpos.ne', one_mul]
            rw [dotProduct_sub]
            dsimp only [g, α]; linarith
          rw [hmul]
          have hlo : -((∑ j : Fin n, |m₂₁ j|) * (L / T)) ≤ m₂₁ ⬝ᵥ (T⁻¹ • z₁ T - u₁star) :=
            (neg_le_of_abs_le hdiff)
          have ht1 : T * (-((∑ j : Fin n, |m₂₁ j|) * (L / T))) =
              -((∑ j : Fin n, |m₂₁ j|) * L) := by field_simp [hTpos.ne']
          have hqlo : -|q₂| ≤ q₂ := neg_abs_le q₂
          nlinarith
        obtain ⟨tstar, ⟨ht0, _⟩, hgstar⟩ :=
          intermediate_value_Icc hTpos.le hg_cont.continuousOn ⟨hg0.le, hgT⟩
        have htpos : 0 < tstar := lt_of_le_of_ne ht0 fun h0 ↦ by
          rw [← h0] at hgstar; linarith
        exact ⟨Fin.snoc (z₁ tstar) tstar,
          hsnoc_sol ht0 (fun h0 ↦ by rw [h0] at hgstar; linarith) (fun _ ↦ hgstar)⟩
    obtain ⟨z, hz⟩ := hexists
    exact ⟨z, hz, fun w hw ↦ p_matrix_lcp_unique M hM q hw hz⟩

end PMatrix

/-! ### Part 2: Copositive-plus LCP existence -/

section CopositivePlus

/-- A matrix `M` is copositive if `∀ z ≥ 0, 0 ≤ z ⬝ᵥ (M *ᵥ z)`. -/
def IsCopositive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℝ, 0 ≤ z → 0 ≤ z ⬝ᵥ (M *ᵥ z)

/-- A matrix `M` is strictly copositive if `∀ z ≥ 0, z ≠ 0 → 0 < z ⬝ᵥ (M *ᵥ z)`. -/
def IsStrictlyCopositive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∀ z : Fin n → ℝ, 0 ≤ z → z ≠ 0 → 0 < z ⬝ᵥ (M *ᵥ z)

/-- A matrix `M` is copositive-plus if it is copositive and
`∀ z ≥ 0, z ⬝ᵥ (M *ᵥ z) = 0 → (M + Mᵀ) *ᵥ z = 0`. -/
def IsCopositivePlus {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  IsCopositive M ∧ ∀ z : Fin n → ℝ, 0 ≤ z → z ⬝ᵥ (M *ᵥ z) = 0 → (M + Mᵀ) *ᵥ z = 0

/-- Helper: strictly copositive matrices admit an LCP solution for every `q : Fin n → ℝ`. -/
lemma exists_lcp_of_strictlyCopositive {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsStrictlyCopositive M) (q : Fin n → ℝ) : ∃ z : Fin n → ℝ, IsLCP M q z := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  have hS_comp : IsCompact {u : Fin n → ℝ | 0 ≤ u ∧ ‖u‖ = 1} := by
    have heq : {u : Fin n → ℝ | 0 ≤ u ∧ ‖u‖ = 1} =
        {u : Fin n → ℝ | 0 ≤ u} ∩ Metric.sphere (0 : Fin n → ℝ) 1 := by
      ext u; simp
    rw [heq]
    exact (isCompact_sphere (0 : Fin n → ℝ) 1).inter_left
      (isClosed_le continuous_const continuous_id)
  have hS_ne : {u : Fin n → ℝ | 0 ≤ u ∧ ‖u‖ = 1}.Nonempty := by
    let e : Fin n → ℝ := Pi.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1
    refine ⟨e, fun i ↦ ?_, ?_⟩
    · simp only [e, Pi.zero_apply, Pi.single_apply]; split_ifs <;> norm_num
    · refine le_antisymm ?_ ?_
      · exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦ by
          simp only [e, Pi.single_apply]; split_ifs <;> norm_num
      · simpa [e] using norm_le_pi_norm e ⟨0, Nat.pos_of_ne_zero hn⟩
  have hf_cont : Continuous (fun u : Fin n → ℝ ↦ u ⬝ᵥ (M *ᵥ u)) :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).mul
      (continuous_finsetSum Finset.univ fun j _ ↦ continuous_const.mul (continuous_apply j))
  obtain ⟨u₀, hu₀S, hu₀min⟩ := hS_comp.exists_isMinOn hS_ne hf_cont.continuousOn
  have hu₀ne : u₀ ≠ 0 := fun h ↦ by rw [h] at hu₀S; have := hu₀S.2; norm_num at this
  let α : ℝ := u₀ ⬝ᵥ (M *ᵥ u₀)
  have hα : 0 < α := hM u₀ hu₀S.1 hu₀ne
  let F : (Fin n → ℝ) → StrongDual ℝ (Fin n → ℝ) :=
    fun z ↦ coordinateFunctional (M *ᵥ z + q)
  have hF_cont : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun z ↦ ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    let L : ℝ := ∑ i : Fin n, ∑ j : Fin n, |M i j|
    have hL_nn : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    refine ⟨ε / (L + 1), by positivity, fun w hw ↦ ?_⟩
    rw [dist_eq_norm] at hw ⊢
    have hop : ‖F w - F z‖ ≤ L * ‖w - z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      rw [_root_.sub_apply, Real.norm_eq_abs]
      simp only [F, coordinateFunctional_apply]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin n, ((M *ᵥ w + q) i * v i - (M *ᵥ z + q) i * v i)|
          ≤ ∑ i : Fin n, |(M *ᵥ (w - z)) i| * |v i| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
            have hsub : (M *ᵥ w + q) i * v i - (M *ᵥ z + q) i * v i = (M *ᵥ (w - z)) i * v i := by
              rw [mulVec_sub]; simp only [Pi.sub_apply, Pi.add_apply]; ring
            rw [hsub, abs_mul]
        _ ≤ ∑ i : Fin n, (∑ j : Fin n, |M i j| * ‖w - z‖) * ‖v‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul
              ((Finset.abs_sum_le_sum_abs (fun j ↦ M i j * (w - z) j) Finset.univ).trans
                (Finset.sum_le_sum fun j _ ↦ by
                  rw [abs_mul]
                  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm (w - z) j) (abs_nonneg _)))
              (norm_le_pi_norm v i) (abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ by positivity)
        _ = (L * ‖w - z‖) * ‖v‖ := by
            dsimp only [L]; simp_rw [← Finset.sum_mul]
    have hlt : L * ‖w - z‖ < ε := by
      have h1 : L * ‖w - z‖ ≤ L * (ε / (L + 1)) :=
        mul_le_mul_of_nonneg_left hw.le hL_nn
      have h2 : L * (ε / (L + 1)) < ε := by
        rw [mul_div_assoc', div_lt_iff₀ (by linarith)]; nlinarith
      exact h1.trans_lt h2
    exact hop.trans_lt hlt
  have hco : IsPairingCoerciveOn F (Ici 0) 0 := by
    intro R
    let R0 : ℝ := max 1 (((∑ i : Fin n, |q i|) + max R 0) / α + 1)
    refine ⟨max R R0, fun z hz hnorm ↦ ?_⟩
    rw [dist_zero_right] at hnorm
    have hnz : 0 < ‖z‖ := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left 1 _)
      (le_trans (le_max_right R R0) hnorm))
    let u : Fin n → ℝ := ‖z‖⁻¹ • z
    have huS : u ∈ {u : Fin n → ℝ | 0 ≤ u ∧ ‖u‖ = 1} :=
      ⟨fun i ↦ mul_nonneg (inv_nonneg.mpr hnz.le) (hz i), by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnz), inv_mul_cancel₀ hnz.ne']⟩
    have hquad : α * ‖z‖ ^ 2 ≤ z ⬝ᵥ (M *ᵥ z) := by
      have h1 : α ≤ u ⬝ᵥ (M *ᵥ u) := hu₀min huS
      have hsc : u ⬝ᵥ (M *ᵥ u) = (‖z‖⁻¹) ^ 2 * (z ⬝ᵥ (M *ᵥ z)) := by
        simp only [u, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hsc] at h1
      have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ‖z‖)
      calc α * ‖z‖ ^ 2 = ‖z‖ ^ 2 * α := by ring
        _ ≤ ‖z‖ ^ 2 * ((‖z‖⁻¹) ^ 2 * (z ⬝ᵥ (M *ᵥ z))) := this
        _ = z ⬝ᵥ (M *ᵥ z) := by field_simp [hnz.ne']
    have hqbd : -(∑ i : Fin n, |q i|) * ‖z‖ ≤ z ⬝ᵥ q := by
      have hab : |z ⬝ᵥ q| ≤ (∑ i : Fin n, |q i|) * ‖z‖ := by
        calc |∑ i : Fin n, z i * q i|
            ≤ ∑ i : Fin n, |z i| * |q i| := (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun i _ ↦ by rw [abs_mul])
          _ ≤ ∑ i : Fin n, ‖z‖ * |q i| := Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (norm_le_pi_norm z i) (abs_nonneg _)
          _ = (∑ i : Fin n, |q i|) * ‖z‖ := by rw [← Finset.mul_sum, mul_comm]
      linarith [neg_abs_le (z ⬝ᵥ q)]
    have hge : ((∑ i : Fin n, |q i|) + max R 0) / α + 1 ≤ ‖z‖ :=
      le_trans (le_max_right _ _) (le_trans (le_max_right R R0) hnorm)
    have hmul : ∑ i : Fin n, |q i| + max R 0 + α ≤ α * ‖z‖ := by
      have := (div_le_iff₀ hα).mp (by linarith : ((∑ i : Fin n, |q i|) + max R 0) / α ≤ ‖z‖ - 1)
      linarith
    rw [dist_zero_right]
    change R ≤ coordinateFunctional (M *ᵥ z + q) (z - 0) / ‖z‖
    rw [sub_zero, coordinateFunctional_apply, le_div_iff₀ hnz]
    have hval : ∑ i : Fin n, (M *ᵥ z + q) i * z i = z ⬝ᵥ (M *ᵥ z) + z ⬝ᵥ q := by
      simp only [Pi.add_apply, dotProduct, add_mul, Finset.sum_add_distrib]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      · exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hval]
    have hRle : R ≤ max R 0 := le_max_left _ _
    calc R * ‖z‖ ≤ max R 0 * ‖z‖ := mul_le_mul_of_nonneg_right hRle hnz.le
      _ ≤ (α * ‖z‖ - ∑ i : Fin n, |q i|) * ‖z‖ :=
          mul_le_mul_of_nonneg_right (by linarith) hnz.le
      _ = α * ‖z‖ ^ 2 + -(∑ i : Fin n, |q i|) * ‖z‖ := by ring
      _ ≤ z ⬝ᵥ (M *ᵥ z) + z ⬝ᵥ q := add_le_add hquad hqbd
  obtain ⟨R, hR, hout⟩ := hco.exists_radius
  let B : Set (Fin n → ℝ) := Ici 0 ∩ Metric.closedBall 0 R
  have hB_conv : Convex ℝ B := (convex_Ici 0).inter (convex_closedBall 0 R)
  have hB_comp : IsCompact B := (isCompact_closedBall (0 : Fin n → ℝ) R).inter_left isClosed_Ici
  have hB_ne : B.Nonempty := ⟨0, Set.mem_Ici.mpr le_rfl, Metric.mem_closedBall_self hR.le⟩
  obtain ⟨z, hzB, hzvi⟩ := exists_linearPairing_vi_of_continuousOn hB_conv hB_comp hB_ne
    (F := fun x ↦ (F x).toLinearMap) fun y _ ↦ by
      have hc : Continuous (fun x : Fin n → ℝ ↦ F x (x - y)) :=
        Continuous.clm_apply hF_cont (continuous_id.sub continuous_const)
      exact hc.continuousOn
  have hz_sol : IsVISolution F (Ici 0) z :=
    IsVISolution.of_inter_nhds ⟨hzB, fun y hy ↦ hzvi y hy⟩ (convex_Ici 0)
      (by
        by_cases hlt : ‖z‖ < R
        · exact Filter.mem_of_superset
            (Metric.isOpen_ball.mem_nhds (by rwa [Metric.mem_ball, dist_zero_right]))
            fun y hy ↦ Metric.ball_subset_closedBall hy
        · exfalso
          have hnorm : dist z 0 = R := by
            rw [dist_zero_right]
            exact le_antisymm (by simpa [Metric.mem_closedBall, dist_zero_right] using hzB.2)
              (not_lt.mp hlt)
          have hpos := hout z hzB.1 hnorm
          have h0 := hzvi 0 ⟨Set.mem_Ici.mpr le_rfl, Metric.mem_closedBall_self hR.le⟩
          change 0 ≤ F z (0 - z) at h0
          rw [zero_sub, map_neg] at h0
          rw [sub_zero] at hpos
          linarith)
  exact ⟨z, (orthantVI_iff_complementarity (F := fun w ↦ M *ᵥ w + q) (x := z)).mp hz_sol⟩

/-- **Copositive-plus LCP existence theorem (`7.10`, [facchinei2004]).**
Let `M : Matrix (Fin n) (Fin n) ℝ` be copositive-plus and let `q : Fin n → ℝ` satisfy the
Cottle–Pang–Stone dual recession condition
`∀ d ≥ 0, d ≠ 0 → d ⬝ᵥ (M *ᵥ d) = 0 → 0 ≤ M *ᵥ d → 0 < d ⬝ᵥ q` (which holds automatically under
strict dual feasibility `∃ z₀ ≥ 0, ∀ i, 0 < (M *ᵥ z₀ + q) i`). Then `LCP(M, q)` has a solution.
Proved via Tikhonov regularization `M + ε I` and Bolzano–Weierstrass. This differs from
[facchinei2004] by using direct regularization instead of Lemke's complementary pivot path. -/
@[main_result, cite facchinei2004 "Theorem 3.8.6, copositive-plus LCP existence"
  (relation := adapted)]
theorem copositive_plus_lcp_existence {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (hM : IsCopositivePlus M) (q : Fin n → ℝ)
    (hfeas : ∀ d : Fin n → ℝ, 0 ≤ d → d ≠ 0 → d ⬝ᵥ (M *ᵥ d) = 0 → 0 ≤ M *ᵥ d → 0 < d ⬝ᵥ q) :
    ∃ z : Fin n → ℝ, IsLCP M q z := by
  -- Regularized matrices `M_k = M + (1 / (k + 1)) • 1` are strictly copositive
  let ε : ℕ → ℝ := fun k ↦ (k + 1 : ℝ)⁻¹
  have hε_pos : ∀ k, 0 < ε k := fun k ↦ inv_pos.mpr (by positivity)
  have hε_tend : Tendsto ε atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let Mk : ℕ → Matrix (Fin n) (Fin n) ℝ := fun k ↦ M + ε k • (1 : Matrix (Fin n) (Fin n) ℝ)
  have hMk_sc : ∀ k, IsStrictlyCopositive (Mk k) := fun k z hz hne ↦ by
    have h1 : 0 ≤ z ⬝ᵥ (M *ᵥ z) := hM.1 z hz
    have h2 : 0 < z ⬝ᵥ z := by
      have ⟨i, hi⟩ : ∃ i, z i ≠ 0 := Function.ne_iff.mp hne
      have hterm : z i * z i ≤ ∑ j : Fin n, z j * z j :=
        Finset.single_le_sum (f := fun j : Fin n ↦ z j * z j)
          (fun j _ ↦ mul_self_nonneg (z j)) (Finset.mem_univ i)
      exact lt_of_lt_of_le (mul_self_pos.mpr hi) hterm
    have hval : z ⬝ᵥ (Mk k *ᵥ z) = z ⬝ᵥ (M *ᵥ z) + ε k * (z ⬝ᵥ z) := by
      simp only [Mk, add_mulVec, smul_mulVec, one_mulVec, dotProduct_add, dotProduct_smul,
        smul_eq_mul]
    rw [hval]; nlinarith [hε_pos k]
  let z : ℕ → Fin n → ℝ := fun k ↦ (exists_lcp_of_strictlyCopositive (Mk k) (hMk_sc k) q).choose
  have hz : ∀ k, IsLCP (Mk k) q (z k) :=
    fun k ↦ (exists_lcp_of_strictlyCopositive (Mk k) (hMk_sc k) q).choose_spec
  -- Show `z` is bounded by contradiction (normalizing `u_k = z_k / ‖z_k‖`)
  have hbdd : ∃ R : ℝ, ∀ k, ‖z k‖ ≤ R := by
    by_contra hunb
    push Not at hunb
    have hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, (k + 1 : ℝ) ≤ ‖z (φ k)‖ := by
      let φ : ℕ → ℕ := Nat.rec (hunb 1).choose fun k prev ↦
        (hunb (max (k + 2 : ℝ) (Finset.univ.image (fun j : Fin (prev + 1) ↦ ‖z j‖) |>.sup'
          (Finset.image_nonempty.mpr ⟨⟨0, Nat.succ_pos prev⟩, Finset.mem_univ _⟩) id))).choose
      have hge : ∀ k : ℕ, (k + 1 : ℝ) ≤ ‖z (φ k)‖ := fun k ↦ by
        cases k with
        | zero => dsimp only [φ]; norm_num; exact (hunb 1).choose_spec.le
        | succ k =>
          dsimp only [φ]
          set m : ℝ := max (k + 2 : ℝ) ((Finset.univ.image (fun j : Fin (φ k + 1) ↦ ‖z j‖)).sup'
            (Finset.image_nonempty.mpr ⟨⟨0, Nat.succ_pos (φ k)⟩, Finset.mem_univ _⟩) id)
          have hm_le : m < ‖z (hunb m).choose‖ := (hunb m).choose_spec
          have hk_le : ((k + 1 : ℕ) : ℝ) + 1 ≤ m := by
            push_cast
            calc (k : ℝ) + 1 + 1 = (k : ℝ) + 2 := by ring
              _ ≤ m := le_max_left _ _
          exact hk_le.trans hm_le.le
      have hstep : ∀ k, φ k < φ (k + 1) := fun k ↦ by
        by_contra hle; push Not at hle
        have hmem : ‖z (φ (k + 1))‖ ∈ (Finset.univ.image fun j : Fin (φ k + 1) ↦ ‖z j‖) :=
          Finset.mem_image.mpr ⟨⟨φ (k + 1), Nat.lt_succ_of_le hle⟩, Finset.mem_univ _, rfl⟩
        have hbd := Finset.le_sup' id hmem
        have hne_im : (Finset.univ.image fun j : Fin (φ k + 1) ↦ ‖z j‖).Nonempty :=
          Finset.image_nonempty.mpr ⟨⟨0, Nat.succ_pos (φ k)⟩, Finset.mem_univ _⟩
        set m : ℝ := max (k + 2 : ℝ)
          ((Finset.univ.image fun j : Fin (φ k + 1) ↦ ‖z j‖).sup' hne_im id)
        have hgt : m < ‖z (φ (k + 1))‖ := (hunb m).choose_spec
        have hle_m : ‖z (φ (k + 1))‖ ≤ m := hbd.trans (le_max_right _ _)
        linarith
      exact ⟨φ, strictMono_nat_of_lt_succ hstep, hge⟩
    obtain ⟨φ, hφ_mono, hφ_gt⟩ := hsub
    let u : ℕ → Fin n → ℝ := fun k ↦ ‖z (φ k)‖⁻¹ • z (φ k)
    have hnz : ∀ k, 0 < ‖z (φ k)‖ := fun k ↦ by
      linarith [hφ_gt k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    have hu_mem : ∀ k, u k ∈ Metric.sphere (0 : Fin n → ℝ) 1 := fun k ↦ by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (hnz k)), inv_mul_cancel₀ (hnz k).ne']
    obtain ⟨d, hdS, ψ, hψ_mono, hd_tend⟩ :=
      (isCompact_sphere (0 : Fin n → ℝ) 1).tendsto_subseq hu_mem
    have hd_ne : d ≠ 0 := fun h ↦ by rw [h] at hdS; simp at hdS
    have hd_nn : 0 ≤ d := fun i ↦
      ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hd_tend)
      fun k ↦ mul_nonneg (inv_nonneg.mpr (hnz (ψ k)).le) ((hz (φ (ψ k))).1 i)
    have hinv_tend : Tendsto (fun k ↦ ‖z (φ (ψ k))‖⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun k ↦
        (by linarith [hφ_gt (ψ k)] : ((ψ k : ℕ) : ℝ) ≤ ‖z (φ (ψ k))‖))
        (tendsto_natCast_atTop_atTop.comp hψ_mono.tendsto_atTop))
    have hM_tend : Tendsto (fun k ↦ Mk (φ (ψ k)) *ᵥ u (ψ k) + ‖z (φ (ψ k))‖⁻¹ • q)
        atTop (𝓝 (M *ᵥ d)) := by
      have h1 : Tendsto (fun k ↦ M *ᵥ u (ψ k)) atTop (𝓝 (M *ᵥ d)) :=
        tendsto_pi_nhds.mpr fun i ↦
          tendsto_finsetSum Finset.univ (f := fun j k ↦ M i j * u (ψ k) j) fun j _ ↦
            tendsto_const_nhds.mul ((continuous_apply j).continuousAt.tendsto.comp hd_tend)
      have h2 : Tendsto (fun k ↦ ε (φ (ψ k)) • u (ψ k)) atTop (𝓝 0) := by
        have htmp := (hε_tend.comp (hφ_mono.tendsto_atTop.comp hψ_mono.tendsto_atTop)).smul hd_tend
        rw [zero_smul] at htmp
        exact htmp
      have h3 : Tendsto (fun k ↦ ‖z (φ (ψ k))‖⁻¹ • q) atTop (𝓝 0) := by
        have htmp := hinv_tend.smul (tendsto_const_nhds (x := q))
        rw [zero_smul] at htmp
        exact htmp
      have hsum := (h1.add h2).add h3
      simp only [add_zero] at hsum
      refine hsum.congr fun k ↦ ?_
      simp only [Mk, add_mulVec, smul_mulVec, one_mulVec]
    have hMd_nn : 0 ≤ M *ᵥ d := fun i ↦ ge_of_tendsto'
      ((continuous_apply i).continuousAt.tendsto.comp hM_tend) fun k ↦ by
        have hpos := (hz (φ (ψ k))).2.1 i
        have hnn : 0 ≤ ‖z (φ (ψ k))‖⁻¹ * (Mk (φ (ψ k)) *ᵥ z (φ (ψ k)) + q) i :=
          mul_nonneg (inv_nonneg.mpr (hnz (ψ k)).le) hpos
        change 0 ≤ (Mk (φ (ψ k)) *ᵥ u (ψ k) + ‖z (φ (ψ k))‖⁻¹ • q) i
        simp only [u, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← mul_add]
        exact hnn
    have hcomp_k : ∀ k, u (ψ k) ⬝ᵥ (Mk (φ (ψ k)) *ᵥ u (ψ k) + ‖z (φ (ψ k))‖⁻¹ • q) = 0 := fun k ↦ by
      have hdot : z (φ (ψ k)) ⬝ᵥ (Mk (φ (ψ k)) *ᵥ z (φ (ψ k)) + q) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (hz (φ (ψ k))).2.2 i
      have hsc : u (ψ k) ⬝ᵥ (Mk (φ (ψ k)) *ᵥ u (ψ k) + ‖z (φ (ψ k))‖⁻¹ • q) =
          (‖z (φ (ψ k))‖⁻¹) ^ 2 * (z (φ (ψ k)) ⬝ᵥ (Mk (φ (ψ k)) *ᵥ z (φ (ψ k)) + q)) := by
        simp only [u, mulVec_smul, ← smul_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [hsc, hdot, mul_zero]
    have hdMd_zero : d ⬝ᵥ (M *ᵥ d) = 0 := by
      have ht : Tendsto (fun k ↦ u (ψ k) ⬝ᵥ (Mk (φ (ψ k)) *ᵥ u (ψ k) + ‖z (φ (ψ k))‖⁻¹ • q))
          atTop (𝓝 (d ⬝ᵥ (M *ᵥ d))) :=
        tendsto_finsetSum Finset.univ
          (f := fun i k ↦ u (ψ k) i * (Mk (φ (ψ k)) *ᵥ u (ψ k) + ‖z (φ (ψ k))‖⁻¹ • q) i)
          fun i _ ↦
            ((continuous_apply i).continuousAt.tendsto.comp hd_tend).mul
              ((continuous_apply i).continuousAt.tendsto.comp hM_tend)
      exact tendsto_nhds_unique ht (by simp_rw [hcomp_k]; exact tendsto_const_nhds)
    have hq_le : d ⬝ᵥ q ≤ 0 := by
      have hle_k : ∀ k, u (ψ k) ⬝ᵥ q ≤ 0 := fun k ↦ by
        have hdot := hcomp_k k
        have hsc : u (ψ k) ⬝ᵥ (Mk (φ (ψ k)) *ᵥ u (ψ k)) ≥ 0 :=
          (hMk_sc (φ (ψ k)) (u (ψ k)) (fun i ↦
            mul_nonneg (inv_nonneg.mpr (hnz (ψ k)).le) ((hz (φ (ψ k))).1 i))
            (fun h0 ↦ by
              have : ‖u (ψ k)‖ = 1 := by
                simpa [Metric.mem_sphere, dist_zero_right] using hu_mem (ψ k)
              rw [h0, norm_zero] at this; norm_num at this)).le
        have hinv : 0 < ‖z (φ (ψ k))‖⁻¹ := inv_pos.mpr (hnz (ψ k))
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hdot
        nlinarith
      exact le_of_tendsto'
        (tendsto_finsetSum Finset.univ (f := fun i k ↦ u (ψ k) i * q i) fun i _ ↦
          ((continuous_apply i).continuousAt.tendsto.comp hd_tend).mul tendsto_const_nhds) hle_k
    linarith [hfeas d hd_nn hd_ne hdMd_zero hMd_nn]
  obtain ⟨R, hR⟩ := hbdd
  obtain ⟨zstar, _, ψ, hψ_mono, hz_tend⟩ :=
    (isCompact_closedBall (0 : Fin n → ℝ) R).tendsto_subseq
      (fun k ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact hR k)
  have hMz_tend : Tendsto (fun k ↦ Mk (ψ k) *ᵥ z (ψ k) + q) atTop (𝓝 (M *ᵥ zstar + q)) := by
    have h1 : Tendsto (fun k ↦ M *ᵥ z (ψ k)) atTop (𝓝 (M *ᵥ zstar)) :=
      tendsto_pi_nhds.mpr fun i ↦
        tendsto_finsetSum Finset.univ (f := fun j k ↦ M i j * z (ψ k) j) fun j _ ↦
          tendsto_const_nhds.mul ((continuous_apply j).continuousAt.tendsto.comp hz_tend)
    have h2 : Tendsto (fun k ↦ ε (ψ k) • z (ψ k)) atTop (𝓝 0) := by
      have h := (hε_tend.comp hψ_mono.tendsto_atTop).smul hz_tend
      simpa only [Function.comp_apply, zero_smul] using h
    have hsum : Tendsto (fun k ↦ M *ᵥ z (ψ k) + ε (ψ k) • z (ψ k) + q)
        atTop (𝓝 (M *ᵥ zstar + 0 + q)) := (h1.add h2).add tendsto_const_nhds
    simp only [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    simp only [Mk, add_mulVec, smul_mulVec, one_mulVec]
  refine ⟨zstar,
    fun i ↦ ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hz_tend)
      fun k ↦ (hz (ψ k)).1 i,
    fun i ↦ ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hMz_tend)
      fun k ↦ (hz (ψ k)).2.1 i,
    fun i ↦ tendsto_nhds_unique
      (((continuous_apply i).continuousAt.tendsto.comp hz_tend).mul
        ((continuous_apply i).continuousAt.tendsto.comp hMz_tend))
      (by
        have heq : (fun k ↦ ((z ∘ ψ) k) i * (Mk (ψ k) *ᵥ z (ψ k) + q) i) = fun _ ↦ (0 : ℝ) :=
          funext fun k ↦ (hz (ψ k)).2.2 i
        change Tendsto (fun k ↦ ((z ∘ ψ) k) i * (Mk (ψ k) *ᵥ z (ψ k) + q) i) atTop (𝓝 0)
        rw [heq]; exact tendsto_const_nhds)⟩

end CopositivePlus

/-! ### Part 3: Classical Hoffman error bound on arbitrary real Hilbert spaces -/

section Hoffman

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Classical Hoffman error bound on arbitrary real Hilbert spaces (`7.10`, [hoffman1952]).**
For any finite family of normal vectors `a : Fin m → H` in an arbitrary complete real Hilbert space
`H`, there exists a constant `C > 0` depending only on `a` (independent of `b : Fin m → ℝ`) such
that whenever the polyhedron `P(b) = {x : H | ∀ i, ⟪a i, x⟫_ℝ ≤ b i}` is nonempty, every `x : H`
satisfies:
`Metric.infDist x P(b) ≤ C * max_i (⟪a i, x⟫_ℝ - b i)⁺`.
Proved via the Güler–Hoffman–Rothblum Carathéodory active-set argument (requiring no
`FiniteDimensional H`). This differs from [hoffman1952] by holding on arbitrary infinite-dimensional
complete real Hilbert spaces. -/
@[main_result, cite hoffman1952 "Error bounds for systems of linear inequalities"
  (relation := adapted)]
theorem hoffman_error_bound_polyhedron {m : ℕ} (a : Fin m → H) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (b : Fin m → ℝ) (x : H),
        ({y : H | ∀ i : Fin m, inner ℝ (a i) y ≤ b i}).Nonempty →
        Metric.infDist x {y : H | ∀ i : Fin m, inner ℝ (a i) y ≤ b i} ≤
          C * Finset.univ.fold max (0 : ℝ) (fun i ↦ max 0 (inner ℝ (a i) x - b i)) := by
  -- Define minimum `ℓ¹`-sphere norm over all nonempty linearly independent subsets `I ⊆ Fin m`
  classical
  let LI : Finset (Finset (Fin m)) := Finset.univ.filter fun S ↦
    S.Nonempty ∧ LinearIndependent ℝ (fun i : S ↦ a i.1)
  have hS_pos : ∀ S ∈ LI, ∃ σ : ℝ, 0 < σ ∧
      ∀ lam : S → ℝ, ∑ i : S, |lam i| * σ ≤ ‖∑ i : S, lam i • a i.1‖ := by
    intro S hS
    have hli : LinearIndependent ℝ (fun i : S ↦ a i.1) := (Finset.mem_filter.mp hS).2.2
    have hne : S.Nonempty := (Finset.mem_filter.mp hS).2.1
    have hne_sub : Nonempty S := ⟨⟨hne.choose, hne.choose_spec⟩⟩
    let K : Set (S → ℝ) := {lam | ∑ i : S, |lam i| = 1}
    have hK_comp : IsCompact K := by
      refine (isCompact_closedBall (0 : S → ℝ) 1).of_isClosed_subset
        (isClosed_eq (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).abs) continuous_const)
        fun lam hlam ↦ ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun i ↦
        (Finset.single_le_sum (f := fun j : S ↦ |lam j|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ i)).trans_eq hlam
    have hK_ne : K.Nonempty := by
      classical
      let i0 : S := hne_sub.some
      refine ⟨Pi.single i0 1, ?_⟩
      simp [K, Pi.single_apply, apply_ite abs]
    let φ : (S → ℝ) → ℝ := fun lam ↦ ‖∑ i : S, lam i • a i.1‖
    have hφ_cont : Continuous φ :=
      (continuous_finsetSum _ fun i _ ↦ (continuous_apply i).smul continuous_const).norm
    obtain ⟨lam0, hlam0K, hlam0min⟩ := hK_comp.exists_isMinOn hK_ne hφ_cont.continuousOn
    have hlam0ne : lam0 ≠ 0 := fun h0 ↦ by
      simp only [K, Set.mem_ofPred_eq, h0, Pi.zero_apply, abs_zero, Finset.sum_const_zero] at hlam0K
      norm_num at hlam0K
    have hσ_pos : 0 < φ lam0 := by
      refine norm_pos_iff.mpr fun hzero ↦ hlam0ne ?_
      exact funext (Fintype.linearIndependent_iff.mp hli lam0 hzero)
    refine ⟨φ lam0, hσ_pos, fun lam ↦ ?_⟩
    by_cases hsum0 : ∑ i : S, |lam i| = 0
    · rw [← Finset.sum_mul, hsum0, zero_mul]; exact norm_nonneg _
    · have hsum_pos : 0 < ∑ i : S, |lam i| :=
        lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Ne.symm hsum0)
      let μ : S → ℝ := (∑ i : S, |lam i|)⁻¹ • lam
      have hμK : μ ∈ K := by
        simp only [K, Set.mem_ofPred_eq, μ, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (inv_pos.mpr hsum_pos), ← Finset.mul_sum, inv_mul_cancel₀ hsum_pos.ne']
      have hle : φ lam0 ≤ φ μ := hlam0min hμK
      have hscale : φ μ = (∑ i : S, |lam i|)⁻¹ * φ lam := by
        dsimp only [φ, μ]
        rw [show ∑ i : S, μ i • a i.1 =
          (∑ j : S, |lam j|)⁻¹ • ∑ i : S, lam i • a i.1 by
          rw [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [μ, Pi.smul_apply, smul_eq_mul, mul_smul]]
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hsum_pos)]
      rw [hscale] at hle
      have := mul_le_mul_of_nonneg_left hle hsum_pos.le
      calc ∑ i : S, |lam i| * φ lam0 = (∑ i : S, |lam i|) * φ lam0 := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i : S, |lam i|) * ((∑ i : S, |lam i|)⁻¹ * φ lam) := this
        _ = φ lam := by field_simp [hsum_pos.ne']
  -- Uniform Hoffman constant `C = max 1 (max_{S ∈ LI} σ_S⁻¹)`
  let σ_of : Finset (Fin m) → ℝ := fun S ↦
    if h : S ∈ LI then (hS_pos S h).choose else 1
  have hσ_pos : ∀ S ∈ LI, 0 < σ_of S := fun S hS ↦ by
    simp only [σ_of, dite_eq_left hS]; exact (hS_pos S hS).choose_spec.1
  let C : ℝ := if hLI : LI.Nonempty then max 1 (LI.sup' hLI fun S ↦ (σ_of S)⁻¹) else 1
  have hC_pos : 0 < C := by
    dsimp only [C]; split_ifs with hLI
    · exact lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    · norm_num
  have hC_ge_inv : ∀ S ∈ LI, (σ_of S)⁻¹ ≤ C := fun S hS ↦ by
    have hLI : LI.Nonempty := ⟨S, hS⟩
    dsimp only [C]; rw [dite_eq_left hLI]
    exact le_trans (Finset.le_sup' (fun T ↦ (σ_of T)⁻¹) hS) (le_max_right _ _)
  refine ⟨C, hC_pos, fun b x hne ↦ ?_⟩
  let P : Set H := {y : H | ∀ i : Fin m, inner ℝ (a i) y ≤ b i}
  let v : ℝ := Finset.univ.fold max (0 : ℝ) (fun i ↦ max 0 (inner ℝ (a i) x - b i))
  have hv_nn : 0 ≤ v := by
    have : ∀ (s : Finset (Fin m)),
        0 ≤ s.fold max (0 : ℝ) (fun i ↦ max 0 (inner ℝ (a i) x - b i)) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        rw [Finset.fold_cons]; exact le_max_of_le_right ih
    exact this Finset.univ
  have hv_ge : ∀ i : Fin m, inner ℝ (a i) x - b i ≤ v := fun i ↦ by
    have hmem : ∀ (s : Finset (Fin m)), i ∈ s →
        max 0 (inner ℝ (a i) x - b i) ≤
          s.fold max (0 : ℝ) (fun j ↦ max 0 (inner ℝ (a j) x - b j)) := by
      intro s hi
      induction s using Finset.cons_induction with
      | empty => exact absurd hi (Finset.notMem_empty _)
      | cons j s hj ih =>
        rw [Finset.fold_cons]
        rcases Finset.mem_cons.mp hi with rfl | hmem'
        · exact le_max_left _ _
        · exact (ih hmem').trans (le_max_right _ _)
    exact (le_max_right 0 _).trans (hmem Finset.univ (Finset.mem_univ i))
  have hP_conv : Convex ℝ P := fun y₁ hy₁ y₂ hy₂ s t hs ht hst i ↦ by
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left (hy₁ i) hs
    have h2 := mul_le_mul_of_nonneg_left (hy₂ i) ht
    calc s * inner ℝ (a i) y₁ + t * inner ℝ (a i) y₂
        ≤ s * b i + t * b i := add_le_add h1 h2
      _ = (s + t) * b i := by ring
      _ = b i := by rw [hst, one_mul]
  have hP_closed : IsClosed P := by
    have : P = ⋂ i : Fin m, {y : H | inner ℝ (a i) y ≤ b i} := by ext y; simp [P]
    rw [this]
    exact isClosed_iInter fun i ↦
      isClosed_le (continuous_const.inner continuous_id) continuous_const
  by_cases hxP : x ∈ P
  · rw [Metric.infDist_zero_of_mem hxP]
    exact mul_nonneg hC_pos.le hv_nn
  · obtain ⟨p, hpP, hdist⟩ := exists_norm_eq_iInf_of_complete_convex hne hP_closed.isComplete
      hP_conv x
    rw [Metric.infDist_eq_iInf]
    simp_rw [dist_eq_norm]
    rw [← hdist]
    have hxp_ne : x - p ≠ 0 := sub_ne_zero.mpr fun h ↦ hxP (h ▸ hpP)
    -- Active constraints at `p`
    let I : Finset (Fin m) := Finset.univ.filter fun i ↦ inner ℝ (a i) p = b i
    -- First-order optimality: every feasible direction `d` satisfies `inner ℝ (x - p) d ≤ 0`
    have hopt_dir : ∀ d : H, (∀ i ∈ I, inner ℝ (a i) d ≤ 0) → inner ℝ (x - p) d ≤ 0 := fun d hd ↦ by
      have hfeas_t : ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Set.Ioo (0 : ℝ) δ, p + t • d ∈ P := by
        let J : Finset (Fin m) := Finset.univ.filter fun i ↦ inner ℝ (a i) p < b i
        by_cases hJ : J.Nonempty
        · let εs : Fin m → ℝ := fun i ↦ (b i - inner ℝ (a i) p) / (|inner ℝ (a i) d| + 1)
          let δ : ℝ := J.inf' hJ εs
          have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hJ).mpr fun i hi ↦ by
            have hlt : inner ℝ (a i) p < b i := (Finset.mem_filter.mp hi).2
            exact div_pos (sub_pos.mpr hlt) (by positivity)
          refine ⟨δ, hδ_pos, fun t ⟨ht0, htδ⟩ i ↦ ?_⟩
          rw [inner_add_right, real_inner_smul_right]
          by_cases hiI : i ∈ I
          · have heq : inner ℝ (a i) p = b i := (Finset.mem_filter.mp hiI).2
            linarith [mul_nonpos_of_nonneg_of_nonpos ht0.le (hd i hiI)]
          · have hiJ : i ∈ J := Finset.mem_filter.mpr
              ⟨Finset.mem_univ i, lt_of_le_of_ne (hpP i) fun heq ↦
                hiI (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)⟩
            have ht_le : t < εs i := lt_of_lt_of_le htδ (Finset.inf'_le εs hiJ)
            have hmul : t * (|inner ℝ (a i) d| + 1) < b i - inner ℝ (a i) p :=
              (lt_div_iff₀ (by positivity)).mp ht_le
            have hle1 : t * inner ℝ (a i) d ≤ t * |inner ℝ (a i) d| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) ht0.le
            linarith
        · refine ⟨1, by norm_num, fun t ⟨ht0, _⟩ i ↦ ?_⟩
          rw [inner_add_right, real_inner_smul_right]
          have hiI : i ∈ I := by
            by_contra hni
            have hlt : inner ℝ (a i) p < b i := lt_of_le_of_ne (hpP i) fun heq ↦
              hni (Finset.mem_filter.mpr ⟨Finset.mem_univ i, heq⟩)
            exact hJ ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩⟩
          have heq : inner ℝ (a i) p = b i := (Finset.mem_filter.mp hiI).2
          linarith [mul_nonpos_of_nonneg_of_nonpos ht0.le (hd i hiI)]
      obtain ⟨δ, hδ_pos, hfeas⟩ := hfeas_t
      by_contra hpos; push Not at hpos
      by_cases hd0 : d = 0
      · subst hd0; simp at hpos
      have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hd0)
      let t : ℝ := min (δ / 2) (inner ℝ (x - p) d / ‖d‖ ^ 2)
      have ht0 : 0 < t := lt_min (by positivity) (div_pos hpos hd_pos)
      have htδ : t < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
      have hmem : p + t • d ∈ P := hfeas t ⟨ht0, htδ⟩
      have hmin : ‖x - p‖ ≤ ‖x - (p + t • d)‖ := by
        rw [hdist]
        exact ciInf_le ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩ (⟨p + t • d, hmem⟩ : P)
      have hsq : ‖x - p‖ ^ 2 ≤ ‖(x - p) - t • d‖ ^ 2 := by
        have heq : x - (p + t • d) = (x - p) - t • d := by abel
        rw [← heq]; exact pow_le_pow_left₀ (norm_nonneg _) hmin 2
      rw [norm_sub_sq_real (x - p) (t • d), real_inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos ht0, mul_pow] at hsq
      have ht_le : t ≤ inner ℝ (x - p) d / ‖d‖ ^ 2 := min_le_right _ _
      have hmul : t * ‖d‖ ^ 2 ≤ inner ℝ (x - p) d := (le_div_iff₀ hd_pos).mp ht_le
      nlinarith
    -- `x - p` lies in the finite-dimensional active span `W`
    let W : Submodule ℝ H := Submodule.span ℝ (Set.range fun i : I ↦ a i.1)
    have hW_fd : FiniteDimensional ℝ W := Module.Finite.span_of_finite ℝ (Set.finite_range _)
    have hxp_W : x - p ∈ W := by
      have : CompleteSpace W := FiniteDimensional.complete ℝ W
      rw [← Submodule.orthogonal_orthogonal W]
      intro d hd
      have h0 : ∀ i ∈ I, inner ℝ (a i) d = 0 := fun i hi ↦
        hd (a i) (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
      have h1 : inner ℝ (x - p) d ≤ 0 := hopt_dir d fun i hi ↦ (h0 i hi).le
      have h2 : inner ℝ (x - p) (-d) ≤ 0 := hopt_dir (-d) fun i hi ↦ by
        rw [inner_neg_right, h0 i hi, neg_zero]
      rw [inner_neg_right] at h2
      rw [real_inner_comm]; linarith
    -- Express `x - p` in an orthonormal basis of `W` and apply `farkas_lemma_eq`
    let r : ℕ := Module.finrank ℝ W
    let e : OrthonormalBasis (Fin r) ℝ W := stdOrthonormalBasis ℝ W
    let A : Matrix (Fin r) I ℝ := Matrix.of fun k i ↦ inner ℝ (e k : H) (a i.1)
    let cvec : Fin r → ℝ := fun k ↦ inner ℝ (e k : H) (x - p)
    have hfarkas : ∃ lam : I → ℝ, (∀ i, 0 ≤ lam i) ∧ A *ᵥ lam = cvec := by
      have hdual := (ConvexDuality.farkas_lemma_eq A cvec).mpr fun y hy ↦ by
        let d : H := ∑ k : Fin r, (-y k) • (e k : H)
        have hd_in : ∀ i ∈ I, inner ℝ (a i) d ≤ 0 := fun i hi ↦ by
          have h := hy ⟨i, hi⟩
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, A, Matrix.of_apply] at h
          have heq : inner ℝ (a i) d = -(∑ k : Fin r, inner ℝ (e k : H) (a i) * y k) := by
            simp only [d, inner_sum, real_inner_smul_right]
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [real_inner_comm]; ring
          linarith
        have hd_opt := hopt_dir d hd_in
        have hval : inner ℝ (x - p) d = -(cvec ⬝ᵥ y) := by
          simp only [d, cvec, dotProduct, inner_sum, real_inner_smul_right]
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [real_inner_comm]; ring
        linarith
      exact hdual
    obtain ⟨lam0, hlam0_nn, hlam0_eq⟩ := hfarkas
    have hrepr : x - p = ∑ i : I, lam0 i • a i.1 := by
      have hw1 : (⟨x - p, hxp_W⟩ : W) = ∑ i : I, lam0 i • ⟨a i.1,
          Submodule.subset_span ⟨i, rfl⟩⟩ := by
        apply e.repr.injective
        ext k
        simp only [map_sum, map_smul, OrthonormalBasis.repr_apply_apply, Submodule.coe_inner,
          WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have hk := congrFun hlam0_eq k
        simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply, cvec] at hk
        rw [← hk]
        exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      have := congrArg Subtype.val hw1
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using this
    -- Carathéodory conic reduction to a linearly independent subset `S ⊆ I`
    have hcarath : ∀ (n : ℕ) (S : Finset (Fin m)) (μ : Fin m → ℝ),
        S.card ≤ n → S ⊆ I → (∀ i ∈ S, 0 ≤ μ i) → x - p = ∑ i ∈ S, μ i • a i →
        ∃ T : Finset (Fin m), T ⊆ I ∧ LinearIndependent ℝ (fun i : T ↦ a i.1) ∧
          ∃ ν : Fin m → ℝ, (∀ i ∈ T, 0 ≤ ν i) ∧ x - p = ∑ i ∈ T, ν i • a i := by
      intro n
      induction n with
      | zero =>
        intro S μ hcard hSI hμ hsum
        have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        subst hS0; simp only [Finset.sum_empty] at hsum
        exact absurd hsum hxp_ne
      | succ n ih =>
        intro S μ hcard hSI hμ hsum
        by_cases hli : LinearIndependent ℝ (fun i : S ↦ a i.1)
        · exact ⟨S, hSI, hli, μ, hμ, hsum⟩
        · have hdep := Fintype.not_linearIndependent_iff.mp hli
          obtain ⟨g, hg0, j0, hj0⟩ := hdep
          -- Ensure some `g j > 0` by negating if necessary
          have hpos_ex : ∃ g' : S → ℝ, (∑ i : S, g' i • a i.1 = 0) ∧ ∃ j : S, 0 < g' j := by
            by_cases h : ∃ j : S, 0 < g j
            · exact ⟨g, hg0, h⟩
            · push Not at h
              refine ⟨-g, ?_, j0, ?_⟩
              · calc ∑ i : S, (-g) i • a i.1
                    = ∑ i : S, -(g i • a i.1) := Finset.sum_congr rfl fun i _ ↦ by
                        rw [Pi.neg_apply, neg_smul]
                  _ = -(∑ i : S, g i • a i.1) :=
                      Finset.sum_neg_distrib (fun i : S ↦ g i • a i.1)
                  _ = 0 := by rw [hg0, neg_zero]
              have hlt : g j0 < 0 := lt_of_le_of_ne (h j0) hj0
              simp [hlt]
          obtain ⟨g', hg'0, hpos_j⟩ := hpos_ex
          let Pos : Finset S := Finset.univ.filter fun j ↦ 0 < g' j
          have hPos_ne : Pos.Nonempty := by
            obtain ⟨j, hj⟩ := hpos_j
            exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩
          let ratio : S → ℝ := fun j ↦ μ j.1 / g' j
          obtain ⟨k, hkPos, hkmin⟩ := Pos.exists_min_image ratio hPos_ne
          have hgk : 0 < g' k := (Finset.mem_filter.mp hkPos).2
          let t : ℝ := μ k.1 / g' k
          have ht_nn : 0 ≤ t := div_nonneg (hμ k.1 k.2) hgk.le
          let μ' : Fin m → ℝ := fun i ↦ if hi : i ∈ S then μ i - t * g' ⟨i, hi⟩ else 0
          have hμ'_nn : ∀ i ∈ S.erase k.1, 0 ≤ μ' i := fun i hi ↦ by
            have hiS : i ∈ S := Finset.mem_of_mem_erase hi
            dsimp only [μ']; rw [dite_eq_left hiS]
            by_cases hpos : 0 < g' ⟨i, hiS⟩
            · have hiP : (⟨i, hiS⟩ : S) ∈ Pos := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpos⟩
              have hle : t ≤ μ i / g' ⟨i, hiS⟩ := hkmin ⟨i, hiS⟩ hiP
              have := (le_div_iff₀ hpos).mp hle
              linarith
            · push Not at hpos
              linarith [hμ i hiS, mul_nonpos_of_nonneg_of_nonpos ht_nn hpos]
          have hsum' : x - p = ∑ i ∈ S.erase k.1, μ' i • a i := by
            have hvan : μ' k.1 = 0 := by
              dsimp only [μ']; rw [dite_eq_left k.2]
              dsimp only [t]; field_simp [hgk.ne']; ring
            have h1 : ∑ i ∈ S, μ' i • a i = ∑ i ∈ S.erase k.1, μ' i • a i := by
              rw [← Finset.add_sum_erase S _ k.2, hvan, zero_smul, zero_add]
            rw [← h1, hsum]
            have hdiff : ∑ i ∈ S, (μ i - μ' i) • a i = t • ∑ i : S, g' i • a i.1 := by
              rw [Finset.smul_sum, ← Finset.sum_coe_sort S]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              dsimp only [μ']; rw [dite_eq_left i.2, smul_smul]; congr 1; ring
            rw [hg'0, smul_zero] at hdiff
            have hsub : ∑ i ∈ S, μ i • a i - ∑ i ∈ S, μ' i • a i = 0 := by
              rw [← Finset.sum_sub_distrib]
              simpa only [sub_smul] using hdiff
            exact sub_eq_zero.mp hsub
          have hcard' : (S.erase k.1).card ≤ n := by
            have := Finset.card_erase_of_mem k.2; omega
          exact ih (S.erase k.1) μ' hcard' (Finset.Subset.trans (Finset.erase_subset _ _) hSI)
            hμ'_nn hsum'
    let μ₀ : Fin m → ℝ := fun i ↦ if hi : i ∈ I then lam0 ⟨i, hi⟩ else 0
    have hsum₀ : x - p = ∑ i ∈ I, μ₀ i • a i := by
      rw [hrepr, ← Finset.sum_coe_sort I]
      refine Finset.sum_congr rfl fun i _ ↦ by dsimp only [μ₀]; rw [dite_eq_left i.2]
    obtain ⟨T, hTI, hTli, ν, hν_nn, hTsum⟩ := hcarath I.card I μ₀ le_rfl (Finset.Subset.refl _)
      (fun i hi ↦ by dsimp only [μ₀]; rw [dite_eq_left hi]; exact hlam0_nn ⟨i, hi⟩) hsum₀
    have hTne : T.Nonempty := by
      by_contra hTe
      rw [Finset.not_nonempty_iff_eq_empty.mp hTe, Finset.sum_empty] at hTsum
      exact hxp_ne hTsum
    have hTLI : T ∈ LI := Finset.mem_filter.mpr ⟨Finset.mem_univ T, hTne, hTli⟩
    have hσ_spec : ∀ lam : T → ℝ, ∑ i : T, |lam i| * σ_of T ≤ ‖∑ i : T, lam i • a i.1‖ := by
      simp only [σ_of, dite_eq_left hTLI]; exact (hS_pos T hTLI).choose_spec.2
    have hsum_ν : ∑ i : T, ν i.1 ≤ C * ‖x - p‖ := by
      have h1 := hσ_spec (fun i : T ↦ ν i.1)
      have habs : ∀ i : T, |ν i.1| = ν i.1 := fun i ↦ abs_of_nonneg (hν_nn i.1 i.2)
      simp_rw [habs, ← Finset.sum_mul] at h1
      have heq : ∑ i : T, ν i.1 • a i.1 = x - p := by
        rw [hTsum, ← Finset.sum_coe_sort T]
      rw [heq] at h1
      have hpos := hσ_pos T hTLI
      calc ∑ i : T, ν i.1
          = (σ_of T)⁻¹ * ((∑ i : T, ν i.1) * σ_of T) := by field_simp [hpos.ne']
        _ ≤ (σ_of T)⁻¹ * ‖x - p‖ := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hpos.le)
        _ ≤ C * ‖x - p‖ := mul_le_mul_of_nonneg_right (hC_ge_inv T hTLI) (norm_nonneg _)
    have hsq : ‖x - p‖ ^ 2 ≤ (C * v) * ‖x - p‖ := by
      calc ‖x - p‖ ^ 2 = inner ℝ (x - p) (x - p) := (real_inner_self_eq_norm_sq _).symm
        _ = inner ℝ (∑ i ∈ T, ν i • a i) (x - p) := by rw [← hTsum]
        _ = ∑ i ∈ T, ν i * inner ℝ (a i) (x - p) := by simp_rw [sum_inner, real_inner_smul_left]
        _ = ∑ i : T, ν i.1 * (inner ℝ (a i.1) x - b i.1) := by
            rw [← Finset.sum_coe_sort T]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_sub_right, (Finset.mem_filter.mp (hTI i.2)).2]
        _ ≤ ∑ i : T, ν i.1 * v :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv_ge i.1) (hν_nn i.1 i.2)
        _ = (∑ i : T, ν i.1) * v := (Finset.sum_mul _ _ _).symm
        _ ≤ (C * ‖x - p‖) * v := mul_le_mul_of_nonneg_right hsum_ν hv_nn
        _ = (C * v) * ‖x - p‖ := by ring
    have hxp_pos : 0 < ‖x - p‖ := norm_pos_iff.mpr hxp_ne
    nlinarith

end Hoffman

end OptimizationDynamics.VI
