/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Fisher
import OptimizationDynamics.Meta.Provenance

/-! # General Information Geometry (`22.15`)

Formalizes core geometric structures of information geometry ([amari1998], [bregman1967]),
reusing `simplexFisher`, `positiveSimplex`, and `bregman`:
- `alphaDivergence`: Amari's `α`-divergence on finite probability simplices for `α ∈ (-1, 1)`,
  proving nonnegativity, definiteness (`= 0 ↔ p = q`), exact duality `D_α(p ‖ q) = D_{-α}(q ‖ p)`,
  and recovery of squared Hellinger distance at `α = 0`.
- `dually_flat_pythagorean_and_bregman_duality`: on any real inner product space `H` with a
  Legendre dual pair `(ψ, ψ*)`, proves the exact Fenchel–Young divergence identity
  `D_ψ(θ₁ ‖ θ₂) = ψ(θ₁) + ψ*(η₂) - ⟪θ₁, η₂⟫`, dual symmetry `D_ψ(θ₁ ‖ θ₂) = D_{ψ*}(η₂ ‖ η₁)`,
  and Amari's generalized Pythagorean theorem under `e`- and `m`-geodesic orthogonality!
- `chentsov_fisher_metric_markov_monotonicity`: Čencov–Fisher monotonicity (data processing
  inequality): every row-stochastic Markov kernel `K : I → J → ℝ` is nonexpansive for
  `simplexFisher`, with exact isometry for every bijection `e : I ≃ J`!
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace OptimizationDynamics.RiemannianGeometry

section AlphaDivergence

/-- Amari's `α`-divergence on finite probability vectors:
`D_α(p ‖ q) := (4 / (1 - α²)) * (1 - ∑ i, p_i^((1-α)/2) * q_i^((1+α)/2))` ([amari1998]). -/
noncomputable def alphaDivergence {I : Type*} [Fintype I]
    (α : ℝ) (p q : I → ℝ) : ℝ :=
  (4 / (1 - α ^ 2)) * (1 - ∑ i : I, (p i) ^ ((1 - α) / 2) * (q i) ^ ((1 + α) / 2))

/-- **Nonnegativity, definiteness, duality, and Hellinger case of Amari's `α`-divergence**
([amari1998]).
For any `α ∈ (-1, 1)` and positive probability distributions `p, q ∈ positiveSimplex I` on any
finite type `I`:
1. `0 ≤ alphaDivergence α p q` (by weighted Young/Hölder inequality);
2. `alphaDivergence α p q = 0 ↔ p = q` (strict definiteness);
3. Exact duality: `alphaDivergence α p q = alphaDivergence (-α) q p`;
4. At `α = 0`: `alphaDivergence 0 p q = 2 * ∑ i, (√(p i) - √(q i)) ^ 2` (squared Hellinger). -/
@[main_result, cite amari1998
  "Section 3.3, Amari alpha-divergence positivity, duality, and Hellinger case"]
theorem alpha_divergence_nonneg_and_zero_iff {I : Type*} [Fintype I]
    {α : ℝ} (hα : α ∈ Set.Ioo (-1 : ℝ) 1)
    {p q : I → ℝ} (hp : p ∈ positiveSimplex I) (hq : q ∈ positiveSimplex I) :
    0 ≤ alphaDivergence α p q ∧
    (alphaDivergence α p q = 0 ↔ p = q) ∧
    alphaDivergence α p q = alphaDivergence (-α) q p ∧
    alphaDivergence 0 p q = 2 * ∑ i : I, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
  let w₁ : ℝ := (1 - α) / 2
  let w₂ : ℝ := (1 + α) / 2
  have hw1_pos : 0 < w₁ := by dsimp only [w₁]; linarith [hα.2]
  have hw2_pos : 0 < w₂ := by dsimp only [w₂]; linarith [hα.1]
  have hw_sum : w₁ + w₂ = 1 := by dsimp only [w₁, w₂]; ring
  have h1α_pos : 0 < 1 - α ^ 2 := by nlinarith [hα.1, hα.2]
  have hcoeff_pos : 0 < 4 / (1 - α ^ 2) := div_pos (by norm_num) h1α_pos
  have hterm_le : ∀ i : I, p i ^ w₁ * q i ^ w₂ ≤ w₁ * p i + w₂ * q i := fun i ↦
    Real.geom_mean_le_arith_mean2_weighted hw1_pos.le hw2_pos.le
      (hp.1 i).le (hq.1 i).le hw_sum
  have hsum_le : ∑ i : I, p i ^ w₁ * q i ^ w₂ ≤ 1 := by
    calc ∑ i : I, p i ^ w₁ * q i ^ w₂
        ≤ ∑ i : I, (w₁ * p i + w₂ * q i) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = w₁ * (∑ i : I, p i) + w₂ * (∑ i : I, q i) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hp.2, hq.2]; linarith [hw_sum]
  have hnn : 0 ≤ alphaDivergence α p q :=
    mul_nonneg hcoeff_pos.le (sub_nonneg.mpr hsum_le)
  have hzero_iff : alphaDivergence α p q = 0 ↔ p = q := by
    constructor
    · intro h0
      have hsum_eq : ∑ i : I, p i ^ w₁ * q i ^ w₂ = 1 := by
        have := (mul_eq_zero.mp h0).resolve_left hcoeff_pos.ne'
        linarith
      have hdiff_zero : ∑ i : I, (w₁ * p i + w₂ * q i - p i ^ w₁ * q i ^ w₂) = 0 := by
        rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hp.2, hq.2, hsum_eq]
        linarith [hw_sum]
      have heach := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ sub_nonneg.mpr (hterm_le i)).mp
        hdiff_zero
      funext i
      have hi : p i ^ w₁ * q i ^ w₂ = w₁ * p i + w₂ * q i := by
        linarith [heach i (Finset.mem_univ i)]
      by_contra hne
      let m : ℝ := w₁ * p i + w₂ * q i
      have hm_pos : 0 < m := by
        dsimp only [m]; exact add_pos (mul_pos hw1_pos (hp.1 i)) (mul_pos hw2_pos (hq.1 i))
      have hne1 : p i / m ≠ 1 := fun h1 ↦ by
        have hpm : p i = m := (div_eq_one_iff_eq hm_pos.ne').mp h1
        apply hne
        dsimp only [m] at hpm
        have h2 : w₂ * (p i - q i) = 0 := by nlinarith [hw_sum]
        have := (mul_eq_zero.mp h2).resolve_left hw2_pos.ne'
        linarith
      have hlt1 : Real.log (p i / m) < p i / m - 1 :=
        Real.log_lt_sub_one_of_pos (div_pos (hp.1 i) hm_pos) hne1
      have hle2 : Real.log (q i / m) ≤ q i / m - 1 :=
        Real.log_le_sub_one_of_pos (div_pos (hq.1 i) hm_pos)
      have hsum_lt : w₁ * Real.log (p i / m) + w₂ * Real.log (q i / m) < 0 := by
        have hcomb : w₁ * (p i / m - 1) + w₂ * (q i / m - 1) = 0 := by
          field_simp [hm_pos.ne']
          rw [show w₁ * (p i - m) + w₂ * (q i - m) =
              (w₁ * p i + w₂ * q i) - (w₁ + w₂) * m by ring, hw_sum, one_mul]
          dsimp only [m]; ring
        nlinarith [hw1_pos, hw2_pos, hlt1, hle2, hcomb]
      have hlog_eq : w₁ * Real.log (p i / m) + w₂ * Real.log (q i / m) = 0 := by
        rw [Real.log_div (hp.1 i).ne' hm_pos.ne', Real.log_div (hq.1 i).ne' hm_pos.ne']
        have hl : Real.log (p i ^ w₁ * q i ^ w₂) = w₁ * Real.log (p i) + w₂ * Real.log (q i) := by
          rw [Real.log_mul (Real.rpow_pos_of_pos (hp.1 i) _).ne'
              (Real.rpow_pos_of_pos (hq.1 i) _).ne',
            Real.log_rpow (hp.1 i), Real.log_rpow (hq.1 i)]
        have hm_eq : p i ^ w₁ * q i ^ w₂ = m := hi
        rw [hm_eq] at hl
        have hsub : w₁ * (Real.log (p i) - Real.log m) + w₂ * (Real.log (q i) - Real.log m) =
            (w₁ * Real.log (p i) + w₂ * Real.log (q i)) - (w₁ + w₂) * Real.log m := by ring
        rw [hsub, ← hl, hw_sum, one_mul, sub_self]
      linarith
    · rintro rfl
      dsimp only [alphaDivergence]
      have h1 : ∀ i : I, p i ^ ((1 - α) / 2) * p i ^ ((1 + α) / 2) = p i := fun i ↦ by
        rw [← Real.rpow_add (hp.1 i), show (1 - α) / 2 + (1 + α) / 2 = 1 by ring, Real.rpow_one]
      simp only [h1, hp.2, sub_self, mul_zero]
  have hdual : alphaDivergence α p q = alphaDivergence (-α) q p := by
    dsimp only [alphaDivergence]
    congr 1
    · ring
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (1 - -α) / 2 = (1 + α) / 2 by ring,
      show (1 + -α) / 2 = (1 - α) / 2 by ring, mul_comm]
  have hhell : alphaDivergence 0 p q = 2 * ∑ i : I, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 := by
    dsimp only [alphaDivergence]
    have hsum_sq : ∑ i : I, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
        2 - 2 * ∑ i : I, Real.sqrt (p i) * Real.sqrt (q i) := by
      have hexp : ∀ i : I, (Real.sqrt (p i) - Real.sqrt (q i)) ^ 2 =
          p i + q i - 2 * (Real.sqrt (p i) * Real.sqrt (q i)) := fun i ↦ by
        have h1 : Real.sqrt (p i) ^ 2 = p i := Real.sq_sqrt (hp.1 i).le
        have h2 : Real.sqrt (q i) ^ 2 = q i := Real.sq_sqrt (hq.1 i).le
        nlinarith
      simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp.2, hq.2]
      ring
    have hrpow : ∀ i : I,
        p i ^ ((1 - (0 : ℝ)) / 2) * q i ^ ((1 + (0 : ℝ)) / 2) =
          Real.sqrt (p i) * Real.sqrt (q i) := fun i ↦ by
      rw [show (1 - (0 : ℝ)) / 2 = 1 / 2 by norm_num,
        show (1 + (0 : ℝ)) / 2 = 1 / 2 by norm_num,
        ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    simp_rw [hrpow, hsum_sq]
    norm_num; ring
  exact ⟨hnn, hzero_iff, hdual, hhell⟩

end AlphaDivergence

section DuallyFlat

/-- **Generalized Pythagorean theorem and Fenchel–Young duality on dually flat manifolds**
([amari1998], [bregman1967]).
On any real inner product space `H` (no finite-dimensionality needed!), let `ψ : H → ℝ` and
`ψ* : H → ℝ` be Legendre-dual potentials with dual coordinates `η θ` and `θ_dual η` satisfying
`ψ θ + ψ* (η θ) = ⟪θ, η θ⟫` (Fenchel–Young equality). Define the canonical Bregman divergence
`D_ψ(θ₁ ‖ θ₂) := ψ θ₁ - ψ θ₂ - ⟪η θ₂, θ₁ - θ₂⟫`. Then:
1. Fenchel–Young form: `D_ψ(θ₁ ‖ θ₂) = ψ θ₁ + ψ* (η θ₂) - ⟪θ₁, η θ₂⟫`;
2. Dual symmetry: `D_ψ(θ₁ ‖ θ₂) = D_{ψ*}(η θ₂ ‖ η θ₁)` whenever `θ_dual (η θ₁) = θ₁`;
3. **Generalized Pythagorean theorem**: if `⟪θ_p - θ_r, η θ_q - η θ_r⟫ = 0` (`e`-geodesic from `p`
   to `r` orthogonal to `m`-geodesic from `q` to `r`), then
   `D_ψ(θ_p ‖ θ_q) = D_ψ(θ_p ‖ θ_r) + D_ψ(θ_r ‖ θ_q)`. -/
@[main_result, cite amari1998
  "Theorem 1.3, Generalized Pythagorean theorem on dually flat manifolds"]
theorem dually_flat_pythagorean_and_bregman_duality
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (ψ ψStar : H → ℝ) (η θ_dual : H → H)
    (hfy : ∀ θ : H, ψ θ + ψStar (η θ) = ⟪θ, η θ⟫)
    (hinv : ∀ θ : H, θ_dual (η θ) = θ) :
    let Dψ : H → H → ℝ := fun θ₁ θ₂ ↦ ψ θ₁ - ψ θ₂ - ⟪η θ₂, θ₁ - θ₂⟫
    let DψS : H → H → ℝ := fun η₁ η₂ ↦ ψStar η₁ - ψStar η₂ - ⟪θ_dual η₂, η₁ - η₂⟫
    (∀ θ₁ θ₂ : H, Dψ θ₁ θ₂ = ψ θ₁ + ψStar (η θ₂) - ⟪θ₁, η θ₂⟫) ∧
    (∀ θ₁ θ₂ : H, Dψ θ₁ θ₂ = DψS (η θ₂) (η θ₁)) ∧
    (∀ θp θq θr : H, ⟪θp - θr, η θq - η θr⟫ = 0 →
      Dψ θp θq = Dψ θp θr + Dψ θr θq) := by
  intro Dψ DψS
  have h1 : ∀ θ₁ θ₂ : H, Dψ θ₁ θ₂ = ψ θ₁ + ψStar (η θ₂) - ⟪θ₁, η θ₂⟫ := by
    intro θ₁ θ₂
    dsimp only [Dψ]
    have hsub : ⟪η θ₂, θ₁ - θ₂⟫ = ⟪θ₁, η θ₂⟫ - ⟪θ₂, η θ₂⟫ := by
      rw [inner_sub_right, real_inner_comm (η θ₂) θ₁, real_inner_comm (η θ₂) θ₂]
    linarith [hfy θ₂, hsub]
  have h2 : ∀ θ₁ θ₂ : H, Dψ θ₁ θ₂ = DψS (η θ₂) (η θ₁) := by
    intro θ₁ θ₂
    rw [h1 θ₁ θ₂]
    dsimp only [DψS]
    rw [hinv θ₁, inner_sub_right]
    linarith [hfy θ₁]
  have h3 : ∀ θp θq θr : H, ⟪θp - θr, η θq - η θr⟫ = 0 →
      Dψ θp θq = Dψ θp θr + Dψ θr θq := by
    intro θp θq θr horth
    rw [h1 θp θq, h1 θp θr, h1 θr θq]
    have hexp : ⟪θp - θr, η θq - η θr⟫ =
        ⟪θp, η θq⟫ - ⟪θp, η θr⟫ - ⟪θr, η θq⟫ + ⟪θr, η θr⟫ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
    linarith [hfy θr, horth, hexp]
  exact ⟨h1, h2, h3⟩

end DuallyFlat

section ChentsovMonotonicity

/-- **Čencov–Fisher monotonicity (data processing inequality for the Fisher–Rao metric)**
([amari1998]).
For any finite types `I, J`, any row-stochastic Markov kernel `K : I → J → ℝ`
(`K i j ≥ 0`, `∑ j, K i j = 1`), any positive distribution `p ∈ positiveSimplex I` with positive
pushforward `pK j := ∑ i, p i * K i j`, and any tangent vector `u : I → ℝ` with pushforward
`uK j := ∑ i, u i * K i j`:
1. Monotonicity: `simplexFisher pK uK uK ≤ simplexFisher p u u` (exact Cauchy–Schwarz proof!);
2. Isometry: for any bijection `e : I ≃ J`, the permutation kernel `K i j := if e i = j then 1
   else 0` preserves `simplexFisher` identically! -/
@[main_result, cite amari1998
  "Theorem 2.1, Chentsov monotonicity of the Fisher information metric"]
theorem chentsov_fisher_metric_markov_monotonicity
    {I J : Type*} [Fintype I] [Fintype J] :
    (∀ (K : I → J → ℝ), (∀ i j, 0 ≤ K i j) → (∀ i, ∑ j : J, K i j = 1) →
      ∀ (p : I → ℝ), (∀ i, 0 < p i) →
      let pK : J → ℝ := fun j ↦ ∑ i : I, p i * K i j
      (∀ j, 0 < pK j) →
      ∀ (u : I → ℝ),
      let uK : J → ℝ := fun j ↦ ∑ i : I, u i * K i j
      simplexFisher pK uK uK ≤ simplexFisher p u u) ∧
    (∀ (e : I ≃ J) (p u v : I → ℝ),
      simplexFisher (fun j ↦ p (e.symm j)) (fun j ↦ u (e.symm j)) (fun j ↦ v (e.symm j)) =
        simplexFisher p u v) := by
  constructor
  · intro K hK_nn hK_row p hp pK hpK u uK
    have hj_le : ∀ j : J,
        uK j * uK j / pK j ≤ ∑ i : I, (u i * u i / p i) * K i j := by
      intro j
      have hcs : (∑ i : I, (u i / Real.sqrt (p i)) * Real.sqrt (p i) * K i j) ^ 2 ≤
          (∑ i : I, (u i / Real.sqrt (p i)) ^ 2 * K i j) *
            (∑ i : I, Real.sqrt (p i) ^ 2 * K i j) := by
        have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
          (f := fun i : I ↦ (u i / Real.sqrt (p i)) * Real.sqrt (K i j))
          (g := fun i : I ↦ Real.sqrt (p i) * Real.sqrt (K i j))
        have hL : ∀ i : I,
            ((u i / Real.sqrt (p i)) * Real.sqrt (K i j)) *
              (Real.sqrt (p i) * Real.sqrt (K i j)) =
            (u i / Real.sqrt (p i)) * Real.sqrt (p i) * K i j := fun i ↦ by
          have hs : Real.sqrt (K i j) * Real.sqrt (K i j) = K i j :=
            Real.mul_self_sqrt (hK_nn i j)
          calc ((u i / Real.sqrt (p i)) * Real.sqrt (K i j)) *
                (Real.sqrt (p i) * Real.sqrt (K i j))
              = (u i / Real.sqrt (p i)) * Real.sqrt (p i) *
                  (Real.sqrt (K i j) * Real.sqrt (K i j)) := by ring
            _ = (u i / Real.sqrt (p i)) * Real.sqrt (p i) * K i j := by rw [hs]
        have hR1 : ∀ i : I,
            ((u i / Real.sqrt (p i)) * Real.sqrt (K i j)) ^ 2 =
            (u i / Real.sqrt (p i)) ^ 2 * K i j := fun i ↦ by
          rw [mul_pow, Real.sq_sqrt (hK_nn i j)]
        have hR2 : ∀ i : I,
            (Real.sqrt (p i) * Real.sqrt (K i j)) ^ 2 =
            Real.sqrt (p i) ^ 2 * K i j := fun i ↦ by
          rw [mul_pow, Real.sq_sqrt (hK_nn i j)]
        simp_rw [hL, hR1, hR2] at h
        exact h
      have hnum : ∑ i : I, (u i / Real.sqrt (p i)) * Real.sqrt (p i) * K i j = uK j := by
        dsimp only [uK]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hsp : Real.sqrt (p i) ≠ 0 := (Real.sqrt_pos.mpr (hp i)).ne'
        field_simp [hsp]
      have hd1 : ∑ i : I, (u i / Real.sqrt (p i)) ^ 2 * K i j =
          ∑ i : I, (u i * u i / p i) * K i j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [div_pow, Real.sq_sqrt (hp i).le, pow_two]
      have hd2 : ∑ i : I, Real.sqrt (p i) ^ 2 * K i j = pK j :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [Real.sq_sqrt (hp i).le]
      rw [hnum, hd1, hd2] at hcs
      have hsq_eq : uK j * uK j = uK j ^ 2 := by ring
      rw [hsq_eq]
      exact (div_le_iff₀ (hpK j)).mpr hcs
    calc simplexFisher pK uK uK
        = ∑ j : J, uK j * uK j / pK j := rfl
      _ ≤ ∑ j : J, ∑ i : I, (u i * u i / p i) * K i j := Finset.sum_le_sum fun j _ ↦ hj_le j
      _ = ∑ i : I, ∑ j : J, (u i * u i / p i) * K i j := Finset.sum_comm
      _ = ∑ i : I, (u i * u i / p i) * ∑ j : J, K i j :=
            Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ i : I, u i * u i / p i := by simp only [hK_row, mul_one]
  · intro e p u v
    dsimp only [simplexFisher]
    exact Fintype.sum_equiv e.symm (fun j ↦ u (e.symm j) * v (e.symm j) / p (e.symm j))
      (fun i ↦ u i * v i / p i) (fun _ ↦ rfl)

end ChentsovMonotonicity

end OptimizationDynamics.RiemannianGeometry
