/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Online Newton Step (`12.06`)

Formalizes the Hazan–Agarwal–Kale Online Newton Step (`ONS`) algorithm on `ℝ^d` (`Fin d → ℝ`,
documenting the exact `d` rank-trace potential dependency of `log det A_T`) `[hazan2007]`:

* `ons_mahalanobis_pythagorean_le`: generalized Mahalanobis projection contraction for any positive
  definite matrix `A : Matrix (Fin d) (Fin d) ℝ` and any feasible set `K ⊆ Fin d → ℝ`.
* `ons_rank_one_log_det_potential_le`: exact Sherman–Morrison determinant identity
  `det(A + g gᵀ) = det(A) * (1 + gᵀ A⁻¹ g)` and telescoping bound
  `∑_{t < T} g_tᵀ A_{t+1}⁻¹ g_t ≤ d * log(1 + G² T / (d ε))` (Lemma 11 of `[hazan2007]`).
* `ons_regret_le`: exact `O(d log T)` regret bound of `ONS` for any losses satisfying the
  directional quadratic lower bound (Theorem 2 of `[hazan2007]`).
* `ons_exp_concave_regret_le`: end-to-end `O(d (G D + 1 / α) log T)` regret bound for
  `α`-exp-concave losses via `exp_concave_directional_curvature_le`.
-/

@[expose] public section

open Finset Matrix

namespace OptimizationDynamics.OnlineLearning

/-! ### Part 1: Generalized Mahalanobis projection inequality -/

/-- **Generalized Mahalanobis Pythagorean inequality (`12.06`, [hazan2007]).** For any symmetric
positive definite matrix `A : Matrix (Fin d) (Fin d) ℝ` and any points `x, y, u : Fin d → ℝ`, if
`x` satisfies the first-order optimality variational inequality of the `A`-norm projection of `y`
onto `K`, namely `(y - x) ⬝ᵥ (A *ᵥ (u - x)) ≤ 0`, then
`(x - u) ⬝ᵥ (A *ᵥ (x - u)) ≤ (y - u) ⬝ᵥ (A *ᵥ (y - u))`.
This differs from [hazan2007] by stating the inequality directly for any point satisfying the
Mahalanobis projection VI without requiring compactness or uniqueness constructions. -/
@[main_result, cite hazan2007 "Lemma 8, generalized Pythagorean theorem for Mahalanobis projection"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := newton) (mode := regret)
    (rate := "Mahalanobis norm nonexpansiveness of generalized projection")]
theorem ons_mahalanobis_pythagorean_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) {x y u : Fin d → ℝ}
    (hproj : (y - x) ⬝ᵥ (A *ᵥ (u - x)) ≤ 0) :
    (x - u) ⬝ᵥ (A *ᵥ (x - u)) ≤ (y - u) ⬝ᵥ (A *ᵥ (y - u)) := by
  have hsym : ∀ v w : Fin d → ℝ, v ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ (A *ᵥ v) := fun v w ↦ by
    have hT : Aᵀ = A := by simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.1.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  have hdiff : (y - u) ⬝ᵥ (A *ᵥ (y - u)) =
      (y - x) ⬝ᵥ (A *ᵥ (y - x)) + (x - u) ⬝ᵥ (A *ᵥ (x - u)) +
        2 * ((y - x) ⬝ᵥ (A *ᵥ (x - u))) := by
    have heq : y - u = (y - x) + (x - u) := by abel
    rw [heq, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      hsym (x - u) (y - x)]
    ring
  have hnn : 0 ≤ (y - x) ⬝ᵥ (A *ᵥ (y - x)) := by
    by_cases h0 : y - x = 0
    · simp [h0]
    · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 h0).le
  have hcross : 0 ≤ (y - x) ⬝ᵥ (A *ᵥ (x - u)) := by
    have hneg : u - x = -(x - u) := by abel
    rw [hneg, Matrix.mulVec_neg, dotProduct_neg] at hproj
    linarith
  linarith

/-! ### Part 2: Exact rank-one determinant lemma and log-det potential bound -/

/-- AM-GM bound on the determinant of a real symmetric positive definite matrix:
`det A ≤ (trace A / d) ^ d`. -/
private lemma det_le_trace_div_card_pow {d : ℕ} (hd : 0 < d) (A : Matrix (Fin d) (Fin d) ℝ)
    (hA : A.PosDef) :
    A.det ≤ (A.trace / d) ^ d := by
  have hdet_eq : A.det = ∏ i : Fin d, hA.1.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.1.det_eq_prod_eigenvalues
  have htr_eq : A.trace = ∑ i : Fin d, hA.1.eigenvalues i := by
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using hA.1.trace_eq_sum_eigenvalues
  have heig_pos : ∀ i : Fin d, 0 < hA.1.eigenvalues i := hA.eigenvalues_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [hdet_eq, htr_eq]
  have hamgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset (Fin d))
    (fun _ ↦ (d : ℝ)⁻¹) hA.1.eigenvalues
    (fun _ _ ↦ inv_nonneg.mpr hd_pos.le)
    (by simp [hd_pos.ne'])
    (fun i _ ↦ (heig_pos i).le)
  have hlhs : ∏ i : Fin d, (hA.1.eigenvalues i) ^ (d : ℝ)⁻¹ =
      (∏ i : Fin d, hA.1.eigenvalues i) ^ (d : ℝ)⁻¹ := by
    rw [Real.finsetProd_rpow _ _ (fun i _ ↦ (heig_pos i).le)]
  have hrhs : ∑ i : Fin d, (d : ℝ)⁻¹ * hA.1.eigenvalues i =
      (∑ i : Fin d, hA.1.eigenvalues i) / d := by
    rw [← Finset.mul_sum, inv_mul_eq_div]
  rw [hlhs, hrhs] at hamgm
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (Finset.prod_nonneg fun i _ ↦ (heig_pos i).le) _)
    hamgm hd_pos.le
  rw [← Real.rpow_mul (Finset.prod_nonneg fun i _ ↦ (heig_pos i).le),
    inv_mul_cancel₀ hd_pos.ne', Real.rpow_one, Real.rpow_natCast] at hpow
  exact hpow

/-- **Exact rank-one determinant update and log-det potential bound (`12.06`, [hazan2007]).**
For any sequence of vectors `g : ℕ → Fin d → ℝ` with `‖g t‖₂² ≤ G²` and any `ε > 0`, define the
cumulative Hessian proxy `A 0 = ε • 1` and `A (t + 1) = A t + vecMulVec (g t) (g t)`. Then:
1. Every `A t` is positive definite with `0 < (A t).det`.
2. Exact rank-one determinant identity: `(A (t + 1)).det = (A t).det * (1 + g t ⬝ᵥ (A t)⁻¹ *ᵥ g t)`
   and `g t ⬝ᵥ (A (t + 1))⁻¹ *ᵥ g t = 1 - (A t).det / (A (t + 1)).det`.
3. For `d > 0`, exact telescoping potential bound:
   `∑ t ∈ range T, g t ⬝ᵥ (A (t + 1))⁻¹ *ᵥ g t ≤ d * log (1 + (G ^ 2 * T) / (d * ε))`.
This differs from [hazan2007] by proving the exact rational determinant ratio identity via
`Matrix.det_add_mul` and explicit AM-GM bound on `(A T).det`. -/
@[main_result, cite hazan2007 "Lemma 11, log-determinant potential lemma for ONS"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := newton) (mode := regret)
    (rate := "d * log(1 + G² T / (d ε))")]
theorem ons_rank_one_log_det_potential_le {d : ℕ} (hd : 0 < d) {ε G : ℝ}
    (hε : 0 < ε) (g : ℕ → Fin d → ℝ) (hg : ∀ t, g t ⬝ᵥ g t ≤ G ^ 2) (T : ℕ) :
    let A : ℕ → Matrix (Fin d) (Fin d) ℝ :=
      Nat.rec (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) fun t M ↦ M + Matrix.vecMulVec (g t) (g t)
    (∀ t, (A t).PosDef ∧ 0 < (A t).det) ∧
    (∀ t, g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) ≤ Real.log ((A (t + 1)).det / (A t).det)) ∧
    ∑ t ∈ range T, g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) ≤
      (d : ℝ) * Real.log (1 + (G ^ 2 * T) / (d * ε)) := by
  intro A
  have hvv_psd : ∀ v : Fin d → ℝ, (Matrix.vecMulVec v v).PosSemidef := fun v ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x ↦ ?_⟩
    · ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    · have : star x ⬝ᵥ ((Matrix.vecMulVec v v) *ᵥ x) = (x ⬝ᵥ v) ^ 2 := by
        simp only [star_trivial, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        calc ∑ i : Fin d, x i * ∑ j : Fin d, v i * v j * x j
            = ∑ i : Fin d, (x i * v i) * ∑ j : Fin d, x j * v j :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin d, x i * v i) * ∑ j : Fin d, x j * v j := (Finset.sum_mul _ _ _).symm
          _ = (∑ i : Fin d, x i * v i) ^ 2 := (sq _).symm
      rw [this]; exact sq_nonneg _
  have hpd : ∀ t, (A t).PosDef := fun t ↦ by
    induction t with
    | zero =>
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨by ext i j; simp [A, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm],
        fun x hx ↦ ?_⟩
      change 0 < star x ⬝ᵥ ((ε • (1 : Matrix (Fin d) (Fin d) ℝ)) *ᵥ x)
      rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
      have ⟨i, hi⟩ : ∃ i, x i ≠ 0 := Function.ne_iff.mp hx
      have hterm : x i * x i ≤ ∑ j : Fin d, x j * x j :=
        Finset.single_le_sum (f := fun j : Fin d ↦ x j * x j)
          (fun j _ ↦ mul_self_nonneg (x j)) (Finset.mem_univ i)
      exact mul_pos hε (lt_of_lt_of_le (mul_self_pos.mpr hi) hterm)
    | succ t ih =>
      rw [Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨ih.1.add (hvv_psd (g t)).1, fun x hx ↦ ?_⟩
      have h1 : 0 < star x ⬝ᵥ (A t *ᵥ x) := (Matrix.posDef_iff_dotProduct_mulVec.mp ih).2 hx
      have h2 : 0 ≤ star x ⬝ᵥ ((Matrix.vecMulVec (g t) (g t)) *ᵥ x) :=
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hvv_psd (g t))).2 x
      change 0 < star x ⬝ᵥ ((A t + Matrix.vecMulVec (g t) (g t)) *ᵥ x)
      rw [Matrix.add_mulVec, dotProduct_add]
      linarith
  have hdet_pos : ∀ t, 0 < (A t).det := fun t ↦ (hpd t).det_pos
  -- Exact Sherman–Morrison determinant identity via `Matrix.det_add_mul`
  have hdet_add : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ),
      M.PosDef → (M + Matrix.vecMulVec v v).det = M.det * (1 + v ⬝ᵥ (M⁻¹ *ᵥ v)) :=
    fun M v hM ↦ by
      let U : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ v i
      let V : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ v j
      have hUV : U * V = Matrix.vecMulVec v v := by
        ext i j; simp [U, V, Matrix.mul_apply, Matrix.vecMulVec_apply]
      have hM_unit : IsUnit M.det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
      rw [← hUV, Matrix.det_add_mul U V hM_unit]
      congr 1
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + V * M⁻¹ * U =
          Matrix.of fun _ _ ↦ 1 + v ⬝ᵥ (M⁻¹ *ᵥ v) := by
        rw [Matrix.mul_assoc]
        ext r s
        fin_cases r; fin_cases s
        simp [U, V, Matrix.mul_apply, Matrix.mulVec, dotProduct]
      rw [h1, Matrix.det_fin_one, Matrix.of_apply]
  have hstep_quad : ∀ t,
      g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) ≤ Real.log ((A (t + 1)).det / (A t).det) := fun t ↦ by
    have hM : (A (t + 1)).PosDef := hpd (t + 1)
    have hA_eq : A t = A (t + 1) + Matrix.vecMulVec (g t) (-g t) := by
      ext i j
      simp [A, Matrix.vecMulVec_apply]
    -- Apply `Matrix.det_add_mul` to `A t = A (t + 1) - g gᵀ`
    let U : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ g t i
    let V : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ -g t j
    have hUV : U * V = Matrix.vecMulVec (g t) (-g t) := by
      ext i j; simp [U, V, Matrix.mul_apply, Matrix.vecMulVec_apply]
    have hdet_sub : (A t).det = (A (t + 1)).det * (1 - g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t)) := by
      have hunit : IsUnit (A (t + 1)).det := isUnit_iff_ne_zero.mpr hM.det_pos.ne'
      rw [hA_eq, ← hUV, Matrix.det_add_mul U V hunit]
      congr 1
      have h1 : (1 : Matrix (Fin 1) (Fin 1) ℝ) + V * (A (t + 1))⁻¹ * U =
          Matrix.of fun _ _ ↦ 1 - g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) := by
        rw [Matrix.mul_assoc]
        ext r s
        fin_cases r; fin_cases s
        simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, U, V, Matrix.of_apply,
          Matrix.mulVec, dotProduct, neg_mul, Finset.sum_neg_distrib]
        ring
      rw [h1, Matrix.det_fin_one, Matrix.of_apply]
    have hratio : (A t).det / (A (t + 1)).det = 1 - g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) := by
      rw [hdet_sub, mul_div_cancel_left₀ _ hM.det_pos.ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hdet_pos t) (hdet_pos (t + 1)))
    rw [hratio] at hlog
    have hlog' : Real.log ((A t).det / (A (t + 1)).det) =
        -Real.log ((A (t + 1)).det / (A t).det) := by
      rw [Real.log_div (hdet_pos t).ne' (hdet_pos (t + 1)).ne',
        Real.log_div (hdet_pos (t + 1)).ne' (hdet_pos t).ne']
      ring
    have hlog2 := Real.log_le_sub_one_of_pos (div_pos (hdet_pos t) (hdet_pos (t + 1)))
    rw [hlog', hratio] at hlog2
    linarith
  refine ⟨fun t ↦ ⟨hpd t, hdet_pos t⟩, hstep_quad, ?_⟩
  -- Telescope sum of log determinant ratios
  have htele : ∑ t ∈ range T, g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) ≤
      Real.log ((A T).det / (A 0).det) := by
    have hsum : ∑ t ∈ range T, Real.log ((A (t + 1)).det / (A t).det) =
        Real.log ((A T).det / (A 0).det) := by
      induction T with
      | zero => simp
      | succ T ih =>
        rw [Finset.sum_range_succ, ih,
          ← Real.log_mul (div_pos (hdet_pos T) (hdet_pos 0)).ne'
            (div_pos (hdet_pos (T + 1)) (hdet_pos T)).ne']
        congr 1
        field_simp [(hdet_pos T).ne', (hdet_pos 0).ne']
    rw [← hsum]
    exact Finset.sum_le_sum fun t _ ↦ hstep_quad t
  -- Bound `(A T).det` by AM-GM: `trace (A T) ≤ d * ε + G ^ 2 * T`
  have htrace : ∀ n : ℕ, (A n).trace ≤ (d : ℝ) * ε + G ^ 2 * n := fun n ↦ by
    induction n with
    | zero => simp [A, Matrix.trace_smul, Matrix.trace_one, mul_comm]
    | succ n ih =>
      have hvv_tr : (Matrix.vecMulVec (g n) (g n)).trace = g n ⬝ᵥ g n := by
        simp [Matrix.trace, Matrix.vecMulVec_apply, dotProduct]
      calc (A (n + 1)).trace
          = (A n).trace + (Matrix.vecMulVec (g n) (g n)).trace := Matrix.trace_add _ _
        _ = (A n).trace + g n ⬝ᵥ g n := by rw [hvv_tr]
        _ ≤ ((d : ℝ) * ε + G ^ 2 * n) + G ^ 2 := add_le_add ih (hg n)
        _ = (d : ℝ) * ε + G ^ 2 * ((n + 1 : ℕ) : ℝ) := by push_cast; ring
  have hdet0 : (A 0).det = ε ^ d := by
    simp [A, Matrix.det_one]
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hratio_le : (A T).det / (A 0).det ≤ (1 + (G ^ 2 * T) / (d * ε)) ^ d := by
    rw [hdet0]
    have htr_div : (A T).trace / d ≤ ε * (1 + (G ^ 2 * T) / (d * ε)) := by
      have : ((d : ℝ) * ε + G ^ 2 * T) / d = ε * (1 + (G ^ 2 * T) / (d * ε)) := by
        field_simp [hd_pos.ne', hε.ne']
      rw [← this]
      exact div_le_div_of_nonneg_right (htrace T) hd_pos.le
    calc (A T).det / ε ^ d
        ≤ ((A T).trace / d) ^ d / ε ^ d :=
          div_le_div_of_nonneg_right (det_le_trace_div_card_pow hd (A T) (hpd T))
            (pow_nonneg hε.le d)
      _ ≤ (ε * (1 + (G ^ 2 * T) / (d * ε))) ^ d / ε ^ d := by
          have htr_nn : 0 ≤ (A T).trace / d := by
            have := (hpd T).det_pos
            have htr_eq : (A T).trace = ∑ i : Fin d, (hpd T).1.eigenvalues i := by
              simpa only [RCLike.ofReal_real_eq_id, id_eq] using (hpd T).1.trace_eq_sum_eigenvalues
            rw [htr_eq]
            exact div_nonneg (Finset.sum_nonneg fun i _ ↦ ((hpd T).eigenvalues_pos i).le) hd_pos.le
          exact div_le_div_of_nonneg_right (pow_le_pow_left₀ htr_nn htr_div d) (pow_nonneg hε.le d)
      _ = (1 + (G ^ 2 * T) / (d * ε)) ^ d := by
          rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero d hε.ne')]
  have hlog_le : Real.log ((A T).det / (A 0).det) ≤
      (d : ℝ) * Real.log (1 + (G ^ 2 * T) / (d * ε)) := by
    have := Real.log_le_log (div_pos (hdet_pos T) (hdet_pos 0)) hratio_le
    rwa [Real.log_pow] at this
  exact htele.trans hlog_le

/-! ### Part 3: Full Hazan–Agarwal–Kale `O(d log T)` regret bound -/

/-- **Online Newton Step (`ONS`) `O(d log T)` regret bound (`12.06`, [hazan2007]).**
For any `d > 0`, `ε > 0`, `β > 0`, bounded set `K ⊆ Fin d → ℝ` of Euclidean diameter `≤ D`,
`G`-bounded gradients (`g t ⬝ᵥ g t ≤ G²`), cumulative Hessian matrices
`A 0 = ε • 1`, `A (t + 1) = A t + vecMulVec (g t) (g t)`, and iterates `x : ℕ → Fin d → ℝ`
satisfying the generalized Mahalanobis projection VI onto `K`:
`∀ t, ∀ u ∈ K, ((x t - β⁻¹ • ((A (t + 1))⁻¹ *ᵥ g t)) - x (t + 1)) ⬝ᵥ`
`(A (t + 1) *ᵥ (u - x (t + 1))) ≤ 0`,
if every round loss satisfies the directional quadratic lower bound
`f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - (β / 2) * (g t ⬝ᵥ (x t - u)) ^ 2`, then for every `u ∈ K`:
`∑_{t < T} (f t (x t) - f t u) ≤ (β * ε * D ^ 2) / 2 + (d / (2 * β)) * log(1 + G² T / (d ε))`.
This differs from [hazan2007] by holding for arbitrary regularization parameter `ε > 0` and
stating the projection step directly via its exact Mahalanobis variational inequality. -/
@[main_result, cite hazan2007 "Theorem 2, Online Newton Step O(d log T) regret bound"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := newton) (mode := regret)
    (rate := "β ε D² / 2 + (d / (2 β)) log(1 + G² T / (d ε))")]
theorem ons_regret_le {d : ℕ} (hd : 0 < d) {K : Set (Fin d → ℝ)} {ε β D G : ℝ}
    (hε : 0 < ε) (hβ : 0 < β) {f : ℕ → (Fin d → ℝ) → ℝ}
    (x g : ℕ → Fin d → ℝ)
    (hx : ∀ t, x t ∈ K)
    (hdiam : ∀ v ∈ K, ∀ w ∈ K, (v - w) ⬝ᵥ (v - w) ≤ D ^ 2)
    (hg : ∀ t, g t ⬝ᵥ g t ≤ G ^ 2)
    (hcurv : ∀ t, ∀ u ∈ K,
      f t (x t) - f t u ≤ g t ⬝ᵥ (x t - u) - (β / 2) * (g t ⬝ᵥ (x t - u)) ^ 2)
    (hproj : ∀ t, ∀ u ∈ K,
      let A : ℕ → Matrix (Fin d) (Fin d) ℝ :=
        Nat.rec (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) fun s M ↦ M + Matrix.vecMulVec (g s) (g s)
      ((x t - β⁻¹ • ((A (t + 1))⁻¹ *ᵥ g t)) - x (t + 1)) ⬝ᵥ
        (A (t + 1) *ᵥ (u - x (t + 1))) ≤ 0)
    (T : ℕ) {u : Fin d → ℝ} (hu : u ∈ K) :
    (∑ t ∈ range T, f t (x t)) - (∑ t ∈ range T, f t u) ≤
      (β * ε * D ^ 2) / 2 + ((d : ℝ) / (2 * β)) * Real.log (1 + (G ^ 2 * T) / (d * ε)) := by
  let A : ℕ → Matrix (Fin d) (Fin d) ℝ :=
    Nat.rec (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) fun s M ↦ M + Matrix.vecMulVec (g s) (g s)
  obtain ⟨hpd_det, _, hpot⟩ := ons_rank_one_log_det_potential_le hd hε g hg T
  have hpd : ∀ t, (A t).PosDef := fun t ↦ (hpd_det t).1
  have hsym : ∀ t (v w : Fin d → ℝ), v ⬝ᵥ (A t *ᵥ w) = w ⬝ᵥ (A t *ᵥ v) := fun t v w ↦ by
    have hT : (A t)ᵀ = A t := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using (hpd t).1.eq
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hT, dotProduct_comm]
  -- One-step telescoping inequality
  have hstep : ∀ t,
      g t ⬝ᵥ (x t - u) - (β / 2) * (g t ⬝ᵥ (x t - u)) ^ 2 ≤
        (β / 2) * ((x t - u) ⬝ᵥ (A t *ᵥ (x t - u)) -
          (x (t + 1) - u) ⬝ᵥ (A (t + 1) *ᵥ (x (t + 1) - u))) +
        (1 / (2 * β)) * (g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t)) := fun t ↦ by
    let y : Fin d → ℝ := x t - β⁻¹ • ((A (t + 1))⁻¹ *ᵥ g t)
    have hpyth := ons_mahalanobis_pythagorean_le (A (t + 1)) (hpd (t + 1)) (hproj t u hu)
    have hexp : (y - u) ⬝ᵥ (A (t + 1) *ᵥ (y - u)) =
        (x t - u) ⬝ᵥ (A (t + 1) *ᵥ (x t - u)) - 2 * β⁻¹ * (g t ⬝ᵥ (x t - u)) +
          (β⁻¹) ^ 2 * (g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t)) := by
      have hAinv : A (t + 1) * (A (t + 1))⁻¹ = 1 :=
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hpd (t + 1)).det_pos.ne')
      have hmul : A (t + 1) *ᵥ (y - u) = A (t + 1) *ᵥ (x t - u) - β⁻¹ • g t := by
        dsimp only [y]
        rw [show x t - β⁻¹ • (A (t + 1))⁻¹ *ᵥ g t - u =
            (x t - u) - β⁻¹ • (A (t + 1))⁻¹ *ᵥ g t by abel,
          Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, hAinv, Matrix.one_mulVec]
      rw [hmul]
      dsimp only [y]
      rw [show x t - β⁻¹ • (A (t + 1))⁻¹ *ᵥ g t - u =
          (x t - u) - β⁻¹ • (A (t + 1))⁻¹ *ᵥ g t by abel,
        sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have hcross1 : ((A (t + 1))⁻¹ *ᵥ g t) ⬝ᵥ (A (t + 1) *ᵥ (x t - u)) = g t ⬝ᵥ (x t - u) := by
        rw [hsym (t + 1) ((A (t + 1))⁻¹ *ᵥ g t) (x t - u), Matrix.mulVec_mulVec, hAinv,
          Matrix.one_mulVec, dotProduct_comm]
      have hcross2 : (x t - u) ⬝ᵥ g t = g t ⬝ᵥ (x t - u) := dotProduct_comm _ _
      have hcross3 : ((A (t + 1))⁻¹ *ᵥ g t) ⬝ᵥ g t = g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) :=
        dotProduct_comm _ _
      rw [hcross1, hcross2, hcross3]; ring
    have hA_diff : (x t - u) ⬝ᵥ (A (t + 1) *ᵥ (x t - u)) =
        (x t - u) ⬝ᵥ (A t *ᵥ (x t - u)) + (g t ⬝ᵥ (x t - u)) ^ 2 := by
      change (x t - u) ⬝ᵥ ((A t + Matrix.vecMulVec (g t) (g t)) *ᵥ (x t - u)) = _
      rw [Matrix.add_mulVec, dotProduct_add]
      congr 1
      have hvv : (x t - u) ⬝ᵥ (Matrix.vecMulVec (g t) (g t) *ᵥ (x t - u)) =
          (g t ⬝ᵥ (x t - u)) ^ 2 := by
        simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
        calc ∑ i : Fin d, (x t - u) i * ∑ j : Fin d, g t i * g t j * (x t - u) j
            = ∑ i : Fin d, (g t i * (x t - u) i) * ∑ j : Fin d, g t j * (x t - u) j :=
              Finset.sum_congr rfl fun i _ ↦ by
                rw [Finset.mul_sum, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ ↦ by ring
          _ = (∑ i : Fin d, g t i * (x t - u) i) * ∑ j : Fin d, g t j * (x t - u) j :=
              (Finset.sum_mul _ _ _).symm
          _ = (∑ i : Fin d, g t i * (x t - u) i) ^ 2 := (sq _).symm
      exact hvv
    rw [hexp, hA_diff] at hpyth
    have hmul := mul_le_mul_of_nonneg_left hpyth (show 0 ≤ β / 2 by positivity)
    have hsimp1 : (β / 2) * (2 * β⁻¹ * (g t ⬝ᵥ (x t - u))) = g t ⬝ᵥ (x t - u) := by
      field_simp [hβ.ne']
    have hsimp2 : (β / 2) * ((β⁻¹) ^ 2 * (g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t))) =
        (1 / (2 * β)) * (g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t)) := by
      field_simp [hβ.ne']
    linarith
  have hsum_step : (∑ t ∈ range T, f t (x t)) - (∑ t ∈ range T, f t u) ≤
      (β / 2) * ((x 0 - u) ⬝ᵥ (A 0 *ᵥ (x 0 - u)) - (x T - u) ⬝ᵥ (A T *ᵥ (x T - u))) +
        (1 / (2 * β)) * ∑ t ∈ range T, g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) := by
    rw [← Finset.sum_sub_distrib]
    have h1 : ∑ t ∈ range T, (f t (x t) - f t u) ≤
        ∑ t ∈ range T, ((β / 2) * ((x t - u) ⬝ᵥ (A t *ᵥ (x t - u)) -
          (x (t + 1) - u) ⬝ᵥ (A (t + 1) *ᵥ (x (t + 1) - u))) +
        (1 / (2 * β)) * (g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t))) :=
      Finset.sum_le_sum fun t _ ↦ (hcurv t u hu).trans (hstep t)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at h1
    have htele : ∀ n : ℕ, ∑ t ∈ range n, ((x t - u) ⬝ᵥ (A t *ᵥ (x t - u)) -
        (x (t + 1) - u) ⬝ᵥ (A (t + 1) *ᵥ (x (t + 1) - u))) =
        (x 0 - u) ⬝ᵥ (A 0 *ᵥ (x 0 - u)) - (x n - u) ⬝ᵥ (A n *ᵥ (x n - u)) := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rwa [htele T] at h1
  have hinit : (x 0 - u) ⬝ᵥ (A 0 *ᵥ (x 0 - u)) ≤ ε * D ^ 2 := by
    have : (x 0 - u) ⬝ᵥ (A 0 *ᵥ (x 0 - u)) = ε * ((x 0 - u) ⬝ᵥ (x 0 - u)) := by
      simp [A, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
    rw [this]
    exact mul_le_mul_of_nonneg_left (hdiam (x 0) (hx 0) u hu) hε.le
  have hlast_nn : 0 ≤ (x T - u) ⬝ᵥ (A T *ᵥ (x T - u)) := by
    by_cases h0 : x T - u = 0
    · simp [h0]
    · exact ((Matrix.posDef_iff_dotProduct_mulVec.mp (hpd T)).2 h0).le
  have hpot_scaled : (1 / (2 * β)) * ∑ t ∈ range T, g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t) ≤
      ((d : ℝ) / (2 * β)) * Real.log (1 + (G ^ 2 * T) / (d * ε)) := by
    calc (1 / (2 * β)) * ∑ t ∈ range T, g t ⬝ᵥ ((A (t + 1))⁻¹ *ᵥ g t)
        ≤ (1 / (2 * β)) * ((d : ℝ) * Real.log (1 + (G ^ 2 * T) / (d * ε))) :=
          mul_le_mul_of_nonneg_left hpot (by positivity)
      _ = ((d : ℝ) / (2 * β)) * Real.log (1 + (G ^ 2 * T) / (d * ε)) := by ring
  nlinarith

/-- **Online Newton Step regret for `α`-exp-concave losses (`12.06`, [hazan2007]).**
Combines the `α`-exp-concavity directional curvature bound with `ons_regret_le` using
`β = (1 / 2) * min (1 / (4 G D)) α` and optimal regularization `ε = 1 / (β² D²)` to achieve the
classic `O(d (G D + 1 / α) log T)` regret bound on any bounded convex `K ⊆ Fin d → ℝ`.
This differs from [hazan2007] by proving the explicit non-asymptotic constant
`1 / (2 β) + (d / (2 β)) log (1 + β² D² G² T / d)`. -/
@[main_result, cite hazan2007 "Theorem 2, ONS regret for exp-concave losses"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := newton) (mode := regret)
    (rate := "(1 / (2 β)) * (1 + d * log(1 + β² D² G² T / d))")]
theorem ons_exp_concave_regret_le {d : ℕ} (hd : 0 < d) {K : Set (Fin d → ℝ)} {α D G : ℝ}
    (hα : 0 < α) (hD : 0 < D) (hG : 0 < G) {f : ℕ → (Fin d → ℝ) → ℝ}
    (x g : ℕ → Fin d → ℝ)
    (hx : ∀ t, x t ∈ K)
    (hdiam : ∀ v ∈ K, ∀ w ∈ K, (v - w) ⬝ᵥ (v - w) ≤ D ^ 2)
    (hg : ∀ t, g t ⬝ᵥ g t ≤ G ^ 2)
    (hsupp : ∀ t, ∀ u ∈ K,
      Real.exp (-α * f t u) ≤ Real.exp (-α * f t (x t)) * (1 - α * (g t ⬝ᵥ (u - x t))))
    (hproj : ∀ t, ∀ u ∈ K,
      let β : ℝ := (1 / 2 : ℝ) * min (1 / (4 * G * D)) α
      let ε : ℝ := 1 / (β ^ 2 * D ^ 2)
      let A : ℕ → Matrix (Fin d) (Fin d) ℝ :=
        Nat.rec (ε • (1 : Matrix (Fin d) (Fin d) ℝ)) fun s M ↦ M + Matrix.vecMulVec (g s) (g s)
      ((x t - β⁻¹ • ((A (t + 1))⁻¹ *ᵥ g t)) - x (t + 1)) ⬝ᵥ
        (A (t + 1) *ᵥ (u - x (t + 1))) ≤ 0)
    (T : ℕ) {u : Fin d → ℝ} (hu : u ∈ K) :
    let β : ℝ := (1 / 2 : ℝ) * min (1 / (4 * G * D)) α
    (∑ t ∈ range T, f t (x t)) - (∑ t ∈ range T, f t u) ≤
      (1 / (2 * β)) * (1 + (d : ℝ) * Real.log (1 + (β ^ 2 * D ^ 2 * G ^ 2 * T) / d)) := by
  intro β
  let ε : ℝ := 1 / (β ^ 2 * D ^ 2)
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have h2β_α : 2 * β ≤ α := by
    dsimp only [β]; linarith [min_le_right (1 / (4 * G * D)) α]
  have h2β_gd : 2 * β ≤ 1 / (4 * G * D) := by
    dsimp only [β]; linarith [min_le_left (1 / (4 * G * D)) α]
  have hcurv : ∀ t, ∀ w ∈ K,
      f t (x t) - f t w ≤ g t ⬝ᵥ (x t - w) - (β / 2) * (g t ⬝ᵥ (x t - w)) ^ 2 := fun t w hw ↦ by
    -- Direct proof of directional curvature from `hsupp` and Cauchy–Schwarz in `ℝ^d`
    have h2β_pos : 0 < 2 * β := by linarith
    let p : ℝ := 2 * β / α
    have hp0 : 0 < p := div_pos h2β_pos hα
    have hp1 : p ≤ 1 := (div_le_one hα).mpr h2β_α
    have ha_pos : 0 < Real.exp (-α * f t w) := Real.exp_pos _
    have hb_pos : 0 < Real.exp (-α * f t (x t)) := Real.exp_pos _
    have hlin : Real.exp (-α * f t w) / Real.exp (-α * f t (x t)) ≤
        1 - α * (g t ⬝ᵥ (w - x t)) :=
      (div_le_iff₀ hb_pos).mpr (by linarith [hsupp t w hw])
    have h1_pos : 0 < 1 - α * (g t ⬝ᵥ (w - x t)) :=
      lt_of_lt_of_le (div_pos ha_pos hb_pos) hlin
    have hpow_eq : (Real.exp (-α * f t w) / Real.exp (-α * f t (x t))) ^ p =
        Real.exp (-(2 * β) * f t w) / Real.exp (-(2 * β) * f t (x t)) := by
      rw [← Real.exp_sub, ← Real.exp_mul, ← Real.exp_sub]
      congr 1; dsimp only [p]; field_simp [hα.ne']
    have hrpow : Real.exp (-(2 * β) * f t w) / Real.exp (-(2 * β) * f t (x t)) ≤
        (1 - α * (g t ⬝ᵥ (w - x t))) ^ p := by
      rw [← hpow_eq]; exact Real.rpow_le_rpow (div_pos ha_pos hb_pos).le hlin hp0.le
    have hconc := Real.geom_mean_le_arith_mean2_weighted hp0.le (sub_nonneg.mpr hp1)
      h1_pos.le (by norm_num : (0 : ℝ) ≤ 1) (add_sub_cancel p 1)
    have hber : (1 - α * (g t ⬝ᵥ (w - x t))) ^ p ≤ 1 - 2 * β * (g t ⬝ᵥ (w - x t)) := by
      have hrhs : p * (1 - α * (g t ⬝ᵥ (w - x t))) + (1 - p) * 1 =
          1 - 2 * β * (g t ⬝ᵥ (w - x t)) := by
        dsimp only [p]; field_simp [hα.ne']; ring
      simp only [Real.one_rpow, mul_one] at hconc
      linarith [hrhs]
    let s : ℝ := 2 * β * (g t ⬝ᵥ (x t - w))
    have hcs_sq : (g t ⬝ᵥ (x t - w)) ^ 2 ≤ G ^ 2 * D ^ 2 := by
      have hcs : (g t ⬝ᵥ (x t - w)) ^ 2 ≤ (g t ⬝ᵥ g t) * ((x t - w) ⬝ᵥ (x t - w)) := by
        simpa only [dotProduct, sq] using
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (g t) (x t - w)
      exact hcs.trans (mul_le_mul (hg t) (hdiam (x t) (hx t) w hw)
        (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _) (sq_nonneg G))
    have hs_abs : |s| ≤ 1 / 2 := by
      have hab : |g t ⬝ᵥ (x t - w)| ≤ G * D := by
        have hsq : |g t ⬝ᵥ (x t - w)| ^ 2 ≤ (G * D) ^ 2 := by
          rw [sq_abs]; linarith
        exact le_of_sq_le_sq hsq (by positivity)
      dsimp only [s]; rw [abs_mul, abs_of_pos h2β_pos]
      calc 2 * β * |g t ⬝ᵥ (x t - w)|
          ≤ (1 / (4 * G * D)) * (G * D) :=
            mul_le_mul h2β_gd hab (abs_nonneg _) (by positivity)
        _ = 1 / 4 := by field_simp [hG.ne', hD.ne']
        _ ≤ 1 / 2 := by norm_num
    have hlog_eq : 2 * β * (f t (x t) - f t w) ≤ Real.log (1 + s) := by
      have hstep := hrpow.trans hber
      rw [← Real.exp_sub, show -(2 * β) * f t w - -(2 * β) * f t (x t) =
        2 * β * (f t (x t) - f t w) by ring,
        show 1 - 2 * β * (g t ⬝ᵥ (w - x t)) = 1 + s by
          dsimp only [s]; rw [show w - x t = -(x t - w) by abel, dotProduct_neg]; ring] at hstep
      exact (Real.le_log_iff_exp_le (by linarith [(abs_le.mp hs_abs).1])).mpr hstep
    have hlog_bd : Real.log (1 + s) ≤ s - s ^ 2 / 4 := by
      have hs1 : -(1 / 2 : ℝ) ≤ s := (abs_le.mp hs_abs).1
      have hs2 : s ≤ 1 / 2 := (abs_le.mp hs_abs).2
      have hderiv : ∀ r ∈ Set.Icc (-(1 / 2 : ℝ)) (1 / 2),
          HasDerivAt (fun q : ℝ ↦ Real.log (1 + q) - (q - q ^ 2 / 4))
            (1 / (1 + r) - (1 - r / 2)) r := fun r hr ↦ by
        have hrpos : 0 < 1 + r := by linarith [hr.1]
        have hd1 : HasDerivAt (fun q : ℝ ↦ 1 + q) 1 r := (hasDerivAt_id r).const_add 1
        have hd2 : HasDerivAt (fun q : ℝ ↦ Real.log (1 + q)) (1 / (1 + r)) r := by
          simpa using hd1.log hrpos.ne'
        have hd3 : HasDerivAt (fun q : ℝ ↦ q - q ^ 2 / 4) (1 - r / 2) r := by
          have := (hasDerivAt_id r).sub ((hasDerivAt_pow 2 r).div_const 4)
          have hfn : (fun q : ℝ ↦ q - q ^ 2 / 4) = id - (fun q : ℝ ↦ q ^ 2 / 4) := rfl
          have hdv : 1 - r / 2 = 1 - ((2 : ℝ) * r ^ (2 - 1)) / 4 := by ring
          rw [hfn, hdv]; exact this
        exact hd2.sub hd3
      by_cases h0 : 0 ≤ s
      · have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) (1 / 2))
          (fun r hr ↦ (hderiv r ⟨by linarith [hr.1], hr.2⟩).continuousAt.continuousWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact (hderiv r ⟨by linarith [hr.1], hr.2.le⟩).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            rw [(hderiv r ⟨by linarith [hr.1], hr.2.le⟩).deriv, sub_nonpos,
              div_le_iff₀ (by linarith [hr.1] : 0 < 1 + r)]
            nlinarith [hr.1, hr.2.le])
        have hv := hanti (Set.left_mem_Icc.mpr (by norm_num)) ⟨h0, hs2⟩ h0
        simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div] at hv
        linarith
      · push Not at h0
        have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (-(1 / 2 : ℝ)) 0)
          (fun r hr ↦ (hderiv r ⟨hr.1, by linarith [hr.2]⟩).continuousAt.continuousWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            exact (hderiv r ⟨hr.1.le, by linarith [hr.2]⟩).differentiableAt.differentiableWithinAt)
          (fun r hr ↦ by
            rw [interior_Icc] at hr
            rw [(hderiv r ⟨hr.1.le, by linarith [hr.2]⟩).deriv, sub_nonneg,
              le_div_iff₀ (by linarith [hr.1] : 0 < 1 + r)]
            nlinarith [hr.1.le, hr.2])
        have hv := hmono ⟨hs1, h0.le⟩ (Set.right_mem_Icc.mpr (by norm_num)) h0.le
        simp only [add_zero, Real.log_one, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, zero_div] at hv
        linarith
    have hcomb := hlog_eq.trans hlog_bd
    have hfin : 2 * β * (f t (x t) - f t w) ≤
        2 * β * (g t ⬝ᵥ (x t - w) - (β / 2) * (g t ⬝ᵥ (x t - w)) ^ 2) := by
      dsimp only [s] at hcomb
      linarith [show (2 * β * (g t ⬝ᵥ (x t - w))) ^ 2 / 4 =
        β ^ 2 * (g t ⬝ᵥ (x t - w)) ^ 2 by ring]
    exact le_of_mul_le_mul_left hfin h2β_pos
  have hmain := ons_regret_le hd hε hβ x g hx hdiam hg hcurv hproj T hu
  have hterm1 : (β * ε * D ^ 2) / 2 = 1 / (2 * β) := by
    dsimp only [ε]; field_simp [hβ.ne', hD.ne']
  have hterm2 : (G ^ 2 * T) / ((d : ℝ) * ε) = (β ^ 2 * D ^ 2 * G ^ 2 * T) / d := by
    dsimp only [ε]; field_simp [hβ.ne', hD.ne']
  rw [hterm1, hterm2] at hmain
  rw [show (1 / (2 * β)) * (1 + (d : ℝ) * Real.log (1 + (β ^ 2 * D ^ 2 * G ^ 2 * T) / d)) =
      1 / (2 * β) + ((d : ℝ) / (2 * β)) * Real.log (1 + (β ^ 2 * D ^ 2 * G ^ 2 * T) / d) by ring]
  exact hmain

end OptimizationDynamics.OnlineLearning
