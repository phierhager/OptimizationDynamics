/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Martingale.VectorSelfNormalized
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Linear stochastic bandits: elliptical potential and OFUL / LinUCB regret (`12.15`)

This module formalizes **Abbasi-Yadkori–Pál–Szepesvári (2011) Theorem 2 & Theorem 3**
[abbasiyadkori2011] for linear stochastic bandits on arbitrary compact action sets `A ⊆ ℝ^d`
(`Fin d → ℝ`, explicit dimension dependence `d` documented as required by the self-normalized
log-determinant potential), reusing `outerProd`, `ridgeGram`, `ridgeGram_posDef`,
`posDef_det_le_trace_div_pow`, and `abbasi_yadkori_vector_self_normalized` directly from
`VectorSelfNormalized.lean` without duplication:

1. **Elliptical potential lemma (`elliptical_potential_lemma`, `[abbasiyadkori2011]`)**:
   For any `x : ℕ → Fin d → ℝ` with `‖x_t‖₂² ≤ L²` and `λ₀ > 0`, letting `V_t = ridgeGram λ₀ x t`:
   `∑_{t<T} min 1 (x_tᵀ V_t⁻¹ x_t) ≤ 2 * log (det V_T / λ₀^d)
     ≤ 2 * d * log (1 + T * L² / (d * λ₀))`.
2. **OFUL confidence ellipsoid (`oful_confidence_ellipsoid_contains_true`, `[abbasiyadkori2011]`)**:
   On an actual sequential probability space `(Ω, mΩ, μ, ℱ)` with predictable actions `X_k` and
   conditionally `R`-sub-Gaussian scalar noise `ξ_k`, the ridge estimator
   `θ̂_t = V_t⁻¹ ∑_{k<t} Y_k X_k`
   satisfies `‖θ̂_t - θ*‖_{V_t} ≤ √λ₀ * S + R * √(2 * log(√(det V_t / λ₀^d) / δ))` simultaneously
   for all `t` with probability at least `1 - δ`.
3. **Deterministic OFUL regret bound (`oful_regret_le_on_good_event`, `[abbasiyadkori2011]`)**:
   On the good event where `θ* ∈ C_t` for all `t < T` and `X_t` maximizes the UCB over `A`,
   `∑_{t<T} ⟨x_t^* - X_t, θ*⟩ ≤ 2 * β_T * √(2 * d * T * log(1 + T * L² / (d * λ₀)))`.
4. **End-to-end high-probability `O(d √T log T)` OFUL regret (`oful_high_prob_regret_le`,
   `[abbasiyadkori2011]`)**: Combines (2) and (3) directly on any filtered probability space.
-/

@[expose] public section

open Finset Matrix MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators Matrix

namespace OptimizationDynamics.OnlineLearning

section EllipticalPotential

/-- Matrix determinant lemma for a rank-one update of a positive definite real matrix:
`det (V + x xᵀ) = det V * (1 + xᵀ V⁻¹ x)`. -/
@[folklore, nolint taxonomy]
theorem posDef_det_add_outerProd {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (x : Fin d → ℝ) :
    (V + outerProd x).det = V.det * (1 + x ⬝ᵥ V⁻¹.mulVec x) := by
  have hV_unit : IsUnit V.det := hV.det_pos.ne'.isUnit
  have hfactor : V + outerProd x = V * (1 + V⁻¹ * outerProd x) := by
    rw [mul_add, mul_one, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv V hV_unit, one_mul]
  rw [hfactor, Matrix.det_mul]
  congr 1
  -- Write V⁻¹ * outerProd x = u * vᵀ with u = V⁻¹ x, v = x, and apply det(1 + u vᵀ) = 1 + vᵀ u.
  let u : Matrix (Fin d) (Fin 1) ℝ := Matrix.of fun i _ ↦ (V⁻¹.mulVec x) i
  let v : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ x j
  have huv : V⁻¹ * outerProd x = u * v := by
    ext i j
    simp only [Matrix.mul_apply, u, v, outerProd, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.mulVec, dotProduct]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [huv, Matrix.det_one_add_mul_comm u v]
  simp only [Matrix.det_unique, Fin.default_eq_zero, Matrix.add_apply, Matrix.one_apply_eq,
    Matrix.mul_apply, u, v, Matrix.of_apply, dotProduct]

/-- Elementary inequality `min 1 u ≤ 2 * log (1 + u)` for all `u ≥ 0`. -/
@[folklore, nolint taxonomy]
theorem min_one_le_two_mul_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    min 1 u ≤ 2 * Real.log (1 + u) := by
  by_cases h1 : u ≤ 1
  · rw [min_eq_right h1]
    have hexp : Real.exp (u / 2) ≤ 1 + u := by
      -- For u ∈ [0, 1], exp(u/2) ≤ 1 + (exp(1/2) - 1) * u ≤ 1 + u since exp(1/2) ≤ 2 (e ≤ 4).
      have hconv := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (1 / 2 : ℝ))
        (sub_nonneg.mpr h1) hu (by ring : 1 - u + u = 1)
      simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
      have hhalf : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he4 : Real.exp 1 < 4 := by
          linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have harg : u * (1 / 2 : ℝ) = u / 2 := by ring
      rw [harg] at hconv
      nlinarith
    have hlog := Real.log_le_log (Real.exp_pos _) hexp
    rw [Real.log_exp] at hlog
    linarith
  · push Not at h1
    rw [min_eq_left h1.le]
    have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
      have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
        have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
          rw [sq, ← Real.exp_add]; norm_num
        have he4 : Real.exp 1 < 4 := by linarith [Real.exp_one_lt_d9]
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have := Real.log_le_log (Real.exp_pos _) this
      rwa [Real.log_exp] at this
    have hmono : Real.log 2 ≤ Real.log (1 + u) := Real.log_le_log (by norm_num) (by linarith)
    linarith

/-- **Elliptical potential lemma (`12.15`, `[abbasiyadkori2011]`).**
For any sequence `x : ℕ → Fin d → ℝ` with `∑_i (x t i)² ≤ L²` (`d ≥ 1`) and `λ₀ > 0`, letting
`V_t = ridgeGram λ₀ (fun k _ ↦ x k) t ()`:
`∑_{t<T} min 1 (x_tᵀ V_t⁻¹ x_t) ≤ 2 * log (det V_T / λ₀^d)
  ≤ 2 * d * log (1 + T * L² / (d * λ₀))`.

Adapted from [abbasiyadkori2011]; differs from the paper's Lemma 11 by proving the exact matrix
determinant update and AM–GM trace bound directly via `posDef_det_le_trace_div_pow`. -/
@[main_result, cite abbasiyadkori2011 "Lemma 11, elliptical potential lemma" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem elliptical_potential_lemma {d : ℕ} (hd : 0 < d) {lam0 L : ℝ}
    (hlam0 : 0 < lam0) (hL : 0 ≤ L) (x : ℕ → Fin d → ℝ)
    (hx : ∀ t, ∑ i : Fin d, (x t i) ^ 2 ≤ L ^ 2) (T : ℕ) :
    let V : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ ridgeGram lam0 (fun k (_ : Unit) ↦ x k) t ()
    ∑ t ∈ range T, min 1 (x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) ≤
      2 * (d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) := by
  intro V
  have hVpd : ∀ t, (V t).PosDef := fun t ↦ ridgeGram_posDef hlam0 _ t ()
  have hstep : ∀ t, (V (t + 1)).det = (V t).det * (1 + x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) := by
    intro t
    have hVsucc : V (t + 1) = V t + outerProd (x t) := by
      simp only [V, ridgeGram, Finset.sum_range_succ, add_assoc]
    rw [hVsucc]
    exact posDef_det_add_outerProd (hVpd t) (x t)
  have hquad_nn : ∀ t, 0 ≤ x t ⬝ᵥ (V t)⁻¹.mulVec (x t) := fun t ↦ by
    have hinv_psd : (V t)⁻¹.PosSemidef := ((hVpd t).inv).posSemidef
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hinv_psd).2 (x t)
    simpa only [star_trivial] using h
  have htel : ∑ t ∈ range T, min 1 (x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) ≤
      2 * (Real.log (V T).det - Real.log (V 0).det) := by
    have h1 : ∑ t ∈ range T, min 1 (x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) ≤
        ∑ t ∈ range T, 2 * Real.log (1 + x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) :=
      Finset.sum_le_sum fun t _ ↦ min_one_le_two_mul_log_one_add (hquad_nn t)
    have h2 : ∑ t ∈ range T, Real.log (1 + x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) =
        Real.log (V T).det - Real.log (V 0).det := by
      have hterm : ∀ t, Real.log (1 + x t ⬝ᵥ (V t)⁻¹.mulVec (x t)) =
          Real.log (V (t + 1)).det - Real.log (V t).det := fun t ↦ by
        rw [hstep t, Real.log_mul (hVpd t).det_pos.ne' (by linarith [hquad_nn t])]
        ring
      simp_rw [hterm]
      exact Finset.sum_range_sub (fun t ↦ Real.log (V t).det) T
    rw [← Finset.mul_sum, h2] at h1
    exact h1
  have hdet0 : (V 0).det = lam0 ^ d := by
    simp only [V, ridgeGram, Finset.range_zero, Finset.sum_empty, add_zero, Matrix.det_smul,
      Fintype.card_fin, Matrix.det_one, mul_one]
  have htr : (V T).trace ≤ (d : ℝ) * lam0 + (T : ℝ) * L ^ 2 := by
    simp only [V, ridgeGram, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
      Fintype.card_fin, smul_eq_mul]
    rw [Matrix.trace_sum]
    have hsum : ∑ t ∈ range T, (outerProd (x t)).trace ≤ (T : ℝ) * L ^ 2 := by
      calc ∑ t ∈ range T, (outerProd (x t)).trace
          = ∑ t ∈ range T, ∑ i : Fin d, (x t i) ^ 2 :=
            Finset.sum_congr rfl fun t _ ↦ by
              simp [Matrix.trace, outerProd, sq]
        _ ≤ ∑ _t ∈ range T, L ^ 2 := Finset.sum_le_sum fun t _ ↦ hx t
        _ = (T : ℝ) * L ^ 2 := by simp
    linarith
  have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
  have hdet_le : (V T).det ≤ (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) ^ d := by
    calc (V T).det ≤ ((V T).trace / (d : ℝ)) ^ d := posDef_det_le_trace_div_pow hd (hVpd T)
      _ ≤ (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) ^ d := by
          gcongr
          · exact div_nonneg (hVpd T).posSemidef.trace_nonneg hd_pos.le
          · rw [div_le_iff₀ hd_pos]
            have hmul : (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) * (d : ℝ) =
                (d : ℝ) * lam0 + (T : ℝ) * L ^ 2 := by field_simp
            linarith
  have hratio : Real.log (V T).det - Real.log (V 0).det ≤
      (d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) := by
    rw [hdet0, ← Real.log_div (hVpd T).det_pos.ne' (pow_pos hlam0 d).ne']
    have hdiv_le : (V T).det / lam0 ^ d ≤ (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) ^ d := by
      have : (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) ^ d / lam0 ^ d =
          (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) ^ d := by
        rw [← div_pow]; congr 1; field_simp
      rw [← this]
      exact div_le_div_of_nonneg_right hdet_le (pow_pos hlam0 d).le
    have hlog := Real.log_le_log (div_pos (hVpd T).det_pos (pow_pos hlam0 d)) hdiv_le
    rw [Real.log_pow] at hlog
    exact hlog
  have := hL
  linarith

end EllipticalPotential

section OFUL

/-- Weighted matrix norm squared `‖v‖_V² = vᵀ V v`. -/
def matNormSq {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  v ⬝ᵥ V.mulVec v

/-- Weighted matrix norm `‖v‖_V = √(vᵀ V v)`. -/
noncomputable def matNorm {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  Real.sqrt (matNormSq V v)

/-- Weighted Cauchy–Schwarz inequality for positive definite matrices:
`|⟨a, b⟩| ≤ ‖a‖_{V⁻¹} * ‖b‖_V`. -/
@[folklore, nolint taxonomy]
theorem abs_dotProduct_le_matNorm_inv_mul {d : ℕ} {V : Matrix (Fin d) (Fin d) ℝ}
    (hV : V.PosDef) (a b : Fin d → ℝ) :
    |a ⬝ᵥ b| ≤ matNorm V⁻¹ a * matNorm V b := by
  have hsq : (a ⬝ᵥ b) ^ 2 ≤ matNormSq V⁻¹ a * matNormSq V b := by
    let p := matNormSq V⁻¹ a
    let q := matNormSq V b
    have hV_unit : IsUnit V.det := hV.det_pos.ne'.isUnit
    have hinv_sym : V⁻¹.IsHermitian := hV.inv.isHermitian
    have hsym : V.IsHermitian := hV.isHermitian
    -- For every t : ℝ, 0 ≤ ‖V⁻¹ a + t b‖_V² = p + 2 t (a ⬝ᵥ b) + t² q.
    have hquad : ∀ t : ℝ, 0 ≤ p + 2 * t * (a ⬝ᵥ b) + t ^ 2 * q := fun t ↦ by
      let w : Fin d → ℝ := V⁻¹.mulVec a + t • b
      have hnn : 0 ≤ w ⬝ᵥ V.mulVec w := by
        simpa only [star_trivial] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV.posSemidef).2 w
      have hVw : V.mulVec w = a + t • V.mulVec b := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_mulVec,
          Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mulVec]
      have hexp : w ⬝ᵥ V.mulVec w = p + 2 * t * (a ⬝ᵥ b) + t ^ 2 * q := by
        rw [hVw]
        simp only [w, dotProduct_add, add_dotProduct, smul_dotProduct, dotProduct_smul,
          smul_eq_mul, p, q, matNormSq]
        have h1 : V⁻¹.mulVec a ⬝ᵥ a = a ⬝ᵥ V⁻¹.mulVec a := dotProduct_comm _ _
        have h2 : V⁻¹.mulVec a ⬝ᵥ V.mulVec b = a ⬝ᵥ b := by
          have hT : Vᵀ = V := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym.eq
          calc V⁻¹.mulVec a ⬝ᵥ V.mulVec b
              = (V⁻¹.mulVec a ᵥ* V) ⬝ᵥ b := Matrix.dotProduct_mulVec _ _ _
            _ = (V.mulVec (V⁻¹.mulVec a)) ⬝ᵥ b := by
                have hv : V.mulVec (V⁻¹.mulVec a) = V⁻¹.mulVec a ᵥ* V := by
                  have h := Matrix.mulVec_transpose V (V⁻¹.mulVec a)
                  rwa [hT] at h
                rw [hv]
            _ = a ⬝ᵥ b := by
                rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hV_unit, Matrix.one_mulVec]
        have h3 : b ⬝ᵥ a = a ⬝ᵥ b := dotProduct_comm _ _
        rw [h1, h2, h3]
        ring
      linarith
    by_cases hq0 : q = 0
    · have hab0 : a ⬝ᵥ b = 0 := by
        by_contra hne
        have := hquad (-(p + 1) / (2 * (a ⬝ᵥ b)))
        rw [hq0, mul_zero, add_zero] at this
        have hsimp : 2 * (-(p + 1) / (2 * (a ⬝ᵥ b))) * (a ⬝ᵥ b) = -(p + 1) := by field_simp
        linarith
      rw [hab0]
      change 0 ^ 2 ≤ matNormSq V⁻¹ a * q
      rw [hq0]; simp
    · have hq_pos : 0 < q := lt_of_le_of_ne
        (by simpa only [star_trivial, q, matNormSq] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV.posSemidef).2 b)
        (Ne.symm hq0)
      have hmin := hquad (-(a ⬝ᵥ b) / q)
      have hsimp : p + 2 * (-(a ⬝ᵥ b) / q) * (a ⬝ᵥ b) + (-(a ⬝ᵥ b) / q) ^ 2 * q =
          (p * q - (a ⬝ᵥ b) ^ 2) / q := by field_simp; ring
      rw [hsimp] at hmin
      have hnum : 0 ≤ p * q - (a ⬝ᵥ b) ^ 2 := by
        have := mul_nonneg hmin hq_pos.le
        rw [div_mul_cancel₀ _ hq_pos.ne'] at this
        exact this
      linarith
  have hp_nn : 0 ≤ matNormSq V⁻¹ a := by
    simpa only [star_trivial, matNormSq] using
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hV.inv.posSemidef).2 a
  have hrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hp_nn] at hrt

/-- **OFUL / LinUCB confidence ellipsoid containment (`12.15`, `[abbasiyadkori2011]`).**
On any sequential probability space `(Ω, mΩ, μ, ℱ)` with predictable actions `X_k : Ω → Fin d → ℝ`
and conditionally `R`-sub-Gaussian noise `ξ_k`, the ridge least-squares estimator
`θhat_t = V_t⁻¹ ∑_{k<t} (⟨X_k, θStar⟩ + ξ_k) X_k` satisfies the simultaneous confidence bound
`‖θhat_t - θStar‖_{V_t} ≤ √λ₀ * S + R * √(2 * log (√(det V_t / λ₀^d) / δ))`
for all `t : ℕ` with probability at least `1 - δ`.

Adapted from [abbasiyadkori2011]; differs from Theorem 2 by reusing
`abbasi_yadkori_vector_self_normalized` directly from `VectorSelfNormalized.lean`. -/
@[main_result, cite abbasiyadkori2011 "Theorem 2, self-normalized confidence ellipsoid"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem oful_confidence_ellipsoid_contains_true
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} {lam0 R S δ : ℝ}
    (hlam0 : 0 < lam0) (hR : 0 < R) (hS : 0 ≤ S) (hδ : 0 < δ)
    {X : ℕ → Ω → Fin d → ℝ} {ξ : ℕ → Ω → ℝ} {θStar : Fin d → ℝ}
    (hθS : Real.sqrt (θStar ⬝ᵥ θStar) ≤ S)
    (hX : ∀ k, Measurable[ℱ k] (X k))
    (hξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hsubg : ∀ k (η : Ω → ℝ), Measurable[ℱ k] η →
      Integrable (fun ω ↦ Real.exp (η ω * ξ k ω)) μ ∧
      μ[fun ω ↦ Real.exp (η ω * ξ k ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp ((R * η ω) ^ 2 / 2)) :
    let V : ℕ → Ω → Matrix (Fin d) (Fin d) ℝ := ridgeGram lam0 X
    let θhat : ℕ → Ω → Fin d → ℝ := fun n ω ↦
      (V n ω)⁻¹.mulVec (∑ k ∈ range n, ((X k ω ⬝ᵥ θStar) + ξ k ω) • X k ω)
    μ.real {ω | ∃ n : ℕ,
      Real.sqrt lam0 * S +
        R * Real.sqrt (2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ)) <
      matNorm (V n ω) (θhat n ω - θStar)} ≤ δ := by
  intro V θhat
  have hay := abbasi_yadkori_vector_self_normalized hX hξ hR hsubg hlam0 hδ
  refine (measureReal_mono ?_).trans hay
  intro ω ⟨n, hgt⟩
  refine ⟨n, ?_⟩
  let Sn : Fin d → ℝ := ∑ k ∈ range n, ξ k ω • X k ω
  have hVpd : (V n ω).PosDef := ridgeGram_posDef hlam0 X n ω
  have hV_unit : IsUnit (V n ω).det := hVpd.det_pos.ne'.isUnit
  -- Exact ridge-error identity: θhat_n - θ* = V_n⁻¹ S_n - λ₀ V_n⁻¹ θ*.
  have herr : θhat n ω - θStar = (V n ω)⁻¹.mulVec (Sn - lam0 • θStar) := by
    have hsum : ∑ k ∈ range n, ((X k ω ⬝ᵥ θStar) + ξ k ω) • X k ω =
        Sn + (∑ k ∈ range n, outerProd (X k ω)).mulVec θStar := by
      simp_rw [add_smul, Finset.sum_add_distrib]
      rw [add_comm]
      congr 1
      rw [Matrix.sum_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ext i
      simp only [outerProd, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.smul_apply,
        smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hVθ : (V n ω).mulVec θStar =
        lam0 • θStar + (∑ k ∈ range n, outerProd (X k ω)).mulVec θStar := by
      simp only [V, ridgeGram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hθ_eq : θStar = (V n ω)⁻¹.mulVec ((V n ω).mulVec θStar) := by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hV_unit, Matrix.one_mulVec]
    dsimp [θhat]
    rw [hsum]
    conv_lhs => arg 2; rw [hθ_eq, hVθ]
    rw [← Matrix.mulVec_sub]
    congr 1
    abel
  -- Triangle inequality for matNorm (V n ω): ‖V⁻¹(Sn - λ₀ θ*)‖_V ≤ ‖Sn‖_{V⁻¹} + λ₀ ‖θ*‖_{V⁻¹}.
  have hnorm_eq : ∀ v : Fin d → ℝ, matNormSq (V n ω) ((V n ω)⁻¹.mulVec v) =
      matNormSq (V n ω)⁻¹ v := fun v ↦ by
    simp only [matNormSq, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV_unit,
      Matrix.one_mulVec, dotProduct_comm]
  have htri : matNorm (V n ω) (θhat n ω - θStar) ≤
      matNorm (V n ω)⁻¹ Sn + lam0 * matNorm (V n ω)⁻¹ θStar := by
    rw [herr]
    have hsq : matNormSq (V n ω) ((V n ω)⁻¹.mulVec (Sn - lam0 • θStar)) ≤
        (matNorm (V n ω)⁻¹ Sn + lam0 * matNorm (V n ω)⁻¹ θStar) ^ 2 := by
      rw [hnorm_eq]
      have hsub : matNormSq (V n ω)⁻¹ (Sn - lam0 • θStar) =
          matNormSq (V n ω)⁻¹ Sn - 2 * lam0 * (Sn ⬝ᵥ (V n ω)⁻¹.mulVec θStar) +
          lam0 ^ 2 * matNormSq (V n ω)⁻¹ θStar := by
        simp only [matNormSq, Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
          dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        have hsym : (V n ω)⁻¹.IsHermitian := hVpd.inv.isHermitian
        have hcomm : θStar ⬝ᵥ (V n ω)⁻¹.mulVec Sn = Sn ⬝ᵥ (V n ω)⁻¹.mulVec θStar := by
          have hT : (V n ω)⁻¹ᵀ = (V n ω)⁻¹ := by
            simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hsym.eq
          calc θStar ⬝ᵥ (V n ω)⁻¹.mulVec Sn
              = (θStar ᵥ* (V n ω)⁻¹) ⬝ᵥ Sn := Matrix.dotProduct_mulVec _ _ _
            _ = ((V n ω)⁻¹.mulVec θStar) ⬝ᵥ Sn := by
                have hv : (V n ω)⁻¹.mulVec θStar = θStar ᵥ* (V n ω)⁻¹ := by
                  have h := Matrix.mulVec_transpose (V n ω)⁻¹ θStar
                  rwa [hT] at h
                rw [hv]
            _ = Sn ⬝ᵥ (V n ω)⁻¹.mulVec θStar := dotProduct_comm _ _
        rw [hcomm]; ring
      have hcs : |Sn ⬝ᵥ (V n ω)⁻¹.mulVec θStar| ≤
          matNorm (V n ω)⁻¹ Sn * matNorm (V n ω)⁻¹ θStar := by
        have h := abs_dotProduct_le_matNorm_inv_mul hVpd Sn ((V n ω)⁻¹.mulVec θStar)
        have heq : matNorm (V n ω) ((V n ω)⁻¹.mulVec θStar) = matNorm (V n ω)⁻¹ θStar := by
          simp [matNorm, hnorm_eq]
        rwa [heq] at h
      have hSnn : 0 ≤ matNormSq (V n ω)⁻¹ Sn := by
        simpa only [star_trivial, matNormSq] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hVpd.inv.posSemidef).2 Sn
      have hθnn : 0 ≤ matNormSq (V n ω)⁻¹ θStar := by
        simpa only [star_trivial, matNormSq] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hVpd.inv.posSemidef).2 θStar
      rw [hsub]
      dsimp only [matNorm] at hcs ⊢
      nlinarith [Real.sq_sqrt hSnn, Real.sq_sqrt hθnn, (abs_le.mp hcs).1,
        Real.sqrt_nonneg (matNormSq (V n ω)⁻¹ Sn), Real.sqrt_nonneg (matNormSq (V n ω)⁻¹ θStar)]
    have hrt := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (by
      have : 0 ≤ matNorm (V n ω)⁻¹ Sn := Real.sqrt_nonneg _
      have : 0 ≤ matNorm (V n ω)⁻¹ θStar := Real.sqrt_nonneg _
      positivity)] at hrt
  -- Bound λ₀ ‖θ*‖_{V⁻¹} ≤ √λ₀ * ‖θ*‖₂ ≤ √λ₀ * S using V ⪰ λ₀ I.
  have hridge_bound : lam0 * matNorm (V n ω)⁻¹ θStar ≤ Real.sqrt lam0 * S := by
    have hinv_le : matNormSq (V n ω)⁻¹ θStar ≤ (θStar ⬝ᵥ θStar) / lam0 := by
      have hVge : ∀ v : Fin d → ℝ, lam0 * (v ⬝ᵥ v) ≤ v ⬝ᵥ (V n ω).mulVec v := fun v ↦ by
        simp only [V, ridgeGram, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_add, dotProduct_smul, smul_eq_mul]
        have hpsd : 0 ≤ v ⬝ᵥ (∑ k ∈ range n, outerProd (X k ω)).mulVec v := by
          have hsum_psd : ∀ m : ℕ, (∑ k ∈ range m, outerProd (X k ω)).PosSemidef := fun m ↦ by
            induction m with
            | zero => simp [Matrix.PosSemidef.zero]
            | succ k ih =>
              rw [Finset.sum_range_succ]
              exact Matrix.PosSemidef.add ih (outerProd_posSemidef _)
          simpa only [star_trivial] using
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hsum_psd n)).2 v
        linarith
      let u := (V n ω)⁻¹.mulVec θStar
      have hcs : matNormSq (V n ω)⁻¹ θStar = θStar ⬝ᵥ u := rfl
      have hVu : (V n ω).mulVec u = θStar := by
        simp [u, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hV_unit]
      have h1 : lam0 * (u ⬝ᵥ u) ≤ matNormSq (V n ω)⁻¹ θStar := by
        have h' := hVge u
        rw [hVu] at h'
        exact h'.trans_eq ((dotProduct_comm u θStar).trans hcs.symm)
      have h2 : (matNormSq (V n ω)⁻¹ θStar) ^ 2 ≤ (θStar ⬝ᵥ θStar) * (u ⬝ᵥ u) := by
        rw [hcs]
        have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ θStar u
        simpa only [dotProduct, sq] using h
      have hnn : 0 ≤ matNormSq (V n ω)⁻¹ θStar := by
        simpa only [star_trivial, matNormSq] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hVpd.inv.posSemidef).2 θStar
      have hθnn : 0 ≤ θStar ⬝ᵥ θStar := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
      have h3 : lam0 * (matNormSq (V n ω)⁻¹ θStar) ^ 2 ≤
          (θStar ⬝ᵥ θStar) * matNormSq (V n ω)⁻¹ θStar := by nlinarith
      by_cases h0 : matNormSq (V n ω)⁻¹ θStar = 0
      · rw [h0]; exact div_nonneg hθnn hlam0.le
      · have hp : 0 < matNormSq (V n ω)⁻¹ θStar := lt_of_le_of_ne hnn (Ne.symm h0)
        rw [le_div_iff₀ hlam0]; nlinarith
    have hrt := Real.sqrt_le_sqrt hinv_le
    have hθnn : 0 ≤ θStar ⬝ᵥ θStar := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    rw [Real.sqrt_div hθnn] at hrt
    calc lam0 * matNorm (V n ω)⁻¹ θStar
        ≤ lam0 * (Real.sqrt (θStar ⬝ᵥ θStar) / Real.sqrt lam0) :=
          mul_le_mul_of_nonneg_left hrt hlam0.le
      _ = Real.sqrt lam0 * Real.sqrt (θStar ⬝ᵥ θStar) := by
          have hsq : Real.sqrt lam0 ^ 2 = lam0 := Real.sq_sqrt hlam0.le
          have hsne : Real.sqrt lam0 ≠ 0 := (Real.sqrt_pos.mpr hlam0).ne'
          field_simp
          nlinarith
      _ ≤ Real.sqrt lam0 * S := mul_le_mul_of_nonneg_left hθS (Real.sqrt_nonneg _)
  have hSn_gt : R * Real.sqrt (2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ)) <
      matNorm (V n ω)⁻¹ Sn := by linarith
  by_cases hlog_nn : 0 ≤ 2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ)
  · have hsq : 2 * R ^ 2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ) ≤
        matNormSq (V n ω)⁻¹ Sn := by
      have h1 := mul_self_le_mul_self (by positivity) hSn_gt.le
      have hSnn : 0 ≤ matNormSq (V n ω)⁻¹ Sn := by
        simpa only [star_trivial, matNormSq] using
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp hVpd.inv.posSemidef).2 Sn
      calc 2 * R ^ 2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ)
          = (R * Real.sqrt (2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ))) *
            (R * Real.sqrt (2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ))) := by
            nlinarith [Real.sq_sqrt hlog_nn]
        _ ≤ matNorm (V n ω)⁻¹ Sn * matNorm (V n ω)⁻¹ Sn := h1
        _ = matNormSq (V n ω)⁻¹ Sn := Real.mul_self_sqrt hSnn
    exact hsq
  · push Not at hlog_nn
    have hSnn : 0 ≤ matNormSq (V n ω)⁻¹ Sn := by
      simpa only [star_trivial, matNormSq] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hVpd.inv.posSemidef).2 Sn
    have hneg : 2 * R ^ 2 * Real.log (Real.sqrt ((V n ω).det / lam0 ^ d) / δ) ≤ 0 := by
      nlinarith [sq_nonneg R]
    exact hneg.trans hSnn

/-- **Deterministic OFUL / LinUCB regret bound (`12.15`, `[abbasiyadkori2011]`).**
On any compact action set `A ⊆ ℝ^d` (`∀ a ∈ A, ‖a‖₂² ≤ L²`), if at every round `t < T` the true
parameter `θ*` satisfies `‖θhat_t - θ*‖_{V_t} ≤ β`, the chosen action `X_t ∈ A` maximizes the
optimistic UCB `⟨a, θhat_t⟩ + β * ‖a‖_{V_t⁻¹}` over `A`, and instantaneous regret is bounded by `2`
(e.g., `|⟨a, θ*⟩| ≤ 1` for all `a ∈ A`), then
`∑_{t<T} ⟨xStar_t - X_t, θ*⟩ ≤ 2 * max β 1 * √(2 * d * T * log(1 + T * L² / (d * λ₀)))`.

Adapted from [abbasiyadkori2011]; differs from Theorem 3 by isolating the deterministic optimistic
regret bound cleanly from the self-normalized tail event so it composes with any radius `β`. -/
@[main_result, cite abbasiyadkori2011 "Theorem 3, OFUL deterministic regret" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem oful_regret_le_on_good_event {d : ℕ} (hd : 0 < d) {lam0 L β : ℝ}
    (hlam0 : 0 < lam0) (hL : 0 ≤ L) (hβ : 0 ≤ β)
    {A : Set (Fin d → ℝ)} {X xStar θhat : ℕ → Fin d → ℝ} {θStar : Fin d → ℝ}
    (T : ℕ)
    (hX_norm : ∀ t, ∑ i : Fin d, (X t i) ^ 2 ≤ L ^ 2)
    (hxStar_mem : ∀ t ∈ range T, xStar t ∈ A)
    (hrew_bdd : ∀ t ∈ range T, (xStar t - X t) ⬝ᵥ θStar ≤ 2)
    (hconf : ∀ t ∈ range T,
      matNorm (ridgeGram lam0 (fun k (_ : Unit) ↦ X k) t ()) (θhat t - θStar) ≤ β)
    (hopt : ∀ t ∈ range T, ∀ a ∈ A,
      a ⬝ᵥ θhat t + β * matNorm (ridgeGram lam0 (fun k (_ : Unit) ↦ X k) t ())⁻¹ a ≤
      X t ⬝ᵥ θhat t + β * matNorm (ridgeGram lam0 (fun k (_ : Unit) ↦ X k) t ())⁻¹ (X t)) :
    ∑ t ∈ range T, (xStar t - X t) ⬝ᵥ θStar ≤
      2 * max β 1 *
        Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0))) := by
  let V : ℕ → Matrix (Fin d) (Fin d) ℝ := fun t ↦ ridgeGram lam0 (fun k (_ : Unit) ↦ X k) t ()
  have hVpd : ∀ t, (V t).PosDef := fun t ↦ ridgeGram_posDef hlam0 _ t ()
  have hinst : ∀ t ∈ range T,
      (xStar t - X t) ⬝ᵥ θStar ≤ 2 * max β 1 * min 1 (matNorm (V t)⁻¹ (X t)) := by
    intro t ht
    have hupper : xStar t ⬝ᵥ θStar ≤ xStar t ⬝ᵥ θhat t + β * matNorm (V t)⁻¹ (xStar t) := by
      have hcs := abs_dotProduct_le_matNorm_inv_mul (hVpd t) (xStar t) (θStar - θhat t)
      have hneg : matNorm (V t) (θStar - θhat t) = matNorm (V t) (θhat t - θStar) := by
        simp only [matNorm, matNormSq, show θStar - θhat t = -(θhat t - θStar) by abel,
          Matrix.mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg]
      rw [hneg] at hcs
      have h1 : xStar t ⬝ᵥ (θStar - θhat t) ≤ β * matNorm (V t)⁻¹ (xStar t) := by
        calc xStar t ⬝ᵥ (θStar - θhat t)
            ≤ matNorm (V t)⁻¹ (xStar t) * matNorm (V t) (θhat t - θStar) := (abs_le.mp hcs).2
          _ ≤ matNorm (V t)⁻¹ (xStar t) * β :=
              mul_le_mul_of_nonneg_left (hconf t ht) (Real.sqrt_nonneg _)
          _ = β * matNorm (V t)⁻¹ (xStar t) := mul_comm _ _
      rw [dotProduct_sub] at h1
      linarith
    have hlower : X t ⬝ᵥ θhat t - X t ⬝ᵥ θStar ≤ β * matNorm (V t)⁻¹ (X t) := by
      have hcs := abs_dotProduct_le_matNorm_inv_mul (hVpd t) (X t) (θhat t - θStar)
      rw [← dotProduct_sub]
      calc X t ⬝ᵥ (θhat t - θStar)
          ≤ matNorm (V t)⁻¹ (X t) * matNorm (V t) (θhat t - θStar) := (abs_le.mp hcs).2
        _ ≤ matNorm (V t)⁻¹ (X t) * β :=
            mul_le_mul_of_nonneg_left (hconf t ht) (Real.sqrt_nonneg _)
        _ = β * matNorm (V t)⁻¹ (X t) := mul_comm _ _
    have hreg : (xStar t - X t) ⬝ᵥ θStar ≤ 2 * β * matNorm (V t)⁻¹ (X t) := by
      rw [sub_dotProduct]
      linarith [hopt t ht (xStar t) (hxStar_mem t ht)]
    have h1 := hrew_bdd t ht
    have h2 : β ≤ max β 1 := le_max_left _ _
    have h3 : 1 ≤ max β 1 := le_max_right _ _
    by_cases hm : matNorm (V t)⁻¹ (X t) ≤ 1
    · rw [min_eq_right hm]
      have hm_nn : 0 ≤ matNorm (V t)⁻¹ (X t) := Real.sqrt_nonneg _
      nlinarith
    · push Not at hm
      rw [min_eq_left hm.le]
      linarith
  have hsum_inst : ∑ t ∈ range T, (xStar t - X t) ⬝ᵥ θStar ≤
      2 * max β 1 * ∑ t ∈ range T, min 1 (matNorm (V t)⁻¹ (X t)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hinst
  have hcs_sum : (∑ t ∈ range T, min 1 (matNorm (V t)⁻¹ (X t))) ^ 2 ≤
      (T : ℝ) * ∑ t ∈ range T, min 1 (matNormSq (V t)⁻¹ (X t)) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (range T) (fun _ ↦ (1 : ℝ))
      (fun t ↦ min 1 (matNorm (V t)⁻¹ (X t)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h
    refine h.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun t _ ↦ ?_) (Nat.cast_nonneg T))
    have hnn : 0 ≤ matNormSq (V t)⁻¹ (X t) := by
      simpa only [star_trivial, matNormSq] using
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hVpd t).inv.posSemidef).2 (X t)
    by_cases hm : matNorm (V t)⁻¹ (X t) ≤ 1
    · rw [min_eq_right hm, matNorm, Real.sq_sqrt hnn]
      have hsq_le1 : matNormSq (V t)⁻¹ (X t) ≤ 1 := by
        have := mul_self_le_mul_self (Real.sqrt_nonneg _) hm
        rwa [Real.mul_self_sqrt hnn, mul_one] at this
      exact le_min hsq_le1 le_rfl
    · push Not at hm
      rw [min_eq_left hm.le, one_pow]
      have : 1 ≤ matNormSq (V t)⁻¹ (X t) := by
        have := mul_self_le_mul_self (by norm_num : (0 : ℝ) ≤ 1) hm.le
        simpa [matNorm, Real.mul_self_sqrt hnn] using this
      exact le_min le_rfl this
  have hellip := elliptical_potential_lemma hd hlam0 hL X hX_norm T
  have hprod : (∑ t ∈ range T, min 1 (matNorm (V t)⁻¹ (X t))) ^ 2 ≤
      2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) := by
    calc (∑ t ∈ range T, min 1 (matNorm (V t)⁻¹ (X t))) ^ 2
        ≤ (T : ℝ) * ∑ t ∈ range T, min 1 (matNormSq (V t)⁻¹ (X t)) := hcs_sum
      _ ≤ (T : ℝ) * (2 * (d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0))) :=
          mul_le_mul_of_nonneg_left hellip (Nat.cast_nonneg T)
      _ = 2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) := by ring
  have hnn_sum : 0 ≤ ∑ t ∈ range T, min 1 (matNorm (V t)⁻¹ (X t)) :=
    Finset.sum_nonneg fun _ _ ↦ le_min zero_le_one (Real.sqrt_nonneg _)
  have hrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_sq hnn_sum] at hrt
  have := hβ
  exact hsum_inst.trans (mul_le_mul_of_nonneg_left hrt (by positivity))

/-- **End-to-end high-probability `O(d √T log T)` OFUL / LinUCB regret (`12.15`).**
Combines `oful_confidence_ellipsoid_contains_true` and `oful_regret_le_on_good_event` on an
arbitrary sequential probability space `(Ω, mΩ, μ, ℱ)`, establishing simultaneous high-probability
regret for linear stochastic bandits with explicit dimension dependence `d`.

Adapted from [abbasiyadkori2011]; differs from Theorem 3 by using the trace–determinant upper
bound `posDef_det_le_trace_div_pow` to give a deterministic radius `β_T` inside the probability
statement. -/
@[main_result, cite abbasiyadkori2011 "Theorem 3, OFUL high-probability regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem oful_high_prob_regret_le
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {d : ℕ} (hd : 0 < d) {lam0 R S L δ : ℝ}
    (hlam0 : 0 < lam0) (hR : 0 < R) (hS : 0 ≤ S) (hL : 0 ≤ L) (hδ : 0 < δ)
    {A : Set (Fin d → ℝ)} {X : ℕ → Ω → Fin d → ℝ} {ξ : ℕ → Ω → ℝ}
    {xStar : ℕ → Fin d → ℝ} {θStar : Fin d → ℝ}
    (hθS : Real.sqrt (θStar ⬝ᵥ θStar) ≤ S)
    (hX_norm : ∀ t ω, ∑ i : Fin d, (X t ω i) ^ 2 ≤ L ^ 2)
    (hxStar_mem : ∀ t, xStar t ∈ A)
    (hrew_bdd : ∀ t ω, (xStar t - X t ω) ⬝ᵥ θStar ≤ 2)
    (hX : ∀ k, Measurable[ℱ k] (X k))
    (hξ : ∀ k, Measurable[ℱ (k + 1)] (ξ k))
    (hsubg : ∀ k (η : Ω → ℝ), Measurable[ℱ k] η →
      Integrable (fun ω ↦ Real.exp (η ω * ξ k ω)) μ ∧
      μ[fun ω ↦ Real.exp (η ω * ξ k ω) | ℱ k] ≤ᵐ[μ]
        fun ω ↦ Real.exp ((R * η ω) ^ 2 / 2))
    (T : ℕ)
    (hopt : ∀ t ω, ∀ a ∈ A,
      let V := ridgeGram lam0 X t ω
      let θhat := V⁻¹.mulVec (∑ k ∈ range t, ((X k ω ⬝ᵥ θStar) + ξ k ω) • X k ω)
      let β := Real.sqrt lam0 * S +
        R * Real.sqrt ((d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) +
          2 * Real.log (1 / δ))
      a ⬝ᵥ θhat + β * matNorm V⁻¹ a ≤ X t ω ⬝ᵥ θhat + β * matNorm V⁻¹ (X t ω)) :
    let β := Real.sqrt lam0 * S +
      R * Real.sqrt ((d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) +
        2 * Real.log (1 / δ))
    μ.real {ω |
      2 * max β 1 *
        Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0))) <
      ∑ t ∈ range T, (xStar t - X t ω) ⬝ᵥ θStar} ≤ δ := by
  intro β
  have hβ_nn : 0 ≤ β := by dsimp [β]; positivity
  let bad : Set Ω := {ω | ∃ n : ℕ,
    Real.sqrt lam0 * S +
      R * Real.sqrt (2 * Real.log (Real.sqrt ((ridgeGram lam0 X n ω).det / lam0 ^ d) / δ)) <
    matNorm (ridgeGram lam0 X n ω)
      ((ridgeGram lam0 X n ω)⁻¹.mulVec (∑ k ∈ range n, ((X k ω ⬝ᵥ θStar) + ξ k ω) • X k ω) -
        θStar)}
  have hbad_le : μ.real bad ≤ δ :=
    oful_confidence_ellipsoid_contains_true hlam0 hR hS hδ hθS hX hξ hsubg
  refine (measureReal_mono ?_).trans hbad_le
  intro ω hgt
  by_contra hgood
  change ¬ ∃ n : ℕ, _ at hgood
  push Not at hgood
  have hconf : ∀ t, t ∈ range T →
      matNorm (ridgeGram lam0 X t ω)
        ((ridgeGram lam0 X t ω)⁻¹.mulVec (∑ k ∈ range t, ((X k ω ⬝ᵥ θStar) + ξ k ω) • X k ω) -
          θStar) ≤ β := by
    intro t ht
    have ht_le : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast (Finset.mem_range.mp ht).le
    have hVpd := ridgeGram_posDef hlam0 X t ω
    have hd_pos : 0 < (d : ℝ) := by exact_mod_cast hd
    have htr : (ridgeGram lam0 X t ω).trace ≤ (d : ℝ) * lam0 + (T : ℝ) * L ^ 2 := by
      simp only [ridgeGram, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one,
        Fintype.card_fin, smul_eq_mul, Matrix.trace_sum]
      have hsum : ∑ k ∈ range t, (outerProd (X k ω)).trace ≤ (T : ℝ) * L ^ 2 := by
        calc ∑ k ∈ range t, (outerProd (X k ω)).trace
            = ∑ k ∈ range t, ∑ i : Fin d, (X k ω i) ^ 2 :=
              Finset.sum_congr rfl fun k _ ↦ by simp [Matrix.trace, outerProd, sq]
          _ ≤ ∑ _k ∈ range t, L ^ 2 := Finset.sum_le_sum fun k _ ↦ hX_norm k ω
          _ = (t : ℝ) * L ^ 2 := by simp
          _ ≤ (T : ℝ) * L ^ 2 := mul_le_mul_of_nonneg_right ht_le (sq_nonneg _)
      linarith
    have hdet_ratio : (ridgeGram lam0 X t ω).det / lam0 ^ d ≤
        (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) ^ d := by
      have hdet_le : (ridgeGram lam0 X t ω).det ≤ (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) ^ d := by
        calc (ridgeGram lam0 X t ω).det
            ≤ ((ridgeGram lam0 X t ω).trace / (d : ℝ)) ^ d := posDef_det_le_trace_div_pow hd hVpd
          _ ≤ (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) ^ d := by
              refine pow_le_pow_left₀ (div_nonneg hVpd.posSemidef.trace_nonneg hd_pos.le) ?_ d
              rw [div_le_iff₀ hd_pos]
              have hmul : (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) * (d : ℝ) =
                  (d : ℝ) * lam0 + (T : ℝ) * L ^ 2 := by field_simp
              linarith
      have heq : (lam0 + (T : ℝ) * L ^ 2 / (d : ℝ)) ^ d / lam0 ^ d =
          (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) ^ d := by
        rw [← div_pow]; congr 1; field_simp
      rw [← heq]
      exact div_le_div_of_nonneg_right hdet_le (pow_pos hlam0 d).le
    have hlog_le : 2 * Real.log (Real.sqrt ((ridgeGram lam0 X t ω).det / lam0 ^ d) / δ) ≤
        (d : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0)) + 2 * Real.log (1 / δ) := by
      have hpos : 0 < (ridgeGram lam0 X t ω).det / lam0 ^ d :=
        div_pos hVpd.det_pos (pow_pos hlam0 d)
      rw [Real.log_div (Real.sqrt_pos.mpr hpos).ne' hδ.ne', Real.log_sqrt hpos.le,
        Real.log_div one_ne_zero hδ.ne', Real.log_one, zero_sub]
      have hlog_d := Real.log_le_log hpos hdet_ratio
      rw [Real.log_pow] at hlog_d
      linarith
    exact (hgood t).trans (by dsimp [β]; gcongr)
  have hdet := oful_regret_le_on_good_event hd hlam0 hL hβ_nn (T := T)
    (fun t ↦ hX_norm t ω) (fun t _ ↦ hxStar_mem t) (fun t _ ↦ hrew_bdd t ω) hconf
    (fun t _ a ha ↦ hopt t ω a ha)
  have hgt' : 2 * max β 1 *
      Real.sqrt (2 * (d : ℝ) * (T : ℝ) * Real.log (1 + (T : ℝ) * L ^ 2 / ((d : ℝ) * lam0))) <
      ∑ t ∈ range T, (xStar t - X t ω) ⬝ᵥ θStar := hgt
  linarith

end OFUL

end OptimizationDynamics.OnlineLearning
