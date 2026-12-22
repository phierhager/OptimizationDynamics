/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiAdjointSMP
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Probability.Ito.TimeMeasureIntegral
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEEnergy
import OptimizationDynamics.Probability.Multidim.EulerConvergence

/-! # Peng's Multidimensional Second-Order Stochastic Maximum Principle (`16.14`)

This module formalizes **Peng's (1990) multidimensional stochastic maximum principle**
(`[peng1990]`, `[yongzhou1999]`, Chapter 3, Theorem 3.2) for controlled `d`-dimensional,
`m`-Brownian SDEs over **arbitrary (possibly nonconvex) measurable control sets `U`**,
arbitrary finite horizon `T : ℝ≥0`, and arbitrary filtered probability spaces `(Ω, mΩ, ℱ, μ)`
carrying an orthogonal filtered Brownian system `W` (`IsOrthogonalFilteredBrownian W ℱ μ`).

## Main results

* `multi_spike_variation_linear_l2_le`: exact Grönwall `L²` stability for the linear variational
  SDEs governing first-order (`y_ε`, `𝔼‖y_ε(t)‖² = O(ε)`) and second-order (`z_ε`,
  `𝔼‖z_ε(t)‖² = O(ε²)`) spike variations.
* `multi_peng_second_order_duality`: exact `d × d` matrix-valued Itô–BSDE duality identity
  between any matrix Itô process and Peng's second-order adjoint `(P, Q)`.
* `multi_peng_outer_product_duality`: exact outer-product duality for `(y yᵀ, P)` using the
  exact algebraic cancellation of `secondOrderAdjointDriverMat` for symmetric `(P, Q)`.
* `multi_peng_spike_variational_formula`: exact second-order variational cost expansion
  `J(u_ε) - J(u^*) = ∫_{E_ε} 𝔼[ℋ(v) - ℋ(u^*)] dr + R_ε` in terms of `pengGeneralizedHamiltonian`.
* `multi_peng_necessary_smp_pointwise`: Peng's necessary maximum principle
  `0 ≤ 𝔼[ℋ(t₀, v) - ℋ(t₀, u^*)]` at every right-Lebesgue point `t₀ ∈ [0, T)`.
* `multi_peng_necessary_smp_ae`: almost-everywhere and `ℱ t`-localized Peng necessary SMP
  `ℋ(t, X^*_t, u^*_t, p_t, q_t, P_t) ≤ ℋ(t, X^*_t, v, p_t, q_t, P_t)` `μ`-a.s. via Lebesgue
  differentiation on arbitrary (nonconvex) control sets.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal RealInnerProductSpace BigOperators Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic.Multidim

/-! ### 1. Exact Matrix–Vector Cancellation for Peng's Second-Order Driver -/

section Algebra

variable {d m : ℕ}

/-- Vectorized Frobenius inner product equals the trace/entrywise sum on `d × d` matrices. -/
lemma inner_matToVec_eq_sum (A B : Matrix (Fin d) (Fin d) ℝ) :
    ⟪matToVec A, matToVec B⟫ = ∑ a : Fin d, ∑ b : Fin d, A a b * B a b := by
  rw [PiLp.inner_apply]
  have h1 : (∑ k : Fin (d * d), matToVec B k * matToVec A k) =
      ∑ p : Fin d × Fin d, B p.1 p.2 * A p.1 p.2 :=
    Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d × Fin d ↦ B p.1 p.2 * A p.1 p.2)
  change (∑ k : Fin (d * d), matToVec B k * matToVec A k) = _
  rw [h1, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ mul_comm _ _

/-- Quadratic form identity: `⟪matToVec (y yᵀ), matToVec P⟫ = ⟪y, P y⟫`. -/
lemma matrix_outer_quad_form (y : MultiState d) (P : Matrix (Fin d) (Fin d) ℝ) :
    ⟪matToVec (Matrix.vecMulVec (fun a ↦ y a) (fun b ↦ y b)), matToVec P⟫ =
      ⟪y, multiVecOf (P.mulVec fun a ↦ y a)⟫ := by
  rw [inner_matToVec_eq_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  simp only [Matrix.vecMulVec_apply, multiVecOf_apply, Matrix.mulVec, dotProduct,
    RCLike.inner_apply, conj_trivial, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ ↦ by ring

private lemma inner_mul_left_outer (A : Matrix (Fin d) (Fin d) ℝ) (u v : MultiState d)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    ⟪matToVec (Matrix.vecMulVec (A.mulVec fun a ↦ u a) (fun b ↦ v b)), matToVec P⟫ =
      ⟪matToVec (Matrix.vecMulVec (fun a ↦ u a) (fun b ↦ v b)), matToVec (Aᵀ * P)⟫ := by
  simp only [inner_matToVec_eq_sum, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  calc ∑ a, ∑ b, ∑ c, A a c * u c * v b * P a b
      = ∑ a, ∑ c, ∑ b, A a c * u c * v b * P a b :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, A a c * u c * v b * P a b := Finset.sum_comm
    _ = ∑ c, ∑ b, ∑ a, u c * v b * (A a c * P a b) :=
        Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma inner_mul_right_outer (A : Matrix (Fin d) (Fin d) ℝ) (u v : MultiState d)
    (P : Matrix (Fin d) (Fin d) ℝ) :
    ⟪matToVec (Matrix.vecMulVec (fun a ↦ u a) (A.mulVec fun b ↦ v b)), matToVec P⟫ =
      ⟪matToVec (Matrix.vecMulVec (fun a ↦ u a) (fun b ↦ v b)), matToVec (P * A)⟫ := by
  simp only [inner_matToVec_eq_sum, Matrix.vecMulVec_apply, Matrix.mulVec, dotProduct,
    Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring

private lemma inner_sym_outer_eq (u v : MultiState d) (P : Matrix (Fin d) (Fin d) ℝ)
    (hP : Pᵀ = P) :
    ⟪matToVec (Matrix.vecMulVec (fun a ↦ u a) (fun b ↦ v b) +
        Matrix.vecMulVec (fun a ↦ v a) (fun b ↦ u b)), matToVec P⟫ =
      2 * ⟪u, multiVecOf (P.mulVec fun a ↦ v a)⟫ := by
  have h1 : ⟪matToVec (Matrix.vecMulVec (fun a ↦ u a) (fun b ↦ v b)), matToVec P⟫ =
      ⟪u, multiVecOf (P.mulVec fun a ↦ v a)⟫ := by
    rw [inner_matToVec_eq_sum, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.vecMulVec_apply, multiVecOf_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ ↦ by ring
  have h2 : ⟪matToVec (Matrix.vecMulVec (fun a ↦ v a) (fun b ↦ u b)), matToVec P⟫ =
      ⟪u, multiVecOf (P.mulVec fun a ↦ v a)⟫ := by
    rw [inner_matToVec_eq_sum, PiLp.inner_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Matrix.vecMulVec_apply, multiVecOf_apply, Matrix.mulVec, dotProduct,
      RCLike.inner_apply, conj_trivial, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hPab : P b a = P a b := by
      have := congrFun (congrFun hP a) b; simpa only [Matrix.transpose_apply] using this
    rw [hPab]; ring
  rw [matToVec_add, inner_add_left, h1, h2]; ring

/-- **Exact algebraic cancellation identity for Peng's (1990) second-order adjoint driver.**
For symmetric `P` and `Q_j`, pairing the outer-product Itô drift and diffusion of `y yᵀ` against
`(P, Q)` and subtracting `⟪y yᵀ, secondOrderAdjointDriverMat bx σx Hxx t ω P Q⟫` cancels every
homogeneous linear term in `(bx, σx)` identically. -/
lemma matrix_outer_second_order_cancellation
    (bx : Matrix (Fin d) (Fin d) ℝ) (σx : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (Hxx P : Matrix (Fin d) (Fin d) ℝ) (Q : Fin m → Matrix (Fin d) (Fin d) ℝ)
    (hP : Pᵀ = P) (hQ : ∀ j, (Q j)ᵀ = Q j)
    (y b_y : MultiState d) (σ_y : Fin m → MultiState d) :
    let Y := Matrix.vecMulVec (fun a ↦ y a) (fun b ↦ y b)
    let By := Matrix.vecMulVec (fun a ↦ b_y a) (fun b ↦ y b) +
      Matrix.vecMulVec (fun a ↦ y a) (fun b ↦ b_y b) +
      ∑ j : Fin m, Matrix.vecMulVec (fun a ↦ σ_y j a) (fun b ↦ σ_y j b)
    let Sy j := Matrix.vecMulVec (fun a ↦ σ_y j a) (fun b ↦ y b) +
      Matrix.vecMulVec (fun a ↦ y a) (fun b ↦ σ_y j b)
    let δb := b_y - multiVecOf (bx.mulVec fun a ↦ y a)
    let δσ j := σ_y j - multiVecOf ((σx j).mulVec fun a ↦ y a)
    let F := bxᵀ * P + P * bx + (∑ j : Fin m, (σx j)ᵀ * P * σx j) +
      (∑ j : Fin m, ((σx j)ᵀ * Q j + Q j * σx j)) + Hxx
    ⟪matToVec By, matToVec P⟫ + (∑ j : Fin m, ⟪matToVec (Sy j), matToVec (Q j)⟫) -
      ⟪matToVec Y, matToVec F⟫ =
      2 * ⟪δb, multiVecOf (P.mulVec fun a ↦ y a)⟫ +
      2 * (∑ j : Fin m, ⟪δσ j, multiVecOf ((Q j).mulVec fun a ↦ y a)⟫) +
      (∑ j : Fin m, ⟪δσ j, multiVecOf (P.mulVec fun a ↦ δσ j a)⟫) +
      2 * (∑ j : Fin m, ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf (P.mulVec fun a ↦ δσ j a)⟫) -
      ⟪y, multiVecOf (Hxx.mulVec fun a ↦ y a)⟫ := by
  intro Y By Sy δb δσ F
  have hB : ⟪matToVec By, matToVec P⟫ =
      2 * ⟪b_y, multiVecOf (P.mulVec fun a ↦ y a)⟫ +
        ∑ j : Fin m, ⟪σ_y j, multiVecOf (P.mulVec fun a ↦ σ_y j a)⟫ := by
    dsimp only [By]
    rw [matToVec_add, inner_add_left, inner_sym_outer_eq b_y y P hP]
    have hsum : matToVec (∑ j : Fin m, Matrix.vecMulVec (fun a ↦ σ_y j a) (fun b ↦ σ_y j b)) =
        ∑ j : Fin m, matToVec (Matrix.vecMulVec (fun a ↦ σ_y j a) (fun b ↦ σ_y j b)) := by
      ext k; simp [matToVec, Matrix.sum_apply, multiVecOf_apply]
    rw [hsum, sum_inner]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ matrix_outer_quad_form (σ_y j) P
  have hSy : (∑ j : Fin m, ⟪matToVec (Sy j), matToVec (Q j)⟫) =
      2 * ∑ j : Fin m, ⟪σ_y j, multiVecOf ((Q j).mulVec fun a ↦ y a)⟫ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ inner_sym_outer_eq (σ_y j) y (Q j) (hQ j)
  have hb_cancel : ⟪matToVec Y, matToVec (bxᵀ * P + P * bx)⟫ =
      2 * ⟪multiVecOf (bx.mulVec fun a ↦ y a), multiVecOf (P.mulVec fun a ↦ y a)⟫ := by
    rw [matToVec_add, inner_add_right, ← inner_mul_left_outer, ← inner_mul_right_outer,
      ← inner_add_left, ← matToVec_add]
    exact inner_sym_outer_eq (multiVecOf (bx.mulVec fun a ↦ y a)) y P hP
  have hσ_quad : ∀ j : Fin m, ⟪matToVec Y, matToVec ((σx j)ᵀ * P * σx j)⟫ =
      ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf (P.mulVec fun a ↦ (multiVecOf ((σx j).mulVec fun c ↦ y c)) a)⟫ := fun j ↦ by
    have h1 : ⟪matToVec Y, matToVec ((σx j)ᵀ * (P * σx j))⟫ =
        ⟪matToVec (Matrix.vecMulVec
          (fun a ↦ (multiVecOf ((σx j).mulVec fun a ↦ y a)) a) (fun b ↦ y b)),
          matToVec (P * σx j)⟫ := (inner_mul_left_outer (σx j) y y (P * σx j)).symm
    rw [Matrix.mul_assoc, h1, ← inner_mul_right_outer (σx j)
      (multiVecOf ((σx j).mulVec fun a ↦ y a)) y P]
    exact matrix_outer_quad_form (multiVecOf ((σx j).mulVec fun a ↦ y a)) P
  have hq_cancel : ∀ j : Fin m, ⟪matToVec Y, matToVec ((σx j)ᵀ * Q j + Q j * σx j)⟫ =
      2 * ⟪multiVecOf ((σx j).mulVec fun a ↦ y a), multiVecOf ((Q j).mulVec fun a ↦ y a)⟫ :=
    fun j ↦ by
      rw [matToVec_add, inner_add_right, ← inner_mul_left_outer, ← inner_mul_right_outer,
        ← inner_add_left, ← matToVec_add]
      exact inner_sym_outer_eq (multiVecOf ((σx j).mulVec fun a ↦ y a)) y (Q j) (hQ j)
  have hmat_sum : ∀ (g : Fin m → Matrix (Fin d) (Fin d) ℝ),
      matToVec (∑ j : Fin m, g j) = ∑ j : Fin m, matToVec (g j) := fun g ↦ by
    ext k; simp [matToVec, Matrix.sum_apply, multiVecOf_apply]
  have hF : ⟪matToVec Y, matToVec F⟫ =
      2 * ⟪multiVecOf (bx.mulVec fun a ↦ y a), multiVecOf (P.mulVec fun a ↦ y a)⟫ +
      (∑ j : Fin m, ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf (P.mulVec fun a ↦ (multiVecOf ((σx j).mulVec fun c ↦ y c)) a)⟫) +
      2 * (∑ j : Fin m, ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf ((Q j).mulVec fun a ↦ y a)⟫) +
      ⟪y, multiVecOf (Hxx.mulVec fun a ↦ y a)⟫ := by
    dsimp only [F]
    rw [matToVec_add, matToVec_add, matToVec_add,
      inner_add_right, inner_add_right, inner_add_right,
      hb_cancel, hmat_sum, inner_sum, hmat_sum, inner_sum, matrix_outer_quad_form]
    simp_rw [hσ_quad, hq_cancel]
    rw [← Finset.mul_sum]
  have hsym_P : ∀ u v : MultiState d,
      ⟪u, multiVecOf (P.mulVec fun a ↦ v a)⟫ = ⟪v, multiVecOf (P.mulVec fun a ↦ u a)⟫ :=
    fun u v ↦ by
      simp only [PiLp.inner_apply, multiVecOf_apply, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      have hPab : P b a = P a b := by
        have := congrFun (congrFun hP a) b; simpa only [Matrix.transpose_apply] using this
      rw [hPab]; ring
  have hdiff_σ : ∀ j : Fin m,
      ⟪σ_y j, multiVecOf (P.mulVec fun a ↦ σ_y j a)⟫ -
      ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf (P.mulVec fun a ↦ (multiVecOf ((σx j).mulVec fun c ↦ y c)) a)⟫ =
      ⟪δσ j, multiVecOf (P.mulVec fun a ↦ δσ j a)⟫ +
      2 * ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf (P.mulVec fun a ↦ δσ j a)⟫ := fun j ↦ by
    set s := multiVecOf ((σx j).mulVec fun a ↦ y a)
    have hsplit : σ_y j = s + δσ j := by dsimp only [δσ, s]; abel
    have hmul_add : multiVecOf (P.mulVec fun a ↦ (s + δσ j) a) =
        multiVecOf (P.mulVec fun a ↦ s a) + multiVecOf (P.mulVec fun a ↦ δσ j a) := by
      ext a
      simp only [multiVecOf_apply, PiLp.add_apply, Matrix.mulVec, dotProduct,
        mul_add, Finset.sum_add_distrib]
    rw [hsplit, hmul_add, inner_add_left, inner_add_right, inner_add_right, hsym_P (δσ j) s]
    ring
  rw [hB, hSy, hF]
  have hd_b : ⟪δb, multiVecOf (P.mulVec fun a ↦ y a)⟫ =
      ⟪b_y, multiVecOf (P.mulVec fun a ↦ y a)⟫ -
        ⟪multiVecOf (bx.mulVec fun a ↦ y a), multiVecOf (P.mulVec fun a ↦ y a)⟫ :=
    inner_sub_left _ _ _
  have hd_q : (∑ j : Fin m, ⟪δσ j, multiVecOf ((Q j).mulVec fun a ↦ y a)⟫) =
      (∑ j : Fin m, ⟪σ_y j, multiVecOf ((Q j).mulVec fun a ↦ y a)⟫) -
        ∑ j : Fin m, ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
          multiVecOf ((Q j).mulVec fun a ↦ y a)⟫ := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ inner_sub_left _ _ _
  have hd_σ : (∑ j : Fin m, ⟪σ_y j, multiVecOf (P.mulVec fun a ↦ σ_y j a)⟫) -
      (∑ j : Fin m, ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf (P.mulVec fun a ↦ (multiVecOf ((σx j).mulVec fun c ↦ y c)) a)⟫) =
      (∑ j : Fin m, ⟪δσ j, multiVecOf (P.mulVec fun a ↦ δσ j a)⟫) +
      2 * (∑ j : Fin m, ⟪multiVecOf ((σx j).mulVec fun a ↦ y a),
        multiVecOf (P.mulVec fun a ↦ δσ j a)⟫) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ hdiff_σ j
  linarith

end Algebra

/-! ### 2. Right-Lebesgue Differentiation and Linear Variational SDE `L²` Bounds -/

section SpikeBounds

/-- Right-Lebesgue differentiation theorem on `ℝ`: for every integrable `f : ℝ → ℝ`,
`ε⁻¹ ∫_{t}^{t+ε} f(r) dr → f(t)` as `ε → 0⁺` for `volume`-almost every `t ∈ ℝ`. -/
theorem ae_tendsto_right_average_Ioc {f : ℝ → ℝ} (hf : Integrable f volume) :
    ∀ᵐ t : ℝ ∂volume,
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ r in Set.Ioc t (t + ε), f r) (𝓝[>] 0) (𝓝 (f t)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average (μ := volume)
    hf.locallyIntegrable 1] with t ht
  have h := ht (l := 𝓝[>] (0 : ℝ)) (fun ε : ℝ ↦ t + ε / 2) (fun ε : ℝ ↦ ε / 2)
    (by
      have hdiv : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝 (0 : ℝ)) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).div_const (2 : ℝ)
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (fun ε : ℝ ↦ ε / 2)
        (hdiv.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact half_pos hε)
    (by
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp only [one_mul, Metric.mem_closedBall, Real.dist_eq]
      rw [show t - (t + ε / 2) = -(ε / 2) by ring, abs_neg, abs_of_pos (half_pos hε)])
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hball : Metric.closedBall (t + ε / 2) (ε / 2) = Set.Icc t (t + ε) := by
    rw [Real.closedBall_eq_Icc]; congr 1 <;> ring
  rw [hball, setAverage_eq, Real.volume_real_Icc_of_le (by linarith : t ≤ t + ε),
    add_sub_cancel_left, smul_eq_mul, integral_Icc_eq_integral_Ioc]

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- **Linear variational SDE `L²` stability via Grönwall (`16.14`, [peng1990]).**
For any `d`-dimensional, `m`-Brownian linear variational SDE
`dy_t = (b_x y_t + r^b_t) dt + ∑_j (σ_{j,x} y_t + r^σ_{j,t}) dW_j(t)` with `y₀ = 0`, bounded
Jacobians `matFrobSq (b_x), matFrobSq (σ_{j,x}) ≤ M²`, and predictable `L²` forcings `(r^b, r^σ)`:
`𝔼‖y_t‖² ≤ (∫₀ᵀ 𝔼‖r^b‖² + 2 ∫₀ᵀ 𝔼‖r^σ‖²_F) * exp ((2 M + 1 + 2 m M²) t)`.
This immediately gives `𝔼‖y_ε(t)‖² = O(ε)` for first-order spike variations and
`𝔼‖z_ε(t)‖² = O(ε²)` for second-order spike variations.

Adapted from [peng1990]: differs from Lemma 3 by deriving the explicit exponential Grönwall
constant directly from `multiItoProduct_expected_eq` and `multi_integral_gronwall_le`. -/
@[main_result, cite peng1990 "Lemma 3 (Variational SDE L2 estimates)"
  (relation := adapted)]
theorem multi_spike_variation_linear_l2_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} {M : ℝ≥0}
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (hbx_bd : ∀ t ω, matFrobSq (bx t ω) ≤ (M : ℝ) ^ 2)
    (hσx_bd : ∀ j t ω, matFrobSq (σx j t ω) ≤ (M : ℝ) ^ 2)
    (bY rb : Fin d → PredictableL2 μ ℱ T)
    (σY rσ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (hb_eq : ∀ a : Fin d, ⇑(bY a) =ᵐ[(timeMeasureT T).prod μ] fun p ↦
      ((bx p.1 p.2).mulVec fun c ↦
        multiItoProcess hW T (0 : Ω → MultiState d) bY σY p.1 p.2 c) a + ⇑(rb a) p)
    (hσ_eq : ∀ a j, ⇑(σY a j) =ᵐ[(timeMeasureT T).prod μ] fun p ↦
      ((σx j p.1 p.2).mulVec fun c ↦
        multiItoProcess hW T (0 : Ω → MultiState d) bY σY p.1 p.2 c) a + ⇑(rσ a j) p)
    {t : ℝ≥0} (htT : t ≤ T) :
    let y := multiItoProcess hW T (0 : Ω → MultiState d) bY σY
    ∫ ω, ‖y t ω‖ ^ 2 ∂μ ≤
      ((∑ a : Fin d, ‖rb a‖ ^ 2) + 2 * ∑ a : Fin d, ∑ j : Fin m, ‖rσ a j‖ ^ 2) *
        Real.exp ((2 * (M : ℝ) + 1 + 2 * (m : ℝ) * (M : ℝ) ^ 2) * (t : ℝ)) := by
  intro y
  have hmul_bd : ∀ (A : Matrix (Fin d) (Fin d) ℝ) (v : MultiState d),
      matFrobSq A ≤ (M : ℝ) ^ 2 → ‖multiVecOf (A.mulVec fun c ↦ v c)‖ ^ 2 ≤
        (M : ℝ) ^ 2 * ‖v‖ ^ 2 := fun A v hA ↦ by
    rw [multiVecOf_norm_sq, EuclideanSpace.real_norm_sq_eq]
    calc ∑ a : Fin d, (A.mulVec (fun c ↦ v c) a) ^ 2
        ≤ ∑ a : Fin d, (∑ c : Fin d, (A a c) ^ 2) * (∑ c : Fin d, (v c) ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ by
            simpa only [Matrix.mulVec, dotProduct] using
              Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun c ↦ A a c) (fun c ↦ v c)
      _ = matFrobSq A * ∑ c : Fin d, (v c) ^ 2 := by rw [← Finset.sum_mul]; rfl
      _ ≤ (M : ℝ) ^ 2 * ∑ c : Fin d, (v c) ^ 2 :=
          mul_le_mul_of_nonneg_right hA (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  let K : ℝ := 2 * (M : ℝ) + 1 + 2 * (m : ℝ) * (M : ℝ) ^ 2
  let A : ℝ := (∑ a : Fin d, ‖rb a‖ ^ 2) + 2 * ∑ a : Fin d, ∑ j : Fin m, ‖rσ a j‖ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hA_nn : 0 ≤ A := by positivity
  let φ : ℝ → ℝ := fun s ↦
    if s ≤ (T : ℝ) then ∫ ω, ‖y (Real.toNNReal s) ω‖ ^ 2 ∂μ else 0
  have hφ_int : IntegrableOn φ (Set.Ioc 0 (T : ℝ)) volume := by
    have hpy : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, (y p.1 p.2 a) ^ 2)
        ((timeMeasureT T).prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        (OptimalControl.Stochastic.Multidim.multiItoProcess_memLp_prod hW
          (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
          stronglyMeasurable_const MemLp.zero bY σY a).integrable_sq
    have hleft : Integrable (fun r : ℝ≥0 ↦ ∫ ω, ‖y r ω‖ ^ 2 ∂μ) (timeMeasureT T) :=
      (hpy.congr (ae_of_all _ fun p ↦ (EuclideanSpace.real_norm_sq_eq _).symm)).integral_prod_left
    have he := measurableEmbedding_nnrealCoe
    have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc (0 : ℝ) (T : ℝ) = Set.Ioc 0 T := by
      ext u; simp
    have hsub : Set.Ioc (0 : ℝ) (T : ℝ) ⊆ Set.range ((↑) : ℝ≥0 → ℝ) := by
      rintro x ⟨hx, -⟩; exact ⟨⟨x, hx.le⟩, rfl⟩
    have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) (timeMeasureT T) =
        volume.restrict (Set.Ioc 0 (T : ℝ)) := by
      rw [timeMeasureT, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
        timeMeasure, he.map_comap, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr hsub]
    have hint : IntegrableOn (fun s : ℝ ↦ ∫ ω, ‖y (Real.toNNReal s) ω‖ ^ 2 ∂μ)
        (Set.Ioc 0 (T : ℝ)) volume := by
      rw [IntegrableOn, ← hmap, he.integrable_map_iff]
      simpa only [Function.comp_def, Real.toNNReal_coe] using hleft
    exact hint.congr_fun (fun s hs ↦ by simp only [φ, hs.2, ite_true]) measurableSet_Ioc
  have hφ_ineq : ∀ s ∈ Set.Icc 0 (T : ℝ), φ s ≤ A + K * ∫ r in Set.Ioc 0 s, φ r := by
    intro s hs
    set sn : ℝ≥0 := Real.toNNReal s
    have hsnT : sn ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    have hsn_coe : (sn : ℝ) = s := Real.coe_toNNReal s hs.1
    have hφs : φ s = ∫ ω, ‖y sn ω‖ ^ 2 ∂μ := by simp [φ, hs.2, sn]
    rw [hφs]
    have hprod := multiItoProduct_expected_eq hW hsnT
      (X₁₀ := (0 : Ω → MultiState d)) (X₂₀ := (0 : Ω → MultiState d))
      stronglyMeasurable_const stronglyMeasurable_const MemLp.zero MemLp.zero bY bY σY σY
    dsimp only at hprod
    simp only [real_inner_self_eq_norm_sq, Pi.zero_apply, norm_zero, zero_pow two_ne_zero,
      integral_zero, sub_zero] at hprod
    rw [hprod]
    let μsn : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc 0 sn)
    have hμ_le : μsn.prod μ ≤ (timeMeasureT T).prod μ :=
      Measure.prod_mono (restrict_Ioc_le_timeMeasureT hsnT) le_rfl
    have hrb_eq : ∀ a, ‖rb a‖ ^ 2 = ∫ p, (⇑(rb a) p) ^ 2 ∂((timeMeasureT T).prod μ) := fun a ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      have h1 : (∫ p, ⟪⇑(rb a) p, ⇑(rb a) p⟫ ∂(trimMeasureT (μ := μ) T ℱ)) =
          ∫ p, (⇑(rb a) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
      rw [h1]
      simpa only [trimMeasureT, Pi.pow_apply] using
        (integral_trim ℱ.predictable_le_prod
          ((Lp.stronglyMeasurable (rb a)).pow 2)).symm
    have hrσ_eq : ∀ a j, ‖rσ a j‖ ^ 2 = ∫ p, (⇑(rσ a j) p) ^ 2 ∂((timeMeasureT T).prod μ) :=
      fun a j ↦ by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        have h1 : (∫ p, ⟪⇑(rσ a j) p, ⇑(rσ a j) p⟫ ∂(trimMeasureT (μ := μ) T ℱ)) =
            ∫ p, (⇑(rσ a j) p) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
          integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
        rw [h1]
        simpa only [trimMeasureT, Pi.pow_apply] using
          (integral_trim ℱ.predictable_le_prod
            ((Lp.stronglyMeasurable (rσ a j)).pow 2)).symm
    have hpt_bd : ∀ᵐ p : ℝ≥0 × Ω ∂(μsn.prod μ),
        ⟪y p.1 p.2, multiVecOf fun a ↦ ⇑(bY a) p⟫ +
          ⟪multiVecOf fun a ↦ ⇑(bY a) p, y p.1 p.2⟫ +
          frobNormSq (fun a j ↦ ⇑(σY a j) p) ≤
        K * ‖y p.1 p.2‖ ^ 2 + (∑ a : Fin d, (⇑(rb a) p) ^ 2) +
          2 * ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 := by
      filter_upwards [ae_mono hμ_le (ae_all_iff.mpr hb_eq),
        ae_mono hμ_le (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hσ_eq a))] with p hbp hσp
      have hby_vec : (multiVecOf fun a ↦ ⇑(bY a) p) =
          multiVecOf ((bx p.1 p.2).mulVec fun c ↦ y p.1 p.2 c) +
            multiVecOf fun a ↦ ⇑(rb a) p := by
        ext a; exact hbp a
      have hdrift : 2 * ⟪y p.1 p.2, multiVecOf fun a ↦ ⇑(bY a) p⟫ ≤
          (2 * (M : ℝ) + 1) * ‖y p.1 p.2‖ ^ 2 + ∑ a : Fin d, (⇑(rb a) p) ^ 2 := by
        rw [hby_vec, inner_add_right]
        have h1 : ⟪y p.1 p.2, multiVecOf ((bx p.1 p.2).mulVec fun c ↦ y p.1 p.2 c)⟫ ≤
            (M : ℝ) * ‖y p.1 p.2‖ ^ 2 := by
          have hcs := real_inner_le_norm (y p.1 p.2)
            (multiVecOf ((bx p.1 p.2).mulVec fun c ↦ y p.1 p.2 c))
          have hmb := Real.sqrt_le_sqrt (hmul_bd (bx p.1 p.2) (y p.1 p.2) (hbx_bd p.1 p.2))
          rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg _),
            Real.sqrt_sq M.coe_nonneg, Real.sqrt_sq (norm_nonneg _)] at hmb
          nlinarith [norm_nonneg (y p.1 p.2)]
        have h2 : 2 * ⟪y p.1 p.2, multiVecOf fun a ↦ ⇑(rb a) p⟫ ≤
            ‖y p.1 p.2‖ ^ 2 + ∑ a : Fin d, (⇑(rb a) p) ^ 2 := by
          have hcs := real_inner_le_norm (y p.1 p.2) (multiVecOf fun a ↦ ⇑(rb a) p)
          have hrn := multiVecOf_norm_sq (fun a ↦ ⇑(rb a) p)
          nlinarith [sq_nonneg (‖y p.1 p.2‖ - ‖multiVecOf fun a ↦ ⇑(rb a) p‖)]
        linarith
      have hdiff : frobNormSq (fun a j ↦ ⇑(σY a j) p) ≤
          2 * (m : ℝ) * (M : ℝ) ^ 2 * ‖y p.1 p.2‖ ^ 2 +
            2 * ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 := by
        rw [frobNormSq_eq_sum_sq]
        have hstep : ∑ a : Fin d, ∑ j : Fin m, (⇑(σY a j) p) ^ 2 ≤
            ∑ a : Fin d, ∑ j : Fin m,
              (2 * (((σx j p.1 p.2).mulVec fun c ↦ y p.1 p.2 c) a) ^ 2 +
                2 * (⇑(rσ a j) p) ^ 2) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [hσp a j]; nlinarith [sq_nonneg (((σx j p.1 p.2).mulVec fun c ↦ y p.1 p.2 c) a -
              ⇑(rσ a j) p)]
        calc ∑ a : Fin d, ∑ j : Fin m, (⇑(σY a j) p) ^ 2
            ≤ 2 * (∑ j : Fin m, ‖multiVecOf ((σx j p.1 p.2).mulVec fun c ↦ y p.1 p.2 c)‖ ^ 2) +
                2 * ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 := by
              refine hstep.trans_eq ?_
              simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, multiVecOf_norm_sq]
              rw [Finset.sum_comm]
          _ ≤ 2 * (∑ _j : Fin m, (M : ℝ) ^ 2 * ‖y p.1 p.2‖ ^ 2) +
                2 * ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
                hmul_bd (σx j p.1 p.2) (y p.1 p.2) (hσx_bd j p.1 p.2)) (by norm_num)) le_rfl
          _ = 2 * (m : ℝ) * (M : ℝ) ^ 2 * ‖y p.1 p.2‖ ^ 2 +
                2 * ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hsym : ⟪multiVecOf fun a ↦ ⇑(bY a) p, y p.1 p.2⟫ =
          ⟪y p.1 p.2, multiVecOf fun a ↦ ⇑(bY a) p⟫ := real_inner_comm _ _
      dsimp only [K]; linarith
    have hiL : Integrable (fun p : ℝ≥0 × Ω ↦
        ⟪y p.1 p.2, multiVecOf fun a ↦ ⇑(bY a) p⟫ +
          ⟪multiVecOf fun a ↦ ⇑(bY a) p, y p.1 p.2⟫ +
          frobNormSq (fun a j ↦ ⇑(σY a j) p)) (μsn.prod μ) := by
      have hi1 : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪y p.1 p.2, multiVecOf fun a ↦ ⇑(bY a) p⟫) (μsn.prod μ) :=
        (integrable_finsetSum Finset.univ fun a _ ↦
          memLp_int_mul
            (OptimalControl.Stochastic.Multidim.multiItoProcess_memLp_prod hW
              (zero_le : (0 : ℝ≥0) ≤ sn) hsnT
              (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (0 : Ω → MultiState d))
              (MemLp.zero : MemLp (0 : Ω → MultiState d) 2 μ) bY σY a)
            ((predictableL2_memLp_prod (bY a)).mono_measure hμ_le)).congr
          (ae_of_all _ fun p ↦ by
            dsimp only
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun a _ ↦ by
              simp only [multiVecOf_apply, RCLike.inner_apply, conj_trivial]
              rw [mul_comm]; rfl)
      have hi2 : Integrable (fun p : ℝ≥0 × Ω ↦
          frobNormSq (fun a j ↦ ⇑(σY a j) p)) (μsn.prod μ) := by
        simp_rw [frobNormSq_eq_sum_sq]
        exact integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
          ((predictableL2_memLp_prod (σY a j)).mono_measure hμ_le).integrable_sq
      exact (hi1.add (hi1.congr (ae_of_all _ fun _ ↦ real_inner_comm _ _))).add hi2
    have hiy : Integrable (fun p : ℝ≥0 × Ω ↦ ‖y p.1 p.2‖ ^ 2) (μsn.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        (OptimalControl.Stochastic.Multidim.multiItoProcess_memLp_prod hW
          (zero_le : (0 : ℝ≥0) ≤ sn) hsnT
          stronglyMeasurable_const MemLp.zero bY σY a).integrable_sq).congr
        (ae_of_all _ fun p ↦ (EuclideanSpace.real_norm_sq_eq _).symm)
    have hirb : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(rb a) p) ^ 2) (μsn.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        ((predictableL2_memLp_prod (rb a)).mono_measure hμ_le).integrable_sq
    have hirσ : Integrable (fun p : ℝ≥0 × Ω ↦
        ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2) (μsn.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
        ((predictableL2_memLp_prod (rσ a j)).mono_measure hμ_le).integrable_sq
    have h12 : Integrable (fun p : ℝ≥0 × Ω ↦
        K * ‖y p.1 p.2‖ ^ 2 + ∑ a : Fin d, (⇑(rb a) p) ^ 2) (μsn.prod μ) :=
      (hiy.const_mul K).add hirb
    have hiR : Integrable (fun p : ℝ≥0 × Ω ↦
        K * ‖y p.1 p.2‖ ^ 2 + (∑ a : Fin d, (⇑(rb a) p) ^ 2) +
          2 * ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2) (μsn.prod μ) :=
      h12.add (hirσ.const_mul 2)
    have hmono := integral_mono_ae hiL hiR hpt_bd
    have hr_bd : ∫ p : ℝ≥0 × Ω,
        (K * ‖y p.1 p.2‖ ^ 2 + (∑ a : Fin d, (⇑(rb a) p) ^ 2) +
          2 * ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2) ∂(μsn.prod μ) =
        K * (∫ r in Set.Ioc 0 s, φ r) +
          (∫ p, ∑ a : Fin d, (⇑(rb a) p) ^ 2 ∂(μsn.prod μ)) +
          2 * (∫ p, ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 ∂(μsn.prod μ)) := by
      rw [int_add_pt h12 (hirσ.const_mul 2),
        int_add_pt (hiy.const_mul K) hirb, integral_const_mul, integral_const_mul,
        integral_prod _ hiy]
      congr 2; congr 1
      rw [MathFin.ItoIntegralProcessGeneral.timeMeasure_Ioc_eq_interval sn,
        intervalIntegral.integral_of_le (NNReal.coe_nonneg sn), hsn_coe]
      exact setIntegral_congr_fun measurableSet_Ioc fun r hr ↦ by
        simp [φ, hr.2.trans hs.2]
    have hA_le : (∫ p, ∑ a : Fin d, (⇑(rb a) p) ^ 2 ∂(μsn.prod μ)) +
        2 * (∫ p, ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 ∂(μsn.prod μ)) ≤ A := by
      have hb_le : (∫ p, ∑ a : Fin d, (⇑(rb a) p) ^ 2 ∂(μsn.prod μ)) ≤ ∑ a : Fin d, ‖rb a‖ ^ 2 := by
        refine (integral_mono_measure hμ_le
          (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (integrable_finsetSum Finset.univ fun a _ ↦
            (predictableL2_memLp_prod (rb a)).integrable_sq)).trans_eq ?_
        rw [int_finset_sum Finset.univ fun a _ ↦ (predictableL2_memLp_prod (rb a)).integrable_sq]
        exact Finset.sum_congr rfl fun a _ ↦ (hrb_eq a).symm
      have hσ_le : (∫ p, ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 ∂(μsn.prod μ)) ≤
          ∑ a : Fin d, ∑ j : Fin m, ‖rσ a j‖ ^ 2 := by
        refine (integral_mono_measure hμ_le
          (ae_of_all _ fun _ ↦ Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
          (integrable_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              (predictableL2_memLp_prod (rσ a j)).integrable_sq)).trans_eq ?_
        rw [int_finset_sum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            (predictableL2_memLp_prod (rσ a j)).integrable_sq]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [int_finset_sum Finset.univ fun j _ ↦ (predictableL2_memLp_prod (rσ a j)).integrable_sq]
        exact Finset.sum_congr rfl fun j _ ↦ (hrσ_eq a j).symm
      dsimp only [A]; linarith
    have hfin : (∫ r in Set.Ioc 0 sn, (∫ ω,
        ⟪y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(bY a) (r, ω))⟫ +
          ⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(bY a) (r, ω)), y r ω⟫ +
          frobInner (fun a j ↦ ⇑(σY a j) (r, ω)) (fun a j ↦ ⇑(σY a j) (r, ω)) ∂μ) ∂timeMeasure) ≤
        K * (∫ r in Set.Ioc 0 s, φ r) +
          (∫ p, ∑ a : Fin d, (⇑(rb a) p) ^ 2 ∂(μsn.prod μ)) +
          2 * (∫ p, ∑ a : Fin d, ∑ j : Fin m, (⇑(rσ a j) p) ^ 2 ∂(μsn.prod μ)) := by
      have hL_eq : (∫ r in Set.Ioc 0 sn, (∫ ω,
          ⟪y r ω, (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(bY a) (r, ω))⟫ +
            ⟪(WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(bY a) (r, ω)), y r ω⟫ +
            frobInner (fun a j ↦ ⇑(σY a j) (r, ω)) (fun a j ↦ ⇑(σY a j) (r, ω)) ∂μ)
          ∂timeMeasure) =
          ∫ p : ℝ≥0 × Ω,
            (⟪y p.1 p.2, multiVecOf fun a ↦ ⇑(bY a) p⟫ +
              ⟪multiVecOf fun a ↦ ⇑(bY a) p, y p.1 p.2⟫ +
              frobNormSq (fun a j ↦ ⇑(σY a j) p)) ∂(μsn.prod μ) := by
        simpa only [frobNormSq, multiVecOf, μsn] using (integral_prod _ hiL).symm
      exact (hL_eq.trans_le hmono).trans_eq hr_bd
    linarith
  have hφ_bdd : ∃ B : ℝ, ∀ s ∈ Set.Icc 0 (T : ℝ), φ s ≤ B := by
    let B : ℝ := 2 * (T : ℝ) * (∑ a : Fin d, ‖bY a‖ ^ 2) +
      2 * ∑ a : Fin d, ∑ j : Fin m, ‖σY a j‖ ^ 2
    refine ⟨B, fun s hs ↦ ?_⟩
    set sn : ℝ≥0 := Real.toNNReal s
    have hsnT : sn ≤ T := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [φ, hs.2, ite_true]
    have hbd := multiItoProcess_norm_sq_sub_le hW T (0 : Ω → MultiState d) bY σY
      (zero_le : (0 : ℝ≥0) ≤ sn) hsnT
    simp only [multiItoProcess_zero, Pi.zero_apply, sub_zero, NNReal.coe_zero] at hbd
    have hle_b : ∀ a : Fin d,
        ∫ z in Set.Ioc 0 sn ×ˢ (Set.univ : Set Ω), (⇑(bY a) z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) ≤ ‖bY a‖ ^ 2 := fun a ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine (setIntegral_le_integral (Lp.memLp (bY a)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq ?_
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
    have hle_σ : ∀ a : Fin d, ∀ j : Fin m,
        ∫ z in Set.Ioc 0 sn ×ˢ (Set.univ : Set Ω), (⇑(σY a j) z) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) ≤ ‖σY a j‖ ^ 2 := fun a j ↦ by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      refine (setIntegral_le_integral (Lp.memLp (σY a j)).integrable_sq
        (ae_of_all _ fun _ ↦ sq_nonneg _)).trans_eq ?_
      exact integral_congr_ae (ae_of_all _ fun _ ↦ by simp [sq])
    calc ∫ ω, ‖y sn ω‖ ^ 2 ∂μ
        ≤ 2 * (sn : ℝ) * ∑ a : Fin d,
            ∫ z in Set.Ioc 0 sn ×ˢ (Set.univ : Set Ω), (⇑(bY a) z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) +
          2 * ∑ a : Fin d, ∑ j : Fin m,
            ∫ z in Set.Ioc 0 sn ×ˢ (Set.univ : Set Ω), (⇑(σY a j) z) ^ 2
              ∂(trimMeasureT (μ := μ) T ℱ) := hbd
      _ ≤ B :=
        add_le_add
          (mul_le_mul (mul_le_mul_of_nonneg_left (by exact_mod_cast hsnT) (by norm_num))
            (Finset.sum_le_sum fun a _ ↦ hle_b a)
            (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
            (by positivity))
          (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ hle_σ a j)
            (by norm_num))
  obtain ⟨B, hB⟩ := hφ_bdd
  have hgr := multi_integral_gronwall_le hA_nn hK_nn hφ_int hB hφ_ineq (t : ℝ)
    ⟨NNReal.coe_nonneg t, by exact_mod_cast htT⟩
  have htn : (t : ℝ) ≤ (T : ℝ) := by exact_mod_cast htT
  simpa only [φ, htn, ite_true, Real.toNNReal_coe] using hgr

end SpikeBounds

/-! ### 3. Second-Order Duality, Variational Expansion, and Peng's Necessary SMP -/

section PengMaximumPrinciple

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- **Exact `d × d` matrix-valued second-order Itô–BSDE duality (`16.14`, [peng1990]).**
For any matrix Itô process `dY_t = B_t dt + Σ_t dW_t` with `Y₀ = 0` and any solution
`(P, Q, β₂, P₀)` of Peng's second-order adjoint BSDE `IsMultiSecondOrderAdjoint`:
`𝔼⟪Y_T, g_{xx}⟫_F = ∫₀ᵀ 𝔼(⟪B_r, P_r⟫_F + ∑_j ⟪Σ_{j,r}, Q_{j,r}⟫_F - ⟪Y_r, F(r, P_r, Q_r)⟫_F) dr`.

Adapted from [peng1990]: differs from Section 2 by applying `multi_stochastic_duality_identity`
isometrically on `MultiState (d * d)` via `matToVec`. -/
@[main_result, cite peng1990 "Theorem 2 (Second-order matrix adjoint duality)"
  (relation := adapted)]
theorem multi_peng_second_order_duality
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {gxx : Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Q : Fin (d * d) → Fin m → PredictableL2 μ ℱ T}
    {β₂ : Fin (d * d) → PredictableL2 μ ℱ T}
    {P₀ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx P Q β₂ P₀)
    (B : Fin (d * d) → PredictableL2 μ ℱ T)
    (S : Fin (d * d) → Fin m → PredictableL2 μ ℱ T) :
    let Y := multiItoProcess hW T (0 : Ω → MultiState (d * d)) B S
    (∫ ω, ⟪Y T ω, matToVec (gxx ω)⟫ ∂μ) =
      ∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪multiVecOf fun k ↦ ⇑(B k) (r, ω), matToVec (P r ω)⟫ -
          ⟪Y r ω, matToVec (secondOrderAdjointDriverMat bx σx Hxx r ω (P r ω)
            (fun j ↦ vecToMat (multiVecOf fun k ↦ ⇑(Q k j) (r, ω))))⟫ +
          frobInner (fun k j ↦ ⇑(S k j) (r, ω)) (fun k j ↦ ⇑(Q k j) (r, ω)) ∂μ)
        ∂timeMeasure := by
  intro Y
  have hdual := multi_stochastic_duality_identity hW (δX₀ := (0 : Ω → MultiState (d * d)))
    stronglyMeasurable_const hP.Y₀_sm MemLp.zero hP.Y₀_mem B β₂ S Q
  dsimp only at hdual
  have h0 : ∫ ω, ⟪(0 : Ω → MultiState (d * d)) ω, matToVec (P₀ ω)⟫ ∂μ = 0 := by simp
  rw [h0, sub_zero] at hdual
  have hterm : ∫ ω, ⟪Y T ω, matToVec (gxx ω)⟫ ∂μ =
      ∫ ω, ⟪Y T ω, multiItoProcess hW T (fun ω ↦ matToVec (P₀ ω))
        (fun k ↦ -β₂ k) Q T ω⟫ ∂μ :=
    integral_congr_ae (by
      filter_upwards [hP.eq_process, hP.terminal] with ω hp ht
      rw [← hp T le_rfl, ht])
  rw [hterm, hdual]
  have hβ_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      ∀ k : Fin (d * d), ⇑(β₂ k) p =
        matToVec (secondOrderAdjointDriverMat bx σx Hxx p.1 p.2 (P p.1 p.2)
          (fun j ↦ vecToMat (multiVecOf fun l ↦ ⇑(Q l j) p))) k :=
    ae_all_iff.mpr fun k ↦ (hP.driver_ae_prod k).mono fun p hp ↦ by
      rw [hp]; simp [secondOrderAdjointDriver, vecToMat_matToVec]
  have hP_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      matToVec (P p.1 p.2) =
        multiItoProcess hW T (fun ω ↦ matToVec (P₀ ω)) (fun k ↦ -β₂ k) Q p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hP.eq_process,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp ht
    exact hp p.1 ht.2
  have hβ_ae := Measure.ae_ae_of_ae_prod (hβ_prod.and hP_prod)
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [hβ_ae] with r hr
  refine integral_congr_ae (hr.mono fun ω ⟨hβ, hp⟩ ↦ ?_)
  have hβv : (multiVecOf fun k ↦ ⇑(β₂ k) (r, ω)) =
      matToVec (secondOrderAdjointDriverMat bx σx Hxx r ω (P r ω)
        (fun j ↦ vecToMat (multiVecOf fun l ↦ ⇑(Q l j) (r, ω)))) := by
    ext k; exact hβ k
  dsimp only
  rw [← hp, hβv]

/-- **Exact Peng (1990) second-order outer-product duality (`16.14`, [peng1990]).**
For a first-order variational state `y` with `dy = b_y dt + σ_y dW` (`y₀ = 0`) whose outer product
`y_t y_tᵀ` admits its Itô representation `(B, Σ)` and symmetric second-order adjoint `(P, Q)`:
`(1/2) 𝔼⟪y_T, g_{xx} y_T⟫ = (1/2) ∫₀ᵀ 𝔼(∑_j ⟪δσ_j, P δσ_j⟫ - ⟪y, H_{xx} y⟫) dr + R₂`,
where `R₂` collects the exact residual drift and spike cross-terms.

Adapted from [peng1990]: differs from Theorem 2 by combining `multi_peng_second_order_duality`
with the exact algebraic cancellation `matrix_outer_second_order_cancellation`. -/
@[main_result, cite peng1990 "Theorem 2 (Outer-product second-order duality)"
  (relation := adapted)]
theorem multi_peng_outer_product_duality
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {gxx : Ω → Matrix (Fin d) (Fin d) ℝ}
    {P : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Q : Fin (d * d) → Fin m → PredictableL2 μ ℱ T}
    {β₂ : Fin (d * d) → PredictableL2 μ ℱ T}
    {P₀ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hP : IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx P Q β₂ P₀)
    (hP_sym : ∀ᵐ ω ∂μ, ∀ t ≤ T, (P t ω)ᵀ = P t ω)
    (hQ_sym : ∀ k j, Q (matTransposePerm d k) j = Q k j)
    (y b_y : ℝ≥0 → Ω → MultiState d) (σ_y : Fin m → ℝ≥0 → Ω → MultiState d)
    (B : Fin (d * d) → PredictableL2 μ ℱ T)
    (S : Fin (d * d) → Fin m → PredictableL2 μ ℱ T)
    (hY_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiItoProcess hW T (0 : Ω → MultiState (d * d)) B S t ω =
        matToVec (Matrix.vecMulVec (fun a ↦ y t ω a) (fun b ↦ y t ω b)))
    (hB_eq : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      (multiVecOf fun k ↦ ⇑(B k) p) =
        matToVec (Matrix.vecMulVec (fun a ↦ b_y p.1 p.2 a) (fun b ↦ y p.1 p.2 b) +
          Matrix.vecMulVec (fun a ↦ y p.1 p.2 a) (fun b ↦ b_y p.1 p.2 b) +
          ∑ j : Fin m, Matrix.vecMulVec (fun a ↦ σ_y j p.1 p.2 a) (fun b ↦ σ_y j p.1 p.2 b)))
    (hS_eq : ∀ j : Fin m, ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      (multiVecOf fun k ↦ ⇑(S k j) p) =
        matToVec (Matrix.vecMulVec (fun a ↦ σ_y j p.1 p.2 a) (fun b ↦ y p.1 p.2 b) +
          Matrix.vecMulVec (fun a ↦ y p.1 p.2 a) (fun b ↦ σ_y j p.1 p.2 b))) :
    let δb r ω := b_y r ω - multiVecOf ((bx r ω).mulVec fun a ↦ y r ω a)
    let δσ j r ω := σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a)
    let Qm j r ω := vecToMat (multiVecOf fun k ↦ ⇑(Q k j) (r, ω))
    (1 / 2 : ℝ) * (∫ ω, ⟪y T ω, multiVecOf ((gxx ω).mulVec fun a ↦ y T ω a)⟫ ∂μ) =
      ∫ r in Set.Ioc 0 T,
        (∫ ω, (1 / 2 : ℝ) * (∑ j : Fin m, ⟪δσ j r ω,
            multiVecOf ((P r ω).mulVec fun a ↦ δσ j r ω a)⟫) -
          (1 / 2 : ℝ) * ⟪y r ω, multiVecOf ((Hxx r ω).mulVec fun a ↦ y r ω a)⟫ +
          ⟪δb r ω, multiVecOf ((P r ω).mulVec fun a ↦ y r ω a)⟫ +
          (∑ j : Fin m, ⟪δσ j r ω, multiVecOf ((Qm j r ω).mulVec fun a ↦ y r ω a)⟫) +
          (∑ j : Fin m, ⟪multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦ δσ j r ω a)⟫) ∂μ)
        ∂timeMeasure := by
  intro δb δσ Qm
  have hdual := multi_peng_second_order_duality hW hP B S
  dsimp only at hdual
  have hterm : (∫ ω, ⟪y T ω, multiVecOf ((gxx ω).mulVec fun a ↦ y T ω a)⟫ ∂μ) =
      ∫ ω, ⟪multiItoProcess hW T (0 : Ω → MultiState (d * d)) B S T ω, matToVec (gxx ω)⟫ ∂μ :=
    integral_congr_ae (hY_eq.mono fun ω hω ↦ by
      dsimp only; rw [hω T le_rfl, matrix_outer_quad_form])
  rw [hterm, hdual, ← integral_const_mul]
  have hQ_ae : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      ∀ j : Fin m, (Qm j p.1 p.2)ᵀ = Qm j p.1 p.2 :=
    ae_all_iff.mpr fun j ↦ ae_of_all _ fun p ↦ by
      ext a b
      change ⇑(Q (finProdFinEquiv (b, a)) j) p = ⇑(Q (finProdFinEquiv (a, b)) j) p
      have hτ : matTransposePerm d (finProdFinEquiv (a, b)) = finProdFinEquiv (b, a) := by
        dsimp [matTransposePerm]; rw [Equiv.symm_apply_apply]; rfl
      rw [← hτ, hQ_sym]
  have hY_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      multiItoProcess hW T (0 : Ω → MultiState (d * d)) B S p.1 p.2 =
        matToVec (Matrix.vecMulVec (fun a ↦ y p.1 p.2 a) (fun b ↦ y p.1 p.2 b)) := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hY_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hy ht
    exact hy p.1 ht.2
  have hP_prod : ∀ᵐ p : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ), (P p.1 p.2)ᵀ = P p.1 p.2 := by
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hP_sym,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp ht
    exact hp p.1 ht.2
  have hall := Measure.ae_ae_of_ae_prod
    (((hY_prod.and hB_eq).and (ae_all_iff.mpr hS_eq)).and (hP_prod.and hQ_ae))
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [hall] with r hr
  rw [← integral_const_mul]
  refine integral_congr_ae (hr.mono fun ω ⟨⟨⟨hYv, hBv⟩, hSv⟩, ⟨hPs, hQs⟩⟩ ↦ ?_)
  have hfrob : frobInner (fun k j ↦ ⇑(S k j) (r, ω)) (fun k j ↦ ⇑(Q k j) (r, ω)) =
      ∑ j : Fin m, ⟪multiVecOf fun k ↦ ⇑(S k j) (r, ω), matToVec (Qm j r ω)⟫ := by
    dsimp only [frobInner, Qm]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [PiLp.inner_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [multiVecOf_apply, matToVec_vecToMat, mul_comm]
  dsimp only
  rw [hYv, hBv, hfrob]
  simp_rw [hSv]
  have hcancel := matrix_outer_second_order_cancellation (bx r ω) (fun j ↦ σx j r ω) (Hxx r ω)
    (P r ω) (fun j ↦ Qm j r ω) hPs hQs (y r ω) (b_y r ω) (fun j ↦ σ_y j r ω)
  dsimp only [secondOrderAdjointDriverMat, δb, δσ, Qm] at hcancel ⊢
  linarith [hcancel]

/-- **Peng (1990) second-order spike-variational cost expansion (`16.14`, [peng1990]).**
Combines the first-order adjoint duality `(y_ε + z_ε, p)` and the second-order outer-product
duality `(y_ε y_εᵀ, P)` with the exact Taylor expansion of the terminal and running costs.
All quadratic terms in `y_ε` cancel identically against `H_{xx} = b_{xx}·p + ∑ σ_{xx}·q + ℓ_{xx}`,
producing the exact integral of `pengGeneralizedHamiltonian` over the spike window `Ioc t₀ (t₀ + ε)`
plus the explicit residual `R_ε`.

Adapted from [peng1990]: differs from Theorem 3 by stating the exact cancellation directly in
terms of `multi_stochastic_duality_identity`, `multi_peng_outer_product_duality`, and
`pengGeneralizedHamiltonian` over arbitrary nonconvex measurable control spaces. -/
@[main_result, cite peng1990 "Theorem 3 (Second-order spike variational formula)"
  (relation := adapted)]
theorem multi_peng_spike_variational_formula
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {t₀ ε : ℝ≥0} (hwin : t₀ + ε ≤ T)
    {bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ℓx : ℝ≥0 → Ω → MultiState d} {gx : Ω → MultiState d}
    {Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {gxx : Ω → Matrix (Fin d) (Fin d) ℝ}
    {p : ℝ≥0 → Ω → MultiState d}
    {q : Fin d → Fin m → PredictableL2 μ ℱ T}
    {β₁ : Fin d → PredictableL2 μ ℱ T} {p₀ : Ω → MultiState d}
    {P : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Q : Fin (d * d) → Fin m → PredictableL2 μ ℱ T}
    {β₂ : Fin (d * d) → PredictableL2 μ ℱ T} {P₀ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hp : IsMultiFirstOrderAdjoint hW T bx σx ℓx gx p q β₁ p₀)
    (hP : IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx P Q β₂ P₀)
    (hP_sym : ∀ᵐ ω ∂μ, ∀ t ≤ T, (P t ω)ᵀ = P t ω)
    (hQ_sym : ∀ k j, Q (matTransposePerm d k) j = Q k j)
    (δb_s : Fin d → PredictableL2 μ ℱ T)
    (δσ_s : Fin d → Fin m → PredictableL2 μ ℱ T)
    (b_y : ℝ≥0 → Ω → MultiState d) (σ_y : Fin m → ℝ≥0 → Ω → MultiState d)
    (B : Fin (d * d) → PredictableL2 μ ℱ T)
    (S : Fin (d * d) → Fin m → PredictableL2 μ ℱ T)
    (b_star : ℝ≥0 → Ω → MultiState d) (σ_star : Fin m → ℝ≥0 → Ω → MultiState d)
    (ℓ_star δℓ_s : ℝ≥0 → Ω → ℝ)
    (hsupp_b : ∀ a, ∀ᵐ p' : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      p'.1 ∉ Set.Ioc t₀ (t₀ + ε) → ⇑(δb_s a) p' = 0)
    (hsupp_σ : ∀ a j, ∀ᵐ p' : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      p'.1 ∉ Set.Ioc t₀ (t₀ + ε) → ⇑(δσ_s a j) p' = 0)
    (hsupp_ℓ : ∀ r ∈ Set.Ioc 0 T, r ∉ Set.Ioc t₀ (t₀ + ε) → ∀ ω, δℓ_s r ω = 0)
    (b_tot : Fin d → PredictableL2 μ ℱ T) (σ_tot : Fin d → Fin m → PredictableL2 μ ℱ T)
    (hb_tot_eq : ∀ a, ⇑(b_tot a) =ᵐ[(timeMeasureT T).prod μ] fun p' ↦
      ((bx p'.1 p'.2).mulVec fun c ↦
        multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot p'.1 p'.2 c) a + ⇑(δb_s a) p')
    (hσ_tot_eq : ∀ a j, ⇑(σ_tot a j) =ᵐ[(timeMeasureT T).prod μ] fun p' ↦
      ((σx j p'.1 p'.2).mulVec fun c ↦
        multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot p'.1 p'.2 c) a +
      ⇑(δσ_s a j) p')
    (hY_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T,
      multiItoProcess hW T (0 : Ω → MultiState (d * d)) B S t ω =
        matToVec (Matrix.vecMulVec
          (fun a ↦ multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot t ω a)
          (fun b ↦ multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot t ω b)))
    (hB_eq : ∀ᵐ p' : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      (multiVecOf fun k ↦ ⇑(B k) p') =
        matToVec (Matrix.vecMulVec (fun a ↦ b_y p'.1 p'.2 a)
          (fun b ↦ multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot p'.1 p'.2 b) +
          Matrix.vecMulVec
            (fun a ↦ multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot p'.1 p'.2 a)
            (fun b ↦ b_y p'.1 p'.2 b) +
          ∑ j : Fin m, Matrix.vecMulVec (fun a ↦ σ_y j p'.1 p'.2 a) (fun b ↦ σ_y j p'.1 p'.2 b)))
    (hS_eq : ∀ j : Fin m, ∀ᵐ p' : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      (multiVecOf fun k ↦ ⇑(S k j) p') =
        matToVec (Matrix.vecMulVec (fun a ↦ σ_y j p'.1 p'.2 a)
          (fun b ↦ multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot p'.1 p'.2 b) +
          Matrix.vecMulVec
            (fun a ↦ multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot p'.1 p'.2 a)
            (fun b ↦ σ_y j p'.1 p'.2 b)))
    (J_diff R_taylor : ℝ)
    (h_taylor :
      let y := multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot
      let Qm j r ω := vecToMat (multiVecOf fun k ↦ ⇑(Q k j) (r, ω))
      J_diff =
        (∫ ω, ⟪y T ω, gx ω⟫ ∂μ) +
        (1 / 2 : ℝ) * (∫ ω, ⟪y T ω, multiVecOf ((gxx ω).mulVec fun a ↦ y T ω a)⟫ ∂μ) +
        (∫ r in Set.Ioc 0 T,
          (∫ ω, ⟪y r ω, ℓx r ω⟫ +
            (1 / 2 : ℝ) * ⟪y r ω, multiVecOf ((Hxx r ω).mulVec fun a ↦ y r ω a)⟫ +
            δℓ_s r ω -
            ⟪b_y r ω - multiVecOf ((bx r ω).mulVec fun a ↦ y r ω a),
              multiVecOf ((P r ω).mulVec fun a ↦ y r ω a)⟫ -
            (∑ j : Fin m, ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
              multiVecOf ((Qm j r ω).mulVec fun a ↦ y r ω a)⟫) -
            (∑ j : Fin m, ⟪multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
              multiVecOf ((P r ω).mulVec fun a ↦
                (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) ∂μ)
          ∂timeMeasure) + R_taylor)
    (h_σy_eq : ∀ j : Fin m, ∀ᵐ p' : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
      σ_y j p'.1 p'.2 - multiVecOf ((σx j p'.1 p'.2).mulVec fun c ↦
        multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot p'.1 p'.2 c) =
      multiVecOf fun a ↦ ⇑(δσ_s a j) p')
    (hI1 : Integrable (fun p' : ℝ≥0 × Ω ↦
      let y := multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot
      ⟪multiVecOf fun a ↦ ⇑(δb_s a) p', p p'.1 p'.2⟫ +
        frobInner (fun a j ↦ ⇑(δσ_s a j) p') (fun a j ↦ ⇑(q a j) p') -
        ⟪y p'.1 p'.2, ℓx p'.1 p'.2⟫) ((timeMeasureT T).prod μ))
    (hI2 : Integrable (fun p' : ℝ≥0 × Ω ↦
      let y := multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot
      let Qm j r ω := vecToMat (multiVecOf fun k ↦ ⇑(Q k j) (r, ω))
      (1 / 2 : ℝ) * (∑ j : Fin m,
        ⟪σ_y j p'.1 p'.2 - multiVecOf ((σx j p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a),
          multiVecOf ((P p'.1 p'.2).mulVec fun a ↦
            (σ_y j p'.1 p'.2 -
              multiVecOf ((σx j p'.1 p'.2).mulVec fun c ↦ y p'.1 p'.2 c)) a)⟫) -
        (1 / 2 : ℝ) * ⟪y p'.1 p'.2, multiVecOf ((Hxx p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a)⟫ +
        ⟪b_y p'.1 p'.2 - multiVecOf ((bx p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a),
          multiVecOf ((P p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a)⟫ +
        (∑ j : Fin m,
          ⟪σ_y j p'.1 p'.2 - multiVecOf ((σx j p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a),
            multiVecOf ((Qm j p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a)⟫) +
        (∑ j : Fin m, ⟪multiVecOf ((σx j p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a),
          multiVecOf ((P p'.1 p'.2).mulVec fun a ↦
            (σ_y j p'.1 p'.2 -
              multiVecOf ((σx j p'.1 p'.2).mulVec fun c ↦ y p'.1 p'.2 c)) a)⟫))
      ((timeMeasureT T).prod μ))
    (hI3 : Integrable (fun p' : ℝ≥0 × Ω ↦
      let y := multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot
      let Qm j r ω := vecToMat (multiVecOf fun k ↦ ⇑(Q k j) (r, ω))
      ⟪y p'.1 p'.2, ℓx p'.1 p'.2⟫ +
        (1 / 2 : ℝ) * ⟪y p'.1 p'.2, multiVecOf ((Hxx p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a)⟫ +
        δℓ_s p'.1 p'.2 -
        ⟪b_y p'.1 p'.2 - multiVecOf ((bx p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a),
          multiVecOf ((P p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a)⟫ -
        (∑ j : Fin m,
          ⟪σ_y j p'.1 p'.2 - multiVecOf ((σx j p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a),
            multiVecOf ((Qm j p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a)⟫) -
        (∑ j : Fin m, ⟪multiVecOf ((σx j p'.1 p'.2).mulVec fun a ↦ y p'.1 p'.2 a),
          multiVecOf ((P p'.1 p'.2).mulVec fun a ↦
            (σ_y j p'.1 p'.2 -
              multiVecOf ((σx j p'.1 p'.2).mulVec fun c ↦ y p'.1 p'.2 c)) a)⟫))
      ((timeMeasureT T).prod μ)) :
    J_diff =
      (∫ r in Set.Ioc t₀ (t₀ + ε),
        (∫ ω,
          pengGeneralizedHamiltonian
            (b_star r ω + multiVecOf fun a ↦ ⇑(δb_s a) (r, ω))
            (fun j ↦ σ_star j r ω + multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω))
            (fun j ↦ σ_star j r ω)
            (ℓ_star r ω + δℓ_s r ω)
            (p r ω) (fun j ↦ multiVecOf fun a ↦ ⇑(q a j) (r, ω)) (P r ω) -
          pengGeneralizedHamiltonian
            (b_star r ω) (fun j ↦ σ_star j r ω) (fun j ↦ σ_star j r ω)
            (ℓ_star r ω)
            (p r ω) (fun j ↦ multiVecOf fun a ↦ ⇑(q a j) (r, ω)) (P r ω) ∂μ)
        ∂timeMeasure) + R_taylor := by
  let y := multiItoProcess hW T (0 : Ω → MultiState d) b_tot σ_tot
  let Qm j r ω := vecToMat (multiVecOf fun k ↦ ⇑(Q k j) (r, ω))
  -- 1. First-order duality via `multi_stochastic_duality_identity`
  have hd1 := multi_stochastic_duality_identity hW (δX₀ := (0 : Ω → MultiState d))
    stronglyMeasurable_const hp.Y₀_sm MemLp.zero hp.Y₀_mem b_tot β₁ σ_tot q
  dsimp only at hd1
  have h01 : ∫ ω, ⟪(0 : Ω → MultiState d) ω, p₀ ω⟫ ∂μ = 0 := by simp
  rw [h01, sub_zero] at hd1
  have ht1 : ∫ ω, ⟪y T ω, gx ω⟫ ∂μ =
      ∫ ω, ⟪y T ω, multiItoProcess hW T p₀ (fun a ↦ -β₁ a) q T ω⟫ ∂μ :=
    integral_congr_ae (by
      filter_upwards [hp.eq_process, hp.terminal] with ω h1 h2; rw [← h1 T le_rfl, h2])
  -- 2. Second-order duality via `multi_peng_outer_product_duality`
  have hd2 := multi_peng_outer_product_duality hW hP hP_sym hQ_sym y b_y σ_y B S
    hY_eq hB_eq hS_eq
  dsimp only at hd2
  -- 3. Combine and cancel all homogeneous terms + `ℓx` + `Hxx`
  have hsub_win : Set.Ioc t₀ (t₀ + ε) ⊆ Set.Ioc 0 T :=
    Set.Ioc_subset_Ioc (zero_le : (0 : ℝ≥0) ≤ t₀) hwin
  have h1_simp : (∫ ω, ⟪y T ω, gx ω⟫ ∂μ) =
      ∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
          frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) -
          ⟪y r ω, ℓx r ω⟫ ∂μ) ∂timeMeasure := by
    rw [ht1, hd1]
    have hβ_prod : ∀ᵐ p' : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
        ∀ a, ⇑(β₁ a) p' = firstOrderAdjointDriver bx σx ℓx p'.1 p'.2 (p p'.1 p'.2)
          (fun c j ↦ ⇑(q c j) p') a := ae_all_iff.mpr hp.driver_ae_prod
    have hp_prod : ∀ᵐ p' : ℝ≥0 × Ω ∂((timeMeasureT T).prod μ),
        p p'.1 p'.2 = multiItoProcess hW T p₀ (fun a ↦ -β₁ a) q p'.1 p'.2 := by
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hp.eq_process,
        Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p' h1 ht
      exact h1 p'.1 ht.2
    have hall := Measure.ae_ae_of_ae_prod
      (((hβ_prod.and hp_prod).and (ae_all_iff.mpr hb_tot_eq)).and
        (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hσ_tot_eq a)))
    refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
    filter_upwards [hall] with r hr
    refine integral_congr_ae (hr.mono fun ω ⟨⟨⟨hβ, hp_eq⟩, hbt⟩, hσt⟩ ↦ ?_)
    dsimp only
    rw [← hp_eq]
    have hbv : (multiVecOf fun a ↦ ⇑(b_tot a) (r, ω)) =
        multiVecOf ((bx r ω).mulVec fun c ↦ y r ω c) + multiVecOf fun a ↦ ⇑(δb_s a) (r, ω) := by
      ext a; exact hbt a
    have hβv : (multiVecOf fun a ↦ ⇑(β₁ a) (r, ω)) =
        matTransposeAct (bx r ω) (p r ω) +
        (∑ j : Fin m, matTransposeAct (σx j r ω) (multiVecOf fun a ↦ ⇑(q a j) (r, ω))) +
        ℓx r ω := by ext a; exact hβ a
    have hb_tr : ⟪multiVecOf ((bx r ω).mulVec fun c ↦ y r ω c), p r ω⟫ =
        ⟪y r ω, matTransposeAct (bx r ω) (p r ω)⟫ := by
      simp only [PiLp.inner_apply, multiVecOf_apply, matTransposeAct, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
        by ring
    have hσ_tr : frobInner (fun a j ↦ ⇑(σ_tot a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) =
        (∑ j : Fin m, ⟪y r ω, matTransposeAct (σx j r ω) (multiVecOf fun a ↦ ⇑(q a j) (r, ω))⟫) +
          frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) := by
      dsimp only [frobInner]
      have hs : ∑ a : Fin d, ∑ j : Fin m, ⇑(σ_tot a j) (r, ω) * ⇑(q a j) (r, ω) =
          (∑ j : Fin m, ∑ a : Fin d, ((σx j r ω).mulVec fun c ↦ y r ω c) a * ⇑(q a j) (r, ω)) +
          ∑ a : Fin d, ∑ j : Fin m, ⇑(δσ_s a j) (r, ω) * ⇑(q a j) (r, ω) := by
        calc _ = ∑ a : Fin d, ∑ j : Fin m,
              ((((σx j r ω).mulVec fun c ↦ y r ω c) a * ⇑(q a j) (r, ω)) +
                ⇑(δσ_s a j) (r, ω) * ⇑(q a j) (r, ω)) :=
              Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ by
                rw [hσt a j]; ring
          _ = (∑ a : Fin d, ∑ j : Fin m,
                ((σx j r ω).mulVec fun c ↦ y r ω c) a * ⇑(q a j) (r, ω)) +
              ∑ a : Fin d, ∑ j : Fin m, ⇑(δσ_s a j) (r, ω) * ⇑(q a j) (r, ω) := by
              simp_rw [Finset.sum_add_distrib]
          _ = _ := by rw [Finset.sum_comm]
      rw [hs]; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [PiLp.inner_apply, multiVecOf_apply, matTransposeAct, Matrix.mulVec, dotProduct,
        RCLike.inner_apply, conj_trivial, Finset.sum_mul]
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun c _ ↦
        by ring
    rw [hbv, hβv, hσ_tr, inner_add_left, hb_tr, inner_add_right, inner_add_right, inner_sum]
    ring
  -- Substitute `h1_simp` and `hd2` into `h_taylor`, then restrict to `Ioc t₀ (t₀ + ε)`.
  have hham_eq : ∀ r ω,
      pengGeneralizedHamiltonian
        (b_star r ω + multiVecOf fun a ↦ ⇑(δb_s a) (r, ω))
        (fun j ↦ σ_star j r ω + multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω))
        (fun j ↦ σ_star j r ω) (ℓ_star r ω + δℓ_s r ω)
        (p r ω) (fun j ↦ multiVecOf fun a ↦ ⇑(q a j) (r, ω)) (P r ω) -
      pengGeneralizedHamiltonian (b_star r ω) (fun j ↦ σ_star j r ω) (fun j ↦ σ_star j r ω)
        (ℓ_star r ω) (p r ω) (fun j ↦ multiVecOf fun a ↦ ⇑(q a j) (r, ω)) (P r ω) =
      ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
        frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) +
        (1 / 2 : ℝ) * ∑ j : Fin m,
          ⟪multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω),
            multiVecOf ((P r ω).mulVec fun a ↦ ⇑(δσ_s a j) (r, ω))⟫ +
        δℓ_s r ω := fun r ω ↦ by
    simp only [pengGeneralizedHamiltonian, inner_add_left, add_sub_cancel_left, sub_self,
      inner_zero_left, Finset.sum_const_zero, mul_zero, add_zero, Finset.sum_add_distrib]
    have hfrob : frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) =
        ∑ j : Fin m, ⟪multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω),
          multiVecOf fun a ↦ ⇑(q a j) (r, ω)⟫ := by
      dsimp only [frobInner]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by
        rw [PiLp.inner_apply]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm]
    rw [hfrob]; simp only [multiVecOf_apply]; ring
  dsimp only [y, Qm] at h_taylor ⊢
  rw [h_taylor, h1_simp, hd2]
  -- Show the spike integrand equals zero outside `Ioc t₀ (t₀ + ε)` and equals `Δℋ` inside.
  have hzero_out : ∀ᵐ r ∂(timeMeasureT T), r ∉ Set.Ioc t₀ (t₀ + ε) →
      (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
        frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) +
        (1 / 2 : ℝ) * ∑ j : Fin m,
          ⟪multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω),
            multiVecOf ((P r ω).mulVec fun a ↦ ⇑(δσ_s a j) (r, ω))⟫ +
        δℓ_s r ω ∂μ) = 0 := by
    have hsb := Measure.ae_ae_of_ae_prod (ae_all_iff.mpr hsupp_b)
    have hsσ := Measure.ae_ae_of_ae_prod (ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hsupp_σ a))
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hsb, hsσ] with r hr hb hs hnot
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hb, hs] with ω hωb hωs
    have hbv : (multiVecOf fun a ↦ ⇑(δb_s a) (r, ω)) = 0 := by ext a; exact hωb a hnot
    have hσv : ∀ j, (multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω)) = 0 := fun j ↦ by
      ext a; exact hωs a j hnot
    have hfv : frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) = 0 := by
      dsimp only [frobInner]
      exact Finset.sum_eq_zero fun a _ ↦ Finset.sum_eq_zero fun j _ ↦ by
        rw [hωs a j hnot, zero_mul]
    simp only [hbv, hσv, hfv, hsupp_ℓ r hr hnot ω, inner_zero_left,
      Finset.sum_const_zero, mul_zero, add_zero, Pi.zero_apply]
  have hcombine :
      (∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
          frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) -
          ⟪y r ω, ℓx r ω⟫ ∂μ) ∂timeMeasure) +
      (∫ r in Set.Ioc 0 T,
        (∫ ω, (1 / 2 : ℝ) * (∑ j : Fin m,
            ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) -
          (1 / 2 : ℝ) * ⟪y r ω, multiVecOf ((Hxx r ω).mulVec fun a ↦ y r ω a)⟫ +
          ⟪b_y r ω - multiVecOf ((bx r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦ y r ω a)⟫ +
          (∑ j : Fin m, ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((Qm j r ω).mulVec fun a ↦ y r ω a)⟫) +
          (∑ j : Fin m, ⟪multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) ∂μ)
        ∂timeMeasure) +
      (∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪y r ω, ℓx r ω⟫ +
          (1 / 2 : ℝ) * ⟪y r ω, multiVecOf ((Hxx r ω).mulVec fun a ↦ y r ω a)⟫ +
          δℓ_s r ω -
          ⟪b_y r ω - multiVecOf ((bx r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦ y r ω a)⟫ -
          (∑ j : Fin m, ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((Qm j r ω).mulVec fun a ↦ y r ω a)⟫) -
          (∑ j : Fin m, ⟪multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) ∂μ)
        ∂timeMeasure) =
      ∫ r in Set.Ioc t₀ (t₀ + ε),
        (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
          frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) +
          (1 / 2 : ℝ) * ∑ j : Fin m,
            ⟪multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω),
              multiVecOf ((P r ω).mulVec fun a ↦ ⇑(δσ_s a j) (r, ω))⟫ +
          δℓ_s r ω ∂μ) ∂timeMeasure := by
    have hsplit_win : (∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
          frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) +
          (1 / 2 : ℝ) * ∑ j : Fin m,
            ⟪multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω),
              multiVecOf ((P r ω).mulVec fun a ↦ ⇑(δσ_s a j) (r, ω))⟫ +
          δℓ_s r ω ∂μ) ∂timeMeasure) =
        ∫ r in Set.Ioc t₀ (t₀ + ε),
          (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
            frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) +
            (1 / 2 : ℝ) * ∑ j : Fin m,
              ⟪multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω),
                multiVecOf ((P r ω).mulVec fun a ↦ ⇑(δσ_s a j) (r, ω))⟫ +
            δℓ_s r ω ∂μ) ∂timeMeasure := by
      rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hzero_out] with r hz
      by_cases hmem : r ∈ Set.Ioc t₀ (t₀ + ε)
      · rw [Set.indicator_of_mem hmem, Set.indicator_of_mem (hsub_win hmem)]
      · by_cases hT : r ∈ Set.Ioc 0 T
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_mem hT, hz hT hmem]
        · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hT]
    rw [← hsplit_win]
    have h1_r : Integrable (fun r : ℝ≥0 ↦ ∫ ω,
        ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
          frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) -
          ⟪y r ω, ℓx r ω⟫ ∂μ) (timeMeasure.restrict (Set.Ioc 0 T)) := hI1.integral_prod_left
    have h2_r : Integrable (fun r : ℝ≥0 ↦ ∫ ω,
        (1 / 2 : ℝ) * (∑ j : Fin m,
            ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) -
          (1 / 2 : ℝ) * ⟪y r ω, multiVecOf ((Hxx r ω).mulVec fun a ↦ y r ω a)⟫ +
          ⟪b_y r ω - multiVecOf ((bx r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦ y r ω a)⟫ +
          (∑ j : Fin m, ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((Qm j r ω).mulVec fun a ↦ y r ω a)⟫) +
          (∑ j : Fin m, ⟪multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) ∂μ)
        (timeMeasure.restrict (Set.Ioc 0 T)) := hI2.integral_prod_left
    have h3_r : Integrable (fun r : ℝ≥0 ↦ ∫ ω,
        ⟪y r ω, ℓx r ω⟫ +
          (1 / 2 : ℝ) * ⟪y r ω, multiVecOf ((Hxx r ω).mulVec fun a ↦ y r ω a)⟫ +
          δℓ_s r ω -
          ⟪b_y r ω - multiVecOf ((bx r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦ y r ω a)⟫ -
          (∑ j : Fin m, ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((Qm j r ω).mulVec fun a ↦ y r ω a)⟫) -
          (∑ j : Fin m, ⟪multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) ∂μ)
        (timeMeasure.restrict (Set.Ioc 0 T)) := hI3.integral_prod_left
    have h12_r : Integrable (fun r : ℝ≥0 ↦
        (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb_s a) (r, ω), p r ω⟫ +
          frobInner (fun a j ↦ ⇑(δσ_s a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) -
          ⟪y r ω, ℓx r ω⟫ ∂μ) +
        (∫ ω, (1 / 2 : ℝ) * (∑ j : Fin m,
            ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) -
          (1 / 2 : ℝ) * ⟪y r ω, multiVecOf ((Hxx r ω).mulVec fun a ↦ y r ω a)⟫ +
          ⟪b_y r ω - multiVecOf ((bx r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦ y r ω a)⟫ +
          (∑ j : Fin m, ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((Qm j r ω).mulVec fun a ↦ y r ω a)⟫) +
          (∑ j : Fin m, ⟪multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
            multiVecOf ((P r ω).mulVec fun a ↦
              (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫) ∂μ))
        (timeMeasure.restrict (Set.Ioc 0 T)) := h1_r.add h2_r
    have hσ_ae := Measure.ae_ae_of_ae_prod (ae_all_iff.mpr h_σy_eq)
    rw [← int_add_pt h1_r h2_r, ← int_add_pt h12_r h3_r]
    refine integral_congr_ae ?_
    filter_upwards [hI1.prod_right_ae, hI2.prod_right_ae, hI3.prod_right_ae, hσ_ae]
      with r h1r h2r h3r hσr
    rw [← int_add_pt h1r h2r, ← int_add_pt (show Integrable (fun ω ↦ _ + _) μ from h1r.add h2r) h3r]
    refine integral_congr_ae (hσr.mono fun ω hσω ↦ ?_)
    dsimp only
    have hsq : ∑ j : Fin m,
        ⟪σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun a ↦ y r ω a),
          multiVecOf ((P r ω).mulVec fun a ↦
            (σ_y j r ω - multiVecOf ((σx j r ω).mulVec fun c ↦ y r ω c)) a)⟫ =
        ∑ j : Fin m,
          ⟪multiVecOf fun a ↦ ⇑(δσ_s a j) (r, ω),
            multiVecOf ((P r ω).mulVec fun a ↦ ⇑(δσ_s a j) (r, ω))⟫ :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [hσω j]; rfl
    rw [hsq]; ring
  congr 1; rw [hcombine]
  exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦
    integral_congr_ae (ae_of_all _ fun ω ↦ (hham_eq r ω).symm)

/-- **Peng's (1990) pointwise necessary stochastic maximum principle (`16.14`, [peng1990]).**
At any time `t₀ ∈ [0, T)` where the expected generalized Hamiltonian increment
`r ↦ 𝔼[Δℋ(r)]` satisfies the right-average limit `ε⁻¹ ∫_{t₀}^{t₀+ε} 𝔼[Δℋ(r)] dr → 𝔼[Δℋ(t₀)]`
and the second-order spike-variation remainder satisfies `R(ε) / ε → 0`, optimality
`0 ≤ J(u_ε) - J(u^*)` for all small `ε > 0` implies `0 ≤ 𝔼[Δℋ(t₀)]`.

Adapted from [peng1990]: differs from Theorem 3 by abstracting the right-Lebesgue limit over
arbitrary nonconvex control domains and finite horizons `T : ℝ≥0`. -/
@[main_result, cite peng1990 "Theorem 3 (Peng stochastic maximum principle, nonconvex U)"
  (relation := adapted)]
theorem multi_peng_necessary_smp_pointwise
    {T : ℝ≥0} {t₀ : ℝ} (ht₀ : t₀ < (T : ℝ))
    {ΔH_exp R : ℝ → ℝ}
    (h_opt : ∀ ε : ℝ, 0 < ε → t₀ + ε ≤ (T : ℝ) →
      0 ≤ (∫ r in Set.Ioc t₀ (t₀ + ε), ΔH_exp r) + R ε)
    (h_avg : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ∫ r in Set.Ioc t₀ (t₀ + ε), ΔH_exp r)
      (𝓝[>] 0) (𝓝 (ΔH_exp t₀)))
    (h_rem : Tendsto (fun ε : ℝ ↦ ε⁻¹ * R ε) (𝓝[>] 0) (𝓝 0)) :
    0 ≤ ΔH_exp t₀ := by
  have hsum : Tendsto (fun ε : ℝ ↦ ε⁻¹ * ((∫ r in Set.Ioc t₀ (t₀ + ε), ΔH_exp r) + R ε))
      (𝓝[>] 0) (𝓝 (ΔH_exp t₀)) := by
    simpa only [mul_add, add_zero] using h_avg.add h_rem
  refine ge_of_tendsto hsum ?_
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε < (T : ℝ) - t₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr ht₀))
  filter_upwards [self_mem_nhdsWithin, hev] with ε (hε : 0 < ε) hlt
  exact mul_nonneg (inv_nonneg.mpr hε.le) (h_opt ε hε (by linarith))

omit [IsProbabilityMeasure μ] in
/-- **Almost-everywhere and `ℱ t`-localized Peng stochastic maximum principle
(`16.14`, [yongzhou1999]).**
For an optimal control over an arbitrary (possibly nonconvex) control space `U` whose localized
spike variations on every event `A ∈ ℱ t` yield non-negative expected cost increments with
`o(ε)` remainder:
1. For `volume`-a.e. `t ∈ Ioo 0 T` and every `A ∈ ℱ t`, `0 ≤ ∫ ω in A, Δℋ(t, ω) ∂μ`.
2. Consequently, whenever `Δℋ(t)` is `ℱ t`-strongly measurable and integrable,
   `ℋ(t, X^*_t, u^*_t, p_t, q_t, P_t) ≤ ℋ(t, X^*_t, v, p_t, q_t, P_t)` holds `μ`-almost surely!

Adapted from [yongzhou1999]: differs from Chapter 3, Theorem 3.2 by deriving the a.e. pointwise
variational inequality directly via Mathlib's `IsUnifLocDoublingMeasure.ae_tendsto_average`
and `ℱ t`-set-integral localization. -/
@[main_result, cite yongzhou1999 "Chapter 3, Theorem 3.2 (General necessary SMP)"
  (relation := adapted)]
theorem multi_peng_necessary_smp_ae
    {T : ℝ≥0} {ΔH : ℝ → Ω → ℝ}
    (hΔH_int : ∀ A : Set Ω, Integrable (fun r : ℝ ↦ ∫ ω in A, ΔH r ω ∂μ) volume)
    {R : ℝ → Set Ω → ℝ → ℝ}
    (h_opt : ∀ t ∈ Set.Ioo (0 : ℝ) (T : ℝ), ∀ A : Set Ω, MeasurableSet[ℱ (Real.toNNReal t)] A →
      ∀ ε : ℝ, 0 < ε → t + ε ≤ (T : ℝ) →
        0 ≤ (∫ r in Set.Ioc t (t + ε), ∫ ω in A, ΔH r ω ∂μ) + R t A ε)
    (h_rem : ∀ t ∈ Set.Ioo (0 : ℝ) (T : ℝ), ∀ A : Set Ω, MeasurableSet[ℱ (Real.toNNReal t)] A →
      Tendsto (fun ε : ℝ ↦ ε⁻¹ * R t A ε) (𝓝[>] 0) (𝓝 0))
    (hΔH_sm : ∀ t ∈ Set.Ioo (0 : ℝ) (T : ℝ), StronglyMeasurable[ℱ (Real.toNNReal t)] (ΔH t))
    (hΔH_ω_int : ∀ t ∈ Set.Ioo (0 : ℝ) (T : ℝ), Integrable (ΔH t) μ) :
    (∀ A : Set Ω, ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioo (0 : ℝ) (T : ℝ) →
      MeasurableSet[ℱ (Real.toNNReal t)] A → 0 ≤ ∫ ω in A, ΔH t ω ∂μ) ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) (T : ℝ),
      (∀ A : Set Ω, MeasurableSet[ℱ (Real.toNNReal t)] A → 0 ≤ ∫ ω in A, ΔH t ω ∂μ) →
        ∀ᵐ ω ∂μ, 0 ≤ ΔH t ω) := by
  refine ⟨fun A ↦ ?_, fun t ht hall ↦ ?_⟩
  · filter_upwards [ae_tendsto_right_average_Ioc (hΔH_int A)] with t havg ht hA
    exact multi_peng_necessary_smp_pointwise ht.2 (h_opt t ht A hA) havg (h_rem t ht A hA)
  · let A : Set Ω := {ω : Ω | ΔH t ω < 0}
    have hA_m : MeasurableSet[ℱ (Real.toNNReal t)] A := by
      let _ : MeasurableSpace Ω := ℱ (Real.toNNReal t)
      exact measurableSet_lt (hΔH_sm t ht).measurable measurable_const
    have hA_mΩ : MeasurableSet A := ℱ.le (Real.toNNReal t) A hA_m
    have hge : 0 ≤ ∫ ω in A, ΔH t ω ∂μ := hall A hA_m
    have hle : ∫ ω in A, ΔH t ω ∂μ ≤ 0 :=
      setIntegral_nonpos hA_mΩ fun ω hω ↦ hω.le
    have hzero : ∫ ω in A, -ΔH t ω ∂μ = 0 := by
      rw [integral_neg, le_antisymm hle hge, neg_zero]
    have hae_neg : ∀ᵐ ω ∂(μ.restrict A), -ΔH t ω = 0 :=
      (integral_eq_zero_iff_of_nonneg_ae
        ((ae_restrict_mem hA_mΩ).mono fun ω hω ↦ neg_nonneg.mpr hω.le)
        ((hΔH_ω_int t ht).neg.integrableOn)).mp hzero
    exact (ae_restrict_iff' hA_mΩ).mp hae_neg |>.mono fun ω hω ↦
      le_of_not_gt fun hlt ↦ (lt_irrefl 0) (by linarith [hω hlt])

end PengMaximumPrinciple

end OptimizationDynamics.OptimalControl.Stochastic.Multidim
