/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.ByzantineAggregators
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Convex.Strong
import OptimizationDynamics.Distributed.GradientHelpers
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Sequences.Recurrence

/-!
# Byzantine-Robust Distributed Optimization (`21.19`)

This module formalizes Byzantine-robust distributed optimization via coordinate-wise trimmed
mean aggregation (`[yin2018]`):
- `trimmedMean1D` and `trimmedMean`: drops the `f` smallest and `f` largest worker values along
  each coordinate and averages the remaining `|V| - 2 f` entries.
- `trimmedMean_byzantine_deviation_le`: under at most `f` Byzantine workers (`2 f < |V|`,
  `|Hᶜ| ≤ f`), proves the deterministic robustness bound
  `‖trimmedMean f g - honestAvg‖ ≤ √d * (3 f / (|V| - 2 f)) * R`, where `R` bounds honest
  gradient dispersion `‖g_i - honestAvg‖` (`i ∈ H`).
- `byzantine_robust_gd_convergence`: establishes geometric convergence `(1 - α μ / 4)^K` in norm
  `‖x_K - xStar_H‖` of distributed gradient descent using `trimmedMean` to the heterogeneity-scaled
  statistical neighborhood `4 δ M_H / μ`, with exact linear convergence when honest stationary
  gradients agree (`M_H = 0`) or when `f = 0`.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed
open scoped InnerProductSpace

section ByzantineGD

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- General Byzantine-robust gradient descent trajectory predicate over an arbitrary real Hilbert
space `H` (`[yin2018]`): honest workers `i ∈ H_set` report exact gradients `F i (x k)`, Byzantine
workers `i ∉ H_set` report arbitrary vectors `g k i`, and the server aggregates via `agg`. -/
def IsByzantineAggregatedGD {H : Type*} [AddCommGroup H] [Module ℝ H]
    (agg : (V → H) → H) (α : ℝ) (H_set : Finset V)
    (F : V → H → H) (x : ℕ → H) (g : ℕ → V → H) : Prop :=
  (∀ k, ∀ i ∈ H_set, g k i = F i (x k)) ∧
  (∀ k, x (k + 1) = x k - α • agg (g k))

/-- Trajectory predicate for coordinate-wise trimmed-mean Byzantine-robust distributed gradient
descent (`[yin2018]`) on `EuclideanSpace ℝ (Fin d)`. -/
def IsByzantineGD {d : ℕ} (f : ℕ) (α : ℝ) (H_set : Finset V)
    (F : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : ℕ → EuclideanSpace ℝ (Fin d))
    (g : ℕ → V → EuclideanSpace ℝ (Fin d)) : Prop :=
  IsByzantineAggregatedGD (trimmedMean f) α H_set F x g

private lemma byz_det_contraction {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {obj : E → ℝ} {grad : E → E} {μ : ℝ} {L : NNReal}
    (hobj : StrongConvexOn Set.univ μ obj)
    (hgrad : ∀ y, HasFDerivAt obj (innerSL ℝ (grad y)) y)
    (hL : LipschitzWith L grad) (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : E} (hxStar : grad xStar = 0)
    {α : ℝ} (hα_pos : 0 < α) (hα_ub : α ≤ (L : ℝ)⁻¹) (y : E) :
    ‖y - α • grad y - xStar‖ ≤ (1 - α * μ / 2) * ‖y - xStar‖ := by
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have hsec := strongSmooth_sector_bound hobj hgrad hL hμ hμL y xStar
  rw [hxStar, sub_zero] at hsec
  have hnorm_sq : ‖y - α • grad y - xStar‖ ^ 2 =
      ‖y - xStar‖ ^ 2 - 2 * α * ⟪grad y, y - xStar⟫_ℝ + α ^ 2 * ‖grad y‖ ^ 2 := by
    have heq : y - α • grad y - xStar = (y - xStar) - α • grad y := by abel
    rw [heq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hα_pos.le, mul_pow]; ring
  have hLpμ : 0 < (L : ℝ) + μ := by linarith
  have h1 := mul_le_mul_of_nonneg_left hsec (show 0 ≤ 2 * α / ((L : ℝ) + μ) by positivity)
  have hlhs : (2 * α / ((L : ℝ) + μ)) * (μ * (L : ℝ) * ‖y - xStar‖ ^ 2 + ‖grad y‖ ^ 2) =
      (2 * α * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖y - xStar‖ ^ 2 +
        (2 * α / ((L : ℝ) + μ)) * ‖grad y‖ ^ 2 := by ring
  have hrhs : (2 * α / ((L : ℝ) + μ)) * (((L : ℝ) + μ) * ⟪grad y, y - xStar⟫_ℝ) =
      2 * α * ⟪grad y, y - xStar⟫_ℝ := by field_simp [hLpμ.ne']
  rw [hlhs, hrhs] at h1
  have hα_le_g : α ^ 2 * ‖grad y‖ ^ 2 ≤ (2 * α / ((L : ℝ) + μ)) * ‖grad y‖ ^ 2 := by
    have h2L : α ≤ 2 / ((L : ℝ) + μ) :=
      hα_ub.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hL_pos hLpμ]; linarith)
    have hα2 : α ^ 2 ≤ 2 * α / ((L : ℝ) + μ) := by
      have hmul := mul_le_mul_of_nonneg_left h2L hα_pos.le
      rw [← sq] at hmul; exact hmul.trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hα2 (sq_nonneg _)
  have hμ_ge : α * μ * ‖y - xStar‖ ^ 2 ≤
      (2 * α * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖y - xStar‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_div_iff₀ hLpμ]; nlinarith [mul_nonneg hα_pos.le hμ.le]
  have hsq_bd : ‖y - α • grad y - xStar‖ ^ 2 ≤ (1 - α * μ) * ‖y - xStar‖ ^ 2 := by linarith
  have hαμ : α * μ ≤ 1 := by
    have := mul_le_mul hα_ub hμL hμ.le (by positivity)
    simpa only [inv_mul_cancel₀ hL_pos.ne'] using this
  have hlin_nn : 0 ≤ 1 - α * μ / 2 := by linarith
  have hsq_cmp : (1 - α * μ) * ‖y - xStar‖ ^ 2 ≤ ((1 - α * μ / 2) * ‖y - xStar‖) ^ 2 := by
    have h2 : 1 - α * μ ≤ (1 - α * μ / 2) ^ 2 := by nlinarith [sq_nonneg (α * μ)]
    have hmul := mul_le_mul_of_nonneg_right h2 (sq_nonneg ‖y - xStar‖)
    exact hmul.trans_eq (by ring)
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hlin_nn (norm_nonneg _))]
  exact hsq_bd.trans hsq_cmp

omit [Fintype V] [DecidableEq V] in
/-- Convergence of Byzantine-robust distributed gradient descent (`[yin2018]`) over an arbitrary
real Hilbert space `H` for any `δ`-robust aggregator `agg : (V → H) → H` satisfying
`‖agg v - honestAvg v‖ ≤ δ * R` whenever honest vectors (`i ∈ H_set`) stay within dispersion `R`
of `honestAvg v`.
Under `μ`-strong convexity and `L`-smoothness of honest objectives and tolerance `8 δ L ≤ μ`,
constant stepsize `0 < α ≤ L⁻¹` yields geometric contraction `(1 - α μ / 4)^K` to `4 δ M_H / μ`.
This theorem differs from `[yin2018]` Theorem 4 by holding for an abstract `δ`-robust aggregator
over an arbitrary real Hilbert space `H`. -/
@[main_result, cite yin2018 "Theorem 4, Byzantine-robust GD with general robust aggregator"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Linear contraction (1 − α μ / 4)^K to 4 δ M_H / μ")]
theorem byzantine_robust_aggregator_gd_convergence
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (H_set : Finset V) (hH_ne : H_set.Nonempty)
    {obj : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hobj : ∀ i ∈ H_set, StrongConvexOn Set.univ μ (obj i))
    (hF : ∀ i ∈ H_set, ∀ y, HasFDerivAt (obj i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i ∈ H_set, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar_H : H} (hxStar : (H_set.card : ℝ)⁻¹ • ∑ i ∈ H_set, F i xStar_H = 0)
    {M_H : ℝ} (hM_nn : 0 ≤ M_H) (hM_bd : ∀ i ∈ H_set, ‖F i xStar_H‖ ≤ M_H)
    {agg : (V → H) → H} {δ : ℝ} (hδ_nn : 0 ≤ δ) (hδ_tol : 8 * δ * (L : ℝ) ≤ μ)
    (hagg : ∀ v : V → H, ∀ R : ℝ, 0 ≤ R →
      (∀ i ∈ H_set, ‖v i - (H_set.card : ℝ)⁻¹ • ∑ j ∈ H_set, v j‖ ≤ R) →
      ‖agg v - (H_set.card : ℝ)⁻¹ • ∑ j ∈ H_set, v j‖ ≤ δ * R)
    {α : ℝ} (hα_pos : 0 < α) (hα_L : α ≤ (L : ℝ)⁻¹)
    {x : ℕ → H} {g : ℕ → V → H}
    (hgd : IsByzantineAggregatedGD agg α H_set F x g) (K : ℕ) :
    ‖x K - xStar_H‖ ≤ (1 - α * μ / 4) ^ K * ‖x 0 - xStar_H‖ + 4 * δ * M_H / μ := by
  have hH_pos : 0 < H_set.card := Finset.Nonempty.card_pos hH_ne
  have hH_pos_r : (0 : ℝ) < H_set.card := Nat.cast_pos.mpr hH_pos
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  let obj_H := fun y ↦ (H_set.card : ℝ)⁻¹ * ∑ i ∈ H_set, obj i y
  let F_H := fun y ↦ (H_set.card : ℝ)⁻¹ • ∑ i ∈ H_set, F i y
  have hobj_H : StrongConvexOn Set.univ μ obj_H := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hsum : ∑ i ∈ H_set, obj i (a • x + b • y) ≤
        ∑ i ∈ H_set, (a * obj i x + b * obj i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) :=
      Finset.sum_le_sum fun i hi ↦ (hobj i hi).2 (Set.mem_univ x) (Set.mem_univ y) ha hb hab
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hH_pos_r.le)
    simp only [obj_H]
    calc
      (H_set.card : ℝ)⁻¹ * ∑ i ∈ H_set, obj i (a • x + b • y)
        ≤ (H_set.card : ℝ)⁻¹ *
            ∑ i ∈ H_set, (a * obj i x + b * obj i y - a * b * (μ / 2 * ‖x - y‖ ^ 2)) := hmul
      _ = a * ((H_set.card : ℝ)⁻¹ * ∑ i ∈ H_set, obj i x) +
            b * ((H_set.card : ℝ)⁻¹ * ∑ i ∈ H_set, obj i y) -
            a * b * (μ / 2 * ‖x - y‖ ^ 2) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
            Finset.sum_const, nsmul_eq_mul]
          field_simp [hH_pos_r.ne']
  have hF_H : ∀ y, HasFDerivAt obj_H (innerSL ℝ (F_H y)) y := fun y ↦ by
    have hsum := HasFDerivAt.fun_sum fun i hi ↦ hF i hi y
    have hsm := hsum.const_smul (H_set.card : ℝ)⁻¹
    convert hsm using 2
    ext z
    simp only [F_H, smul_apply, sum_apply,
      innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]
    rw [sum_inner]
  have hL_H : LipschitzWith L F_H := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : F_H x₁ - F_H x₂ = (H_set.card : ℝ)⁻¹ • ∑ i ∈ H_set, (F i x₁ - F i x₂) := by
      simp only [F_H, Finset.sum_sub_distrib, smul_sub]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hH_pos_r.le)]
    calc
      (H_set.card : ℝ)⁻¹ * ‖∑ i ∈ H_set, (F i x₁ - F i x₂)‖
        ≤ (H_set.card : ℝ)⁻¹ * ∑ i ∈ H_set, ‖F i x₁ - F i x₂‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hH_pos_r.le)
      _ ≤ (H_set.card : ℝ)⁻¹ * ∑ _i ∈ H_set, (L : ℝ) * ‖x₁ - x₂‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i hi ↦ by
              simpa only [dist_eq_norm] using (hL i hi).dist_le_mul x₁ x₂)
              (inv_nonneg.mpr hH_pos_r.le)
      _ = (L : ℝ) * ‖x₁ - x₂‖ := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            field_simp [hH_pos_r.ne']
  have hstep : ∀ k : ℕ, ‖x (k + 1) - xStar_H‖ ≤
      (1 - α * μ / 4) * ‖x k - xStar_H‖ + α * δ * M_H := fun k ↦ by
    have havg_eq : (H_set.card : ℝ)⁻¹ • ∑ j ∈ H_set, g k j = F_H (x k) := by
      refine congrArg ((H_set.card : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j hj ↦ ?_)
      exact hgd.1 k j hj
    have hhon_bd : ∀ i ∈ H_set,
        ‖g k i - (H_set.card : ℝ)⁻¹ • ∑ j ∈ H_set, g k j‖ ≤
          2 * (L : ℝ) * ‖x k - xStar_H‖ + M_H := fun i hi ↦ by
      rw [hgd.1 k i hi, havg_eq]
      have hsplit : F i (x k) - F_H (x k) =
          (F i (x k) - F i xStar_H) + F i xStar_H + (F_H xStar_H - F_H (x k)) := by
        dsimp only [F_H]; rw [hxStar, zero_sub]; abel
      have h1 : ‖F i (x k) - F i xStar_H‖ ≤ (L : ℝ) * ‖x k - xStar_H‖ := by
        simpa only [dist_eq_norm] using (hL i hi).dist_le_mul (x k) xStar_H
      have h2 : ‖F i xStar_H‖ ≤ M_H := hM_bd i hi
      have h3 : ‖F_H xStar_H - F_H (x k)‖ ≤ (L : ℝ) * ‖x k - xStar_H‖ := by
        have h3' := hL_H.dist_le_mul xStar_H (x k)
        rwa [dist_eq_norm, dist_eq_norm, norm_sub_rev xStar_H (x k)] at h3'
      rw [hsplit]
      linarith [norm_add_le (F i (x k) - F i xStar_H + F i xStar_H) (F_H xStar_H - F_H (x k)),
        norm_add_le (F i (x k) - F i xStar_H) (F i xStar_H)]
    have htrim_bd := hagg (g k) (2 * (L : ℝ) * ‖x k - xStar_H‖ + M_H) (by positivity) hhon_bd
    rw [havg_eq] at htrim_bd
    have hdet := byz_det_contraction hobj_H hF_H hL_H hμ hμL hxStar hα_pos hα_L (x k)
    have hsplit : x (k + 1) - xStar_H =
        (x k - α • F_H (x k) - xStar_H) + α • (F_H (x k) - agg (g k)) := by
      rw [hgd.2 k, smul_sub]; abel
    have htri := hsplit ▸ norm_add_le (x k - α • F_H (x k) - xStar_H)
      (α • (F_H (x k) - agg (g k)))
    have hsm : ‖α • (F_H (x k) - agg (g k))‖ = α * ‖agg (g k) - F_H (x k)‖ := by
      rw [norm_smul, Real.norm_of_nonneg hα_pos.le, norm_sub_rev]
    have hmul_trim := mul_le_mul_of_nonneg_left htrim_bd hα_pos.le
    have htol : 2 * α * δ * (L : ℝ) ≤ α * μ / 4 := by
      have := mul_le_mul_of_nonneg_left hδ_tol hα_pos.le; linarith
    have hc_mul := mul_le_mul_of_nonneg_right htol (norm_nonneg (x k - xStar_H))
    have hexp : α * (δ * (2 * (L : ℝ) * ‖x k - xStar_H‖ + M_H)) =
        (2 * α * δ * (L : ℝ)) * ‖x k - xStar_H‖ + α * δ * M_H := by ring
    linarith
  have hq_nn : 0 ≤ 1 - α * μ / 4 := by
    have h1 : α * μ ≤ 1 := by
      have := mul_le_mul hα_L hμL hμ.le (by positivity)
      simpa only [inv_mul_cancel₀ hL_pos.ne'] using this
    linarith
  have hq_lt1 : 1 - α * μ / 4 < 1 := by linarith [mul_pos hα_pos hμ]
  have hrec := le_pow_mul_add_one_sub_pow_mul_div (u := fun k ↦ ‖x k - xStar_H‖)
    hq_nn hq_lt1 hstep K
  have h1q : 1 - (1 - α * μ / 4) = α * μ / 4 := by ring
  have hdiv : (α * δ * M_H) / (1 - (1 - α * μ / 4)) = 4 * δ * M_H / μ := by
    rw [h1q]; field_simp [hα_pos.ne', hμ.ne']
  have hb_nn : 0 ≤ (α * δ * M_H) / (1 - (1 - α * μ / 4)) := by
    rw [hdiv]; positivity
  have hle1 : 1 - (1 - α * μ / 4) ^ K ≤ 1 := by linarith [pow_nonneg hq_nn K]
  have hle_b := mul_le_of_le_one_left hb_nn hle1
  rw [hdiv] at hle_b hrec
  linarith [hrec, hle_b]

/-- Convergence of Byzantine-robust distributed gradient descent (`[yin2018]`) using coordinate-wise
trimmed mean aggregation (`trimmedMean`) over `EuclideanSpace ℝ (Fin d)`.
This theorem differs from `[yin2018]` Theorem 4 by proving deterministic linear contraction to
`4 δ M_H / μ` for finite-sum strongly convex heterogeneous objectives as an explicit
instantiation of `byzantine_robust_aggregator_gd_convergence`. -/
@[main_result, cite yin2018 "Theorem 4, Byzantine-robust gradient descent via trimmed mean"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Linear contraction (1 − α μ / 4)^K to 4 δ M_H / μ")]
theorem byzantine_robust_gd_convergence {d f : ℕ} (hf_lt : 2 * f < Fintype.card V)
    (H_set : Finset V) (hH_byz : (H_setᶜ).card ≤ f)
    {obj : V → EuclideanSpace ℝ (Fin d) → ℝ}
    {F : V → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {μ : ℝ} {L : NNReal}
    (hobj : ∀ i ∈ H_set, StrongConvexOn Set.univ μ (obj i))
    (hF : ∀ i ∈ H_set, ∀ y, HasFDerivAt (obj i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i ∈ H_set, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar_H : EuclideanSpace ℝ (Fin d)}
    (hxStar : (H_set.card : ℝ)⁻¹ • ∑ i ∈ H_set, F i xStar_H = 0)
    {M_H : ℝ} (hM_nn : 0 ≤ M_H) (hM_bd : ∀ i ∈ H_set, ‖F i xStar_H‖ ≤ M_H)
    (hδ_tol : 8 * (Real.sqrt d * (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ))) *
      (L : ℝ) ≤ μ)
    {α : ℝ} (hα_pos : 0 < α) (hα_L : α ≤ (L : ℝ)⁻¹)
    {x : ℕ → EuclideanSpace ℝ (Fin d)} {g : ℕ → V → EuclideanSpace ℝ (Fin d)}
    (hgd : IsByzantineGD f α H_set F x g) (K : ℕ) :
    let δ : ℝ := Real.sqrt d * (3 * (f : ℝ) / ((Fintype.card V - 2 * f : ℕ) : ℝ))
    ‖x K - xStar_H‖ ≤ (1 - α * μ / 4) ^ K * ‖x 0 - xStar_H‖ + 4 * δ * M_H / μ := by
  have hH_ne : H_set.Nonempty := by
    by_contra h0
    rw [Finset.not_nonempty_iff_eq_empty] at h0
    simp only [h0, Finset.compl_empty, Finset.card_univ] at hH_byz
    omega
  exact byzantine_robust_aggregator_gd_convergence H_set hH_ne hobj hF hL hμ hμL hxStar hM_nn hM_bd
    (by positivity) hδ_tol
    (fun v R hR hv ↦ trimmedMean_byzantine_deviation_le hf_lt H_set hH_byz v hR hv)
    hα_pos hα_L hgd K

end ByzantineGD

end

end OptimizationDynamics.Convergence.Distributed
