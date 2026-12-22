/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.GradientHelpers
import OptimizationDynamics.Foundations.Analysis.Convex.Strong
public import Mathlib.Probability.Process.Filtration
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Probability.MartingaleDifference
import OptimizationDynamics.Sequences.Recurrence

/-!
# Communication Compression (`EF21`) and Quantized Optimization (`QSGD`, `21.17`–`21.18`)

This module formalizes communication-compressed and quantized distributed optimization:
- `IsContractiveCompressor`, `IsEF21`, and `ef21_linear_convergence` (`[richtarik2021]`):
  biased contractive compressors `‖C_i(x) - x‖² ≤ (1 - δ) ‖x‖²` (`δ ∈ (0, 1]`) with gradient
  error feedback `g_{k+1,i} = g_{k,i} + C_i(F_i(x_{k+1}) - g_{k,i})` yield linear
  convergence `(1 - γ μ)^K` of `(fAvg f (x_K) - fAvg f xStar) + (2 γ / δ) · G_K` for
  `μ`-strongly convex `L`-smooth objectives when `γ ≤ δ / (4 L)`.
- `IsUnbiasedCompressor`, `stochasticQuantize`, `stochasticQuantize_isUnbiasedCompressor`,
  `IsQSGD`, and `qsgd_quantized_convergence` (`[alistarh2017]`): constructs the explicit `s`-level
  coordinate stochastic quantizer `stochasticQuantize` on `EuclideanSpace ℝ (Fin d)` over the
  product uniform measure on `[0, 1]^d`, proves unbiasedness and tight variance bound
  `ω_q = d / (4 s²)`, and proves expected geometric contraction `(1 - η μ / 2)^K` of `QSGD` to
  the `O(η ω_q ζ_*² / (μ |V|))` neighborhood under worker-averaged unbiased compression.
-/

@[expose] public section

namespace OptimizationDynamics.Convergence.Distributed

noncomputable section

open OptimizationDynamics OptimizationDynamics.Distributed MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

section EF21

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A compressor `C : H → H` is `δ`-contractive (`0 < δ ≤ 1`, `[richtarik2021]`) if
`‖C x - x‖² ≤ (1 - δ) * ‖x‖²` for every `x : H`. Covers `Top-k`, `Random-k`, and biased
contractive sparsifiers. -/
def IsContractiveCompressor (C : H → H) (δ : ℝ) : Prop :=
  0 < δ ∧ δ ≤ 1 ∧ ∀ x : H, ‖C x - x‖ ^ 2 ≤ (1 - δ) * ‖x‖ ^ 2

/-- Trajectory predicate for `EF21` (`[richtarik2021]`): worker gradient memories `g k i` track
local gradients via contractive compression of innovations `F i (x (k + 1)) - g k i`, while the
server updates `x (k + 1) = x k - γ • avgVec (g k)`. -/
def IsEF21 (γ : ℝ) (C : V → H → H) (F : V → H → H)
    (x : ℕ → H) (g : ℕ → V → H) : Prop :=
  (∀ k, x (k + 1) = x k - γ • avgVec (g k)) ∧
  (∀ k i, g (k + 1) i = g k i + C i (F i (x (k + 1)) - g k i))

private lemma ef21_avgVec_norm_sq_le (z : V → H) :
    ‖avgVec z‖ ^ 2 ≤ (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖z i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have h1 := sum_norm_sub_eq_add z (0 : H)
  simp only [sub_zero, consensusEnergy] at h1
  have hnn : 0 ≤ ∑ i : V, ‖z i - avgVec z‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hle : (Fintype.card V : ℝ) * ‖avgVec z‖ ^ 2 ≤ ∑ i : V, ‖z i‖ ^ 2 := by linarith
  exact (le_inv_mul_iff₀ hn_pos).mpr (by linarith)

omit [Fintype V] [Nonempty V] in
private lemma ef21_pl_of_strongConvex {f : H → ℝ} {F : H → H} {μ : ℝ}
    (hf : StrongConvexOn Set.univ μ f)
    (hF : ∀ y, HasFDerivAt f (innerSL ℝ (F y)) y)
    (hμ : 0 < μ) (x xStar : H) :
    2 * μ * (f x - f xStar) ≤ ‖F x‖ ^ 2 := by
  have hsc := hf.inner_sub_add_sq_le (Set.mem_univ x) (Set.mem_univ xStar) (hF x)
  have hhy : ⟪F x, x - xStar⟫_ℝ ≤
      (2 * μ)⁻¹ * ‖F x‖ ^ 2 + (μ / 2) * ‖x - xStar‖ ^ 2 := by
    have ha := abs_le.mp (abs_real_inner_le_norm (F x) (x - xStar))
    have hnn : 0 ≤ (‖F x‖ - μ * ‖x - xStar‖) ^ 2 := sq_nonneg _
    have hle : 2 * μ * ⟪F x, x - xStar⟫_ℝ ≤
        ‖F x‖ ^ 2 + μ ^ 2 * ‖x - xStar‖ ^ 2 := by nlinarith [ha.2]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ (2 * μ)⁻¹)
    have hr1 : (2 * μ)⁻¹ * (2 * μ * ⟪F x, x - xStar⟫_ℝ) = ⟪F x, x - xStar⟫_ℝ := by
      field_simp [hμ.ne']
    have hr2 : (2 * μ)⁻¹ * (‖F x‖ ^ 2 + μ ^ 2 * ‖x - xStar‖ ^ 2) =
        (2 * μ)⁻¹ * ‖F x‖ ^ 2 + (μ / 2) * ‖x - xStar‖ ^ 2 := by
      field_simp [hμ.ne']
    linarith
  rw [norm_sub_rev xStar x] at hsc
  have hsub : f x - f xStar ≤ ⟪F x, x - xStar⟫_ℝ - (μ / 2) * ‖x - xStar‖ ^ 2 := by
    have h1 : ⟪F x, xStar - x⟫_ℝ = -⟪F x, x - xStar⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    linarith
  have hpl : f x - f xStar ≤ (2 * μ)⁻¹ * ‖F x‖ ^ 2 := by linarith
  have hmul2 := mul_le_mul_of_nonneg_left hpl (by positivity : 0 ≤ 2 * μ)
  have heq : 2 * μ * ((2 * μ)⁻¹ * ‖F x‖ ^ 2) = ‖F x‖ ^ 2 := by field_simp [hμ.ne']
  linarith

omit [Fintype V] [Nonempty V] [InnerProductSpace ℝ H] in
private lemma ef21_contractive_step {a b : H} {δ : ℝ}
    (hδ_pos : 0 < δ) (hδ_le : δ ≤ 1)
    {C : H → H} (hC : ‖C (a + b) - (a + b)‖ ^ 2 ≤ (1 - δ) * ‖a + b‖ ^ 2) :
    ‖C (a + b) - (a + b)‖ ^ 2 ≤ (1 - δ / 2) * ‖a‖ ^ 2 + (2 / δ) * ‖b‖ ^ 2 := by
  have hy := young_add_sq a b (by positivity : 0 < δ / 2)
  have h1δ : 0 ≤ 1 - δ := sub_nonneg.mpr hδ_le
  have hc1 : (1 - δ) * (1 + δ / 2) ≤ 1 - δ / 2 := by
    nlinarith [sq_nonneg δ]
  have hc2 : (1 - δ) * (1 + (δ / 2)⁻¹) ≤ 2 / δ := by
    have heq : (1 - δ) * (1 + (δ / 2)⁻¹) = 2 / δ - 1 - δ := by
      field_simp [hδ_pos.ne']; ring
    linarith
  have hmul := mul_le_mul_of_nonneg_left hy h1δ
  have hm1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖a‖)
  have hm2 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖b‖)
  linarith

/-- Linear convergence of `EF21` (`[richtarik2021]`) for `μ`-strongly convex, `L`-smooth
distributed optimization over an arbitrary real Hilbert space `H`.
Tracking the Lyapunov function `Φ_k = (fAvg f (x k) - fAvg f xStar) + (2 γ / δ) * G_k`, with
lag `G_k = |V|⁻¹ ∑_i ‖g_{k,i} - F_i(x_k)‖²`, any `δ`-contractive compressor (`0 < δ ≤ 1`) achieves
linear convergence `Φ_K ≤ (1 - γ μ)^K * Φ_0` for constant stepsize `0 < γ ≤ δ / (4 L)`.
This theorem differs from `[richtarik2021]` Theorem 1 by establishing linear objective-plus-lag
contraction under `μ`-strong convexity over an arbitrary real Hilbert space `H`. -/
@[main_result, cite richtarik2021 "Theorem 1, EF21 linear convergence under strong convexity"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent) (mode := lastIterate)
    (rate := "Linear contraction (1 − γ μ)^K for γ ≤ δ / (4 L)")]
theorem ef21_linear_convergence
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {δ : ℝ} {C : V → H → H} (hC : ∀ i, IsContractiveCompressor (C i) δ)
    {γ : ℝ} (hγ_pos : 0 < γ) (hγ_ub : γ ≤ δ / (4 * (L : ℝ)))
    {x : ℕ → H} {g : ℕ → V → H} (hef : IsEF21 γ C F x g) (K : ℕ) :
    let n : ℝ := Fintype.card V
    let G (k : ℕ) : ℝ := n⁻¹ * ∑ i : V, ‖g k i - F i (x k)‖ ^ 2
    let Φ (k : ℕ) : ℝ := (fAvg f (x k) - fAvg f xStar) + (2 * γ / δ) * G k
    Φ K ≤ (1 - γ * μ) ^ K * Φ 0 := by
  intro n G Φ
  obtain ⟨i₀⟩ := ‹Nonempty V›
  have hδ_pos : 0 < δ := (hC i₀).1
  have hδ_le : δ ≤ 1 := (hC i₀).2.1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have havg_sc := avg_strongConvexOn hf
  have havg_fderiv : ∀ y, HasFDerivAt (fAvg f) (innerSL ℝ (FAvg F y)) y := avg_hasFDerivAt hF
  have havg_lip := avg_lipschitzWith hL
  have hstep : ∀ k : ℕ, Φ (k + 1) ≤ (1 - γ * μ) * Φ k := fun k ↦ by
    let gBar := avgVec (g k)
    let gTrue := FAvg F (x k)
    have hdesc := OptimizationDynamics.descentLemma convex_univ (Set.mem_univ (x k))
      (Set.mem_univ (x (k + 1))) (fun w _ ↦ havg_fderiv w) havg_lip.lipschitzOnWith
    have hdx : x (k + 1) - x k = -(γ • gBar) := by
      rw [hef.1 k]; abel
    have hinner_id : -⟪gTrue, γ • gBar⟫_ℝ = -(γ / 2) * ‖gTrue‖ ^ 2 -
        (γ / 2) * ‖gBar‖ ^ 2 + (γ / 2) * ‖gBar - gTrue‖ ^ 2 := by
      rw [real_inner_smul_right]
      have hid : 2 * ⟪gTrue, gBar⟫_ℝ =
          ‖gTrue‖ ^ 2 + ‖gBar‖ ^ 2 - ‖gBar - gTrue‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]; ring
      have hid' : γ * ⟪gTrue, gBar⟫_ℝ =
          (γ / 2) * ‖gTrue‖ ^ 2 + (γ / 2) * ‖gBar‖ ^ 2 - (γ / 2) * ‖gBar - gTrue‖ ^ 2 := by
        have h1 : γ * ⟪gTrue, gBar⟫_ℝ = (γ / 2) * (2 * ⟪gTrue, gBar⟫_ℝ) := by ring
        rw [h1, hid]; ring
      linarith
    have hdx_norm : ‖x (k + 1) - x k‖ ^ 2 = γ ^ 2 * ‖gBar‖ ^ 2 := by
      rw [hdx, norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le, mul_pow]
    have hdesc' : fAvg f (x (k + 1)) - fAvg f (x k) ≤
        -⟪gTrue, γ • gBar⟫_ℝ + (L : ℝ) / 2 * (γ ^ 2 * ‖gBar‖ ^ 2) := by
      have h2 : ⟪FAvg F (x k), x (k + 1) - x k⟫_ℝ = -⟪gTrue, γ • gBar⟫_ℝ := by
        rw [hdx, inner_neg_right]
      rw [h2, hdx_norm] at hdesc
      linarith
    have hf_desc : fAvg f (x (k + 1)) - fAvg f xStar ≤
        (fAvg f (x k) - fAvg f xStar) - (γ / 2) * ‖gTrue‖ ^ 2 -
          (γ / 2) * (1 - (L : ℝ) * γ) * ‖gBar‖ ^ 2 + (γ / 2) * ‖gBar - gTrue‖ ^ 2 := by
      have halg : -(γ / 2) * ‖gBar‖ ^ 2 + (L : ℝ) / 2 * (γ ^ 2 * ‖gBar‖ ^ 2) =
          -((γ / 2) * (1 - (L : ℝ) * γ) * ‖gBar‖ ^ 2) := by ring
      linarith [hdesc', hinner_id, halg]
    have hpl := ef21_pl_of_strongConvex havg_sc havg_fderiv hμ (x k) xStar
    have hdiff_G : ‖gBar - gTrue‖ ^ 2 ≤ G k := by
      have heq : gBar - gTrue = avgVec (fun i ↦ g k i - F i (x k)) := by
        simp only [gBar, gTrue, FAvg, avgVec, Finset.sum_sub_distrib, smul_sub]
      rw [heq]
      exact ef21_avgVec_norm_sq_le _
    have hG_step : G (k + 1) ≤ (1 - δ / 2) * G k +
        (2 / δ) * (L : ℝ) ^ 2 * γ ^ 2 * ‖gBar‖ ^ 2 := by
      have hi : ∀ i : V, ‖g (k + 1) i - F i (x (k + 1))‖ ^ 2 ≤
          (1 - δ / 2) * ‖g k i - F i (x k)‖ ^ 2 +
            (2 / δ) * (L : ℝ) ^ 2 * γ ^ 2 * ‖gBar‖ ^ 2 :=
        fun i ↦ by
          have heq : g (k + 1) i - F i (x (k + 1)) =
              C i (F i (x (k + 1)) - g k i) - (F i (x (k + 1)) - g k i) := by
            rw [hef.2 k i]; abel
          have hsplit : F i (x (k + 1)) - g k i =
              (F i (x k) - g k i) + (F i (x (k + 1)) - F i (x k)) := by abel
          have hCi := (hC i).2.2 (F i (x (k + 1)) - g k i)
          rw [hsplit] at hCi heq
          have hcs := ef21_contractive_step hδ_pos hδ_le hCi
          rw [← heq, norm_sub_rev (F i (x k)) (g k i)] at hcs
          have hlip : ‖F i (x (k + 1)) - F i (x k)‖ ^ 2 ≤
              (L : ℝ) ^ 2 * γ ^ 2 * ‖gBar‖ ^ 2 := by
            have h1 : ‖F i (x (k + 1)) - F i (x k)‖ ≤ (L : ℝ) * ‖x (k + 1) - x k‖ := by
              simpa only [dist_eq_norm] using (hL i).dist_le_mul (x (k + 1)) (x k)
            have hsq : ‖F i (x (k + 1)) - F i (x k)‖ ^ 2 ≤
                (L : ℝ) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
              have := mul_self_le_mul_self (norm_nonneg _) h1; linarith
            rw [hdx_norm] at hsq
            linarith
          have hmul := mul_le_mul_of_nonneg_left hlip (by positivity : 0 ≤ 2 / δ)
          linarith
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul] at hsum
      have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
      have hrhs : n⁻¹ * ((1 - δ / 2) * ∑ i : V, ‖g k i - F i (x k)‖ ^ 2 +
            (2 / δ) * (L : ℝ) ^ 2 * γ ^ 2 * ((Fintype.card V : ℝ) * ‖gBar‖ ^ 2)) =
          (1 - δ / 2) * G k + (2 / δ) * (L : ℝ) ^ 2 * γ ^ 2 * ‖gBar‖ ^ 2 := by
        dsimp only [G, n]; field_simp [hn_pos.ne']
      dsimp only [n] at hrhs ⊢
      exact hmul.trans_eq hrhs
    have hLγ : (L : ℝ) * γ ≤ δ / 4 := by
      have := mul_le_mul_of_nonneg_left hγ_ub L.coe_nonneg
      have hr : (L : ℝ) * (δ / (4 * (L : ℝ))) = δ / 4 := by field_simp [hL_pos.ne']
      linarith
    have hbar_coeff : (2 * γ / δ) * ((2 / δ) * (L : ℝ) ^ 2 * γ ^ 2) ≤
        (γ / 2) * (1 - (L : ℝ) * γ) := by
      have hsq : (L : ℝ) ^ 2 * γ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * δ ^ 2 := by
        have h1 : 0 ≤ (L : ℝ) * γ := mul_nonneg L.coe_nonneg hγ_pos.le
        have h2 := mul_self_le_mul_self h1 hLγ
        linarith
      have hLγ_le14 : (L : ℝ) * γ ≤ 1 / 4 := by linarith
      have hr1 : 1 - (L : ℝ) * γ ≥ 3 / 4 := by linarith
      have hl : (2 * γ / δ) * ((2 / δ) * (L : ℝ) ^ 2 * γ ^ 2) =
          γ * (4 * ((L : ℝ) ^ 2 * γ ^ 2) / δ ^ 2) := by
        field_simp [hδ_pos.ne']; ring
      have hdiv_le : 4 * ((L : ℝ) ^ 2 * γ ^ 2) / δ ^ 2 ≤ 1 / 4 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
        linarith
      have hm1 := mul_le_mul_of_nonneg_left hdiv_le hγ_pos.le
      have hm2 : (γ / 2) * (3 / 4 : ℝ) ≤ (γ / 2) * (1 - (L : ℝ) * γ) :=
        mul_le_mul_of_nonneg_left hr1 (by positivity)
      linarith
    have hG_coeff : (γ / 2) + (2 * γ / δ) * (1 - δ / 2) = (1 - δ / 4) * (2 * γ / δ) := by
      field_simp [hδ_pos.ne']; ring
    have hγμ_le : γ * μ ≤ δ / 4 := by
      have h1 : γ * μ ≤ γ * (L : ℝ) := mul_le_mul_of_nonneg_left hμL hγ_pos.le
      linarith
    have hG_nn : 0 ≤ G k := mul_nonneg (inv_nonneg.mpr hn_pos.le)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hf_min_nn : 0 ≤ fAvg f (x k) - fAvg f xStar := by
      have h1 : ⟪FAvg F xStar, x k - xStar⟫_ℝ = 0 := by rw [hxStar, inner_zero_left]
      have hsc := havg_sc.inner_sub_add_sq_le (Set.mem_univ xStar) (Set.mem_univ (x k))
        (havg_fderiv xStar)
      have hnn : 0 ≤ (μ / 2) * ‖x k - xStar‖ ^ 2 := by positivity
      linarith
    have hw_nn : 0 ≤ 2 * γ / δ := by positivity
    have hcomb1 := mul_le_mul_of_nonneg_left hG_step hw_nn
    have hcomb2 : (2 * γ / δ) * (1 - δ / 4) * G k ≤ (1 - γ * μ) * ((2 * γ / δ) * G k) := by
      have hc : 1 - δ / 4 ≤ 1 - γ * μ := by linarith
      have := mul_le_mul_of_nonneg_right hc (mul_nonneg hw_nn hG_nn)
      linarith
    have hbar_mul := mul_le_mul_of_nonneg_right hbar_coeff (sq_nonneg ‖gBar‖)
    have hpl_mul : -(γ / 2) * ‖gTrue‖ ^ 2 ≤ -(γ * μ) * (fAvg f (x k) - fAvg f xStar) := by
      nlinarith [hγ_pos]
    have hassoc : ((γ / 2) + (2 * γ / δ) * (1 - δ / 2)) * G k =
        (2 * γ / δ) * (1 - δ / 4) * G k := by
      rw [hG_coeff]; ring
    have hexp_G : (γ / 2) * G k + (2 * γ / δ) * ((1 - δ / 2) * G k +
          (2 / δ) * (L : ℝ) ^ 2 * γ ^ 2 * ‖gBar‖ ^ 2) =
        ((γ / 2) + (2 * γ / δ) * (1 - δ / 2)) * G k +
          ((2 * γ / δ) * ((2 / δ) * (L : ℝ) ^ 2 * γ ^ 2)) * ‖gBar‖ ^ 2 := by ring
    have hsub_f : (fAvg f (x k) - fAvg f xStar) - (γ * μ) * (fAvg f (x k) - fAvg f xStar) =
        (1 - γ * μ) * (fAvg f (x k) - fAvg f xStar) := by ring
    have hdiff_G_mul := mul_le_mul_of_nonneg_left hdiff_G (by positivity : 0 ≤ γ / 2)
    have hdist : (1 - γ * μ) * (fAvg f (x k) - fAvg f xStar + 2 * γ / δ * G k) =
        (1 - γ * μ) * (fAvg f (x k) - fAvg f xStar) +
          (1 - γ * μ) * (2 * γ / δ * G k) := by ring
    dsimp only [Φ]
    linarith only [hf_desc, hdiff_G_mul, hcomb1, hcomb2, hbar_mul, hpl_mul, hassoc, hexp_G,
      hsub_f, hdist]
  have hq_nn : 0 ≤ 1 - γ * μ := by
    have h1 : γ * μ ≤ γ * (L : ℝ) := mul_le_mul_of_nonneg_left hμL hγ_pos.le
    have h2 : γ * (L : ℝ) ≤ δ / 4 := by
      have := mul_le_mul_of_nonneg_right hγ_ub L.coe_nonneg
      have hr : δ / (4 * (L : ℝ)) * (L : ℝ) = δ / 4 := by field_simp [hL_pos.ne']
      linarith
    linarith
  exact le_pow_mul_of_le_mul hq_nn hstep K

end EF21

section QSGDConvergence

variable {V : Type*} [Fintype V] [Nonempty V]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- Trajectory predicate for `QSGD` (`[alistarh2017]`): at step `k`, each worker `i : V`
quantizes its local gradient `F i (x k ω)` via `Q (ξ k i ω)` and the server takes an averaged
gradient step `x (k + 1) ω = x k ω - η • avgVec (fun i ↦ Q (ξ k i ω) (F i (x k ω)))`. -/
def IsQSGD {Θ : Type*} (η : ℝ) (Q : Θ → H → H) (F : V → H → H)
    (x : ℕ → Ω → H) (ξ : ℕ → V → Ω → Θ) : Prop :=
  ∀ k ω, x (k + 1) ω = x k ω - η • avgVec (fun i ↦ Q (ξ k i ω) (F i (x k ω)))

omit [Nonempty V] in
private lemma qsgd_avgVec_memLp_two {ℙ : Measure Ω}
    {z : V → Ω → H} (hz : ∀ i, MemLp (z i) 2 ℙ) :
    MemLp (fun ω ↦ avgVec (fun i ↦ z i ω)) 2 ℙ := by
  convert (memLp_finsetSum Finset.univ fun i _ ↦ hz i).const_smul
    (Fintype.card V : ℝ)⁻¹ using 1
  ext ω; simp [avgVec]

omit [Nonempty V] in
private lemma qsgd_avgVec_stronglyMeasurable {m : MeasurableSpace Ω}
    {z : V → Ω → H} (hz : ∀ i, StronglyMeasurable[m] (z i)) :
    StronglyMeasurable[m] (fun ω ↦ avgVec (fun i ↦ z i ω)) := by
  convert (Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ hz i).const_smul
    (Fintype.card V : ℝ)⁻¹ using 1
  ext ω; simp [avgVec]

omit [Fintype V] [Nonempty V] in
private lemma qsgd_dual_integrable {ℙ : Measure Ω} [IsProbabilityMeasure ℙ]
    {ξ : Ω → H} (hξ : MemLp ξ 2 ℙ) :
    Integrable (fun ω ↦ innerSL ℝ (ξ ω)) ℙ := by
  have hmem : MemLp (fun ω ↦ innerSL ℝ (ξ ω)) 2 ℙ :=
    hξ.mono ((innerSL ℝ (E := H)).continuous.comp_aestronglyMeasurable hξ.aestronglyMeasurable)
      (ae_of_all ℙ fun ω ↦ by simp)
  exact hmem.integrable one_le_two

omit [Fintype V] [Nonempty V] in
private lemma qsgd_det_step {f : H → ℝ} {F : H → H} {μ : ℝ} {L : NNReal}
    (hf : StrongConvexOn Set.univ μ f)
    (hF : ∀ y, HasFDerivAt f (innerSL ℝ (F y)) y)
    (hL : LipschitzWith L F)
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : F xStar = 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_ub : η ≤ (L : ℝ)⁻¹) (y : H) :
    ‖y - η • F y - xStar‖ ^ 2 ≤ (1 - η * μ) * ‖y - xStar‖ ^ 2 := by
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have hsec := strongSmooth_sector_bound hf hF hL hμ hμL y xStar
  rw [hxStar, sub_zero] at hsec
  have hnorm_sq : ‖y - η • F y - xStar‖ ^ 2 =
      ‖y - xStar‖ ^ 2 - 2 * η * ⟪F y, y - xStar⟫_ℝ + η ^ 2 * ‖F y‖ ^ 2 := by
    have heq : y - η • F y - xStar = (y - xStar) - η • F y := by abel
    rw [heq, norm_sub_sq_real, real_inner_smul_right, real_inner_comm, norm_smul,
      Real.norm_of_nonneg hη_pos.le, mul_pow]; ring
  have hLpμ : 0 < (L : ℝ) + μ := by linarith
  have h1 := mul_le_mul_of_nonneg_left hsec (show 0 ≤ 2 * η / ((L : ℝ) + μ) by positivity)
  have hlhs : (2 * η / ((L : ℝ) + μ)) * (μ * (L : ℝ) * ‖y - xStar‖ ^ 2 + ‖F y‖ ^ 2) =
      (2 * η * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖y - xStar‖ ^ 2 +
        (2 * η / ((L : ℝ) + μ)) * ‖F y‖ ^ 2 := by ring
  have hrhs : (2 * η / ((L : ℝ) + μ)) * (((L : ℝ) + μ) * ⟪F y, y - xStar⟫_ℝ) =
      2 * η * ⟪F y, y - xStar⟫_ℝ := by field_simp [hLpμ.ne']
  rw [hlhs, hrhs] at h1
  have hη_le_g : η ^ 2 * ‖F y‖ ^ 2 ≤ (2 * η / ((L : ℝ) + μ)) * ‖F y‖ ^ 2 := by
    have h2L : η ≤ 2 / ((L : ℝ) + μ) :=
      hη_ub.trans (by rw [inv_eq_one_div, div_le_div_iff₀ hL_pos hLpμ]; linarith)
    have hη2 : η ^ 2 ≤ 2 * η / ((L : ℝ) + μ) := by
      have hmul := mul_le_mul_of_nonneg_left h2L hη_pos.le
      rw [← sq] at hmul; exact hmul.trans_eq (by ring)
    exact mul_le_mul_of_nonneg_right hη2 (sq_nonneg _)
  have hμ_ge : η * μ * ‖y - xStar‖ ^ 2 ≤
      (2 * η * μ * (L : ℝ) / ((L : ℝ) + μ)) * ‖y - xStar‖ ^ 2 := by
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    rw [le_div_iff₀ hLpμ]; nlinarith [mul_nonneg hη_pos.le hμ.le]
  linarith

/-- Expected convergence of `QSGD` (`[alistarh2017]`) for `μ`-strongly convex, `L`-smooth
distributed optimization over an arbitrary real Hilbert space `H` with unbiased `ω_q`-variance
bounded worker compressors `Q`.
Under conditional unbiasedness, per-worker quantization variance `ω_q ‖F_i(x_k)‖²`, and pairwise
uncorrelated quantization errors across workers `i ≠ j`, constant stepsize
`0 < η ≤ min (L⁻¹) (μ |V| / (8 ω_q L² + 2 μ L))` yields geometric contraction `(1 - η μ / 2)^K`
to the neighborhood `4 η ω_q ζ_*² / (μ |V|)`.
This theorem differs from `[alistarh2017]` Theorem 3.2 by establishing linear contraction under
`μ`-strong convexity over an arbitrary real Hilbert space `H` with explicit constant-stepsize
`|V|⁻¹` variance reduction. -/
@[main_result, cite alistarh2017 "Theorem 3.2, QSGD expected convergence" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Contraction (1 − η μ / 2)^K to O(η ω_q ζ_*² / (μ |V|))")]
theorem qsgd_quantized_convergence
    {Θ : Type*} {ℙ : Measure Ω} [IsProbabilityMeasure ℙ] {ℱ : Filtration ℕ mΩ}
    {f : V → H → ℝ} {F : V → H → H} {μ : ℝ} {L : NNReal}
    (hf : ∀ i, StrongConvexOn Set.univ μ (f i))
    (hF : ∀ i y, HasFDerivAt (f i) (innerSL ℝ (F i y)) y)
    (hL : ∀ i, LipschitzWith L (F i))
    (hμ : 0 < μ) (hμL : μ ≤ L)
    {xStar : H} (hxStar : FAvg F xStar = 0)
    {ζSq ω_q : ℝ} (hω_nn : 0 ≤ ω_q)
    (hζ : (Fintype.card V : ℝ)⁻¹ * ∑ i : V, ‖F i xStar‖ ^ 2 ≤ ζSq)
    {Q : Θ → H → H} {x : ℕ → Ω → H} {ξ : ℕ → V → Ω → Θ}
    (hx_adapt : ∀ k, StronglyMeasurable[ℱ k] (x k))
    (hx_L2 : ∀ k, MemLp (x k) 2 ℙ)
    (hq_L2 : ∀ k i, MemLp (fun ω ↦ Q (ξ k i ω) (F i (x k ω)) - F i (x k ω)) 2 ℙ)
    (hq_zero : ∀ k i,
      ℙ[fun ω ↦ innerSL ℝ (Q (ξ k i ω) (F i (x k ω)) - F i (x k ω)) | ℱ k] =ᵐ[ℙ] 0)
    (hq_var : ∀ k i,
      ∫ ω, ‖Q (ξ k i ω) (F i (x k ω)) - F i (x k ω)‖ ^ 2 ∂ℙ ≤
        ω_q * ∫ ω, ‖F i (x k ω)‖ ^ 2 ∂ℙ)
    (hq_uncorr : ∀ k i j, i ≠ j →
      ∫ ω, ⟪Q (ξ k i ω) (F i (x k ω)) - F i (x k ω),
          Q (ξ k j ω) (F j (x k ω)) - F j (x k ω)⟫_ℝ ∂ℙ = 0)
    {η : ℝ} (hη_pos : 0 < η) (hη_L : η ≤ (L : ℝ)⁻¹)
    (hη_ub : 4 * η * ω_q * (L : ℝ) ^ 2 ≤ μ * (Fintype.card V : ℝ))
    (hqsgd : IsQSGD η Q F x ξ) (K : ℕ) :
    let n : ℝ := Fintype.card V
    let q : ℝ := 1 - η * μ / 2
    (∫ ω, ‖x K ω - xStar‖ ^ 2 ∂ℙ) ≤
      q ^ K * (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂ℙ) + 8 * η * ω_q * ζSq / (μ * n) := by
  intro n q
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr Fintype.card_pos
  have hL_pos : (0 : ℝ) < L := lt_of_lt_of_le hμ hμL
  have havg_sc := avg_strongConvexOn hf
  have havg_fderiv : ∀ y, HasFDerivAt (fAvg f) (innerSL ℝ (FAvg F y)) y := avg_hasFDerivAt hF
  have havg_lip := avg_lipschitzWith hL
  have hstep : ∀ k : ℕ,
      (∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂ℙ) ≤
        q * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂ℙ) + 4 * η ^ 2 * ω_q * ζSq / n := fun k ↦ by
    let e_i (i : V) (ω : Ω) : H := Q (ξ k i ω) (F i (x k ω)) - F i (x k ω)
    let e_bar (ω : Ω) : H := avgVec (fun i ↦ e_i i ω)
    let d (ω : Ω) : H := x k ω - η • FAvg F (x k ω) - xStar
    have hF_L2 : ∀ i, MemLp (fun ω ↦ F i (x k ω)) 2 ℙ := fun i ↦ by
      have hdom : MemLp (fun ω ↦ ‖F i xStar‖ + (L : ℝ) * (‖x k ω‖ + ‖xStar‖)) 2 ℙ :=
        (memLp_const ‖F i xStar‖).add (((hx_L2 k).norm.add (memLp_const ‖xStar‖)).const_mul L)
      refine hdom.mono ((hL i).continuous.comp_aestronglyMeasurable (hx_L2 k).aestronglyMeasurable)
        (ae_of_all ℙ fun ω ↦ ?_)
      have hlip : ‖F i (x k ω) - F i xStar‖ ≤ (L : ℝ) * ‖x k ω - xStar‖ := by
        simpa only [dist_eq_norm] using (hL i).dist_le_mul (x k ω) xStar
      have h1 : ‖F i (x k ω)‖ ≤ ‖F i (x k ω) - F i xStar‖ + ‖F i xStar‖ := by
        simpa only [sub_add_cancel] using norm_add_le (F i (x k ω) - F i xStar) (F i xStar)
      have h2 : ‖x k ω - xStar‖ ≤ ‖x k ω‖ + ‖xStar‖ := norm_sub_le _ _
      have hnn : 0 ≤ ‖F i xStar‖ + (L : ℝ) * (‖x k ω‖ + ‖xStar‖) := by positivity
      simp only [Real.norm_eq_abs, abs_of_nonneg hnn]; nlinarith [L.coe_nonneg]
    have hFavg_L2 : MemLp (fun ω ↦ FAvg F (x k ω)) 2 ℙ := qsgd_avgVec_memLp_two hF_L2
    have hd_L2 : MemLp d 2 ℙ :=
      ((hx_L2 k).sub (hFavg_L2.const_smul η)).sub (memLp_const xStar)
    have hd_meas : StronglyMeasurable[ℱ k] d := by
      have hFm := qsgd_avgVec_stronglyMeasurable fun i ↦
        (hL i).continuous.comp_stronglyMeasurable (hx_adapt k)
      exact ((hx_adapt k).sub (hFm.const_smul η)).sub stronglyMeasurable_const
    have he_L2 : MemLp (fun ω ↦ η • e_bar ω) 2 ℙ :=
      (qsgd_avgVec_memLp_two (hq_L2 k)).const_smul η
    have hcross_0 : ∫ ω, ⟪η • e_bar ω, d ω⟫_ℝ ∂ℙ = 0 := by
      have hint_i : ∀ i, Integrable (fun ω ↦ ⟪e_i i ω, d ω⟫_ℝ) ℙ := fun i ↦
        ((hq_L2 k i).norm.integrable_mul hd_L2.norm).mono'
          ((hq_L2 k i).aestronglyMeasurable.inner hd_L2.aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have h0_i : ∀ i, ∫ ω, ⟪e_i i ω, d ω⟫_ℝ ∂ℙ = 0 := fun i ↦ by
        simpa only [innerSL_apply_apply] using
          integral_apply_eq_zero (ℱ.le k) hd_meas (hint_i i)
            (qsgd_dual_integrable (hq_L2 k i)) (hq_zero k i)
      have heq : ∀ ω, ⟪η • e_bar ω, d ω⟫_ℝ = (η * n⁻¹) * ∑ i : V, ⟪e_i i ω, d ω⟫_ℝ :=
        fun ω ↦ by simp only [e_bar, avgVec, real_inner_smul_left, sum_inner]; ring
      simp_rw [heq]
      rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hint_i i,
        Finset.sum_eq_zero (fun i _ ↦ h0_i i), mul_zero]
    have hpt_eq : ∀ ω, ‖x (k + 1) ω - xStar‖ ^ 2 =
        ‖d ω‖ ^ 2 - 2 * ⟪η • e_bar ω, d ω⟫_ℝ + ‖η • e_bar ω‖ ^ 2 := fun ω ↦ by
      have hsub : x (k + 1) ω - xStar = d ω - η • e_bar ω := by
        rw [hqsgd k ω]
        have heq : avgVec (fun i ↦ Q (ξ k i ω) (F i (x k ω))) =
            FAvg F (x k ω) + e_bar ω := by
          simp only [FAvg, avgVec, e_bar, e_i, ← smul_add, ← Finset.sum_add_distrib]
          refine congrArg (n⁻¹ • ·) (Finset.sum_congr rfl fun i _ ↦ by abel)
        rw [heq, smul_add]; dsimp only [d]; abel
      rw [hsub, norm_sub_sq_real, real_inner_comm]
    have hd_int : Integrable (fun ω ↦ ‖d ω‖ ^ 2) ℙ := hd_L2.norm.integrable_sq
    have he_int : Integrable (fun ω ↦ ‖η • e_bar ω‖ ^ 2) ℙ := he_L2.norm.integrable_sq
    have hcross_int : Integrable (fun ω ↦ ⟪η • e_bar ω, d ω⟫_ℝ) ℙ :=
      (he_L2.norm.integrable_mul hd_L2.norm).mono'
        (he_L2.aestronglyMeasurable.inner hd_L2.aestronglyMeasurable)
        (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
    have hint_eq : ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂ℙ =
        (∫ ω, ‖d ω‖ ^ 2 ∂ℙ) - 2 * (∫ ω, ⟪η • e_bar ω, d ω⟫_ℝ ∂ℙ) +
          ∫ ω, ‖η • e_bar ω‖ ^ 2 ∂ℙ := by
      simp_rw [hpt_eq]
      have hadd := integral_add (f := fun ω ↦ ‖d ω‖ ^ 2 - 2 * ⟪η • e_bar ω, d ω⟫_ℝ)
        (g := fun ω ↦ ‖η • e_bar ω‖ ^ 2) (hd_int.sub (hcross_int.const_mul 2)) he_int
      have hsub := integral_sub hd_int (hcross_int.const_mul 2)
      simpa only [Pi.add_apply, Pi.sub_apply, integral_const_mul] using
        hadd.trans (congrArg (· + ∫ ω, ‖η • e_bar ω‖ ^ 2 ∂ℙ) hsub)
    have hxk_int : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) ℙ :=
      ((hx_L2 k).sub (memLp_const xStar)).norm.integrable_sq
    have hd_bd : ∫ ω, ‖d ω‖ ^ 2 ∂ℙ ≤ (1 - η * μ) * ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂ℙ := by
      have hm := integral_mono hd_int (hxk_int.const_mul (1 - η * μ)) fun ω ↦
        qsgd_det_step havg_sc havg_fderiv havg_lip hμ hμL hxStar hη_pos hη_L (x k ω)
      simpa only [integral_const_mul] using hm
    have he_var : ∫ ω, ‖e_bar ω‖ ^ 2 ∂ℙ ≤
        n⁻¹ ^ 2 * ∑ i : V, ∫ ω, ‖e_i i ω‖ ^ 2 ∂ℙ := by
      have hint_pair : ∀ i j : V, Integrable (fun ω ↦ ⟪e_i i ω, e_i j ω⟫_ℝ) ℙ := fun i j ↦
        ((hq_L2 k i).norm.integrable_mul (hq_L2 k j).norm).mono'
          ((hq_L2 k i).aestronglyMeasurable.inner (hq_L2 k j).aestronglyMeasurable)
          (ae_of_all ℙ fun ω ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)
      have hexp : ∀ ω, ‖e_bar ω‖ ^ 2 = n⁻¹ ^ 2 *
          ∑ i : V, ∑ j : V, ⟪e_i i ω, e_i j ω⟫_ℝ := fun ω ↦ by
        simp only [e_bar, avgVec, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        congr 1; rw [← real_inner_self_eq_norm_sq, sum_inner]
        exact Finset.sum_congr rfl fun i _ ↦ inner_sum _ _ _
      have hcalc : ∫ ω, ‖e_bar ω‖ ^ 2 ∂ℙ =
          n⁻¹ ^ 2 * ∑ i : V, ∑ j : V, ∫ ω, ⟪e_i i ω, e_i j ω⟫_ℝ ∂ℙ := by
        simp_rw [hexp]
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦
          integrable_finsetSum _ fun j _ ↦ hint_pair i j]
        congr 1
        exact Finset.sum_congr rfl fun i _ ↦ integral_finsetSum _ fun j _ ↦ hint_pair i j
      have hdiag : ∑ i : V, ∑ j : V, ∫ ω, ⟪e_i i ω, e_i j ω⟫_ℝ ∂ℙ =
          ∑ i : V, ∫ ω, ‖e_i i ω‖ ^ 2 ∂ℙ := by
        classical
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        refine (Finset.sum_eq_single i (fun j _ hji ↦ hq_uncorr k i j hji.symm)
          (fun hi ↦ absurd (Finset.mem_univ i) hi)).trans ?_
        dsimp only [e_i]
        simp_rw [real_inner_self_eq_norm_sq]
      rw [hcalc, hdiag]
    have hF_bd : ∑ i : V, ∫ ω, ‖F i (x k ω)‖ ^ 2 ∂ℙ ≤
        2 * n * (L : ℝ) ^ 2 * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂ℙ) + 2 * n * ζSq := by
      have hi : ∀ i : V, ∫ ω, ‖F i (x k ω)‖ ^ 2 ∂ℙ ≤
          2 * (L : ℝ) ^ 2 * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂ℙ) + 2 * ‖F i xStar‖ ^ 2 := fun i ↦ by
        have hpt : ∀ ω, ‖F i (x k ω)‖ ^ 2 ≤
            2 * (L : ℝ) ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖F i xStar‖ ^ 2 := fun ω ↦ by
          have h1 : ‖F i (x k ω) - F i xStar‖ ≤ (L : ℝ) * ‖x k ω - xStar‖ := by
            simpa only [dist_eq_norm] using (hL i).dist_le_mul (x k ω) xStar
          have htri : ‖F i (x k ω)‖ ≤ ‖F i (x k ω) - F i xStar‖ + ‖F i xStar‖ := by
            simpa only [sub_add_cancel] using norm_add_le (F i (x k ω) - F i xStar) (F i xStar)
          have hsq := mul_self_le_mul_self (norm_nonneg _) htri
          nlinarith [sq_nonneg (‖F i (x k ω) - F i xStar‖ - ‖F i xStar‖),
            mul_self_le_mul_self (norm_nonneg _) h1]
        have hrhs_int : Integrable (fun ω ↦
            2 * (L : ℝ) ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * ‖F i xStar‖ ^ 2) ℙ :=
          (hxk_int.const_mul _).add (integrable_const _)
        have hm := integral_mono (hF_L2 i).norm.integrable_sq hrhs_int hpt
        rw [integral_add (hxk_int.const_mul _) (integrable_const _), integral_const_mul,
          integral_const, smul_eq_mul, probReal_univ, one_mul] at hm
        exact hm
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hi i
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.mul_sum] at hsum
      have hFstar : ∑ i : V, ‖F i xStar‖ ^ 2 ≤ n * ζSq := (inv_mul_le_iff₀ hn_pos).mp hζ
      dsimp only [n] at hFstar ⊢
      linarith
    have he_bd : ∫ ω, ‖η • e_bar ω‖ ^ 2 ∂ℙ ≤
        2 * η ^ 2 * ω_q * (L : ℝ) ^ 2 / n * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂ℙ) +
          2 * η ^ 2 * ω_q * ζSq / n := by
      have heq : ∫ ω, ‖η • e_bar ω‖ ^ 2 ∂ℙ = η ^ 2 * ∫ ω, ‖e_bar ω‖ ^ 2 ∂ℙ := by
        simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, integral_const_mul]
      have hvar_sum : ∑ i : V, ∫ ω, ‖e_i i ω‖ ^ 2 ∂ℙ ≤
          ω_q * ∑ i : V, ∫ ω, ‖F i (x k ω)‖ ^ 2 ∂ℙ := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ hq_var k i
      have h1 := mul_le_mul_of_nonneg_left hF_bd hω_nn
      have h2 := mul_le_mul_of_nonneg_left (hvar_sum.trans h1) (sq_nonneg n⁻¹)
      have h3 := mul_le_mul_of_nonneg_left (he_var.trans h2) (sq_nonneg η)
      rw [heq]
      refine h3.trans_eq ?_
      field_simp [hn_pos.ne']
    have hcoeff : 1 - η * μ + 2 * η ^ 2 * ω_q * (L : ℝ) ^ 2 / n ≤ q := by
      have h1 : 2 * η ^ 2 * ω_q * (L : ℝ) ^ 2 / n ≤ η * μ / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul_of_nonneg_left hη_ub hη_pos.le
        dsimp only [n]; linarith
      dsimp only [q]; linarith
    have hD_nn : 0 ≤ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂ℙ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hζ_nn : 0 ≤ ζSq := le_trans (by positivity) hζ
    have h24 : 2 * η ^ 2 * ω_q * ζSq / n ≤ 4 * η ^ 2 * ω_q * ζSq / n := by
      have hnn : 0 ≤ η ^ 2 * ω_q * ζSq / n := by positivity
      have heq : 4 * η ^ 2 * ω_q * ζSq / n =
          2 * η ^ 2 * ω_q * ζSq / n + 2 * (η ^ 2 * ω_q * ζSq / n) := by ring
      linarith
    have hm := mul_le_mul_of_nonneg_right hcoeff hD_nn
    rw [hint_eq, hcross_0, mul_zero, sub_zero]
    linarith
  have hq_nn : 0 ≤ q := by
    have h1 : η * μ ≤ 1 := by
      have := mul_le_mul hη_L hμL hμ.le (by positivity)
      simpa only [inv_mul_cancel₀ hL_pos.ne'] using this
    dsimp only [q]; linarith
  have hq_lt1 : q < 1 := by dsimp only [q]; linarith [mul_pos hη_pos hμ]
  have hrec := le_pow_mul_add_one_sub_pow_mul_div
    (u := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂ℙ) hq_nn hq_lt1 hstep K
  have h1q : 1 - q = η * μ / 2 := by dsimp only [q]; ring
  have hdiv : (4 * η ^ 2 * ω_q * ζSq / n) / (1 - q) = 8 * η * ω_q * ζSq / (μ * n) := by
    rw [h1q]; field_simp [hη_pos.ne', hμ.ne', hn_pos.ne']; ring
  have hζ_nn : 0 ≤ ζSq := le_trans (by positivity) hζ
  have hb_nn : 0 ≤ (4 * η ^ 2 * ω_q * ζSq / n) / (1 - q) := by
    rw [hdiv]; positivity
  have hle1 : 1 - q ^ K ≤ 1 := by linarith [pow_nonneg hq_nn K]
  have hle_b := mul_le_of_le_one_left hb_nn hle1
  rw [hdiv] at hle_b hrec
  linarith [hrec, hle_b]

end QSGDConvergence


end

end OptimizationDynamics.Convergence.Distributed
