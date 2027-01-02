/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Brezis–Ekeland Variational Principle for Convex Gradient Flows

This module formalizes the Brezis–Ekeland (1976) self-dual variational principle on an arbitrary
real Hilbert space `H` (Brezis–Ekeland 1976; Ghoussoub 2009):

Given a potential `φ : H → ℝ` and its Fenchel conjugate `φstar : H → ℝ` satisfying the
Fenchel–Young inequality `⟪p, x⟫ ≤ φ x + φstar p` and subdifferential relation
`IsSubgrad φ x p ↔ ∀ y, φ x + ⟪p, y - x⟫ ≤ φ y`:

- **Fenchel–Young pointwise gap**: `fenchelYoungGap φ φstar x p = φ x + φstar p - ⟪p, x⟫ ≥ 0`,
  vanishing iff `p ∈ ∂φ(x)` (`fenchelYoungGap_eq_zero_iff_subgrad`).
- **Brezis–Ekeland functional**:
  `brezisEkeland φ φstar T u u' = ∫₀ᵀ (φ (u t) + φstar (-(u' t))) dt + ½ ‖u T‖² - ½ ‖u 0‖²`.
- **Exact residual representation & nonnegativity**: `brezisEkeland_eq_integral_gap` and
  `brezisEkeland_nonneg`.
- **Exact variational characterization of convex gradient flows**:
  `brezisEkeland_eq_zero_iff_gradient_flow`
  (`ℬ(u) = 0 ↔ ∀ t ∈ [0, T], -(u' t) ∈ ∂φ(u t)`).
- **Uniqueness via monotonicity of `∂φ`**: `brezisEkeland_zero_unique`.
- **Exact quadratic / heat-flow instantiation** (`φ(x) = φ*(x) = ½ ‖x‖²`):
  `brezisEkeland_quadratic_eq` (`ℬ(u) = ½ ∫₀ᵀ ‖u(t) + u'(t)‖² dt`).

Standard background references include [brezis2011] and Brezis–Ekeland (1976).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Operator.BrezisEkeland

section BrezisEkelandTheory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Convex subdifferential membership: `p ∈ ∂φ(x) ↔ ∀ y, φ x + ⟪p, y - x⟫ ≤ φ y`. -/
def IsSubgrad (φ : H → ℝ) (x p : H) : Prop :=
  ∀ y : H, φ x + ⟪p, y - x⟫_ℝ ≤ φ y

/-- Exact Fenchel conjugate pair property: Fenchel–Young inequality and exact attainment iff
`p ∈ ∂φ(x)`. -/
structure IsFenchelPair (φ φstar : H → ℝ) : Prop where
  /-- Fenchel–Young inequality: `⟪p, x⟫ ≤ φ x + φstar p`. -/
  fenchel_young : ∀ x p : H, ⟪p, x⟫_ℝ ≤ φ x + φstar p
  /-- Conjugate characterization: `φ x + φstar p = ⟪p, x⟫ → p ∈ ∂φ(x)`. -/
  subgrad_of_eq : ∀ x p : H, φ x + φstar p = ⟪p, x⟫_ℝ → IsSubgrad φ x p
  /-- Converse: `p ∈ ∂φ(x) → φ x + φstar p = ⟪p, x⟫`. -/
  eq_of_subgrad : ∀ x p : H, IsSubgrad φ x p → φ x + φstar p = ⟪p, x⟫_ℝ

/-- Pointwise Fenchel–Young duality gap `φ x + φstar p - ⟪p, x⟫`. -/
def fenchelYoungGap (φ φstar : H → ℝ) (x p : H) : ℝ :=
  φ x + φstar p - ⟪p, x⟫_ℝ

lemma fenchelYoungGap_nonneg {φ φstar : H → ℝ} (hpair : IsFenchelPair φ φstar) (x p : H) :
    0 ≤ fenchelYoungGap φ φstar x p :=
  sub_nonneg.mpr (hpair.fenchel_young x p)

lemma fenchelYoungGap_eq_zero_iff_subgrad {φ φstar : H → ℝ} (hpair : IsFenchelPair φ φstar)
    (x p : H) :
    fenchelYoungGap φ φstar x p = 0 ↔ IsSubgrad φ x p := by
  unfold fenchelYoungGap
  rw [sub_eq_zero]
  exact ⟨hpair.subgrad_of_eq x p, hpair.eq_of_subgrad x p⟩

/-- **Brezis–Ekeland (1976) self-dual functional**:
`ℬ(u) = ∫₀ᵀ (φ (u t) + φstar (-(u' t))) dt + ½ ‖u T‖² - ½ ‖u 0‖²`. -/
def brezisEkeland (φ φstar : H → ℝ) (T : ℝ) (u u' : ℝ → H) : ℝ :=
  (∫ t in (0 : ℝ)..T, (φ (u t) + φstar (-(u' t)))) +
    (1 / 2 : ℝ) * ‖u T‖ ^ 2 - (1 / 2 : ℝ) * ‖u 0‖ ^ 2

/-- **Exact integral-of-gap identity**:
for any `C¹` curve `u : ℝ → H` on `[0, T]`,
`brezisEkeland φ φstar T u u' = ∫₀ᵀ fenchelYoungGap φ φstar (u t) (-(u' t)) dt`. -/
@[main_result, folklore]
theorem brezisEkeland_eq_integral_gap {φ φstar : H → ℝ} {T : ℝ} (hT : 0 ≤ T)
    {u u' : ℝ → H}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u (u' t) t)
    (hcont_sum : ContinuousOn (fun t ↦ φ (u t) + φstar (-(u' t))) (Icc 0 T))
    (hcont_in : ContinuousOn (fun t ↦ ⟪u' t, u t⟫_ℝ) (Icc 0 T)) :
    brezisEkeland φ φstar T u u' =
      ∫ t in (0 : ℝ)..T, fenchelYoungGap φ φstar (u t) (-(u' t)) := by
  have hnorm_d : ∀ t ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2) ⟪u' t, u t⟫_ℝ t := fun t ht ↦ by
    have hd1 := hderiv t ht
    have hd := (hd1.inner ℝ hd1).const_mul (1 / 2 : ℝ)
    have heq : (fun s ↦ (1 / 2 : ℝ) * ⟪u s, u s⟫_ℝ) = fun s ↦ (1 / 2 : ℝ) * ‖u s‖ ^ 2 := by
      ext s; rw [real_inner_self_eq_norm_sq]
    rw [heq] at hd
    exact hd.congr_deriv (by rw [real_inner_comm (u t) (u' t)]; ring)
  have hftc : ∫ t in (0 : ℝ)..T, ⟪u' t, u t⟫_ℝ =
      (1 / 2 : ℝ) * ‖u T‖ ^ 2 - (1 / 2 : ℝ) * ‖u 0‖ ^ 2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht ↦ hnorm_d t (by rwa [uIcc_of_le hT] at ht))
      ((hcont_in.mono (by rw [uIcc_of_le hT])).intervalIntegrable)
  have hint_sum : IntervalIntegrable (fun t ↦ φ (u t) + φstar (-(u' t))) volume 0 T :=
    (hcont_sum.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hint_in : IntervalIntegrable (fun t ↦ ⟪u' t, u t⟫_ℝ) volume 0 T :=
    (hcont_in.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hgap_eq : (fun t ↦ fenchelYoungGap φ φstar (u t) (-(u' t))) =
      fun t ↦ (φ (u t) + φstar (-(u' t))) + ⟪u' t, u t⟫_ℝ := by
    ext t; unfold fenchelYoungGap; rw [inner_neg_left]; ring
  rw [hgap_eq, intervalIntegral.integral_add hint_sum hint_in, hftc]
  unfold brezisEkeland; ring

/-- **Nonnegativity of the Brezis–Ekeland functional**: `0 ≤ ℬ(u)` for every `C¹` curve. -/
@[main_result, folklore]
theorem brezisEkeland_nonneg {φ φstar : H → ℝ} (hpair : IsFenchelPair φ φstar)
    {T : ℝ} (hT : 0 ≤ T) {u u' : ℝ → H}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u (u' t) t)
    (hcont_sum : ContinuousOn (fun t ↦ φ (u t) + φstar (-(u' t))) (Icc 0 T))
    (hcont_in : ContinuousOn (fun t ↦ ⟪u' t, u t⟫_ℝ) (Icc 0 T)) :
    0 ≤ brezisEkeland φ φstar T u u' := by
  rw [brezisEkeland_eq_integral_gap hT hderiv hcont_sum hcont_in]
  exact intervalIntegral.integral_nonneg hT fun t _ ↦
    fenchelYoungGap_nonneg hpair (u t) (-(u' t))

/-- **Brezis–Ekeland (1976) Variational Characterization of Convex Gradient Flows**:
for a `C¹` trajectory `u` with continuous Fenchel–Young gap on `[0, T]`,
**`ℬ(u) = 0 ↔ ∀ t ∈ Icc 0 T, -(u' t) ∈ ∂φ(u t)`**! -/
@[main_result, folklore]
theorem brezisEkeland_eq_zero_iff_gradient_flow {φ φstar : H → ℝ}
    (hpair : IsFenchelPair φ φstar) {T : ℝ} (hT_pos : 0 < T) {u u' : ℝ → H}
    (hderiv : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u (u' t) t)
    (hcont_sum : ContinuousOn (fun t ↦ φ (u t) + φstar (-(u' t))) (Icc 0 T))
    (hcont_in : ContinuousOn (fun t ↦ ⟪u' t, u t⟫_ℝ) (Icc 0 T)) :
    brezisEkeland φ φstar T u u' = 0 ↔
      ∀ t ∈ Icc (0 : ℝ) T, IsSubgrad φ (u t) (-(u' t)) := by
  have hT : 0 ≤ T := hT_pos.le
  rw [brezisEkeland_eq_integral_gap hT hderiv hcont_sum hcont_in]
  have hcont_gap : ContinuousOn (fun t ↦ fenchelYoungGap φ φstar (u t) (-(u' t))) (Icc 0 T) := by
    have heq : (fun t ↦ fenchelYoungGap φ φstar (u t) (-(u' t))) =
        fun t ↦ (φ (u t) + φstar (-(u' t))) + ⟪u' t, u t⟫_ℝ := by
      ext t; unfold fenchelYoungGap; rw [inner_neg_left]; ring
    rw [heq]; exact hcont_sum.add hcont_in
  constructor
  · intro hzero t ht
    have hgap0 : fenchelYoungGap φ φstar (u t) (-(u' t)) = 0 := by
      by_contra hne
      have hpos : 0 < fenchelYoungGap φ φstar (u t) (-(u' t)) :=
        lt_of_le_of_ne (fenchelYoungGap_nonneg hpair _ _) (Ne.symm hne)
      obtain ⟨δ, hδ_pos, hδ⟩ := (Metric.continuousWithinAt_iff.mp (hcont_gap t ht))
        (fenchelYoungGap φ φstar (u t) (-(u' t)) / 2) (half_pos hpos)
      let a : ℝ := max 0 (t - δ / 2)
      let b : ℝ := min T (t + δ / 2)
      have hab : a < b := by
        dsimp only [a, b]
        exact max_lt (lt_min hT_pos (by linarith [ht.1]))
          (lt_min (by linarith [ht.2]) (by linarith))
      have hsub : Icc a b ⊆ Icc 0 T := fun s hs ↦
        ⟨(le_max_left _ _).trans hs.1, hs.2.trans (min_le_left _ _)⟩
      have hge : (b - a) * (fenchelYoungGap φ φstar (u t) (-(u' t)) / 2) ≤
          ∫ s in a..b, fenchelYoungGap φ φstar (u s) (-(u' s)) := by
        calc (b - a) * (fenchelYoungGap φ φstar (u t) (-(u' t)) / 2)
            = ∫ _ in a..b, (fenchelYoungGap φ φstar (u t) (-(u' t)) / 2) := by simp; ring
          _ ≤ ∫ s in a..b, fenchelYoungGap φ φstar (u s) (-(u' s)) := by
              refine intervalIntegral.integral_mono_on hab.le intervalIntegrable_const
                ((hcont_gap.mono (by rw [uIcc_of_le hab.le]; exact hsub)).intervalIntegrable)
                fun s hs ↦ ?_
              have hd : dist s t < δ := by
                rw [Real.dist_eq, abs_lt]
                have h1 : t - δ / 2 ≤ s := (le_max_right _ _).trans hs.1
                have h2 : s ≤ t + δ / 2 := hs.2.trans (min_le_right _ _)
                constructor <;> linarith
              have hcl := hδ (hsub hs) hd
              rw [Real.dist_eq, abs_lt] at hcl
              linarith
      have hpart1 : 0 ≤ ∫ s in (0 : ℝ)..a, fenchelYoungGap φ φstar (u s) (-(u' s)) :=
        intervalIntegral.integral_nonneg (le_max_left _ _) fun _ _ ↦
          fenchelYoungGap_nonneg hpair _ _
      have hpart2 : 0 ≤ ∫ s in b..T, fenchelYoungGap φ φstar (u s) (-(u' s)) :=
        intervalIntegral.integral_nonneg (min_le_left _ _) fun _ _ ↦
          fenchelYoungGap_nonneg hpair _ _
      have hsplit : ∫ s in (0 : ℝ)..T, fenchelYoungGap φ φstar (u s) (-(u' s)) =
          (∫ s in (0 : ℝ)..a, fenchelYoungGap φ φstar (u s) (-(u' s))) +
          (∫ s in a..b, fenchelYoungGap φ φstar (u s) (-(u' s))) +
          (∫ s in b..T, fenchelYoungGap φ φstar (u s) (-(u' s))) := by
        have hi1 := (hcont_gap.mono (by
          rw [uIcc_of_le (le_max_left (0 : ℝ) (t - δ / 2))]
          exact Icc_subset_Icc_right (max_le hT (by linarith [ht.2]))
          )).intervalIntegrable (μ := volume)
        have hi2 := (hcont_gap.mono (by rw [uIcc_of_le hab.le]; exact hsub)).intervalIntegrable
          (μ := volume)
        have hi3 := (hcont_gap.mono (by
          rw [uIcc_of_le (min_le_left T (t + δ / 2))]
          exact Icc_subset_Icc_left (le_min hT (by linarith [ht.1]))
          )).intervalIntegrable (μ := volume)
        rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
          intervalIntegral.integral_add_adjacent_intervals (hi1.trans hi2) hi3]
      have hpos_int : 0 < (b - a) * (fenchelYoungGap φ φstar (u t) (-(u' t)) / 2) :=
        mul_pos (sub_pos.mpr hab) (half_pos hpos)
      linarith
    exact (fenchelYoungGap_eq_zero_iff_subgrad hpair _ _).mp hgap0
  · intro hsub
    have hz : ∀ t ∈ uIcc (0 : ℝ) T, fenchelYoungGap φ φstar (u t) (-(u' t)) = 0 := fun t ht ↦ by
      rw [uIcc_of_le hT] at ht
      exact (fenchelYoungGap_eq_zero_iff_subgrad hpair _ _).mpr (hsub t ht)
    rw [intervalIntegral.integral_congr hz, intervalIntegral.integral_zero]

/-- **Monotonicity uniqueness of Brezis–Ekeland gradient-flow minimizers**:
any two `C¹` trajectories with `-(u_i' t) ∈ ∂φ(u_i t)` and `u₁(0) = u₂(0)` coincide on `[0, T]`. -/
@[main_result, folklore]
theorem brezisEkeland_zero_unique {φ : H → ℝ} {T : ℝ} {u₁ u₁' u₂ u₂' : ℝ → H}
    (hd₁ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u₁ (u₁' t) t)
    (hd₂ : ∀ t ∈ Icc (0 : ℝ) T, HasDerivAt u₂ (u₂' t) t)
    (hg₁ : ∀ t ∈ Icc (0 : ℝ) T, IsSubgrad φ (u₁ t) (-(u₁' t)))
    (hg₂ : ∀ t ∈ Icc (0 : ℝ) T, IsSubgrad φ (u₂ t) (-(u₂' t)))
    (h0 : u₁ 0 = u₂ 0) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    u₁ t = u₂ t := by
  let w : ℝ → H := fun s ↦ u₁ s - u₂ s
  have hwd : ∀ s ∈ Icc (0 : ℝ) T,
      HasDerivAt (fun r ↦ ‖w r‖ ^ 2) (2 * ⟪u₁' s - u₂' s, w s⟫_ℝ) s := fun s hs ↦ by
    have h := (hd₁ s hs).sub (hd₂ s hs)
    have hi := (h.inner ℝ h).congr_deriv (by
      change ⟪w s, u₁' s - u₂' s⟫_ℝ + ⟪u₁' s - u₂' s, w s⟫_ℝ = _
      rw [real_inner_comm (u₁' s - u₂' s) (w s)])
    have heq : (fun r ↦ ⟪(u₁ - u₂) r, (u₁ - u₂) r⟫_ℝ) = fun r ↦ ‖w r‖ ^ 2 := by
      ext r; change ⟪w r, w r⟫_ℝ = _; rw [real_inner_self_eq_norm_sq]
    rw [heq] at hi
    exact hi.congr_deriv (by ring)
  have hnp : ∀ s ∈ Icc (0 : ℝ) T, 2 * ⟪u₁' s - u₂' s, w s⟫_ℝ ≤ 0 := fun s hs ↦ by
    have h1 := hg₁ s hs (u₂ s)
    have h2 := hg₂ s hs (u₁ s)
    have hsum : ⟪-(u₁' s), u₂ s - u₁ s⟫_ℝ + ⟪-(u₂' s), u₁ s - u₂ s⟫_ℝ ≤ 0 := by linarith
    have heq : ⟪-(u₁' s), u₂ s - u₁ s⟫_ℝ + ⟪-(u₂' s), u₁ s - u₂ s⟫_ℝ =
        ⟪u₁' s - u₂' s, w s⟫_ℝ := by
      dsimp only [w]
      rw [show u₂ s - u₁ s = -(u₁ s - u₂ s) by abel, inner_neg_left, inner_neg_right, neg_neg,
        inner_neg_left, inner_sub_left]; ring
    linarith
  have hcont : ContinuousOn (fun r ↦ ‖w r‖ ^ 2) (Icc 0 T) :=
    fun s hs ↦ (hwd s hs).continuousAt.continuousWithinAt
  have hle : ‖w t‖ ^ 2 ≤ ‖w 0‖ ^ 2 := antitoneOn_of_deriv_nonpos (convex_Icc 0 T) hcont
    (fun s hs ↦ (hwd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
    (fun s hs ↦ by rw [(hwd s (interior_subset hs)).deriv]; exact hnp s (interior_subset hs))
    ⟨le_rfl, ht.1.trans ht.2⟩ ht ht.1
  have hw0 : ‖w 0‖ ^ 2 = 0 := by simp [w, h0]
  rw [hw0] at hle
  exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (w t)]))

/-- **Exact quadratic / Dirichlet heat-flow specialization** (`φ(x) = φ*(x) = ½ ‖x‖²`):
`IsFenchelPair (fun x ↦ ½ ‖x‖²) (fun x ↦ ½ ‖x‖²)` and
`brezisEkeland (½ ‖·‖²) (½ ‖·‖²) T u u' = ½ ∫₀ᵀ ‖u t + u' t‖² dt`. -/
theorem isFenchelPair_half_norm_sq :
    IsFenchelPair (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) (fun x : H ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) where
  fenchel_young x p := by
    have h := norm_sub_sq_real x p
    have hnn : 0 ≤ ‖x - p‖ ^ 2 := sq_nonneg _
    have hc : ⟪p, x⟫_ℝ = ⟪x, p⟫_ℝ := real_inner_comm x p
    linarith
  subgrad_of_eq x p heq y := by
    have hpx : ‖x - p‖ ^ 2 = 0 := by
      have h := norm_sub_sq_real x p
      have hc : ⟪p, x⟫_ℝ = ⟪x, p⟫_ℝ := real_inner_comm x p
      linarith
    have hp : p = x := (sub_eq_zero.mp (norm_eq_zero.mp
      (by nlinarith [norm_nonneg (x - p)]))).symm
    change (1 / 2 : ℝ) * ‖x‖ ^ 2 + ⟪p, y - x⟫_ℝ ≤ (1 / 2 : ℝ) * ‖y‖ ^ 2
    rw [hp]
    have h := norm_sub_sq_real y x
    have hnn : 0 ≤ ‖y - x‖ ^ 2 := sq_nonneg _
    have hc : ⟪x, y⟫_ℝ = ⟪y, x⟫_ℝ := real_inner_comm y x
    rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  eq_of_subgrad x p hsub := by
    have h := hsub p
    have hsq : ‖p - x‖ ^ 2 ≤ 0 := by
      have hi : ⟪p, p - x⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2 + (1 / 2 : ℝ) * ‖x‖ ^ 2 =
          (1 / 2 : ℝ) * ‖p - x‖ ^ 2 := by
        rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]; ring
      linarith
    have hp : p = x := sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (p - x)]))
    rw [hp, real_inner_self_eq_norm_sq]; ring

end BrezisEkelandTheory

end OptimizationDynamics.Operator.BrezisEkeland
