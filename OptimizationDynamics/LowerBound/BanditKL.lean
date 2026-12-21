/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.InformationTheory.KullbackLeibler.DataProcessing

/-!
# KL Divergence, Pinsker, and Bretagnolle–Huber Inequalities for Bandits

Provides binary and finite-support KL divergences (`bernoulliKL`, `discreteKL`), Pinsker's
inequality (finite and general measurable spaces via `InformationTheory.klDiv_map_le`),
the Bretagnolle–Huber inequality (`bretagnolle_huber_le`), and the exact Gaussian KL divergence
(`klDiv_gaussianReal_eq`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory InformationTheory Filter Real
open scoped ENNReal NNReal Topology

namespace OptimizationDynamics.BanditLowerBound

/-! ### Part 1: Elementary KL divergence, Pinsker, and Bretagnolle–Huber inequalities -/

/-- Exact binary (Bernoulli) KL divergence `d(p, q) = p log(p/q) + (1-p) log((1-p)/(1-q))`
with the standard `0 log 0 = 0` convention. -/
noncomputable def bernoulliKL (p q : ℝ) : ℝ :=
  (if p = 0 then 0 else p * Real.log (p / q)) +
    (if 1 - p = 0 then 0 else (1 - p) * Real.log ((1 - p) / (1 - q)))

/-- Bernoulli probability mass function on `Bool` (`true ↦ p`, `false ↦ 1 - p`). -/
def bernoulliPMF (p : ℝ) : Bool → ℝ
  | true => p
  | false => 1 - p

lemma bernoulliPMF_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) :
    0 ≤ bernoulliPMF p b := by
  cases b <;> dsimp [bernoulliPMF] <;> linarith

lemma bernoulliPMF_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (b : Bool) :
    0 < bernoulliPMF p b := by
  cases b <;> dsimp [bernoulliPMF] <;> linarith

lemma sum_bernoulliPMF (p : ℝ) : ∑ b : Bool, bernoulliPMF p b = 1 := by
  simp [bernoulliPMF]

/-- Finite-support KL divergence `∑ x, p x log(p x / q x)` with `0 log 0 = 0`. -/
noncomputable def discreteKL {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, if p x = 0 then 0 else p x * Real.log (p x / q x)

private lemma log_term_ge_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a - b ≤ if a = 0 then 0 else a * Real.log (a / b) := by
  by_cases ha0 : a = 0
  · subst ha0; simp; linarith
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    simp only [ha0, ↓reduceIte]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hb ha_pos)
    have h1 : Real.log (b / a) = -Real.log (a / b) := by
      rw [← Real.log_inv, inv_div]
    rw [h1] at hlog
    have hm := mul_le_mul_of_nonneg_left hlog ha_pos.le
    have : a * (b / a - 1) = b - a := by field_simp [ha_pos.ne']
    linarith

lemma discreteKL_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hq : ∀ x, 0 < q x)
    (hp_sum : ∑ x, p x = 1) (hq_sum : ∑ x, q x = 1) :
    0 ≤ discreteKL p q := by
  calc (0 : ℝ) = ∑ x, (p x - q x) := by rw [sum_sub_distrib, hp_sum, hq_sum, sub_self]
    _ ≤ discreteKL p q := sum_le_sum fun x _ ↦ log_term_ge_sub (hp x) (hq x)

lemma bernoulliKL_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) : 0 ≤ bernoulliKL p q := by
  have h1 := log_term_ge_sub hp0 hq0
  have h2 := log_term_ge_sub (sub_nonneg.mpr hp1) (sub_pos.mpr hq1)
  unfold bernoulliKL
  linarith

/-- Continuity of `q ↦ bernoulliKL p q` on `(0, 1)` for `p ∈ (0, 1)`. -/
lemma continuousOn_bernoulliKL_right {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ContinuousOn (fun q ↦ bernoulliKL p q) (Set.Ioo 0 1) := by
  have hpne : p ≠ 0 := hp0.ne'
  have h1pne : 1 - p ≠ 0 := (sub_pos.mpr hp1).ne'
  have heq : (fun q ↦ bernoulliKL p q) =
      fun q ↦ p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q)) := by
    ext q; simp [bernoulliKL, hpne, h1pne]
  rw [heq]
  intro q hq
  have hq0 : q ≠ 0 := hq.1.ne'
  have h1q0 : 1 - q ≠ 0 := (sub_pos.mpr hq.2).ne'
  refine (ContinuousWithinAt.add ?_ ?_)
  · refine continuousWithinAt_const.mul ?_
    refine (continuousWithinAt_const.div continuousWithinAt_id hq0).log ?_
    exact (div_pos hp0 hq.1).ne'
  · refine continuousWithinAt_const.mul ?_
    refine (continuousWithinAt_const.div
      (continuousWithinAt_const.sub continuousWithinAt_id) h1q0).log ?_
    exact (div_pos (sub_pos.mpr hp1) (sub_pos.mpr hq.2)).ne'

/-- Quadratic upper bound on the symmetric Bernoulli divergence:
`d(1/2, 1/2 + ε) ≤ 4 ε²` for `ε ∈ [0, 1/4]`. -/
lemma bernoulliKL_half_le {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 4) :
    bernoulliKL (1 / 2) (1 / 2 + ε) ≤ 4 * ε ^ 2 := by
  have h1 : (1 / 2 : ℝ) ≠ 0 := by norm_num
  have h2 : (1 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
  unfold bernoulliKL
  simp only [h1, h2, ↓reduceIte]
  have hp1 : 0 < 1 / 2 + ε := by linarith
  have hp2 : 0 < 1 - (1 / 2 + ε) := by linarith
  have hlog_eq :
      (1 / 2) * Real.log ((1 / 2) / (1 / 2 + ε)) +
        (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - (1 / 2 + ε))) =
      -(1 / 2) * Real.log (1 - 4 * ε ^ 2) := by
    have hmul :
        ((1 / 2) / (1 / 2 + ε)) * ((1 - 1 / 2) / (1 - (1 / 2 + ε))) = (1 - 4 * ε ^ 2)⁻¹ := by
      have hd : 1 - 4 * ε ^ 2 = 4 * (1 / 2 + ε) * (1 / 2 - ε) := by ring
      have hs : 1 - (1 / 2 + ε) = 1 / 2 - ε := by ring
      rw [hs, hd]
      field_simp [hp1.ne', (show 1 / 2 - ε ≠ 0 by linarith)]
      norm_num
    have hrw :
        (1 / 2) * Real.log ((1 / 2) / (1 / 2 + ε)) +
          (1 - 1 / 2) * Real.log ((1 - 1 / 2) / (1 - (1 / 2 + ε))) =
        (1 / 2) * (Real.log ((1 / 2) / (1 / 2 + ε)) +
          Real.log ((1 - 1 / 2) / (1 - (1 / 2 + ε)))) := by ring
    rw [hrw, ← Real.log_mul (div_pos (by norm_num) hp1).ne'
      (div_pos (by norm_num) hp2).ne', hmul, Real.log_inv]
    ring
  rw [hlog_eq]
  -- Use log(1 - x) ≥ -2 x for x ∈ [0, 1/2], i.e. -log(1 - x) ≤ 2 x.
  set x := 4 * ε ^ 2
  have hx0 : 0 ≤ x := by positivity
  have hx1 : x ≤ 1 / 2 := by nlinarith
  have hpos : 0 < 1 - x := by linarith
  have hinv_le : (1 - x)⁻¹ ≤ 1 + 2 * x := by
    rw [inv_le_iff_one_le_mul₀ hpos]
    nlinarith
  have hneg_log : -Real.log (1 - x) ≤ 2 * x := by
    rw [← Real.log_inv]
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
    linarith
  nlinarith

/-- Scalar inequality underlying Pinsker's inequality:
`3 (t - 1)² ≤ (4 + 2 t) (t log t - t + 1)` for all `t > 0`. -/
private lemma pinsker_scalar {t : ℝ} (ht : 0 < t) :
    3 * (t - 1) ^ 2 ≤ (4 + 2 * t) * (t * Real.log t - t + 1) := by
  let g (s : ℝ) : ℝ := (4 + 2 * s) * (s * Real.log s - s + 1) - 3 * (s - 1) ^ 2
  let g' (s : ℝ) : ℝ := (4 + 2 * s) * Real.log s + 2 * (s * Real.log s - s + 1) - 6 * (s - 1)
  have hg_deriv : ∀ s > 0, HasDerivAt g (g' s) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ 4 + 2 * r) 2 s := by
      simpa using ((hasDerivAt_id s).const_mul 2).const_add 4
    have h2 : HasDerivAt (fun r : ℝ ↦ r * Real.log r - r + 1) (Real.log s) s := by
      have hm := (hasDerivAt_id s).mul (Real.hasDerivAt_log hs.ne')
      have hs1 := (hm.sub (hasDerivAt_id s)).add_const 1
      refine hs1.congr_deriv ?_
      simp [mul_inv_cancel₀ hs.ne']
    have h3 : HasDerivAt (fun r : ℝ ↦ 3 * (r - 1) ^ 2) (6 * (s - 1)) s := by
      have hp := ((hasDerivAt_id s).sub_const 1).pow 2
      refine (hp.const_mul 3).congr_deriv ?_
      dsimp; ring
    convert (h1.mul h2).sub h3 using 1
    dsimp [g']; ring
  have hg'_eq (s : ℝ) : g' s = (4 + 4 * s) * Real.log s - 8 * (s - 1) := by
    dsimp [g']; ring
  have hg'_deriv : ∀ s > 0,
      HasDerivAt g' (4 * Real.log s + 4 / s - 4) s := fun s hs ↦ by
    have heq : g' = fun r : ℝ ↦ (4 + 4 * r) * Real.log r - 8 * (r - 1) := funext hg'_eq
    rw [heq]
    have h1 : HasDerivAt (fun r : ℝ ↦ 4 + 4 * r) 4 s := by
      simpa using ((hasDerivAt_id s).const_mul 4).const_add 4
    have h2 := Real.hasDerivAt_log hs.ne'
    have h3 : HasDerivAt (fun r : ℝ ↦ 8 * (r - 1)) 8 s := by
      simpa using ((hasDerivAt_id s).sub_const 1).const_mul 8
    convert (h1.mul h2).sub h3 using 1
    field_simp [hs.ne']
    ring
  have hg''_nn : ∀ s > 0, 0 ≤ 4 * Real.log s + 4 / s - 4 := fun s hs ↦ by
    have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
    rw [Real.log_inv] at hlog
    have : 4 / s = 4 * s⁻¹ := div_eq_mul_inv 4 s
    rw [this]; linarith
  have hg'_mono : MonotoneOn g' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun s hs ↦ (hg'_deriv s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hg'_deriv s (by simpa using hs)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ by
        have hsp : 0 < s := by simpa using hs
        rw [(hg'_deriv s hsp).deriv]
        exact hg''_nn s hsp)
  have hg'1 : g' 1 = 0 := by simp [hg'_eq]
  have hg1 : g 1 = 0 := by simp [g]
  have hg_nn : 0 ≤ g t := by
    rcases le_total t 1 with ht1 | ht1
    · have hanti : AntitoneOn g (Set.Ioc 0 1) :=
        antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
          (fun s hs ↦ (hg_deriv s hs.1).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hg_deriv s (interior_subset hs).1).differentiableAt.differentiableWithinAt)
          (fun s hs ↦ by
            have hmem := interior_subset hs
            rw [(hg_deriv s hmem.1).deriv, ← hg'1]
            exact hg'_mono hmem.1 zero_lt_one hmem.2)
      rw [← hg1]
      exact hanti ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
    · have hmono : MonotoneOn g (Set.Ici 1) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 1)
          (fun s hs ↦ (hg_deriv s (lt_of_lt_of_le zero_lt_one hs)).continuousAt.continuousWithinAt)
          (fun s hs ↦
            (hg_deriv s (lt_of_lt_of_le zero_lt_one (interior_subset hs))).differentiableAt
              |>.differentiableWithinAt)
          (fun s hs ↦ by
            have hmem := interior_subset hs
            have hsp : 0 < s := lt_of_lt_of_le zero_lt_one hmem
            rw [(hg_deriv s hsp).deriv, ← hg'1]
            exact hg'_mono zero_lt_one hsp hmem)
      rw [← hg1]
      exact hmono Set.self_mem_Ici ht1 ht1
  dsimp [g] at hg_nn
  linarith

/-- **Pinsker's inequality on finite probability distributions** (allowing zeros in `p`). -/
lemma sq_l1_le_two_mul_discreteKL {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (hq : ∀ x, 0 < q x) (hq_sum : ∑ x, q x = 1) :
    (∑ x, |p x - q x|) ^ 2 ≤ 2 * discreteKL p q := by
  let klTerm (x : α) : ℝ :=
    (if p x = 0 then 0 else p x * Real.log (p x / q x)) - p x + q x
  have hkl_nn (x : α) : 0 ≤ klTerm x := by
    dsimp [klTerm]
    have := log_term_ge_sub (hp x) (hq x)
    linarith
  let u (x : α) : ℝ := Real.sqrt (4 * q x + 2 * p x)
  let v (x : α) : ℝ := Real.sqrt (klTerm x / 3)
  have hterm (x : α) : |p x - q x| ≤ u x * v x := by
    have hu_nn : 0 ≤ 4 * q x + 2 * p x := by linarith [hp x, hq x]
    have hv_nn : 0 ≤ klTerm x / 3 := div_nonneg (hkl_nn x) (by norm_num)
    rw [show u x * v x = Real.sqrt ((4 * q x + 2 * p x) * (klTerm x / 3)) from
      (Real.sqrt_mul hu_nn _).symm, ← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    by_cases hpx : p x = 0
    · dsimp [klTerm]; simp only [hpx, ↓reduceIte]; nlinarith [hq x]
    · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
      have hsc := pinsker_scalar (div_pos hpos (hq x))
      have hm := mul_le_mul_of_nonneg_left hsc (sq_nonneg (q x))
      dsimp [klTerm]
      simp only [hpx, ↓reduceIte]
      have hl : (p x - q x) ^ 2 = q x ^ 2 * (p x / q x - 1) ^ 2 := by
        field_simp [(hq x).ne']
      have hr : (4 * q x + 2 * p x) *
          ((p x * Real.log (p x / q x) - p x + q x) / 3) =
          q x ^ 2 * ((4 + 2 * (p x / q x)) *
            (p x / q x * Real.log (p x / q x) - p x / q x + 1)) / 3 := by
        field_simp [(hq x).ne']
      rw [hl, hr]; linarith
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hsum_u : ∑ x, u x ^ 2 = 6 := by
    have hsq (x : α) : u x ^ 2 = 4 * q x + 2 * p x :=
      Real.sq_sqrt (by linarith [hp x, hq x])
    simp_rw [hsq, sum_add_distrib, ← mul_sum, hq_sum, hp_sum]; norm_num
  have hsum_v : ∑ x, v x ^ 2 = discreteKL p q / 3 := by
    have hsq (x : α) : v x ^ 2 = klTerm x / 3 :=
      Real.sq_sqrt (div_nonneg (hkl_nn x) (by norm_num))
    simp_rw [hsq, ← sum_div]
    have hkt : ∑ x, klTerm x = discreteKL p q := by
      dsimp [klTerm, discreteKL]
      rw [sum_add_distrib, sum_sub_distrib, hp_sum, hq_sum]
      ring
    rw [hkt]
  calc (∑ x, |p x - q x|) ^ 2
      ≤ (∑ x, u x * v x) ^ 2 :=
        pow_le_pow_left₀ (sum_nonneg fun _ _ ↦ abs_nonneg _)
          (sum_le_sum fun x _ ↦ hterm x) 2
    _ ≤ (∑ x, u x ^ 2) * (∑ x, v x ^ 2) := hcs
    _ = 6 * (discreteKL p q / 3) := by rw [hsum_u, hsum_v]
    _ = 2 * discreteKL p q := by ring

/-- Event form of Pinsker's inequality: `(P(A) - Q(A))² ≤ KL(P ‖ Q) / 2`. -/
lemma pinsker_event_sq_le {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (hq : ∀ x, 0 < q x) (hq_sum : ∑ x, q x = 1) (A : Finset α) :
    (∑ x ∈ A, p x - ∑ x ∈ A, q x) ^ 2 ≤ discreteKL p q / 2 := by
  classical
  have h1 : |∑ x ∈ A, p x - ∑ x ∈ A, q x| ≤ ∑ x ∈ A, |p x - q x| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  have h2 : |∑ x ∈ Aᶜ, p x - ∑ x ∈ Aᶜ, q x| ≤ ∑ x ∈ Aᶜ, |p x - q x| := by
    rw [← sum_sub_distrib]; exact abs_sum_le_sum_abs _ _
  have hcomp : ∑ x ∈ Aᶜ, p x - ∑ x ∈ Aᶜ, q x = -(∑ x ∈ A, p x - ∑ x ∈ A, q x) := by
    have hsp := sum_add_sum_compl A p
    have hsq := sum_add_sum_compl A q
    linarith
  rw [hcomp, abs_neg] at h2
  have htot : 2 * |∑ x ∈ A, p x - ∑ x ∈ A, q x| ≤ ∑ x, |p x - q x| := by
    rw [← sum_add_sum_compl A (fun x ↦ |p x - q x|)]; linarith
  have hsq : 4 * (∑ x ∈ A, p x - ∑ x ∈ A, q x) ^ 2 ≤ (∑ x, |p x - q x|) ^ 2 := by
    calc 4 * (∑ x ∈ A, p x - ∑ x ∈ A, q x) ^ 2
        = (2 * |∑ x ∈ A, p x - ∑ x ∈ A, q x|) ^ 2 := by rw [mul_pow, sq_abs]; ring
      _ ≤ (∑ x, |p x - q x|) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg (by norm_num) (abs_nonneg _)) htot 2
  have hpinsk := sq_l1_le_two_mul_discreteKL hp hp_sum hq hq_sum
  linarith

/-- Binary Pinsker inequality: `2 (p - q)² ≤ bernoulliKL p q`. -/
lemma two_mul_sq_le_bernoulliKL {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) : 2 * (p - q) ^ 2 ≤ bernoulliKL p q := by
  have h := pinsker_event_sq_le (p := bernoulliPMF p) (q := bernoulliPMF q)
    (bernoulliPMF_nonneg hp0 hp1) (sum_bernoulliPMF p)
    (bernoulliPMF_pos hq0 hq1) (sum_bernoulliPMF q) {true}
  have hkl : discreteKL (bernoulliPMF p) (bernoulliPMF q) = bernoulliKL p q := by
    rw [discreteKL, Fintype.sum_bool]
    rfl
  rw [hkl] at h
  simp only [sum_singleton, bernoulliPMF] at h
  linarith

/-- General measurable-space **Pinsker's inequality** via Mathlib's data processing inequality
applied to the event indicator `A.indicator (fun _ ↦ true) : α → Bool`. -/
lemma pinsker_measure_sq_le {α : Type*} [MeasurableSpace α]
    (μ ν : Measure α) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {A : Set α} (hA : MeasurableSet A) (hkl_ne : klDiv μ ν ≠ ⊤) :
    (μ.real A - ν.real A) ^ 2 ≤ (klDiv μ ν).toReal / 2 := by
  classical
  let g : α → Bool := fun x ↦ decide (x ∈ A)
  have hg : Measurable g := by
    intro s _
    have hpre : g ⁻¹' s =
        (if true ∈ s then A else ∅) ∪ (if false ∈ s then Aᶜ else ∅) := by
      ext x
      by_cases hx : x ∈ A <;> simp [g, hx]
    rw [hpre]
    have h1 : MeasurableSet (if true ∈ s then A else ∅) := by
      split_ifs <;> [exact hA; exact MeasurableSet.empty]
    have h2 : MeasurableSet (if false ∈ s then Aᶜ else ∅) := by
      split_ifs <;> [exact hA.compl; exact MeasurableSet.empty]
    exact h1.union h2
  have hdpi : klDiv (μ.map g) (ν.map g) ≤ klDiv μ ν := klDiv_map_le μ ν hg
  set p := μ.real A
  set q := ν.real A
  have hp0 : 0 ≤ p := measureReal_nonneg
  have hp1 : p ≤ 1 := by
    calc μ.real A ≤ μ.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  have hq0 : 0 ≤ q := measureReal_nonneg
  have hq1 : q ≤ 1 := by
    calc ν.real A ≤ ν.real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by simp
  by_cases hq_zero : q = 0
  · have hνA : ν A = 0 := (measureReal_eq_zero_iff (measure_ne_top ν A)).mp hq_zero
    by_cases hp_zero : p = 0
    · change (p - q) ^ 2 ≤ _; rw [hp_zero, hq_zero]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hμA : μ A ≠ 0 := fun h0 ↦ hp_zero (by simp [p, measureReal_def, h0])
      exact absurd ((klDiv_ne_top_iff.mp hkl_ne).1 hνA) hμA
  · by_cases hq_one : q = 1
    · have hνAc : ν Aᶜ = 0 := by
        have hsum : ν.real A + ν.real Aᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self]; simp
        exact (measureReal_eq_zero_iff (measure_ne_top ν Aᶜ)).mp (by linarith)
      have hμAc : μ Aᶜ = 0 := (klDiv_ne_top_iff.mp hkl_ne).1 hνAc
      have hp_one : p = 1 := by
        have hsum : μ.real A + μ.real Aᶜ = 1 := by
          rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self]; simp
        have h0 : μ.real Aᶜ = 0 := by simp [measureReal_def, hμAc]
        linarith
      change (p - q) ^ 2 ≤ _; rw [hp_one, hq_one]
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    · have hq0' : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq_zero)
      have hq1' : q < 1 := lt_of_le_of_ne hq1 hq_one
      have hkl_bool_ne : klDiv (μ.map g) (ν.map g) ≠ ⊤ :=
        ne_top_of_le_ne_top hkl_ne hdpi
      have hmap_true (m : Measure α) : (m.map g) {true} = m A := by
        rw [Measure.map_apply hg (measurableSet_singleton true)]
        congr 1; ext x; simp [g]
      have hmap_false (m : Measure α) : (m.map g) {false} = m Aᶜ := by
        rw [Measure.map_apply hg (measurableSet_singleton false)]
        congr 1; ext x; simp [g]
      have htoReal_le : (klDiv (μ.map g) (ν.map g)).toReal ≤ (klDiv μ ν).toReal :=
        ENNReal.toReal_mono hkl_ne hdpi
      have hac_b : μ.map g ≪ ν.map g := (klDiv_ne_top_iff.mp hkl_bool_ne).1
      have hbool_eq : (klDiv (μ.map g) (ν.map g)).toReal = bernoulliKL p q := by
        rw [toReal_klDiv_eq_integral_klFun hac_b]
        have hfin : ∫ b : Bool, klFun ((μ.map g).rnDeriv (ν.map g) b).toReal ∂(ν.map g) =
            ∑ b : Bool, (ν.map g).real {b} *
              klFun (((μ.map g).rnDeriv (ν.map g) b).toReal) := by
          rw [integral_fintype]
          · exact sum_congr rfl fun b _ ↦ by rw [smul_eq_mul]
          · exact Integrable.of_finite
        rw [hfin]
        have hrn (b : Bool) : ((μ.map g).rnDeriv (ν.map g) b).toReal =
            (μ.map g).real {b} / (ν.map g).real {b} := by
          have hpos_b : (ν.map g) {b} ≠ 0 := by
            cases b
            · rw [hmap_false]
              intro h0
              have : q = 1 := by
                have hsum : ν.real A + ν.real Aᶜ = 1 := by
                  rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self]; simp
                have : ν.real Aᶜ = 0 := by simp [measureReal_def, h0]
                linarith
              exact hq_one this
            · rw [hmap_true]
              intro h0
              exact hq_zero (by simp [q, measureReal_def, h0])
          have htop_b : (ν.map g) {b} ≠ ⊤ := measure_ne_top _ _
          have heq := Measure.setLIntegral_rnDeriv hac_b (s := {b})
          rw [lintegral_singleton] at heq
          have heq' : (μ.map g) {b} = (μ.map g).rnDeriv (ν.map g) b * (ν.map g) {b} := by
            simpa [mul_comm] using heq.symm
          have htr := congrArg ENNReal.toReal heq'
          rw [ENNReal.toReal_mul] at htr
          have hpos_r : (ν.map g).real {b} ≠ 0 := by
            simp only [measureReal_def]
            exact ENNReal.toReal_ne_zero.mpr ⟨hpos_b, htop_b⟩
          change (μ.map g).real {b} =
            ((μ.map g).rnDeriv (ν.map g) b).toReal * (ν.map g).real {b} at htr
          field_simp [hpos_r]
          linarith
        have hcomp_m (m : Measure α) [IsProbabilityMeasure m] : m.real Aᶜ = 1 - m.real A := by
          have hsum : m.real A + m.real Aᶜ = 1 := by
            rw [← measureReal_union disjoint_compl_right hA.compl, Set.union_compl_self]; simp
          linarith
        have hpt (b : Bool) : (ν.map g).real {b} *
            klFun (((μ.map g).rnDeriv (ν.map g) b).toReal) =
            (if (μ.map g).real {b} = 0 then 0 else
              (μ.map g).real {b} * Real.log ((μ.map g).real {b} / (ν.map g).real {b})) +
              ((ν.map g).real {b} - (μ.map g).real {b}) := by
          rw [hrn b, klFun_apply]
          have hν_pos : (ν.map g).real {b} ≠ 0 := by
            cases b
            · simp only [measureReal_def, hmap_false]
              exact (show ν.real Aᶜ ≠ 0 by rw [hcomp_m ν]; linarith)
            · simp only [measureReal_def, hmap_true]; exact hq_zero
          by_cases hμ0 : (μ.map g).real {b} = 0
          · simp [hμ0]
          · simp only [hμ0, ↓reduceIte]; field_simp [hν_pos]; ring
        simp_rw [hpt, sum_add_distrib]
        have hsum_diff : ∑ b : Bool, ((ν.map g).real {b} - (μ.map g).real {b}) = 0 := by
          simp only [Fintype.sum_bool, measureReal_def, hmap_true, hmap_false]
          have h1 : (ν A).toReal + (ν Aᶜ).toReal = 1 := by
            have := hcomp_m ν; simp only [measureReal_def] at this; linarith
          have h2 : (μ A).toReal + (μ Aᶜ).toReal = 1 := by
            have := hcomp_m μ; simp only [measureReal_def] at this; linarith
          linarith
        rw [hsum_diff, add_zero]
        simp only [Fintype.sum_bool, measureReal_def, hmap_true, hmap_false]
        have h1 : (μ Aᶜ).toReal = 1 - p := by simpa [measureReal_def, p] using hcomp_m μ
        have h2 : (ν Aᶜ).toReal = 1 - q := by simpa [measureReal_def, q] using hcomp_m ν
        rw [h1, h2]; rfl
      have hbin := two_mul_sq_le_bernoulliKL hp0 hp1 hq0' hq1'
      linarith

/-- **Bretagnolle–Huber inequality** on finite probability spaces:
`(1 / 2) exp(-KL(P ‖ Q)) ≤ P(Aᶜ) + Q(A)` for every event `A`. -/
lemma bretagnolle_huber_le {α : Type*} [Fintype α] [DecidableEq α] {p q : α → ℝ}
    (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (hq : ∀ x, 0 < q x) (hq_sum : ∑ x, q x = 1) (A : Finset α) :
    (1 / 2 : ℝ) * Real.exp (-discreteKL p q) ≤ ∑ x ∈ Aᶜ, p x + ∑ x ∈ A, q x := by
  have hbc_pos : 0 < ∑ x, Real.sqrt (p x * q x) := by
    by_contra hle
    push Not at hle
    have hall : ∀ x, Real.sqrt (p x * q x) = 0 := fun x ↦
      le_antisymm
        (calc Real.sqrt (p x * q x) ≤ ∑ y, Real.sqrt (p y * q y) :=
              single_le_sum (f := fun y ↦ Real.sqrt (p y * q y))
                (fun _ _ ↦ Real.sqrt_nonneg _) (mem_univ x)
          _ ≤ 0 := hle)
        (Real.sqrt_nonneg _)
    have hp0 : ∀ x, p x = 0 := fun x ↦ by
      have h0 : p x * q x = 0 := by
        have := congrArg (· ^ 2) (hall x)
        rwa [Real.sq_sqrt (mul_nonneg (hp x) (hq x).le), zero_pow two_ne_zero] at this
      exact (mul_eq_zero.mp h0).resolve_right (hq x).ne'
    have : ∑ x, p x = 0 := by simp [hp0]
    linarith
  have hjensen : Real.exp (-discreteKL p q) ≤ (∑ x, Real.sqrt (p x * q x)) ^ 2 := by
    set S := ∑ x, Real.sqrt (p x * q x)
    have hlog_le : ∑ x, (if p x = 0 then 0 else p x * Real.log (Real.sqrt (q x / p x) / S)) ≤
        0 := by
      have hterm (x : α) :
          (if p x = 0 then 0 else p x * Real.log (Real.sqrt (q x / p x) / S)) ≤
            Real.sqrt (p x * q x) / S - p x := by
        by_cases hpx : p x = 0
        · rw [ite_eq_left hpx, hpx, zero_mul, Real.sqrt_zero, zero_div, sub_zero]
        · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
          rw [ite_eq_right hpx]
          have harg_pos : 0 < Real.sqrt (q x / p x) / S :=
            div_pos (Real.sqrt_pos.mpr (div_pos (hq x) hpos)) hbc_pos
          have hl := Real.log_le_sub_one_of_pos harg_pos
          have hm := mul_le_mul_of_nonneg_left hl hpos.le
          have hsqrt_eq : p x * Real.sqrt (q x / p x) = Real.sqrt (p x * q x) := by
            calc p x * Real.sqrt (q x / p x)
                = Real.sqrt (p x ^ 2) * Real.sqrt (q x / p x) := by
                  rw [Real.sqrt_sq hpos.le]
              _ = Real.sqrt (p x ^ 2 * (q x / p x)) :=
                  (Real.sqrt_mul (sq_nonneg _) _).symm
              _ = Real.sqrt (p x * q x) := by congr 1; field_simp [hpos.ne']
          have hr : p x * (Real.sqrt (q x / p x) / S - 1) =
              Real.sqrt (p x * q x) / S - p x := by
            rw [mul_sub, mul_one, ← mul_div_assoc, hsqrt_eq]
          linarith
      calc ∑ x, (if p x = 0 then 0 else p x * Real.log (Real.sqrt (q x / p x) / S))
          ≤ ∑ x, (Real.sqrt (p x * q x) / S - p x) := sum_le_sum fun x _ ↦ hterm x
        _ = (∑ x, Real.sqrt (p x * q x)) / S - ∑ x, p x := by
            rw [sum_sub_distrib, ← sum_div]
        _ = 0 := by rw [div_self hbc_pos.ne', hp_sum, sub_self]
    have hsum_eq :
        ∑ x, (if p x = 0 then 0 else p x * Real.log (Real.sqrt (q x / p x) / S)) =
          -(1 / 2) * discreteKL p q - Real.log S := by
      have hpt (x : α) :
          (if p x = 0 then 0 else p x * Real.log (Real.sqrt (q x / p x) / S)) =
            -(1 / 2) * (if p x = 0 then 0 else p x * Real.log (p x / q x)) -
              p x * Real.log S := by
        by_cases hpx : p x = 0
        · simp [hpx]
        · have hpos : 0 < p x := lt_of_le_of_ne (hp x) (Ne.symm hpx)
          rw [ite_eq_right hpx, ite_eq_right hpx,
            Real.log_div (Real.sqrt_pos.mpr (div_pos (hq x) hpos)).ne' hbc_pos.ne',
            Real.log_sqrt (div_nonneg (hq x).le hpos.le),
            show q x / p x = (p x / q x)⁻¹ by rw [inv_div], Real.log_inv]
          ring
      simp_rw [hpt, sum_sub_distrib, ← mul_sum, ← sum_mul, hp_sum, one_mul]
      rfl
    have hkey : -discreteKL p q ≤ 2 * Real.log S := by linarith
    have hexp := Real.exp_le_exp.mpr hkey
    rwa [show 2 * Real.log S = Real.log (S ^ 2) by rw [Real.log_pow]; ring,
      Real.exp_log (sq_pos_of_pos hbc_pos)] at hexp
  have hcs : (∑ x, Real.sqrt (p x * q x)) ^ 2 ≤
      (∑ x, min (p x) (q x)) * (∑ x, max (p x) (q x)) := by
    have hprod (x : α) : Real.sqrt (p x * q x) =
        Real.sqrt (min (p x) (q x)) * Real.sqrt (max (p x) (q x)) := by
      rw [← Real.sqrt_mul (le_min (hp x) (hq x).le), min_mul_max]
    simp_rw [hprod]
    calc (∑ x, Real.sqrt (min (p x) (q x)) * Real.sqrt (max (p x) (q x))) ^ 2
        ≤ (∑ x, Real.sqrt (min (p x) (q x)) ^ 2) *
            (∑ x, Real.sqrt (max (p x) (q x)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ x, min (p x) (q x)) * (∑ x, max (p x) (q x)) := by
          congr 1
          · exact sum_congr rfl fun x _ ↦ Real.sq_sqrt (le_min (hp x) (hq x).le)
          · exact sum_congr rfl fun x _ ↦ Real.sq_sqrt (le_max_of_le_left (hp x))
  have hmax_le : ∑ x, max (p x) (q x) ≤ 2 := by
    have hsum_mm (x : α) : min (p x) (q x) + max (p x) (q x) = p x + q x := min_add_max _ _
    have htot : ∑ x, min (p x) (q x) + ∑ x, max (p x) (q x) = 2 := by
      rw [← sum_add_distrib]
      simp_rw [hsum_mm]
      rw [sum_add_distrib, hp_sum, hq_sum]; norm_num
    have hmin_nn : 0 ≤ ∑ x, min (p x) (q x) :=
      sum_nonneg fun x _ ↦ le_min (hp x) (hq x).le
    linarith
  have hmin_le : ∑ x, min (p x) (q x) ≤ ∑ x ∈ Aᶜ, p x + ∑ x ∈ A, q x := by
    rw [← sum_add_sum_compl A (fun x ↦ min (p x) (q x)), add_comm]
    exact add_le_add (sum_le_sum fun x _ ↦ min_le_left _ _)
      (sum_le_sum fun x _ ↦ min_le_right _ _)
  have hmin_nn : 0 ≤ ∑ x, min (p x) (q x) := sum_nonneg fun x _ ↦ le_min (hp x) (hq x).le
  linarith [mul_le_mul_of_nonneg_left hmax_le hmin_nn]

/-- Exact KL divergence between two equal-variance real Gaussian laws:
`(klDiv (gaussianReal μ₁ v) (gaussianReal μ₂ v)).toReal = (μ₁ - μ₂)² / (2 v)` for `v > 0`. -/
lemma klDiv_gaussianReal_eq (μ₁ μ₂ : ℝ) {v : ℝ≥0} (hv : 0 < v) :
    klDiv (gaussianReal μ₁ v) (gaussianReal μ₂ v) =
      ENNReal.ofReal ((μ₁ - μ₂) ^ 2 / (2 * (v : ℝ))) := by
  have hv_ne : v ≠ 0 := hv.ne'
  have hv_pos : (0 : ℝ) < v := hv
  have h1 : gaussianReal μ₁ v = volume.withDensity (gaussianPDF μ₁ v) :=
    gaussianReal_of_var_ne_zero μ₁ hv_ne
  have h2 : gaussianReal μ₂ v = volume.withDensity (gaussianPDF μ₂ v) :=
    gaussianReal_of_var_ne_zero μ₂ hv_ne
  have hvol_ac2 : volume ≪ gaussianReal μ₂ v := by
    rw [h2]
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    rw [withDensity_apply _ hs, lintegral_eq_zero_iff (measurable_gaussianPDF μ₂ v)] at h0
    have hpos : ∀ x, gaussianPDF μ₂ v x ≠ 0 := fun x ↦ by
      rw [gaussianPDF]; exact (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos μ₂ v x hv_ne)).ne'
    have hmem : ∀ᵐ x ∂volume.restrict s, False := h0.mono fun x hx ↦ hpos x hx
    rw [ae_iff] at hmem
    simpa [Measure.restrict_apply_univ] using hmem
  have hac1 : gaussianReal μ₁ v ≪ volume := by
    rw [h1]; exact withDensity_absolutelyContinuous volume _
  have hac : gaussianReal μ₁ v ≪ gaussianReal μ₂ v := hac1.trans hvol_ac2
  have hrn : (gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) =ᵐ[volume]
      fun x ↦ ENNReal.ofReal (gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x) := by
    have h12 : (gaussianReal μ₁ v).rnDeriv volume =ᵐ[volume] gaussianPDF μ₁ v := by
      rw [h1]; exact Measure.rnDeriv_withDensity volume (measurable_gaussianPDF μ₁ v)
    have h22 : (gaussianReal μ₂ v).rnDeriv volume =ᵐ[volume] gaussianPDF μ₂ v := by
      rw [h2]; exact Measure.rnDeriv_withDensity volume (measurable_gaussianPDF μ₂ v)
    have hdiv : (gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) =ᵐ[volume]
        fun x ↦ (gaussianReal μ₁ v).rnDeriv volume x / (gaussianReal μ₂ v).rnDeriv volume x := by
      have hpos2 : ∀ᵐ x ∂volume, (gaussianReal μ₂ v).rnDeriv volume x ≠ 0 := by
        filter_upwards [h22] with x hx
        rw [hx, gaussianPDF]
        exact (ENNReal.ofReal_pos.mpr (gaussianPDFReal_pos μ₂ v x hv_ne)).ne'
      have htop2 : ∀ᵐ x ∂volume, (gaussianReal μ₂ v).rnDeriv volume x ≠ ⊤ := by
        filter_upwards [h22] with x hx
        rw [hx, gaussianPDF]; exact ENNReal.ofReal_ne_top
      have hmul : (gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) *
          (gaussianReal μ₂ v).rnDeriv volume =ᵐ[volume] (gaussianReal μ₁ v).rnDeriv volume :=
        Measure.rnDeriv_mul_rnDeriv hac
      filter_upwards [hmul, hpos2, htop2] with x hmx hp2 ht2
      have hmx' : (gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) x *
          (gaussianReal μ₂ v).rnDeriv volume x = (gaussianReal μ₁ v).rnDeriv volume x := hmx
      rw [← hmx', ENNReal.mul_div_cancel_right hp2 ht2]
    filter_upwards [hdiv, h12, h22] with x hdx h1x h2x
    rw [hdx, h1x, h2x, gaussianPDF, gaussianPDF,
      ← ENNReal.ofReal_div_of_pos (gaussianPDFReal_pos μ₂ v x hv_ne)]
  have hrn' : (gaussianReal μ₁ v).rnDeriv (gaussianReal μ₂ v) =ᵐ[gaussianReal μ₁ v]
      fun x ↦ ENNReal.ofReal (gaussianPDFReal μ₁ v x / gaussianPDFReal μ₂ v x) :=
    (by rw [h1]; exact withDensity_absolutelyContinuous volume _ :
      gaussianReal μ₁ v ≪ volume).ae_eq hrn
  have hllr_eq : llr (gaussianReal μ₁ v) (gaussianReal μ₂ v) =ᵐ[gaussianReal μ₁ v]
      fun x ↦ (μ₁ - μ₂) / (v : ℝ) * (x - μ₁) + (μ₁ - μ₂) ^ 2 / (2 * (v : ℝ)) := by
    filter_upwards [hrn'] with x hx
    unfold llr
    rw [hx, ENNReal.toReal_ofReal (div_nonneg (gaussianPDFReal_nonneg μ₁ v x)
      (gaussianPDFReal_nonneg μ₂ v x)), gaussianPDFReal_def, gaussianPDFReal_def]
    have hcoef_pos : 0 < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
    rw [mul_div_mul_left _ _ hcoef_pos.ne', ← Real.exp_sub, Real.log_exp]
    field_simp [hv_pos.ne']
    ring
  have hX_int : Integrable (fun x : ℝ ↦ x) (gaussianReal μ₁ v) :=
    (memLp_id_gaussianReal 1).integrable le_rfl
  have hsub_int : Integrable (fun x : ℝ ↦ (μ₁ - μ₂) / (v : ℝ) * (x - μ₁)) (gaussianReal μ₁ v) :=
    (hX_int.sub (integrable_const μ₁)).const_mul _
  have hllr_int : Integrable (llr (gaussianReal μ₁ v) (gaussianReal μ₂ v)) (gaussianReal μ₁ v) :=
    (hsub_int.add (integrable_const _)).congr hllr_eq.symm
  rw [klDiv_of_ac_of_integrable hac hllr_int]
  congr 1
  rw [integral_congr_ae hllr_eq, integral_add hsub_int (integrable_const _),
    integral_const_mul, integral_sub hX_int (integrable_const μ₁),
    integral_id_gaussianReal, integral_const, integral_const]
  simp [measureReal_def]


end OptimizationDynamics.BanditLowerBound
