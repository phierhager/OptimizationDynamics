/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Entropy
public import Mathlib.Analysis.SpecialFunctions.Sigmoid

/-!
# Finite rational quantization of Bernoulli probabilities

The classical KL-to-chi-square inequality combines with a square-root-odds
grid. The grid outputs exact rational probabilities, including endpoints.
The resulting conservative error constant does not require a probability
margin or a bounded logit. This is a local derivation; priority is unaudited.
-/

@[expose] public section

open scoped BigOperators

namespace OptimizationDynamics

/-- Classical chi-square upper bound for relative entropy with equal masses. -/
theorem relativeEntropy_le_sum_chisq {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 < q i)
    (hmass : ∑ i, p i = ∑ i, q i) :
    relativeEntropy p q ≤ ∑ i, (p i - q i) ^ 2 / q i := by
  have hterm (i : ι) :
      p i * (Real.log (p i) - Real.log (q i)) ≤
        (p i - q i) ^ 2 / q i + p i - q i := by
    by_cases hz : p i = 0
    · simp [hz, pow_two, (hq i).ne']
    · have hpos : 0 < p i := lt_of_le_of_ne (hp i) (Ne.symm hz)
      have h := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos hpos (hq i))) (hp i)
      rw [Real.log_div hz (hq i).ne'] at h
      convert h using 1
      field_simp [(hq i).ne']
      ring
  have h := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hmass,
    add_sub_cancel_right, relativeEntropy] using h

namespace BernoulliQuantization

/-- Bernoulli specialization of the library's existing relative entropy. -/
noncomputable def divergence (u v : ℝ) : ℝ :=
  relativeEntropy (fun b : Bool ↦ if b then u else 1 - u)
    (fun b : Bool ↦ if b then v else 1 - v)

/-- Squaring odds makes the finite probability grid rational. -/
noncomputable def squareOdds (u : ℝ) : ℝ := u ^ 2 / (u ^ 2 + (1 - u) ^ 2)

/-- The square-odds denominator is uniformly bounded away from zero. -/
theorem denominator_ge (u : ℝ) : 1 / 2 ≤ u ^ 2 + (1 - u) ^ 2 := by
  nlinarith [sq_nonneg (u - 1 / 2)]

/-- The grid always gives a valid probability. -/
theorem squareOdds_mem (u : ℝ) : squareOdds u ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 < u ^ 2 + (1 - u) ^ 2 := lt_of_lt_of_le (by norm_num) (denominator_ge u)
  constructor
  · exact div_nonneg (sq_nonneg _) hd.le
  · exact (div_le_one hd).mpr (by nlinarith [sq_nonneg (1 - u)])

/-- Strictly interior parameters give strictly interior probabilities. -/
theorem squareOdds_interior {w : ℝ} (hw : 0 < w) (hw1 : w < 1) :
    0 < squareOdds w ∧ squareOdds w < 1 := by
  have hd : 0 < w ^ 2 + (1 - w) ^ 2 := lt_of_lt_of_le (by norm_num) (denominator_ge w)
  constructor
  · exact div_pos (sq_pos_of_pos hw) hd
  · exact (div_lt_one hd).mpr (by nlinarith [sq_pos_of_pos (sub_pos.mpr hw1)])

/-- The coding coordinate for a Bernoulli logit is its half-logit sigmoid. -/
theorem squareOdds_sigmoid_half (r : ℝ) :
    squareOdds (Real.sigmoid (r / 2)) = Real.sigmoid r := by
  have he : Real.exp (-r) = Real.exp (-(r / 2)) * Real.exp (-(r / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [squareOdds, Real.sigmoid]
  rw [he]
  field_simp
  ring

/-- Classical chi-square upper bound, valid also at selected endpoints. -/
theorem divergence_le_chisq {u v : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hv : 0 < v) (hv1 : v < 1) :
    divergence u v ≤ (u - v) ^ 2 / (v * (1 - v)) := by
  have h := relativeEntropy_le_sum_chisq
    (p := fun b : Bool ↦ if b then u else 1 - u)
    (q := fun b : Bool ↦ if b then v else 1 - v)
    (by intro b; cases b <;> simp <;> linarith)
    (by intro b; cases b <;> simp <;> linarith)
    (by simp)
  unfold divergence
  convert h using 1
  simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
  field_simp [hv.ne', (sub_pos.mpr hv1).ne']
  ring

/-- An algebraic form of the chi-square loss on the rational grid. -/
theorem chisq_squareOdds {u w : ℝ} (hw : 0 < w) (hw1 : w < 1) :
    (squareOdds u - squareOdds w) ^ 2 / (squareOdds w * (1 - squareOdds w)) =
      (u - w) ^ 2 * (u + w - 2 * u * w) ^ 2 /
        ((u ^ 2 + (1 - u) ^ 2) ^ 2 * (w * (1 - w)) ^ 2) := by
  have huD : u ^ 2 + (1 - u) ^ 2 ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (denominator_ge u))
  have hwD : w ^ 2 + (1 - w) ^ 2 ≠ 0 := ne_of_gt
    (lt_of_lt_of_le (by norm_num) (denominator_ge w))
  unfold squareOdds
  field_simp [huD, hwD, hw.ne', (sub_pos.mpr hw1).ne']
  ring

/-- A finite-grid rounding radius controls the odds factor, including endpoints.
The middle branch states that an interior grid index is at least one grid
step from each endpoint. The radius has slack to avoid exact-tie decisions. -/
theorem odds_factor_le {u w h : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 < w) (hw1 : w < 1) (_hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hr : |u - w| ≤ 9 / 16 * h)
    (hgrid : u = 0 ∨ u = 1 ∨ (h ≤ u ∧ u ≤ 1 - h)) :
    u + w - 2 * u * w ≤ 23 / 7 * (w * (1 - w)) := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp hr
  rcases hgrid with rfl | rfl | ⟨hleft, hright⟩
  · have hb : w ≤ 9 / 16 := by linarith
    nlinarith [mul_nonneg hw.le (sub_nonneg.mpr hb)]
  · have hb : 7 / 16 ≤ w := by linarith
    nlinarith [mul_nonneg (by linarith : 0 ≤ 1 - w) (sub_nonneg.mpr hb)]
  · have hl : u - w ≤ 9 / 7 * w := by linarith
    have hr : w - u ≤ 9 / 7 * (1 - w) := by linarith
    by_cases hw2 : w ≤ 1 / 2
    · have hp := mul_nonneg (sub_nonneg.mpr hl) (by linarith : 0 ≤ 1 - 2 * w)
      nlinarith [sq_nonneg w]
    · have hp := mul_nonneg (sub_nonneg.mpr hr) (by linarith : 0 ≤ 2 * w - 1)
      nlinarith [sq_nonneg (1 - w)]

/-- Conservative, margin-free finite-output bound for square-root-odds coding.
For `h=2^-b` and a grid index `u=j*h`, all premises can be checked with rational
sigmoid enclosures. The selected probability `squareOdds u` is rational. -/
theorem divergence_squareOdds_le {u w h : ℝ} (hu : 0 ≤ u) (hu1 : u ≤ 1)
    (hw : 0 < w) (hw1 : w < 1) (hh : 0 ≤ h) (hh1 : h ≤ 1)
    (hr : |u - w| ≤ 9 / 16 * h)
    (hgrid : u = 0 ∨ u = 1 ∨ (h ≤ u ∧ u ≤ 1 - h)) :
    divergence (squareOdds u) (squareOdds w) ≤ 16 * h ^ 2 := by
  have hprob := squareOdds_mem u
  have hwprob := squareOdds_interior hw hw1
  apply (divergence_le_chisq hprob.1 hprob.2 hwprob.1 hwprob.2).trans
  rw [chisq_squareOdds hw hw1]
  let D := u ^ 2 + (1 - u) ^ 2
  let T := w * (1 - w)
  let N := u + w - 2 * u * w
  have hD : 1 / 2 ≤ D := denominator_ge u
  have hT : 0 < T := mul_pos hw (sub_pos.mpr hw1)
  have hN : 0 ≤ N := by
    have := add_nonneg (mul_nonneg hu (sub_nonneg.mpr hw1.le))
      (mul_nonneg hw.le (sub_nonneg.mpr hu1))
    dsimp [N]
    nlinarith
  have hNb : N ≤ 23 / 7 * T := odds_factor_le hu hu1 hw hw1 hh hh1 hr hgrid
  obtain ⟨hlo, hhi⟩ := abs_le.mp hr
  have hδ : (u - w) ^ 2 ≤ 81 / 256 * h ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hhi) (by linarith : 0 ≤ 9 / 16 * h + (u - w))
    nlinarith
  have hNsq : N ^ 2 ≤ 529 / 49 * T ^ 2 := by
    have hp := mul_nonneg (sub_nonneg.mpr hNb) (by positivity : 0 ≤ 23 / 7 * T + N)
    nlinarith
  have hprod := mul_le_mul hδ hNsq (sq_nonneg N) (by positivity : 0 ≤ 81 / 256 * h ^ 2)
  have hDsq : 1 / 4 ≤ D ^ 2 := by nlinarith
  have hden := mul_le_mul_of_nonneg_right hDsq
    (mul_nonneg (sq_nonneg h) (sq_nonneg T))
  change (u - w) ^ 2 * N ^ 2 / (D ^ 2 * T ^ 2) ≤ 16 * h ^ 2
  apply (div_le_iff₀ (mul_pos (sq_pos_of_pos (by linarith : 0 < D)) (sq_pos_of_pos hT))).mpr
  nlinarith [mul_nonneg (sq_nonneg h) (sq_nonneg T)]

end BernoulliQuantization
end OptimizationDynamics
