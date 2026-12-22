/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.LpMetric
public import OptimizationDynamics.Foundations.Probability.Kernel.RandomMap
public import OptimizationDynamics.Dynamics.Langevin
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Foundations.Probability.Kernel.Coupling

/-!
# General Separable-Hilbert `W₂` Contractive Sampling and Convex Smooth Potentials (`23.20`)

This module establishes the infinite-dimensional Hilbert-space backbone for nonasymptotic
Wasserstein-2 sampling guarantees:

1. **Baillon–Haddad cocoercivity and Euler contraction** (`IsStronglyConvexSmooth`) on arbitrary
   real inner-product spaces `H`: for every `C¹` `m`-strongly convex, `L`-smooth potential
   `U : H → ℝ` (`0 < m ≤ L`), the gradient `∇U` is `(m, L)`-cocoercive, and `gradientStep h ∇U`
   is `(1 - m h)`-Lipschitz for `0 ≤ h ≤ 1 / L` (and `max |1 - m h| |1 - L h|`-Lipschitz for
   `0 ≤ h ≤ 2 / (m + L)`).
2. **`W₂` pushforward and Banach fixed-point convergence** on arbitrary separable real Hilbert
   spaces `H`: every `L²`-contractive coupled Markov kernel `K : Kernel H H` acts as an
   `r`-contraction on `CompleteSpace (WassersteinPProbability 2 0)`, admits a unique invariant
   measure `π_* ∈ P₂(H)`, and satisfies `W₂(K^n μ₀, π_*) ≤ r^n W₂(μ₀, π_*)`.
3. **Hilbert-space ULA specialization** (`hilbert_ula_contractive_convergence`): applies directly
   to `Kernel.randomMap` of `langevinStep h ∇U` with any square-integrable Hilbert-valued noise
   distribution `ν_ξ` (covering trace-class `Q`-Gaussian innovations on infinite-dimensional
   Hilbert spaces).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Filter Function Set intervalIntegral
open scoped ENNReal NNReal Topology Interval

namespace OptimizationDynamics.Transport

section StronglyConvexSmooth

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A `C¹` `m`-strongly convex, `L`-smooth potential `U : H → ℝ` with gradient `gradU : H → H`
on an arbitrary real inner-product space `H`. -/
structure IsStronglyConvexSmooth (U : H → ℝ) (gradU : H → H) (m L : ℝ) : Prop where
  /-- Strong convexity parameter is strictly positive. -/
  hm_pos : 0 < m
  /-- Strong convexity parameter does not exceed smoothness parameter. -/
  hm_le_L : m ≤ L
  /-- `gradU x` represents the Fréchet gradient of `U` at every `x`. -/
  hasFDeriv : ∀ x : H, HasFDerivAt U (innerSL ℝ (gradU x)) x
  /-- `gradU` is `m`-strongly monotone. -/
  strong_mono : ∀ x y : H, m * ‖x - y‖ ^ 2 ≤ inner ℝ (gradU x - gradU y) (x - y)
  /-- `gradU` is `L`-Lipschitz continuous. -/
  lip : ∀ x y : H, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖

lemma IsStronglyConvexSmooth.hL_pos {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) : 0 < L :=
  hU.hm_pos.trans_le hU.hm_le_L

private lemma line_inner_continuous {gradU : H → H} {L : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradU x - gradU y‖ ≤ L * ‖x - y‖) (x y : H) :
    Continuous (fun t : ℝ ↦ inner ℝ (gradU (x + t • (y - x))) (y - x)) := by
  refine Continuous.inner ?_ continuous_const
  refine Metric.continuous_iff.mpr fun t ε hε ↦ ?_
  refine ⟨ε / (L * ‖y - x‖ + 1), by positivity, fun a hab ↦ ?_⟩
  have h1 : ‖gradU (x + a • (y - x)) - gradU (x + t • (y - x))‖ ≤
      (L * ‖y - x‖) * dist a t := by
    calc ‖gradU (x + a • (y - x)) - gradU (x + t • (y - x))‖
        ≤ L * ‖(x + a • (y - x)) - (x + t • (y - x))‖ := hlip _ _
      _ = L * ‖(a - t) • (y - x)‖ := by
          congr 1; rw [show (x + a • (y - x)) - (x + t • (y - x)) = (a - t) • (y - x) by module]
      _ = (L * ‖y - x‖) * dist a t := by
          rw [norm_smul, Real.norm_eq_abs, ← Real.dist_eq]; ring
  rw [dist_eq_norm]
  have hmul : (L * ‖y - x‖ + 1) * dist a t < (L * ‖y - x‖ + 1) * (ε / (L * ‖y - x‖ + 1)) :=
    mul_lt_mul_of_pos_left hab (by positivity)
  have hcanc : (L * ‖y - x‖ + 1) * (ε / (L * ‖y - x‖ + 1)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  have hnonneg : L * ‖y - x‖ * dist a t ≤ (L * ‖y - x‖ + 1) * dist a t := by
    nlinarith [dist_nonneg (x := a) (y := t)]
  exact h1.trans_lt (hnonneg.trans_lt (hmul.trans_eq hcanc))

/-- Line-integral identity `U y - U x = ∫₀¹ ⟨gradU(x + t (y - x)), y - x⟩ dt`. -/
lemma IsStronglyConvexSmooth.sub_eq_integral {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (x y : H) :
    U y - U x = ∫ t in (0 : ℝ)..1, inner ℝ (gradU (x + t • (y - x))) (y - x) := by
  let γ : ℝ → H := fun t ↦ x + t • (y - x)
  have hγ (t : ℝ) : HasDerivAt γ (y - x) t := by
    simpa [γ] using (hasDerivAt_id t).smul_const (y - x) |>.const_add x
  have hderiv (t : ℝ) (_ : t ∈ uIcc (0 : ℝ) 1) :
      HasDerivAt (U ∘ γ) (inner ℝ (gradU (γ t)) (y - x)) t := by
    have hcomp := (hU.hasFDeriv (γ t)).comp_hasDerivAt t (hγ t)
    simpa using hcomp
  have hcont := line_inner_continuous hU.hL_pos hU.lip x y
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 1)
  simpa [γ] using hint.symm

/-- Quadratic strong-convexity lower bound `U y ≥ U x + ⟨gradU x, y - x⟩ + (m / 2) ‖y - x‖²`. -/
lemma IsStronglyConvexSmooth.quad_lower {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (x y : H) :
    U x + inner ℝ (gradU x) (y - x) + (m / 2) * ‖y - x‖ ^ 2 ≤ U y := by
  have heq := hU.sub_eq_integral x y
  have hcont := line_inner_continuous hU.hL_pos hU.lip x y
  have hlo : ∫ t in (0 : ℝ)..1, (inner ℝ (gradU x) (y - x) + t * (m * ‖y - x‖ ^ 2)) ≤
      ∫ t in (0 : ℝ)..1, inner ℝ (gradU (x + t • (y - x))) (y - x) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
      (hcont.intervalIntegrable 0 1) fun t ht ↦ ?_
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp
    · have hs := hU.strong_mono (x + t • (y - x)) x
      rw [show (x + t • (y - x)) - x = t • (y - x) by module, inner_smul_right,
        norm_smul, Real.norm_of_nonneg ht.1] at hs
      have hdiv : m * (t * ‖y - x‖ ^ 2) ≤
          inner ℝ (gradU (x + t • (y - x)) - gradU x) (y - x) :=
        le_of_mul_le_mul_left (by
          calc t * (m * (t * ‖y - x‖ ^ 2)) = m * (t * ‖y - x‖) ^ 2 := by ring
            _ ≤ t * inner ℝ (gradU (x + t • (y - x)) - gradU x) (y - x) := hs) ht0
      rw [inner_sub_left] at hdiv
      linarith
  have hval : ∫ t in (0 : ℝ)..1, (inner ℝ (gradU x) (y - x) + t * (m * ‖y - x‖ ^ 2)) =
      inner ℝ (gradU x) (y - x) + (m / 2) * ‖y - x‖ ^ 2 := by
    have hadd : ∫ t in (0 : ℝ)..1, (inner ℝ (gradU x) (y - x) + t * (m * ‖y - x‖ ^ 2)) =
        (∫ _ in (0 : ℝ)..1, inner ℝ (gradU x) (y - x)) +
          ∫ t in (0 : ℝ)..1, t * (m * ‖y - x‖ ^ 2) :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ by
          simpa [mul_two, ← two_mul] using ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      exact h
    rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_mul_const, hid]
    norm_num
    ring
  linarith

/-- Quadratic smoothness upper bound `U y ≤ U x + ⟨gradU x, y - x⟩ + (L / 2) ‖y - x‖²`. -/
lemma IsStronglyConvexSmooth.quad_upper {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (x y : H) :
    U y ≤ U x + inner ℝ (gradU x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
  have heq := hU.sub_eq_integral x y
  have hcont := line_inner_continuous hU.hL_pos hU.lip x y
  have hhi : ∫ t in (0 : ℝ)..1, inner ℝ (gradU (x + t • (y - x))) (y - x) ≤
      ∫ t in (0 : ℝ)..1, (inner ℝ (gradU x) (y - x) + t * (L * ‖y - x‖ ^ 2)) := by
    refine intervalIntegral.integral_mono_on zero_le_one (hcont.intervalIntegrable 0 1)
      ((continuous_const.add (continuous_id.mul continuous_const)).intervalIntegrable 0 1)
      fun t ht ↦ ?_
    have hcs : inner ℝ (gradU (x + t • (y - x)) - gradU x) (y - x) ≤
        ‖gradU (x + t • (y - x)) - gradU x‖ * ‖y - x‖ := real_inner_le_norm _ _
    have hlip := hU.lip (x + t • (y - x)) x
    rw [show (x + t • (y - x)) - x = t • (y - x) by module, norm_smul,
      Real.norm_of_nonneg ht.1] at hlip
    have hmul : ‖gradU (x + t • (y - x)) - gradU x‖ * ‖y - x‖ ≤ t * (L * ‖y - x‖ ^ 2) := by
      calc ‖gradU (x + t • (y - x)) - gradU x‖ * ‖y - x‖
          ≤ (L * (t * ‖y - x‖)) * ‖y - x‖ := mul_le_mul_of_nonneg_right hlip (norm_nonneg _)
        _ = t * (L * ‖y - x‖ ^ 2) := by ring
    rw [inner_sub_left] at hcs
    linarith
  have hval : ∫ t in (0 : ℝ)..1, (inner ℝ (gradU x) (y - x) + t * (L * ‖y - x‖ ^ 2)) =
      inner ℝ (gradU x) (y - x) + (L / 2) * ‖y - x‖ ^ 2 := by
    have hadd : ∫ t in (0 : ℝ)..1, (inner ℝ (gradU x) (y - x) + t * (L * ‖y - x‖ ^ 2)) =
        (∫ _ in (0 : ℝ)..1, inner ℝ (gradU x) (y - x)) +
          ∫ t in (0 : ℝ)..1, t * (L * ‖y - x‖ ^ 2) :=
      intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 1)
        ((continuous_id.mul continuous_const).intervalIntegrable 0 1)
    have hid : ∫ t in (0 : ℝ)..1, t = (1 : ℝ) / 2 := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ by
          simpa [mul_two, ← two_mul] using ((hasDerivAt_id t).mul (hasDerivAt_id t)).div_const 2)
        (continuous_id.intervalIntegrable 0 1)
      norm_num at h
      exact h
    rw [hadd, intervalIntegral.integral_const, intervalIntegral.integral_mul_const, hid]
    norm_num
    ring
  linarith

/-- **Baillon–Haddad `(m, L)`-cocoercivity** on arbitrary real inner-product spaces:
`(m L / (m + L)) ‖x - y‖² + (1 / (m + L)) ‖gradU x - gradU y‖² ≤ ⟨gradU x - gradU y, x - y⟩`. -/
theorem IsStronglyConvexSmooth.cocoercive {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (x y : H) :
    (m * L / (m + L)) * ‖x - y‖ ^ 2 + (1 / (m + L)) * ‖gradU x - gradU y‖ ^ 2 ≤
      inner ℝ (gradU x - gradU y) (x - y) := by
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  have hmLp : 0 < m + L := by linarith
  rcases eq_or_lt_of_le hU.hm_le_L with rfl | hm_lt_L
  · have h1 := hU.strong_mono x y
    have h2 : ‖gradU x - gradU y‖ ^ 2 ≤ (m * ‖x - y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hU.lip x y) 2
    have h3 : (1 / (m + m)) * ‖gradU x - gradU y‖ ^ 2 ≤ (1 / (m + m)) * (m * ‖x - y‖) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    have hsum : (m * m / (m + m)) * ‖x - y‖ ^ 2 + (1 / (m + m)) * ‖gradU x - gradU y‖ ^ 2 ≤
        m * ‖x - y‖ ^ 2 := by
      calc (m * m / (m + m)) * ‖x - y‖ ^ 2 + (1 / (m + m)) * ‖gradU x - gradU y‖ ^ 2
          ≤ (m * m / (m + m)) * ‖x - y‖ ^ 2 + (1 / (m + m)) * (m * ‖x - y‖) ^ 2 := by linarith
        _ = m * ‖x - y‖ ^ 2 := by field_simp [hm0.ne']
    exact hsum.trans h1
  · have hLm_pos : 0 < L - m := sub_pos.mpr hm_lt_L
    let φ : H → ℝ := fun z ↦ U z - (m / 2) * ‖z‖ ^ 2
    let gφ : H → H := fun z ↦ gradU z - m • z
    have hnorm_id (a b : H) : ‖b‖ ^ 2 - ‖a‖ ^ 2 - 2 * inner ℝ a (b - a) = ‖b - a‖ ^ 2 := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real, real_inner_comm b a]
      ring
    have hφ_conv (a b : H) : φ a + inner ℝ (gφ a) (b - a) ≤ φ b := by
      have hlo := hU.quad_lower a b
      have hi : (m / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2 - 2 * inner ℝ a (b - a)) = (m / 2) * ‖b - a‖ ^ 2 := by
        rw [hnorm_id a b]
      dsimp [φ, gφ]
      rw [inner_sub_left, real_inner_smul_left]
      linarith
    have hφ_upper (a b : H) : φ b ≤ φ a + inner ℝ (gφ a) (b - a) + ((L - m) / 2) * ‖b - a‖ ^ 2 := by
      have hhi := hU.quad_upper a b
      have hi : (m / 2) * (‖b‖ ^ 2 - ‖a‖ ^ 2 - 2 * inner ℝ a (b - a)) = (m / 2) * ‖b - a‖ ^ 2 := by
        rw [hnorm_id a b]
      dsimp [φ, gφ]
      rw [inner_sub_left, real_inner_smul_left]
      linarith
    have hφ_grad_ineq (a b : H) :
        (1 / (2 * (L - m))) * ‖gφ b - gφ a‖ ^ 2 ≤ φ b - φ a - inner ℝ (gφ a) (b - a) := by
      let w : H := b - (1 / (L - m)) • (gφ b - gφ a)
      have hw1 : φ a + inner ℝ (gφ a) (w - a) ≤ φ w := hφ_conv a w
      have hw2 : φ w ≤ φ b + inner ℝ (gφ b) (w - b) + ((L - m) / 2) * ‖w - b‖ ^ 2 :=
        hφ_upper b w
      have hwb : w - b = -(1 / (L - m)) • (gφ b - gφ a) := by
        dsimp [w]; module
      have hwa : w - a = (b - a) + (w - b) := by module
      have h_in1 : inner ℝ (gφ a) (w - a) = inner ℝ (gφ a) (b - a) -
          (1 / (L - m)) * inner ℝ (gφ a) (gφ b - gφ a) := by
        rw [hwa, inner_add_right, hwb, neg_smul, inner_neg_right, inner_smul_right]
        ring
      have h_in2 : inner ℝ (gφ b) (w - b) =
          -(1 / (L - m)) * inner ℝ (gφ b) (gφ b - gφ a) := by
        rw [hwb, neg_smul, inner_neg_right, inner_smul_right]
        ring
      have h_nrm : ‖w - b‖ ^ 2 = (1 / (L - m)) ^ 2 * ‖gφ b - gφ a‖ ^ 2 := by
        rw [hwb, neg_smul, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity)]
        ring
      have h_diff : inner ℝ (gφ b) (gφ b - gφ a) - inner ℝ (gφ a) (gφ b - gφ a) =
          ‖gφ b - gφ a‖ ^ 2 := by
        rw [← inner_sub_left, real_inner_self_eq_norm_sq]
      rw [h_in1] at hw1
      rw [h_in2, h_nrm] at hw2
      have h_diff' : (1 / (L - m)) * inner ℝ (gφ b) (gφ b - gφ a) -
          (1 / (L - m)) * inner ℝ (gφ a) (gφ b - gφ a) =
          (1 / (L - m)) * ‖gφ b - gφ a‖ ^ 2 := by
        linear_combination (1 / (L - m)) * h_diff
      have hcalc : (1 / (L - m)) * ‖gφ b - gφ a‖ ^ 2 -
          ((L - m) / 2) * ((1 / (L - m)) ^ 2 * ‖gφ b - gφ a‖ ^ 2) =
          (1 / (2 * (L - m))) * ‖gφ b - gφ a‖ ^ 2 := by
        field_simp [hLm_pos.ne']; ring
      linarith
    have h1 := hφ_grad_ineq x y
    have h2 := hφ_grad_ineq y x
    have hsym_n : ‖gφ x - gφ y‖ ^ 2 = ‖gφ y - gφ x‖ ^ 2 := by rw [norm_sub_rev]
    rw [← hsym_n] at h1
    have hmono_φ : (1 / (L - m)) * ‖gφ x - gφ y‖ ^ 2 ≤ inner ℝ (gφ x - gφ y) (x - y) := by
      have h_add : inner ℝ (gφ x) (y - x) + inner ℝ (gφ y) (x - y) =
          -inner ℝ (gφ x - gφ y) (x - y) := by
        calc inner ℝ (gφ x) (y - x) + inner ℝ (gφ y) (x - y)
            = inner ℝ (gφ y) (x - y) - inner ℝ (gφ x) (x - y) := by
              rw [← neg_sub x y, inner_neg_right]; ring
          _ = inner ℝ (gφ y - gφ x) (x - y) := (inner_sub_left _ _ _).symm
          _ = -inner ℝ (gφ x - gφ y) (x - y) := by
              rw [← neg_sub (gφ x) (gφ y), inner_neg_left]
      have hhalf : (1 / (2 * (L - m))) * ‖gφ x - gφ y‖ ^ 2 +
          (1 / (2 * (L - m))) * ‖gφ x - gφ y‖ ^ 2 = (1 / (L - m)) * ‖gφ x - gφ y‖ ^ 2 := by
        field_simp [hLm_pos.ne']
        ring
      linarith [h1, h2, h_add, hhalf]
    have hm_mul := mul_le_mul_of_nonneg_left hmono_φ hLm_pos.le
    rw [← mul_assoc, mul_one_div_cancel hLm_pos.ne', one_mul] at hm_mul
    have hgφ_eq : gφ x - gφ y = (gradU x - gradU y) - m • (x - y) := by
      dsimp [gφ]; module
    have hnorm_exp : ‖gφ x - gφ y‖ ^ 2 = ‖gradU x - gradU y‖ ^ 2 -
        2 * m * inner ℝ (gradU x - gradU y) (x - y) + m ^ 2 * ‖x - y‖ ^ 2 := by
      rw [hgφ_eq, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hm0.le]
      ring
    have hin_exp : inner ℝ (gφ x - gφ y) (x - y) =
        inner ℝ (gradU x - gradU y) (x - y) - m * ‖x - y‖ ^ 2 := by
      rw [hgφ_eq, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hnorm_exp, hin_exp] at hm_mul
    have hcle : m * L * ‖x - y‖ ^ 2 + ‖gradU x - gradU y‖ ^ 2 ≤
        (m + L) * inner ℝ (gradU x - gradU y) (x - y) := by
      linarith
    have hdiv : (m * L / (m + L)) * ‖x - y‖ ^ 2 + (1 / (m + L)) * ‖gradU x - gradU y‖ ^ 2 =
        (m * L * ‖x - y‖ ^ 2 + ‖gradU x - gradU y‖ ^ 2) / (m + L) := by
      ring
    rw [hdiv, div_le_iff₀ hmLp]
    linarith

/-- Exact Euler contraction of `gradientStep h gradU` for `0 ≤ h ≤ 1 / L` on arbitrary real
inner-product spaces:
`‖gradientStep h gradU x - gradientStep h gradU y‖ ≤ (1 - m h) ‖x - y‖`. -/
theorem IsStronglyConvexSmooth.gradientStep_lipschitz {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) {h : ℝ} (hh0 : 0 ≤ h) (hhL : h ≤ 1 / L)
    (x y : H) :
    ‖gradientStep h gradU x - gradientStep h gradU y‖ ≤ (1 - m * h) * ‖x - y‖ := by
  have hm0 := hU.hm_pos
  have hL0 := hU.hL_pos
  have hmLp : 0 < m + L := by linarith
  have h2mL : h ≤ 2 / (m + L) := hhL.trans (by
    rw [one_div, le_div_iff₀ hmLp, inv_mul_eq_div, div_le_iff₀ hL0]
    linarith [hU.hm_le_L])
  have hco := hU.cocoercive x y
  have h_g_lb : m * ‖x - y‖ ≤ ‖gradU x - gradU y‖ := by
    by_cases hxy : ‖x - y‖ = 0
    · simp [hxy]
    · have hpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hxy)
      have h1 := (hU.strong_mono x y).trans (real_inner_le_norm _ _)
      have h2 : m * ‖x - y‖ * ‖x - y‖ ≤ ‖gradU x - gradU y‖ * ‖x - y‖ := by linarith [sq (‖x - y‖)]
      exact le_of_mul_le_mul_right h2 hpos
  have h_gsq_lb : m ^ 2 * ‖x - y‖ ^ 2 ≤ ‖gradU x - gradU y‖ ^ 2 := by
    calc m ^ 2 * ‖x - y‖ ^ 2 = (m * ‖x - y‖) ^ 2 := by ring
      _ ≤ ‖gradU x - gradU y‖ ^ 2 := pow_le_pow_left₀ (by positivity) h_g_lb 2
  have hneg : h * (h - 2 / (m + L)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hh0 (sub_nonpos.mpr h2mL)
  have hstep_sq : ‖gradientStep h gradU x - gradientStep h gradU y‖ ^ 2 ≤
      ((1 - m * h) * ‖x - y‖) ^ 2 := by
    have hsub : gradientStep h gradU x - gradientStep h gradU y =
        (x - y) - h • (gradU x - gradU y) := by
      simp [gradientStep]; module
    rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg hh0]
    have hinner_sub : 2 * (h * inner ℝ (x - y) (gradU x - gradU y)) =
        2 * h * inner ℝ (gradU x - gradU y) (x - y) := by
      rw [real_inner_comm]; ring
    have hmul_co := mul_le_mul_of_nonneg_left hco (show 0 ≤ 2 * h by linarith)
    have hmul_g := mul_le_mul_of_nonpos_left h_gsq_lb hneg
    calc ‖x - y‖ ^ 2 - 2 * (h * inner ℝ (x - y) (gradU x - gradU y)) +
          (h * ‖gradU x - gradU y‖) ^ 2
        ≤ ‖x - y‖ ^ 2 - 2 * h * ((m * L / (m + L)) * ‖x - y‖ ^ 2 +
            (1 / (m + L)) * ‖gradU x - gradU y‖ ^ 2) + h ^ 2 * ‖gradU x - gradU y‖ ^ 2 := by
          linarith
      _ = (1 - 2 * h * m * L / (m + L)) * ‖x - y‖ ^ 2 +
            (h * (h - 2 / (m + L))) * ‖gradU x - gradU y‖ ^ 2 := by
          field_simp [hmLp.ne']; ring
      _ ≤ (1 - 2 * h * m * L / (m + L)) * ‖x - y‖ ^ 2 +
            (h * (h - 2 / (m + L))) * (m ^ 2 * ‖x - y‖ ^ 2) := by linarith
      _ = ((1 - m * h) * ‖x - y‖) ^ 2 := by
          field_simp [hmLp.ne']; ring
  have h1mh : 0 ≤ 1 - m * h := by
    have hmh : m * h ≤ 1 := by
      calc m * h ≤ L * (1 / L) := mul_le_mul hU.hm_le_L hhL hh0 hL0.le
        _ = 1 := mul_one_div_cancel hL0.ne'
    linarith
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg h1mh (norm_nonneg _))).mp hstep_sq

end StronglyConvexSmooth

section HilbertW2Contraction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
private lemma measurable_dist_sq_zero :
    Measurable (fun x : H ↦ edist x (0 : H) ^ (2 : ℝ)) := by
  fun_prop

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
/-- If `K : Kernel H H` admits a coupled Markov kernel `C` contracting squared distance by `r²`
and sends `δ₀` into `P₂(H)`, then `kernelPushW2` maps `WassersteinPProbability 2 0` into itself
with `W₂` Lipschitz constant `r`. -/
def kernelPushW2 (K : Kernel H H) [IsMarkovKernel K]
    (hK_grow : ∃ C₀ C₁ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧
      ∀ x : H, ∫⁻ y, edist y (0 : H) ^ (2 : ℝ) ∂(K x) ≤ C₀ * edist x (0 : H) ^ (2 : ℝ) + C₁)
    (μ : WassersteinPProbability 2 (0 : H)) : WassersteinPProbability 2 (0 : H) :=
  ⟨Kernel.probabilityPush K μ.toProbabilityMeasure, by
    rcases hK_grow with ⟨C₀, C₁, hC₀, hC₁, hgrow⟩
    have hmeas : Measurable (fun y : H ↦ edist y (0 : H) ^ (2 : ℝ)) := measurable_dist_sq_zero
    change (∫⁻ y, edist y (0 : H) ^ (2 : ℝ) ∂(K ∘ₘ (μ.toProbabilityMeasure : Measure H))) < ∞
    rw [Measure.lintegral_bind K.aemeasurable hmeas.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, edist y (0 : H) ^ (2 : ℝ) ∂(K x) ∂(μ.toProbabilityMeasure : Measure H)
        ≤ ∫⁻ x, (C₀ * edist x (0 : H) ^ (2 : ℝ) + C₁)
            ∂(μ.toProbabilityMeasure : Measure H) := lintegral_mono hgrow
      _ = C₀ * (∫⁻ x, edist x (0 : H) ^ (2 : ℝ) ∂(μ.toProbabilityMeasure : Measure H)) + C₁ := by
          rw [lintegral_add_right _ (by fun_prop), lintegral_const_mul _ hmeas,
            MeasureTheory.lintegral_const, measure_univ, mul_one]
      _ < ∞ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hC₀ μ.finiteMoment, hC₁⟩⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
lemma kernelPushW2_iterate_finiteMoment (K : Kernel H H) [IsMarkovKernel K]
    (hK_grow : ∃ C₀ C₁ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧
      ∀ x : H, ∫⁻ y, edist y (0 : H) ^ (2 : ℝ) ∂(K x) ≤ C₀ * edist x (0 : H) ^ (2 : ℝ) + C₁)
    (μ₀ : WassersteinPProbability 2 (0 : H)) (n : ℕ) :
    ∫⁻ x, edist x (0 : H) ^ (2 : ℝ)
      ∂(((Kernel.probabilityPush K)^[n] μ₀.toProbabilityMeasure : ProbabilityMeasure H) :
        Measure H) < ∞ := by
  induction n with
  | zero => exact μ₀.finiteMoment
  | succ n ih =>
      rw [iterate_succ_apply']
      exact (kernelPushW2 K hK_grow ⟨_, ih⟩).finiteMoment

omit [InnerProductSpace ℝ H] in
lemma kernelPushW2_dist_le [Fact ((1 : ℝ) ≤ 2)] (K : Kernel H H) [IsMarkovKernel K]
    (C : Kernel (H × H) (H × H))
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2))
    {r : ℝ} (hr0 : 0 ≤ r)
    (hD : ∀ p : H × H, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(C p) ≤
      ENNReal.ofReal (r ^ 2) * edist p.1 p.2 ^ (2 : ℝ))
    (hK_grow : ∃ C₀ C₁ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧
      ∀ x : H, ∫⁻ y, edist y (0 : H) ^ (2 : ℝ) ∂(K x) ≤ C₀ * edist x (0 : H) ^ (2 : ℝ) + C₁)
    (μ ν : WassersteinPProbability 2 (0 : H)) :
    dist (kernelPushW2 K hK_grow μ) (kernelPushW2 K hK_grow ν) ≤ r * dist μ ν := by
  obtain ⟨π, hπ, hπ_opt⟩ := WassersteinPProbability.exists_optimal_wassersteinPCoupling 2
    (μ.toProbabilityMeasure : Measure H) (ν.toProbabilityMeasure : Measure H)
  have hcp : IsCoupling (C ∘ₘ π) ((kernelPushW2 K hK_grow μ).toProbabilityMeasure : Measure H)
      ((kernelPushW2 K hK_grow ν).toProbabilityMeasure : Measure H) :=
    hπ.comp_kernel K K C hC
  have hcost_le : wassersteinPCost 2
      ((kernelPushW2 K hK_grow μ).toProbabilityMeasure : Measure H)
      ((kernelPushW2 K hK_grow ν).toProbabilityMeasure : Measure H) ≤
      ENNReal.ofReal (r ^ 2) *
        wassersteinPCost 2 (μ.toProbabilityMeasure : Measure H)
          (ν.toProbabilityMeasure : Measure H) := by
    calc wassersteinPCost 2 _ _
        ≤ ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(C ∘ₘ π) := wassersteinPCost_le_lintegral hcp
      _ = ∫⁻ p, ∫⁻ w, edist w.1 w.2 ^ (2 : ℝ) ∂(C p) ∂π :=
          Measure.lintegral_bind C.aemeasurable (Measurable.aemeasurable (by fun_prop))
      _ ≤ ∫⁻ p, ENNReal.ofReal (r ^ 2) * edist p.1 p.2 ^ (2 : ℝ) ∂π := lintegral_mono hD
      _ = ENNReal.ofReal (r ^ 2) * ∫⁻ p, edist p.1 p.2 ^ (2 : ℝ) ∂π :=
          lintegral_const_mul _ (by fun_prop)
      _ = ENNReal.ofReal (r ^ 2) * wassersteinPCost 2 _ _ := by rw [hπ_opt]
  have hdist_sq : dist (kernelPushW2 K hK_grow μ) (kernelPushW2 K hK_grow ν) ^ (2 : ℝ) ≤
      (r * dist μ ν) ^ (2 : ℝ) := by
    rw [WassersteinPProbability.dist_rpow_eq_cost, Real.mul_rpow hr0 dist_nonneg,
      WassersteinPProbability.dist_rpow_eq_cost]
    have hfin1 : wassersteinPCost 2 (μ.toProbabilityMeasure : Measure H)
        (ν.toProbabilityMeasure : Measure H) ≠ ⊤ :=
      (WassersteinPProbability.wassersteinPCost_lt_top (by norm_num)
        μ.finiteMoment ν.finiteMoment).ne
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1) hcost_le
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg r)] at hreal
    simpa [Real.rpow_two] using hreal
  have hrp : 0 ≤ (r * dist μ ν) := mul_nonneg hr0 dist_nonneg
  have hsq' : dist (kernelPushW2 K hK_grow μ) (kernelPushW2 K hK_grow ν) ^ 2 ≤
      (r * dist μ ν) ^ 2 := by
    simpa [Real.rpow_two] using hdist_sq
  exact (sq_le_sq₀ dist_nonneg hrp).mp hsq'

omit [InnerProductSpace ℝ H] in
/-- **General separable-Hilbert `W₂` geometric sampling convergence (23.20).** On an arbitrary
complete second-countable real Hilbert space `H`, any Markov kernel `K : Kernel H H` admitting an
`L²`-contractive Markov coupling `C` (`r < 1`) and quadratic growth bound induces a strict
`r`-contraction on `WassersteinPProbability 2 0`, possesses a unique invariant law
`π_* ∈ P₂(H)`, and converges geometrically in `W₂` from every `μ₀ ∈ P₂(H)`
[durmusmoulines2019]. -/
@[main_result, cite durmusmoulines2019 "Section 2" (relation := generalizes)]
theorem hilbert_contractive_sampler_convergence [Fact ((1 : ℝ) ≤ 2)]
    (K : Kernel H H) [IsMarkovKernel K]
    (C : Kernel (H × H) (H × H))
    (hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hD : ∀ p : H × H, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(C p) ≤
      ENNReal.ofReal (r ^ 2) * edist p.1 p.2 ^ (2 : ℝ))
    (hK_grow : ∃ C₀ C₁ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧
      ∀ x : H, ∫⁻ y, edist y (0 : H) ^ (2 : ℝ) ∂(K x) ≤ C₀ * edist x (0 : H) ^ (2 : ℝ) + C₁) :
    ∃ πStar : WassersteinPProbability 2 (0 : H),
      K.Invariant (πStar.toProbabilityMeasure : Measure H) ∧
      (∀ ν : WassersteinPProbability 2 (0 : H),
        K.Invariant (ν.toProbabilityMeasure : Measure H) → ν = πStar) ∧
      (∀ (μ₀ : WassersteinPProbability 2 (0 : H)) (n : ℕ),
        dist (⟨(Kernel.probabilityPush K)^[n] μ₀.toProbabilityMeasure,
          kernelPushW2_iterate_finiteMoment K hK_grow μ₀ n⟩ :
            WassersteinPProbability 2 (0 : H)) πStar ≤
          r ^ n * dist μ₀ πStar) := by
  let T : WassersteinPProbability 2 (0 : H) → WassersteinPProbability 2 (0 : H) :=
    kernelPushW2 K hK_grow
  let rNN : ℝ≥0 := ⟨r, hr0⟩
  have hrNN : rNN < 1 := hr1
  have hcontract : ContractingWith rNN T := by
    refine ⟨hrNN, lipschitzWith_iff_dist_le_mul.mpr fun μ ν ↦ ?_⟩
    exact kernelPushW2_dist_le K C hC hr0 hD hK_grow μ ν
  have : Nonempty (WassersteinPProbability 2 (0 : H)) :=
    ⟨⟨⟨Measure.dirac 0, inferInstance⟩, by simp⟩⟩
  let πStar := hcontract.fixedPoint T
  have hfixed : T πStar = πStar := hcontract.fixedPoint_isFixedPt
  have hinv : K.Invariant (πStar.toProbabilityMeasure : Measure H) := by
    change (K ∘ₘ (πStar.toProbabilityMeasure : Measure H)) = _
    have h1 := congrArg (fun μ : WassersteinPProbability 2 (0 : H) ↦
      (μ.toProbabilityMeasure : Measure H)) hfixed
    exact h1
  refine ⟨πStar, hinv, fun ν hν ↦ ?_, fun μ₀ n ↦ ?_⟩
  · have hν_fix : T ν = ν := by
      apply WassersteinPProbability.ext
      apply Subtype.ext
      exact hν
    exact hcontract.fixedPoint_unique hν_fix
  · have h_it_eq (m : ℕ) : (T^[m] μ₀).toProbabilityMeasure =
        (Kernel.probabilityPush K)^[m] μ₀.toProbabilityMeasure := by
      induction m with
      | zero => rfl
      | succ m ih =>
          simp only [iterate_succ_apply']
          apply Subtype.ext
          change (K ∘ₘ ((T^[m] μ₀).toProbabilityMeasure : Measure H)) =
            (K ∘ₘ ((Kernel.probabilityPush K)^[m] μ₀.toProbabilityMeasure : Measure H))
          rw [ih]
    have hbound (k : ℕ) : dist (T^[k] μ₀) πStar ≤ r ^ k * dist μ₀ πStar := by
      induction k with
      | zero => simp
      | succ k ih =>
          rw [iterate_succ_apply', pow_succ', mul_assoc]
          calc dist (T (T^[k] μ₀)) πStar
              = dist (T (T^[k] μ₀)) (T πStar) := by rw [hfixed]
            _ ≤ r * dist (T^[k] μ₀) πStar := kernelPushW2_dist_le K C hC hr0 hD hK_grow _ _
            _ ≤ r * (r ^ k * dist μ₀ πStar) := mul_le_mul_of_nonneg_left ih hr0
    have heq : (⟨(Kernel.probabilityPush K)^[n] μ₀.toProbabilityMeasure,
        kernelPushW2_iterate_finiteMoment K hK_grow μ₀ n⟩ :
        WassersteinPProbability 2 (0 : H)) = T^[n] μ₀ := by
      apply WassersteinPProbability.ext
      exact (h_it_eq n).symm
    rw [heq]
    exact hbound n

/-- Helper: measurable `gradU` from Lipschitz bound. -/
private lemma isStronglyConvexSmooth_measurable_grad {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) : Measurable gradU :=
  (Metric.continuous_iff.mpr fun a ε hε ↦ by
    have hL0 := hU.hL_pos
    refine ⟨ε / (L + 1), by positivity, fun b hab ↦ ?_⟩
    have hmul : (L + 1) * dist b a < (L + 1) * (ε / (L + 1)) :=
      mul_lt_mul_of_pos_left hab (by positivity)
    have hcanc : (L + 1) * (ε / (L + 1)) = ε := mul_div_cancel₀ _ (by positivity)
    have hnonneg : L * dist b a ≤ (L + 1) * dist b a := by
      nlinarith [dist_nonneg (x := b) (y := a)]
    calc dist (gradU b) (gradU a)
        = ‖gradU b - gradU a‖ := dist_eq_norm _ _
      _ ≤ L * ‖b - a‖ := hU.lip b a
      _ = L * dist b a := by rw [dist_eq_norm]
      _ ≤ (L + 1) * dist b a := hnonneg
      _ < ε := hmul.trans_eq hcanc).measurable

lemma measurable_ulaMap {H Ξ : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace H] [BorelSpace H]
    [SecondCountableTopology H] [MeasurableSpace Ξ]
    {U : H → ℝ} {gradU : H → H} {m L : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (h : ℝ) {ξ : Ξ → H} (hξ : Measurable ξ) :
    Measurable (fun p : H × Ξ ↦ langevinStep h gradU p.1 (ξ p.2)) := by
  have hg : Measurable gradU := isStronglyConvexSmooth_measurable_grad hU
  change Measurable fun p : H × Ξ ↦ (p.1 - h • gradU p.1) + Real.sqrt (2 * h) • ξ p.2
  exact (measurable_fst.sub ((hg.comp measurable_fst).const_smul h)).add
    ((hξ.comp measurable_snd).const_smul (Real.sqrt (2 * h)))

omit [CompleteSpace H] in
private lemma ula_moment_growth {Ξ : Type*} [MeasurableSpace Ξ]
    {U : H → ℝ} {gradU : H → H} {m L h : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (ν : ProbabilityMeasure Ξ) (ξ : Ξ → H) (hξ_meas : Measurable ξ)
    (hξ_mom : ∫⁻ z, edist (ξ z) (0 : H) ^ (2 : ℝ) ∂(ν : Measure Ξ) < ∞) :
    ∃ C₀ C₁ : ℝ≥0∞, C₀ < ∞ ∧ C₁ < ∞ ∧
      ∀ x : H, ∫⁻ y, edist y (0 : H) ^ (2 : ℝ)
        ∂(Kernel.randomMap ν (fun p : H × Ξ ↦ langevinStep h gradU p.1 (ξ p.2)) x) ≤
        C₀ * edist x (0 : H) ^ (2 : ℝ) + C₁ := by
  let F : H × Ξ → H := fun p ↦ langevinStep h gradU p.1 (ξ p.2)
  have hF : Measurable F := measurable_ulaMap hU h hξ_meas
  have hFx (x : H) : Measurable (fun z : Ξ ↦ F (x, z)) := hF.comp measurable_prodMk_left
  let C₀ : ℝ≥0∞ := ENNReal.ofReal (2 * (1 - m * h) ^ 2)
  let C₁ : ℝ≥0∞ := ENNReal.ofReal (4 * ‖gradientStep h gradU 0‖ ^ 2) +
    ENNReal.ofReal (4 * (2 * h)) * ∫⁻ z, edist (ξ z) (0 : H) ^ (2 : ℝ) ∂(ν : Measure Ξ)
  refine ⟨C₀, C₁, ENNReal.ofReal_lt_top, ?_, fun x ↦ ?_⟩
  · exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.ofReal_lt_top, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hξ_mom⟩
  · rw [Kernel.randomMap_apply ν hF,
      MeasureTheory.lintegral_map measurable_dist_sq_zero (hFx x)]
    have hpt (z : Ξ) : edist (F (x, z)) (0 : H) ^ (2 : ℝ) ≤
        C₀ * edist x (0 : H) ^ (2 : ℝ) +
          (ENNReal.ofReal (4 * ‖gradientStep h gradU 0‖ ^ 2) +
            ENNReal.ofReal (4 * (2 * h)) * edist (ξ z) (0 : H) ^ (2 : ℝ)) := by
      have hnorm : ‖F (x, z)‖ ≤
          (1 - m * h) * ‖x‖ + (‖gradientStep h gradU 0‖ + Real.sqrt (2 * h) * ‖ξ z‖) := by
        have h1 : F (x, z) = (gradientStep h gradU x - gradientStep h gradU 0) +
            (gradientStep h gradU 0 + Real.sqrt (2 * h) • ξ z) := by
          simp [F, langevinStep, gradientStep]
        calc ‖F (x, z)‖
            ≤ ‖gradientStep h gradU x - gradientStep h gradU 0‖ +
                ‖gradientStep h gradU 0 + Real.sqrt (2 * h) • ξ z‖ := by
              rw [h1]; exact norm_add_le _ _
          _ ≤ (1 - m * h) * ‖x - 0‖ +
                (‖gradientStep h gradU 0‖ + ‖Real.sqrt (2 * h) • ξ z‖) := by
              gcongr
              · exact hU.gradientStep_lipschitz hh0.le hhL x 0
              · exact norm_add_le _ _
          _ = (1 - m * h) * ‖x‖ +
                (‖gradientStep h gradU 0‖ + Real.sqrt (2 * h) * ‖ξ z‖) := by
              simp [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hsq : ‖F (x, z)‖ ^ 2 ≤ 2 * (1 - m * h) ^ 2 * ‖x‖ ^ 2 +
          (4 * ‖gradientStep h gradU 0‖ ^ 2 + 4 * (2 * h) * ‖ξ z‖ ^ 2) := by
        have hsq0 : (Real.sqrt (2 * h) * ‖ξ z‖) ^ 2 = (2 * h) * ‖ξ z‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
        have hnonneg : 0 ≤ (1 - m * h) * ‖x‖ +
            (‖gradientStep h gradU 0‖ + Real.sqrt (2 * h) * ‖ξ z‖) := by
          have h1mh : 0 ≤ 1 - m * h := by
            have : m * h ≤ L * (1 / L) := mul_le_mul hU.hm_le_L hhL hh0.le hU.hL_pos.le
            rw [mul_one_div_cancel hU.hL_pos.ne'] at this; linarith
          positivity
        have hsq1 : ‖F (x, z)‖ ^ 2 ≤ ((1 - m * h) * ‖x‖ +
            (‖gradientStep h gradU 0‖ + Real.sqrt (2 * h) * ‖ξ z‖)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        nlinarith [sq_nonneg ((1 - m * h) * ‖x‖ -
            (‖gradientStep h gradU 0‖ + Real.sqrt (2 * h) * ‖ξ z‖)),
          sq_nonneg (‖gradientStep h gradU 0‖ - Real.sqrt (2 * h) * ‖ξ z‖)]
      simp only [ENNReal.rpow_two, edist_dist, dist_zero_right,
        ← ENNReal.ofReal_pow (norm_nonneg _)]
      have hm1 : ENNReal.ofReal (2 * (1 - m * h) ^ 2 * ‖x‖ ^ 2) =
          C₀ * ENNReal.ofReal (‖x‖ ^ 2) := ENNReal.ofReal_mul (by positivity)
      have hm2 : ENNReal.ofReal (4 * (2 * h) * ‖ξ z‖ ^ 2) =
          ENNReal.ofReal (4 * (2 * h)) * ENNReal.ofReal (‖ξ z‖ ^ 2) :=
        ENNReal.ofReal_mul (by positivity)
      calc ENNReal.ofReal (‖F (x, z)‖ ^ 2)
          ≤ ENNReal.ofReal (2 * (1 - m * h) ^ 2 * ‖x‖ ^ 2 +
              (4 * ‖gradientStep h gradU 0‖ ^ 2 + 4 * (2 * h) * ‖ξ z‖ ^ 2)) :=
            ENNReal.ofReal_le_ofReal hsq
        _ = C₀ * ENNReal.ofReal (‖x‖ ^ 2) +
              (ENNReal.ofReal (4 * ‖gradientStep h gradU 0‖ ^ 2) +
                ENNReal.ofReal (4 * (2 * h)) * ENNReal.ofReal (‖ξ z‖ ^ 2)) := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_add (by positivity) (by positivity), hm1, hm2]
    calc ∫⁻ z, edist (F (x, z)) (0 : H) ^ (2 : ℝ) ∂(ν : Measure Ξ)
        ≤ ∫⁻ z, (C₀ * edist x (0 : H) ^ (2 : ℝ) +
            (ENNReal.ofReal (4 * ‖gradientStep h gradU 0‖ ^ 2) +
              ENNReal.ofReal (4 * (2 * h)) * edist (ξ z) (0 : H) ^ (2 : ℝ)))
            ∂(ν : Measure Ξ) := lintegral_mono hpt
      _ = C₀ * edist x (0 : H) ^ (2 : ℝ) + C₁ := by
          rw [lintegral_add_left (by fun_prop), MeasureTheory.lintegral_const,
            measure_univ, mul_one, lintegral_add_left (by fun_prop),
            MeasureTheory.lintegral_const, measure_univ, mul_one,
            lintegral_const_mul _ (by fun_prop)]

omit [CompleteSpace H] in
lemma ula_iterate_finiteMoment {Ξ : Type*} [MeasurableSpace Ξ]
    {U : H → ℝ} {gradU : H → H} {m L h : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (ν : ProbabilityMeasure Ξ) (ξ : Ξ → H) (hξ_meas : Measurable ξ)
    (hξ_mom : ∫⁻ z, edist (ξ z) (0 : H) ^ (2 : ℝ) ∂(ν : Measure Ξ) < ∞)
    (μ₀ : WassersteinPProbability 2 (0 : H)) (n : ℕ) :
    let F : H × Ξ → H := fun p ↦ langevinStep h gradU p.1 (ξ p.2)
    have hF : Measurable F := measurable_ulaMap hU h hξ_meas
    let K := Kernel.randomMap ν F
    have _ : IsMarkovKernel K := Kernel.isMarkovKernel_randomMap ν hF
    ∫⁻ x, edist x (0 : H) ^ (2 : ℝ)
      ∂(((Kernel.probabilityPush K)^[n] μ₀.toProbabilityMeasure : ProbabilityMeasure H) :
        Measure H) < ∞ := by
  intro F hF K _
  exact kernelPushW2_iterate_finiteMoment K (ula_moment_growth hU hh0 hhL ν ξ hξ_meas hξ_mom) μ₀ n

/-- **Arbitrary-Hilbert ULA `W₂` geometric convergence (23.20).** For any `C¹` `m`-strongly
convex `L`-smooth potential `U` on a complete second-countable real Hilbert space `H`, any
step size `0 < h ≤ 1 / L`, and any square-integrable Hilbert-valued noise law `ν_ξ`, the
ULA kernel `randomMap ν_ξ (fun p ↦ langevinStep h gradU p.1 p.2)` converges geometrically in `W₂`
at rate `(1 - m * h) ^ n` to its unique invariant law `π_h ∈ P₂(H)` [dalalyan2017]. -/
@[main_result, cite dalalyan2017 "Theorem 1" (relation := generalizes)]
theorem hilbert_ula_contractive_convergence [Fact ((1 : ℝ) ≤ 2)] {Ξ : Type*} [MeasurableSpace Ξ]
    {U : H → ℝ} {gradU : H → H} {m L h : ℝ}
    (hU : IsStronglyConvexSmooth U gradU m L) (hh0 : 0 < h) (hhL : h ≤ 1 / L)
    (ν : ProbabilityMeasure Ξ) (ξ : Ξ → H) (hξ_meas : Measurable ξ)
    (hξ_mom : ∫⁻ z, edist (ξ z) (0 : H) ^ (2 : ℝ) ∂(ν : Measure Ξ) < ∞) :
    let F : H × Ξ → H := fun p ↦ langevinStep h gradU p.1 (ξ p.2)
    have hF : Measurable F := measurable_ulaMap hU h hξ_meas
    let K := Kernel.randomMap ν F
    have _ : IsMarkovKernel K := Kernel.isMarkovKernel_randomMap ν hF
    ∃ π_h : WassersteinPProbability 2 (0 : H),
      K.Invariant (π_h.toProbabilityMeasure : Measure H) ∧
      (∀ ν' : WassersteinPProbability 2 (0 : H),
        K.Invariant (ν'.toProbabilityMeasure : Measure H) → ν' = π_h) ∧
      (∀ (μ₀ : WassersteinPProbability 2 (0 : H)) (n : ℕ),
        dist (⟨(Kernel.probabilityPush K)^[n] μ₀.toProbabilityMeasure,
          ula_iterate_finiteMoment hU hh0 hhL ν ξ hξ_meas hξ_mom μ₀ n⟩ :
            WassersteinPProbability 2 (0 : H)) π_h ≤ (1 - m * h) ^ n * dist μ₀ π_h) := by
  intro F hF K _
  let C : Kernel (H × H) (H × H) := Kernel.synchronousKernel ν F
  have hC_meas : Measurable (fun p : (H × H) × Ξ ↦ (F (p.1.1, p.2), F (p.1.2, p.2))) :=
    (hF.comp (Measurable.prodMk (measurable_fst.comp measurable_fst) measurable_snd)).prodMk
      (hF.comp (Measurable.prodMk (measurable_snd.comp measurable_fst) measurable_snd))
  have hC : ∀ p, IsCoupling (C p) (K p.1) (K p.2) :=
    fun p ↦ Kernel.isCoupling_synchronousKernel ν hF p
  have hr0 : 0 ≤ 1 - m * h := by
    have : m * h ≤ L * (1 / L) := mul_le_mul hU.hm_le_L hhL hh0.le hU.hL_pos.le
    rw [mul_one_div_cancel hU.hL_pos.ne'] at this; linarith
  have hr1 : 1 - m * h < 1 := by linarith [mul_pos hU.hm_pos hh0]
  have hD : ∀ p : H × H, ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(C p) ≤
      ENNReal.ofReal ((1 - m * h) ^ 2) * edist p.1 p.2 ^ (2 : ℝ) := by
    intro p
    change ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ)
      ∂(Kernel.randomMap ν (fun q : (H × H) × Ξ ↦ (F (q.1.1, q.2), F (q.1.2, q.2))) p) ≤ _
    have hCx : Measurable (fun z : Ξ ↦ (F (p.1, z), F (p.2, z))) :=
      hC_meas.comp measurable_prodMk_left
    rw [Kernel.randomMap_apply ν hC_meas, MeasureTheory.lintegral_map (by fun_prop) hCx]
    have hpt (z : Ξ) : edist (F (p.1, z)) (F (p.2, z)) ^ (2 : ℝ) ≤
        ENNReal.ofReal ((1 - m * h) ^ 2) * edist p.1 p.2 ^ (2 : ℝ) := by
      have hsub : F (p.1, z) - F (p.2, z) =
          gradientStep h gradU p.1 - gradientStep h gradU p.2 :=
        langevinStep_sub_same_noise h gradU p.1 p.2 (ξ z)
      have hnorm : ‖F (p.1, z) - F (p.2, z)‖ ≤ (1 - m * h) * ‖p.1 - p.2‖ := by
        rw [hsub]
        exact hU.gradientStep_lipschitz hh0.le hhL p.1 p.2
      simp only [ENNReal.rpow_two, edist_dist, dist_eq_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (sq_nonneg _)]
      apply ENNReal.ofReal_le_ofReal
      calc ‖F (p.1, z) - F (p.2, z)‖ ^ 2
          ≤ ((1 - m * h) * ‖p.1 - p.2‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ = (1 - m * h) ^ 2 * ‖p.1 - p.2‖ ^ 2 := by ring
    calc ∫⁻ z, edist (F (p.1, z)) (F (p.2, z)) ^ (2 : ℝ) ∂(ν : Measure Ξ)
        ≤ ∫⁻ _, ENNReal.ofReal ((1 - m * h) ^ 2) * edist p.1 p.2 ^ (2 : ℝ) ∂(ν : Measure Ξ) :=
          lintegral_mono hpt
      _ = ENNReal.ofReal ((1 - m * h) ^ 2) * edist p.1 p.2 ^ (2 : ℝ) := by
          rw [MeasureTheory.lintegral_const, measure_univ, mul_one]
  exact hilbert_contractive_sampler_convergence K C hC hr0 hr1 hD
    (ula_moment_growth hU hh0 hhL ν ξ hξ_meas hξ_mom)

end HilbertW2Contraction

end OptimizationDynamics.Transport
