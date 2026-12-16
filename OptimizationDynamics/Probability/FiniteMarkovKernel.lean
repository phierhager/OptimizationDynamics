/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteControlledProcess

/-!
# Finite Markov kernels in total variation

Finite stochastic rows act on signed vectors by `FiniteProbability.mix`. Their action is
nonexpansive in the sum of absolute coordinate differences. On probability vectors this
distance is twice total variation. No irreducibility, positive entries, or invariant law is
assumed for the basic estimate. Strict discounting gives uniqueness of a discounted flow
even among signed vectors; this is used to reconstruct policies from feasible occupancies.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.FiniteProbability

variable {S T : Type*} [Fintype S] [Fintype T]

/-- Sum of absolute coordinate differences; twice total variation for probability vectors. -/
def l1Distance (p q : S → ℝ) : ℝ := ∑ s, |p s - q s|

theorem l1Distance_nonneg (p q : S → ℝ) : 0 ≤ l1Distance p q :=
  sum_nonneg fun _ _ ↦ abs_nonneg _

@[simp] theorem l1Distance_self (p : S → ℝ) : l1Distance p p = 0 := by
  simp [l1Distance]

theorem l1Distance_comm (p q : S → ℝ) : l1Distance p q = l1Distance q p := by
  simp only [l1Distance, abs_sub_comm]

@[simp] theorem l1Distance_eq_zero_iff {p q : S → ℝ} : l1Distance p q = 0 ↔ p = q := by
  constructor
  · intro h
    funext s
    have hs : |p s - q s| ≤ l1Distance p q :=
      single_le_sum (fun t _ ↦ abs_nonneg (p t - q t)) (mem_univ s)
    rw [h] at hs
    exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hs (abs_nonneg _)))
  · rintro rfl
    exact l1Distance_self _

theorem l1Distance_triangle (p q r : S → ℝ) :
    l1Distance p r ≤ l1Distance p q + l1Distance q r := by
  simp only [l1Distance, ← sum_add_distrib]
  exact sum_le_sum fun s _ ↦ abs_sub_le (p s) (q s) (r s)

/-- Probability vectors have unnormalized total-variation distance at most two. -/
theorem l1Distance_le_two {p q : S → ℝ} (hp : p ∈ simplex S) (hq : q ∈ simplex S) :
    l1Distance p q ≤ 2 := by
  calc
    l1Distance p q ≤ ∑ s, (p s + q s) := by
      apply sum_le_sum
      intro s _
      calc
        |p s - q s| ≤ |p s| + |q s| := abs_sub _ _
        _ = p s + q s := by rw [abs_of_nonneg (hp.1 s), abs_of_nonneg (hq.1 s)]
    _ = 2 := by rw [sum_add_distrib, hp.2, hq.2]; norm_num

theorem norm_sub_le_l1Distance (p q : S → ℝ) : ‖p - q‖ ≤ l1Distance p q := by
  apply (pi_norm_le_iff_of_nonneg (l1Distance_nonneg p q)).2
  intro s
  exact single_le_sum (fun t _ ↦ abs_nonneg (p t - q t)) (mem_univ s)

/-- Total variation controls the difference of expectations of any bounded finite function. -/
theorem abs_expectation_sub_le_l1Distance (p q f : S → ℝ) :
    |expectation p f - expectation q f| ≤ ‖f‖ * l1Distance p q := by
  simp only [expectation, ← sum_sub_distrib, ← sub_mul]
  calc
    |∑ s, (p s - q s) * f s| ≤ ∑ s, |p s - q s| * |f s| := by
      simpa only [abs_mul] using abs_sum_le_sum_abs (fun s ↦ (p s - q s) * f s) univ
    _ ≤ ∑ s, |p s - q s| * ‖f‖ := sum_le_sum fun s _ ↦
      mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f s)
        (abs_nonneg _)
    _ = ‖f‖ * l1Distance p q := by rw [← sum_mul, mul_comm]; rfl

/-- Markov transition is nonexpansive for the unnormalized total-variation distance. -/
theorem l1Distance_mix_le {K : S → T → ℝ} (hK : ∀ s, K s ∈ simplex T) (p q : S → ℝ) :
    l1Distance (mix p K) (mix q K) ≤ l1Distance p q := by
  unfold l1Distance mix
  calc
    (∑ t, |(∑ s, p s * K s t) - ∑ s, q s * K s t|) ≤
        ∑ t, ∑ s, |p s - q s| * K s t := by
      apply sum_le_sum
      intro t _
      rw [← sum_sub_distrib]
      calc
        |∑ s, (p s * K s t - q s * K s t)| ≤
            ∑ s, |p s * K s t - q s * K s t| := abs_sum_le_sum_abs _ _
        _ = _ := by
          simp only [← sub_mul, abs_mul, abs_of_nonneg ((hK _).1 _)]
    _ = ∑ s, |p s - q s| := by
      rw [sum_comm]
      simp only [← mul_sum, (hK _).2, mul_one]

/-- Adding the same source and multiplying by a nonnegative discount scales the distance. -/
theorem l1Distance_affine (μ p q : S → ℝ) (γ : NNReal) :
    l1Distance (fun s ↦ μ s + γ * p s) (fun s ↦ μ s + γ * q s) =
      γ * l1Distance p q := by
  unfold l1Distance
  rw [mul_sum]
  apply sum_congr rfl
  intro s _
  have h : μ s + γ * p s - (μ s + γ * q s) = γ * (p s - q s) := by ring
  rw [h, abs_mul, abs_of_nonneg γ.coe_nonneg]

/-- Discounted flow conservation has at most one solution, including signed solutions. -/
theorem eq_of_discounted_flow {K : S → S → ℝ} (hK : ∀ s, K s ∈ simplex S)
    {γ : NNReal} (hγ : γ < 1) {μ p q : S → ℝ}
    (hp : p = fun s ↦ μ s + γ * mix p K s)
    (hq : q = fun s ↦ μ s + γ * mix q K s) : p = q := by
  have hd : l1Distance p q ≤ γ * l1Distance p q := by
    calc
      l1Distance p q = γ * l1Distance (mix p K) (mix q K) := by
        conv_lhs => rw [hp, hq]
        exact l1Distance_affine _ _ _ _
      _ ≤ γ * l1Distance p q :=
        mul_le_mul_of_nonneg_left (l1Distance_mix_le hK p q) γ.coe_nonneg
  apply l1Distance_eq_zero_iff.mp
  have hγ' : (γ : ℝ) < 1 := hγ
  have hn := l1Distance_nonneg p q
  nlinarith

/-- A common probability component of mass `δ` contracts total variation by `1-δ`.
The estimate follows by subtracting that common component before taking absolute values. -/
theorem l1Distance_mix_le_of_minorization {K : S → T → ℝ}
    (hK : ∀ s, K s ∈ simplex T) {ν : T → ℝ} (hν : ν ∈ simplex T) {δ : ℝ}
    (hminor : ∀ s t, δ * ν t ≤ K s t) {p q : S → ℝ}
    (hp : p ∈ simplex S) (hq : q ∈ simplex S) :
    l1Distance (mix p K) (mix q K) ≤ (1 - δ) * l1Distance p q := by
  have hrow (s : S) : ∑ t, (K s t - δ * ν t) = 1 - δ := by
    rw [sum_sub_distrib, (hK s).2, ← mul_sum, hν.2, mul_one]
  have hcancel (t : T) : mix p K t - mix q K t =
      ∑ s, (p s - q s) * (K s t - δ * ν t) := by
    simp only [mix, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, hp.2, hq.2]
    ring
  unfold l1Distance
  simp_rw [hcancel]
  calc
    (∑ t, |∑ s, (p s - q s) * (K s t - δ * ν t)|) ≤
        ∑ t, ∑ s, |p s - q s| * (K s t - δ * ν t) := by
      apply sum_le_sum
      intro t _
      refine (abs_sum_le_sum_abs _ _).trans_eq ?_
      simp only [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hminor _ _))]
    _ = (1 - δ) * ∑ s, |p s - q s| := by
      rw [sum_comm]
      simp only [← mul_sum, hrow, ← sum_mul]
      ring

end OptimizationDynamics.FiniteProbability
