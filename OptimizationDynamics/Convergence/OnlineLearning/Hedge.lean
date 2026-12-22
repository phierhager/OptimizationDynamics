/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Hedge
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import OptimizationDynamics.Foundations.Analysis.SpecialFunctions.ExpQuadratic
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# The external-regret guarantee for Hedge

The log-normalizer telescopes. The one-step upper bound follows from the
chord bound for the exponential on the interval of possible losses.
-/

public section

open Finset Set

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [Nonempty ι]
  {ℓ : ℕ → ι → ℝ} {η : ℝ}

/-- **Hedge loss bound.** For losses in `[0,1]`, the cumulative expected loss
multiplied by `1 − exp(−η)` is at most `η` times the cumulative loss of any
fixed expert plus the log of the number of experts. This is the `β = exp(−η)`
parameterization of the bound of [freund1997]. The log-normalizer calculation
also applies to real `η` of either sign. -/
@[main_result, cite freund1997 "Theorem 2, Hedge loss bound" (relation := generalizes),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "Cumulative loss bound with an exact logarithmic term")]
theorem hedge_cumulative_loss_le (hℓ : ∀ n i, ℓ n i ∈ Set.Icc 0 1) (N : ℕ) (i : ι) :
    (1 - Real.exp (-η)) * (∑ n ∈ range N, ∑ j, hedge η ℓ n j * ℓ n j) ≤
      η * (∑ n ∈ range N, ℓ n i) + Real.log (Fintype.card ι) := by
  classical
  let Z := fun n ↦ ∑ j, hedgeWeight η ℓ n j
  let L := fun n ↦ ∑ j, hedge η ℓ n j * ℓ n j
  let c := 1 - Real.exp (-η)
  have hZ (n : ℕ) : 0 < Z n := sum_hedgeWeight_pos η ℓ n
  have hchord (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      Real.exp (-η * t) ≤ 1 - c * t := by
    have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-η))
      (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
    rw [mul_comm (-η)]
    dsimp [c]
    linarith
  have hratio (n : ℕ) : Z (n + 1) / Z n = ∑ j, hedge η ℓ n j * Real.exp (-η * ℓ n j) := by
    simp only [Z, hedgeWeight_succ, sum_div, hedge, mul_div_right_comm]
  have hlog (n : ℕ) : Real.log (Z (n + 1)) - Real.log (Z n) ≤ -c * L n := by
    have h := Real.log_le_sub_one_of_pos (div_pos (hZ (n + 1)) (hZ n))
    rw [Real.log_div (hZ (n + 1)).ne' (hZ n).ne'] at h
    have hb : Z (n + 1) / Z n ≤ 1 - c * L n := by
      rw [hratio]
      have hsum : ∑ j, hedge η ℓ n j = 1 := (hedge_mem_simplex η ℓ n).2
      calc
        _ ≤ ∑ j, hedge η ℓ n j * (1 - c * ℓ n j) :=
          sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (hchord _ (hℓ n j)) ((hedge_mem_simplex η ℓ n).1 j)
        _ = 1 - c * L n := by
          simp only [mul_sub, mul_one, sum_sub_distrib, hsum, L, mul_sum]
          congr 1
          exact sum_congr rfl fun j _ ↦ by ring
    linarith
  have htot (n : ℕ) : Real.log (Z n) + c * (∑ t ∈ range n, L t) ≤ Real.log (Z 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ]
      linarith [hlog n]
  have hlow : -η * (∑ n ∈ range N, ℓ n i) ≤ Real.log (Z N) := by
    have hw : hedgeWeight η ℓ N i ≤ Z N :=
      single_le_sum (f := fun j ↦ hedgeWeight η ℓ N j) (fun _ _ ↦ (Real.exp_pos _).le) (mem_univ i)
    change Real.exp (-η * ∑ n ∈ range N, ℓ n i) ≤ Z N at hw
    simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hw
  have hinit : Z 0 = (Fintype.card ι : ℝ) := by simp [Z, hedgeWeight]
  have h := htot N
  rw [hinit] at h
  change c * (∑ n ∈ range N, L n) ≤ _
  linarith

/-- **Additive regret of Hedge.** The log of the number of experts divided by
the learning rate, plus half the learning rate times the horizon, bounds the
cumulative expected loss minus the loss of any fixed expert. This corollary
uses the `[0,1]` loss guarantee of [freund1997]. -/
@[main_result, cite freund1997 "Theorem 2, additive regret corollary" (relation := specializes),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "log(number of experts) / η + η N / 2")]
theorem hedge_regret_le (hη : 0 < η) (hℓ : ∀ n i, ℓ n i ∈ Set.Icc 0 1) (N : ℕ) (i : ι) :
    (∑ n ∈ range N, ∑ j, hedge η ℓ n j * ℓ n j) - (∑ n ∈ range N, ℓ n i) ≤
      Real.log (Fintype.card ι) / η + η * N / 2 := by
  let L := ∑ n ∈ range N, ∑ j, hedge η ℓ n j * ℓ n j
  have hL0 : 0 ≤ L := sum_nonneg fun n _ ↦ sum_nonneg fun j _ ↦
    mul_nonneg ((hedge_mem_simplex η ℓ n).1 j) (hℓ n j).1
  have hLN : L ≤ N := by
    calc
      L ≤ ∑ _n ∈ range N, (1 : ℝ) := sum_le_sum fun n _ ↦ by
        have h := hedge_mem_simplex η ℓ n
        calc
          _ ≤ ∑ j, hedge η ℓ n j := sum_le_sum fun j _ ↦
            mul_le_of_le_one_right (h.1 j) (hℓ n j).2
          _ = 1 := h.2
      _ = _ := by simp
  have h := hedge_cumulative_loss_le (η := η) hℓ N i
  change (1 - Real.exp (-η)) * L ≤ _ at h
  have hq := mul_le_mul_of_nonneg_right (exp_neg_le_quadratic hη.le) hL0
  have hN := mul_le_mul_of_nonneg_left hLN (sq_nonneg η)
  have hb : η * (Real.log (Fintype.card ι) / η + η * N / 2) =
      Real.log (Fintype.card ι) + η ^ 2 * N / 2 := by
    field_simp [hη.ne']
  apply (mul_le_mul_iff_right₀ hη).mp
  rw [hb]
  change η * (L - (∑ n ∈ range N, ℓ n i)) ≤ _
  nlinarith only [h, hq, hN]

/-- **Hedge with a known horizon.** Choosing the learning rate from the
horizon and number of experts gives the usual square-root external regret
bound from the loss guarantee of [freund1997]. -/
@[main_result, cite freund1997 "Theorem 2, square-root regret corollary" (relation := specializes),
  convergence (problem := general) (algorithm := multiplicativeWeights) (mode := regret)
    (rate := "√(2 N log(number of experts))")]
theorem hedge_regret_le_sqrt (hℓ : ∀ n i, ℓ n i ∈ Set.Icc 0 1)
    {N : ℕ} (hN : 0 < N) (hm : 1 < Fintype.card ι) (i : ι) :
    let η := Real.sqrt (2 * Real.log (Fintype.card ι) / N)
    (∑ n ∈ range N, ∑ j, hedge η ℓ n j * ℓ n j) - (∑ n ∈ range N, ℓ n i) ≤
      Real.sqrt (2 * N * Real.log (Fintype.card ι)) := by
  dsimp only
  let c := Real.log (Fintype.card ι)
  let η := Real.sqrt (2 * c / N)
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hc : 0 < c := Real.log_pos (by exact_mod_cast hm)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hs : η ^ 2 * N = 2 * c := by
    change (Real.sqrt (2 * c / N)) ^ 2 * N = _
    rw [Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hN0.ne']
  have he : c / η + η * N / 2 = η * N := by
    field_simp [hη.ne']
    nlinarith only [hs]
  have hroot : Real.sqrt (2 * N * c) = η * N := by
    rw [show 2 * (N : ℝ) * c = (η * N) ^ 2 by
      linear_combination -(N : ℝ) * hs, Real.sqrt_sq (by positivity)]
  exact (hedge_regret_le hη hℓ N i).trans_eq (he.trans hroot.symm)

alias multiplicativeWeights_cumulativeLoss_le := hedge_cumulative_loss_le

alias multiplicativeWeights_regret_le := hedge_regret_le

alias multiplicativeWeights_regret_le_sqrt := hedge_regret_le_sqrt

@[deprecated (since := "2026-12-13")]
alias hedge_cumulativeLoss_le := OptimizationDynamics.hedge_cumulative_loss_le

end OptimizationDynamics
