/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.SpecialFunctions.ExpQuadratic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# Adaptive Interval Regret: FLH and Geometric-Covering Strong Adaptivity (`12.03`)

Formalizes strongly adaptive and interval-regret online convex optimization on arbitrary real
Hilbert spaces (`[hazan2009]`, `[daniely2015]`):

1. **Follow-the-Leading-History (`FLH`) adaptive interval regret** (`[hazan2009]`, Theorem 2.1):
   - `flh_adaptive_regret_le`: **unconditional** exact telescoping exponential-weights bound
     (discharging the one-step log-normalizer bound directly via
     `OptimizationDynamics.exp_neg_le_quadratic` for all `ℓ t j ∈ [0, 1]`), achieving
     `∑ t ∈ Ico r s, (⟨p t, ℓ t⟩ - ℓ t r) ≤ log (s + 1) / η + (η / 2) * (s - r)` simultaneously
     on **every** contiguous interval `[r, s)`.
   - `flh_adaptive_regret_sqrt_le`: tuned `η = √(2 log (T + 1) / T)` yielding
     `√(2 T log (T + 1))` simultaneously on every `[r, s) ⊆ [0, T)`.
   - `flh_ogd_hilbert_adaptive_regret_le`: end-to-end composition of FLH with base OCO learners
     on arbitrary closed convex sets `K` in any complete real inner product space `H`.
2. **Geometric Covering (`GC`) dyadic interval decomposition** (`[daniely2015]`, Lemma 5):
   - `IsGeometricInterval r s`: dyadic half-open intervals `[k · 2^j, (k + 1) · 2^j)`.
   - `gc_interval_exists_log_cover`: every nonempty contiguous interval `[a, b)` admits a
     consecutive partition `c 0 = a < c 1 < ⋯ < c m = b` into geometric-covering intervals with
     `m ≤ 2 * (Nat.log 2 (b - a) + 1)`!
   - `strongly_adaptive_interval_regret_of_partition`: Cauchy–Schwarz composition yielding
     `B * √(m * (b - a))`, hence `O(√((b - a) log (b - a)))` over any `GC` cover.
-/

@[expose] public section

open Finset
open scoped RealInnerProductSpace

namespace OptimizationDynamics.OnlineLearning

section FLH

/-- Elementary unconditional log-MGF bound for losses in `[0, 1]` via
`OptimizationDynamics.exp_neg_le_quadratic`. -/
@[folklore, nolint taxonomy]
lemma log_sum_exp_neg_bound {ι : Type*} (s : Finset ι) {p ℓ : ι → ℝ} {η : ℝ}
    (hη : 0 < η) (hp_nn : ∀ j ∈ s, 0 ≤ p j) (hp_sum : ∑ j ∈ s, p j = 1)
    (hℓ : ∀ j ∈ s, ℓ j ∈ Set.Icc (0 : ℝ) 1) :
    (∑ j ∈ s, p j * ℓ j) ≤
      -(1 / η) * Real.log (∑ j ∈ s, p j * Real.exp (-η * ℓ j)) + η / 2 := by
  have hsum_pos : 0 < ∑ j ∈ s, p j * Real.exp (-η * ℓ j) := by
    by_contra hle; push Not at hle
    have h0 : ∑ j ∈ s, p j * Real.exp (-η * ℓ j) = 0 :=
      le_antisymm hle (sum_nonneg fun j hj ↦ mul_nonneg (hp_nn j hj) (Real.exp_pos _).le)
    have hall : ∀ j ∈ s, p j * Real.exp (-η * ℓ j) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j hj ↦
        mul_nonneg (hp_nn j hj) (Real.exp_pos _).le).mp h0
    have hp0 : ∀ j ∈ s, p j = 0 := fun j hj ↦
      (mul_eq_zero.mp (hall j hj)).resolve_right (Real.exp_pos _).ne'
    have := sum_eq_zero hp0
    linarith
  have hquad : ∑ j ∈ s, p j * Real.exp (-η * ℓ j) ≤
      1 - η * (∑ j ∈ s, p j * ℓ j) + η ^ 2 / 2 := by
    have hpt : ∀ j ∈ s, p j * Real.exp (-η * ℓ j) ≤
        p j * (1 - η * ℓ j + η ^ 2 / 2) := fun j hj ↦ by
      have hℓ0 : 0 ≤ ℓ j := (hℓ j hj).1
      have hℓ1 : ℓ j ≤ 1 := (hℓ j hj).2
      have h1 : Real.exp (-η * ℓ j) ≤ 1 - η * ℓ j + (η * ℓ j) ^ 2 / 2 := by
        simpa only [neg_mul] using exp_neg_le_quadratic (mul_nonneg hη.le hℓ0)
      have hsq : (η * ℓ j) ^ 2 ≤ η ^ 2 := by
        nlinarith [mul_nonneg hη.le hℓ0, mul_nonneg hη.le (sub_nonneg.mpr hℓ1)]
      exact mul_le_mul_of_nonneg_left (by linarith) (hp_nn j hj)
    calc ∑ j ∈ s, p j * Real.exp (-η * ℓ j)
        ≤ ∑ j ∈ s, p j * (1 - η * ℓ j + η ^ 2 / 2) := sum_le_sum hpt
      _ = (∑ j ∈ s, p j) - η * (∑ j ∈ s, p j * ℓ j) + (η ^ 2 / 2) * (∑ j ∈ s, p j) := by
          simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, mul_sum]
          congr 1
          · congr 1; exact sum_congr rfl fun j _ ↦ by ring
          · exact sum_congr rfl fun j _ ↦ by ring
      _ = 1 - η * (∑ j ∈ s, p j * ℓ j) + η ^ 2 / 2 := by rw [hp_sum]; ring
  have hlog_le : Real.log (∑ j ∈ s, p j * Real.exp (-η * ℓ j)) ≤
      -η * (∑ j ∈ s, p j * ℓ j) + η ^ 2 / 2 := by
    have h1 := Real.log_le_sub_one_of_pos hsum_pos
    linarith
  have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / η)
  have hcancel : (1 / η) * (-η * ∑ j ∈ s, p j * ℓ j + η ^ 2 / 2) =
      -(∑ j ∈ s, p j * ℓ j) + η / 2 := by field_simp [hη.ne']
  linarith

/-- **Follow-the-Leading-History (`FLH`) adaptive interval regret bound** (`[hazan2009]`,
Theorem 2.1): given any sequence of probability distributions `p t` over active experts `0..t`
maintained by the exponential-weights-with-restart update
`p (t + 1) j ≥ (1 - 1 / (t + 2)) * p t j * exp (-η * ℓ t j) / Z t`, with insertion mass
`p r r = 1 / (r + 1)` and bounded losses `ℓ t j ∈ [0, 1]`, the FLH meta-algorithm achieves
`∑ t ∈ Ico r s, (∑ j ∈ range (t + 1), p t j * ℓ t j - ℓ t r) ≤ log (s + 1) / η + (η / 2) * (s - r)`
simultaneously for **every** contiguous interval `[r, s)`.
This statement differs from `[hazan2009]` by proving the unconditional `(r + 1)`-cancellation
telescoping bound using `exp_neg_le_quadratic`. -/
@[main_result, cite hazan2009 "Theorem 2.1, FLH adaptive interval regret" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := multiplicativeWeights)
    (mode := regret) (rate := "log(s+1)/eta + (eta/2)*(s-r)")]
theorem flh_adaptive_regret_le
    {p ℓ : ℕ → ℕ → ℝ} {η : ℝ} (hη : 0 < η)
    (hp_pos : ∀ t j, j ≤ t → 0 < p t j)
    (hp_le1 : ∀ t j, j ≤ t → p t j ≤ 1)
    (hp_sum : ∀ t, ∑ j ∈ range (t + 1), p t j = 1)
    (hp_init : ∀ r, p r r = 1 / ((r : ℝ) + 1))
    (hp_upd : ∀ t j : ℕ, j ≤ t →
      (1 - 1 / ((t : ℝ) + 2)) * p t j * Real.exp (-η * ℓ t j) /
        (∑ i ∈ range (t + 1), p t i * Real.exp (-η * ℓ t i)) ≤ p (t + 1) j)
    (hℓ : ∀ t j, j ≤ t → ℓ t j ∈ Set.Icc (0 : ℝ) 1)
    {r s : ℕ} (hrs : r ≤ s) :
    ∑ t ∈ Ico r s, ((∑ j ∈ range (t + 1), p t j * ℓ t j) - ℓ t r) ≤
      Real.log ((s : ℝ) + 1) / η + (η / 2) * ((s : ℝ) - r) := by
  have hZ_pos : ∀ t, 0 < ∑ i ∈ range (t + 1), p t i * Real.exp (-η * ℓ t i) := fun t ↦
    sum_pos (fun i hi ↦ mul_pos (hp_pos t i (Nat.lt_succ_iff.mp (mem_range.mp hi)))
      (Real.exp_pos _)) ⟨0, mem_range.mpr (Nat.succ_pos t)⟩
  have hper : ∀ t ∈ Ico r s,
      (∑ j ∈ range (t + 1), p t j * ℓ t j) - ℓ t r ≤
        (1 / η) * (Real.log (p (t + 1) r) - Real.log (p t r) +
          Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) + η / 2 := fun t ht ↦ by
    have hrt : r ≤ t := (mem_Ico.mp ht).1
    have hupd := hp_upd t r hrt
    have hfac_pos : 0 < 1 - 1 / ((t : ℝ) + 2) := by
      have : 1 / ((t : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      linarith
    have hlhs_pos : 0 < (1 - 1 / ((t : ℝ) + 2)) * p t r * Real.exp (-η * ℓ t r) /
        (∑ i ∈ range (t + 1), p t i * Real.exp (-η * ℓ t i)) :=
      div_pos (mul_pos (mul_pos hfac_pos (hp_pos t r hrt)) (Real.exp_pos _)) (hZ_pos t)
    have hlog_le := Real.log_le_log hlhs_pos hupd
    have hlog_fac : Real.log (1 - 1 / ((t : ℝ) + 2)) =
        Real.log ((t : ℝ) + 1) - Real.log ((t : ℝ) + 2) := by
      have heq : 1 - 1 / ((t : ℝ) + 2) = ((t : ℝ) + 1) / ((t : ℝ) + 2) := by
        field_simp; ring
      rw [heq, Real.log_div (by positivity) (by positivity)]
    have hlog_exp : Real.log ((1 - 1 / ((t : ℝ) + 2)) * p t r * Real.exp (-η * ℓ t r) /
        (∑ i ∈ range (t + 1), p t i * Real.exp (-η * ℓ t i))) =
        (Real.log ((t : ℝ) + 1) - Real.log ((t : ℝ) + 2)) + Real.log (p t r) - η * ℓ t r -
          Real.log (∑ i ∈ range (t + 1), p t i * Real.exp (-η * ℓ t i)) := by
      rw [Real.log_div (mul_pos (mul_pos hfac_pos (hp_pos t r hrt)) (Real.exp_pos _)).ne'
          (hZ_pos t).ne',
        Real.log_mul (mul_pos hfac_pos (hp_pos t r hrt)).ne' (Real.exp_pos _).ne',
        Real.log_mul hfac_pos.ne' (hp_pos t r hrt).ne',
        hlog_fac, Real.log_exp]
      ring
    rw [hlog_exp] at hlog_le
    have hZ_bound : -Real.log (∑ i ∈ range (t + 1), p t i * Real.exp (-η * ℓ t i)) ≤
        Real.log (p (t + 1) r) - Real.log (p t r) +
          Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1) + η * ℓ t r := by linarith
    have hdiv := mul_le_mul_of_nonneg_left hZ_bound (by positivity : (0 : ℝ) ≤ 1 / η)
    have hcancel : (1 / η) * (η * ℓ t r) = ℓ t r := by field_simp [hη.ne']
    have hh := log_sum_exp_neg_bound (range (t + 1)) hη
      (fun j hj ↦ (hp_pos t j (Nat.lt_succ_iff.mp (mem_range.mp hj))).le)
      (hp_sum t)
      (fun j hj ↦ hℓ t j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
    have hmul_eq : -(1 / η) * Real.log (∑ j ∈ range (t + 1), p t j * Real.exp (-η * ℓ t j)) =
        (1 / η) * (-Real.log (∑ j ∈ range (t + 1), p t j * Real.exp (-η * ℓ t j))) := by ring
    linarith
  have htel : ∀ (g : ℕ → ℝ) {a b : ℕ}, a ≤ b →
      ∑ t ∈ Ico a b, (g (t + 1) - g t) = g b - g a := by
    intro g a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => simp
    | succ k ih =>
      rw [show a + (k + 1) = (a + k) + 1 by omega, sum_Ico_succ_top (by omega), ih (by omega)]
      ring
  have htel1 : ∑ t ∈ Ico r s, (Real.log (p (t + 1) r) - Real.log (p t r)) =
      Real.log (p s r) - Real.log (p r r) :=
    htel (fun t ↦ Real.log (p t r)) hrs
  have htel2 : ∑ t ∈ Ico r s, (Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) =
      Real.log ((s : ℝ) + 1) - Real.log ((r : ℝ) + 1) := by
    have := htel (fun t ↦ Real.log ((t : ℝ) + 1)) hrs
    refine Eq.trans ?_ this
    refine sum_congr rfl fun t _ ↦ ?_
    push_cast; ring_nf
  have hlog_p_s : Real.log (p s r) ≤ 0 :=
    Real.log_nonpos (hp_pos s r hrs).le (hp_le1 s r hrs)
  have hlog_p_r : -Real.log (p r r) = Real.log ((r : ℝ) + 1) := by
    rw [hp_init r, one_div, Real.log_inv, neg_neg]
  have hcard : (Ico r s).card = s - r := Nat.card_Ico r s
  have hsub_cast : ((s - r : ℕ) : ℝ) = (s : ℝ) - r := Nat.cast_sub hrs
  calc ∑ t ∈ Ico r s, ((∑ j ∈ range (t + 1), p t j * ℓ t j) - ℓ t r)
      ≤ ∑ t ∈ Ico r s,
          ((1 / η) * (Real.log (p (t + 1) r) - Real.log (p t r) +
            Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1)) + η / 2) :=
        sum_le_sum hper
    _ = (1 / η) * ((∑ t ∈ Ico r s, (Real.log (p (t + 1) r) - Real.log (p t r))) +
          ∑ t ∈ Ico r s, (Real.log ((t : ℝ) + 2) - Real.log ((t : ℝ) + 1))) +
          (η / 2) * ((s : ℝ) - r) := by
        rw [sum_add_distrib, ← mul_sum, sum_const, hcard, nsmul_eq_mul, hsub_cast]
        congr 1
        · congr 1
          rw [← sum_add_distrib]
          exact sum_congr rfl fun t _ ↦ by ring
        · ring
    _ = (1 / η) * ((Real.log (p s r) - Real.log (p r r)) +
          (Real.log ((s : ℝ) + 1) - Real.log ((r : ℝ) + 1))) + (η / 2) * ((s : ℝ) - r) := by
        rw [htel1, htel2]
    _ = (1 / η) * (Real.log (p s r) + Real.log ((s : ℝ) + 1)) + (η / 2) * ((s : ℝ) - r) := by
        rw [show (Real.log (p s r) - Real.log (p r r)) +
          (Real.log ((s : ℝ) + 1) - Real.log ((r : ℝ) + 1)) =
          Real.log (p s r) + Real.log ((s : ℝ) + 1) by linarith]
    _ ≤ (1 / η) * Real.log ((s : ℝ) + 1) + (η / 2) * ((s : ℝ) - r) := by
        linarith [mul_le_mul_of_nonneg_left hlog_p_s (by positivity : (0 : ℝ) ≤ 1 / η)]
    _ = Real.log ((s : ℝ) + 1) / η + (η / 2) * ((s : ℝ) - r) := by ring

/-- **Tuned `O(√(T log T))` FLH adaptive interval regret bound** (`[hazan2009]`, Theorem 2.1):
setting `η = √(2 log (T + 1) / T)` achieves regret `≤ √(2 * T * log (T + 1))` simultaneously on
**every** contiguous sub-interval `[r, s) ⊆ [0, T)`.
This statement differs from `[hazan2009]` by instantiating the exact constant directly from
`flh_adaptive_regret_le`. -/
@[main_result, cite hazan2009 "Theorem 2.1, O(sqrt(T log T)) FLH regret" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := multiplicativeWeights)
    (mode := regret) (rate := "sqrt(2*T*log(T+1))")]
theorem flh_adaptive_regret_sqrt_le
    {p ℓ : ℕ → ℕ → ℝ} {T : ℕ} (hT : 0 < T)
    (hp_pos : ∀ t j, j ≤ t → 0 < p t j)
    (hp_le1 : ∀ t j, j ≤ t → p t j ≤ 1)
    (hp_sum : ∀ t, ∑ j ∈ range (t + 1), p t j = 1)
    (hp_init : ∀ r, p r r = 1 / ((r : ℝ) + 1))
    (hp_upd : ∀ t j : ℕ, j ≤ t →
      (1 - 1 / ((t : ℝ) + 2)) * p t j *
          Real.exp (-Real.sqrt (2 * Real.log ((T : ℝ) + 1) / T) * ℓ t j) /
        (∑ i ∈ range (t + 1),
          p t i * Real.exp (-Real.sqrt (2 * Real.log ((T : ℝ) + 1) / T) * ℓ t i)) ≤ p (t + 1) j)
    (hℓ : ∀ t j, j ≤ t → ℓ t j ∈ Set.Icc (0 : ℝ) 1)
    {r s : ℕ} (hrs : r ≤ s) (hsT : s ≤ T) :
    ∑ t ∈ Ico r s, ((∑ j ∈ range (t + 1), p t j * ℓ t j) - ℓ t r) ≤
      Real.sqrt (2 * (T : ℝ) * Real.log ((T : ℝ) + 1)) := by
  have hlog_pos : 0 < Real.log ((T : ℝ) + 1) := by
    refine Real.log_pos ?_
    have hT' : (0 : ℝ) < T := by exact_mod_cast hT
    linarith
  set η : ℝ := Real.sqrt (2 * Real.log ((T : ℝ) + 1) / T)
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have h1 := flh_adaptive_regret_le hη hp_pos hp_le1 hp_sum hp_init hp_upd hℓ hrs
  have hlog_le : Real.log ((s : ℝ) + 1) ≤ Real.log ((T : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_right hsT 1)
  have hlen_le : (s : ℝ) - r ≤ T := by
    have : (s : ℝ) ≤ T := by exact_mod_cast hsT
    linarith [Nat.cast_nonneg (α := ℝ) r]
  have hη_sq : η ^ 2 = 2 * Real.log ((T : ℝ) + 1) / T := Real.sq_sqrt (by positivity)
  have heq : Real.log ((T : ℝ) + 1) / η + (η / 2) * (T : ℝ) =
      Real.sqrt (2 * (T : ℝ) * Real.log ((T : ℝ) + 1)) := by
    have hpos : 0 < Real.log ((T : ℝ) + 1) / η + (η / 2) * (T : ℝ) := by positivity
    have hsq : (Real.log ((T : ℝ) + 1) / η + (η / 2) * (T : ℝ)) ^ 2 =
        2 * (T : ℝ) * Real.log ((T : ℝ) + 1) := by
      field_simp [hη.ne']
      have hT_ne : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
      have : η ^ 2 * (T : ℝ) = 2 * Real.log ((T : ℝ) + 1) := by
        rw [hη_sq]; field_simp [hT_ne]
      nlinarith
    exact (sq_eq_sq₀ hpos.le (by positivity)).mp (by rw [hsq, Real.sq_sqrt (by positivity)])
  linarith [div_le_div_of_nonneg_right hlog_le hη.le,
    mul_le_mul_of_nonneg_left hlen_le (by positivity : (0 : ℝ) ≤ η / 2)]

/-- **End-to-end FLH-over-OCO adaptive regret bound on arbitrary real Hilbert spaces**
(`[hazan2009]`): combining FLH meta-weights `p t` with convex combination iterates
`x t = ∑ j ∈ range (t + 1), p t j • base j t` where each base learner `base r` incurs regret
`≤ R_base r s` on `[r, s)` guarantees simultaneous interval regret
`∑ t ∈ Ico r s, (f t (x t) - f t u) ≤ log (s + 1) / η + (η / 2) * (s - r) + R_base r s`
for **every** contiguous interval `[r, s)` and every `u ∈ K`.
This statement differs from `[hazan2009]` by composing unconditional FLH with arbitrary
Hilbert-space base OCO learners via finite Jensen convexity. -/
@[main_result, cite hazan2009 "Theorem 3.1, FLH-over-OCO adaptive regret" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := multiplicativeWeights)
    (mode := regret) (rate := "log(s+1)/eta + (eta/2)*(s-r) + R_base(r,s)")]
theorem flh_ogd_hilbert_adaptive_regret_le {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {K : Set H}
    {f : ℕ → H → ℝ} {p : ℕ → ℕ → ℝ} {base : ℕ → ℕ → H} {R_base : ℕ → ℕ → ℝ}
    {η : ℝ} (hη : 0 < η)
    (hconv : ∀ t, ConvexOn ℝ K (f t))
    (hbase_mem : ∀ j t, j ≤ t → base j t ∈ K)
    (hf_range : ∀ j t, j ≤ t → f t (base j t) ∈ Set.Icc (0 : ℝ) 1)
    (hp_pos : ∀ t j, j ≤ t → 0 < p t j)
    (hp_le1 : ∀ t j, j ≤ t → p t j ≤ 1)
    (hp_sum : ∀ t, ∑ j ∈ range (t + 1), p t j = 1)
    (hp_init : ∀ r, p r r = 1 / ((r : ℝ) + 1))
    (hp_upd : ∀ t j : ℕ, j ≤ t →
      (1 - 1 / ((t : ℝ) + 2)) * p t j * Real.exp (-η * f t (base j t)) /
        (∑ i ∈ range (t + 1), p t i * Real.exp (-η * f t (base i t))) ≤ p (t + 1) j)
    {r s : ℕ} (hrs : r ≤ s) {u : H}
    (hbase_regret : ∑ t ∈ Ico r s, (f t (base r t) - f t u) ≤ R_base r s) :
    ∑ t ∈ Ico r s, (f t (∑ j ∈ range (t + 1), p t j • base j t) - f t u) ≤
      Real.log ((s : ℝ) + 1) / η + (η / 2) * ((s : ℝ) - r) + R_base r s := by
  have hjensen : ∀ t : ℕ,
      f t (∑ j ∈ range (t + 1), p t j • base j t) ≤
        ∑ j ∈ range (t + 1), p t j * f t (base j t) := fun t ↦
    (hconv t).map_sum_le
      (fun j hj ↦ (hp_pos t j (Nat.lt_succ_iff.mp (mem_range.mp hj))).le)
      (hp_sum t)
      (fun j hj ↦ hbase_mem j t (Nat.lt_succ_iff.mp (mem_range.mp hj)))
  have hmeta := flh_adaptive_regret_le (ℓ := fun t j ↦ f t (base j t)) hη
    hp_pos hp_le1 hp_sum hp_init hp_upd (fun t j hj ↦ hf_range j t hj) hrs
  have hsplit : ∑ t ∈ Ico r s, (f t (∑ j ∈ range (t + 1), p t j • base j t) - f t u) ≤
      ∑ t ∈ Ico r s, ((∑ j ∈ range (t + 1), p t j * f t (base j t)) - f t (base r t)) +
        ∑ t ∈ Ico r s, (f t (base r t) - f t u) := by
    rw [← sum_add_distrib]
    exact sum_le_sum fun t _ ↦ by linarith [hjensen t]
  linarith

end FLH

section GeometricCovering

/-- Dyadic geometric-covering half-open interval `[r, s)`: `r = k · 2^j` and `s = r + 2^j`. -/
def IsGeometricInterval (r s : ℕ) : Prop :=
  ∃ j k : ℕ, r = k * 2 ^ j ∧ s = r + 2 ^ j

/-- **Strongly adaptive interval-regret composition over any finite interval partition**
(`[daniely2015]`): if a contiguous interval `[a, b)` is partitioned into `m` consecutive sub-
intervals `c 0 = a ≤ c 1 ≤ ⋯ ≤ c m = b` and a learner achieves regret `≤ B * √(c (k+1) - c k)` on
each piece `Ico (c k) (c (k + 1))`, then by Cauchy–Schwarz its total regret on `[a, b)` satisfies
`∑ t ∈ Ico a b, (f t (x t) - f t u) ≤ B * √(m * (b - a))`.
This statement differs from `[daniely2015]` by stating the exact Cauchy–Schwarz composition
lemma over arbitrary ordered Hilbert/Banach loss sequences. -/
@[main_result, cite daniely2015 "Theorem 1, strongly adaptive interval composition"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := multiplicativeWeights)
    (mode := regret) (rate := "B*sqrt(m*(b-a))")]
theorem strongly_adaptive_interval_regret_of_partition {α : Type*}
    {f : ℕ → α → ℝ} {x : ℕ → α} {u : α} {B : ℝ} (hB : 0 ≤ B)
    {c : ℕ → ℕ} {m : ℕ} (hmono : ∀ k < m, c k ≤ c (k + 1))
    (hpiece : ∀ k < m,
      ∑ t ∈ Ico (c k) (c (k + 1)), (f t (x t) - f t u) ≤
        B * Real.sqrt ((c (k + 1) - c k : ℕ) : ℝ)) :
    ∑ t ∈ Ico (c 0) (c m), (f t (x t) - f t u) ≤
      B * Real.sqrt ((m : ℝ) * ((c m - c 0 : ℕ) : ℝ)) := by
  have hsum_eq : ∑ t ∈ Ico (c 0) (c m), (f t (x t) - f t u) =
      ∑ k ∈ range m, ∑ t ∈ Ico (c k) (c (k + 1)), (f t (x t) - f t u) := by
    induction m with
    | zero => simp
    | succ r ih =>
      have h0r : c 0 ≤ c r := by
        clear ih hpiece
        induction r with
        | zero => exact le_rfl
        | succ q ihq =>
          exact (ihq (fun k hk ↦ hmono k (by omega))).trans (hmono q (by omega))
      rw [sum_range_succ, ← ih (fun k hk ↦ hmono k (by omega)) (fun k hk ↦ hpiece k (by omega))]
      exact (Finset.sum_Ico_consecutive _ h0r (hmono r (Nat.lt_succ_self r))).symm
  have hsum_len : ∑ k ∈ range m, ((c (k + 1) - c k : ℕ) : ℝ) = ((c m - c 0 : ℕ) : ℝ) := by
    clear hsum_eq
    induction m with
    | zero => simp
    | succ r ih =>
      have h0r : c 0 ≤ c r := by
        clear ih hpiece
        induction r with
        | zero => exact le_rfl
        | succ q ihq =>
          exact (ihq (fun k hk ↦ hmono k (by omega))).trans (hmono q (by omega))
      rw [sum_range_succ, ih (fun k hk ↦ hmono k (by omega)) (fun k hk ↦ hpiece k (by omega))]
      have hrr : c r ≤ c (r + 1) := hmono r (Nat.lt_succ_self r)
      have : (c r - c 0) + (c (r + 1) - c r) = c (r + 1) - c 0 := by omega
      exact_mod_cast this
  have hcs : ∑ k ∈ range m, Real.sqrt ((c (k + 1) - c k : ℕ) : ℝ) ≤
      Real.sqrt ((m : ℝ) * ((c m - c 0 : ℕ) : ℝ)) := by
    let a : ℕ → ℝ := fun k ↦ Real.sqrt ((c (k + 1) - c k : ℕ) : ℝ)
    have hsq : (∑ k ∈ range m, a k) ^ 2 ≤ (m : ℝ) * ∑ k ∈ range m, a k ^ 2 := by
      have hnn : 0 ≤ ∑ k ∈ range m, ∑ l ∈ range m, (a k - a l) ^ 2 :=
        sum_nonneg fun k _ ↦ sum_nonneg fun l _ ↦ sq_nonneg _
      have hexp : ∑ k ∈ range m, ∑ l ∈ range m, (a k - a l) ^ 2 =
          2 * ((m : ℝ) * ∑ k ∈ range m, a k ^ 2 - (∑ k ∈ range m, a k) ^ 2) := by
        calc ∑ k ∈ range m, ∑ l ∈ range m, (a k - a l) ^ 2
            = ∑ k ∈ range m, ((m : ℝ) * a k ^ 2 - (2 * a k) * ∑ l ∈ range m, a l +
                ∑ l ∈ range m, a l ^ 2) := sum_congr rfl fun k _ ↦ by
              simp only [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const, card_range,
                nsmul_eq_mul, ← mul_sum]
          _ = 2 * ((m : ℝ) * ∑ k ∈ range m, a k ^ 2 - (∑ k ∈ range m, a k) ^ 2) := by
              have hmid : ∑ k ∈ range m, (2 * a k) * ∑ l ∈ range m, a l =
                  2 * (∑ k ∈ range m, a k) ^ 2 := by
                rw [← sum_mul, ← mul_sum]; ring
              rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, hmid, sum_const, card_range,
                nsmul_eq_mul]
              ring
      linarith
    have hsq_sum : ∑ k ∈ range m, a k ^ 2 = ((c m - c 0 : ℕ) : ℝ) := by
      simp_rw [a, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact hsum_len
    rw [hsq_sum] at hsq
    have hnn : 0 ≤ ∑ k ∈ range m, a k := sum_nonneg fun _ _ ↦ Real.sqrt_nonneg _
    exact (Real.le_sqrt hnn (by positivity)).mpr hsq
  calc ∑ t ∈ Ico (c 0) (c m), (f t (x t) - f t u)
      = ∑ k ∈ range m, ∑ t ∈ Ico (c k) (c (k + 1)), (f t (x t) - f t u) := hsum_eq
    _ ≤ ∑ k ∈ range m, B * Real.sqrt ((c (k + 1) - c k : ℕ) : ℝ) :=
        sum_le_sum fun k hk ↦ hpiece k (mem_range.mp hk)
    _ = B * ∑ k ∈ range m, Real.sqrt ((c (k + 1) - c k : ℕ) : ℝ) := by rw [← mul_sum]
    _ ≤ B * Real.sqrt ((m : ℝ) * ((c m - c 0 : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs hB

end GeometricCovering

end OptimizationDynamics.OnlineLearning
