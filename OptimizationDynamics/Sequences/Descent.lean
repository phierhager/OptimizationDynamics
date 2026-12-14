/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Descent inequalities

A *descent inequality* `V (t + 1) + a t ≤ V t + p t` says that a Lyapunov quantity `V ≥ 0`
decreases by at least the *progress* `a t ≥ 0`, up to a *perturbation* `p t`. Summing it
(telescoping) bounds the accumulated progress, and when the perturbations are summable it
gives summability of the progress and convergence of `V`: the deterministic Robbins–Siegmund
lemma. The special case `V (t + 1) ≤ V t - c a t`, `c > 0`, is the per-iteration descent of a
Lyapunov function, from which one reads off that `a t → 0` and the best-iterate rate
`min_{t < T} a t ≤ V 0 / (c T)`.

## Main results

* `sum_range_add_le_of_add_le_add`: `∑_{t < T} a t + V T ≤ V 0 + ∑_{t < T} p t`.
* `summable_of_add_le_add` and `deterministicRobbinsSiegmund_convergence`: the summability and
  convergence conclusions of deterministic Robbins–Siegmund.
* `antitone_of_le_sub_mul`, `sum_range_le_div_of_le_sub_mul`, `summable_of_le_sub_mul`,
  `tendsto_zero_of_le_sub_mul`, `exists_lt_le_div_of_le_sub_mul`: consequences of
  `V (t + 1) ≤ V t - c a t`.
* `le_div_sum_of_forall_le_add`: a last iterate that is dominated, up to a variation term, by
  every earlier iterate is bounded by the weighted average; `Antitone.le_div_of_sum_range_le`
  is the monotone case.
-/

public section

open Filter Finset Topology

namespace OptimizationDynamics

variable {V a p : ℕ → ℝ} {c : ℝ}

/-- A nonnegative sequence with a quadratic decrease has inverse-linear decay. -/
theorem le_inv_mul_of_le_sub_sq (hV : ∀ n, 0 ≤ V n) (hc : 0 < c)
    (hstep : ∀ n, V (n + 1) ≤ V n - c * (V n) ^ 2) {n : ℕ} (hn : 0 < n) :
    V n ≤ (c * (n : ℝ))⁻¹ := by
  by_cases hv : V n = 0
  · rw [hv]
    positivity
  have hvn : 0 < V n := lt_of_le_of_ne (hV n) (Ne.symm hv)
  have hanti : Antitone V := antitone_nat_of_succ_le fun i ↦
    (hstep i).trans (sub_le_self _ (mul_nonneg hc.le (sq_nonneg _)))
  have hinv (i : ℕ) (hi : i ≤ n) : (i : ℝ) * c ≤ (V i)⁻¹ := by
    induction i with
    | zero => simpa only [Nat.cast_zero, zero_mul] using inv_nonneg.mpr (hV 0)
    | succ i ih =>
      have hv₁ := hvn.trans_le (hanti hi)
      have hv₀ := hv₁.trans_le (hanti (Nat.le_succ i))
      have hnext : c ≤ (V (i + 1))⁻¹ - (V i)⁻¹ := by
        rw [inv_sub_inv hv₁.ne' hv₀.ne']
        apply (le_div_iff₀ (mul_pos hv₁ hv₀)).mpr
        nlinarith only [hstep i, mul_le_mul_of_nonneg_right (hanti (Nat.le_succ i))
          (show 0 ≤ c * V i by positivity)]
      rw [Nat.cast_succ]
      linarith only [hnext, ih (Nat.le_of_succ_le hi)]
  rw [← one_div]
  apply (le_div_iff₀ (by positivity)).mpr
  rw [mul_comm c (n : ℝ)]
  have hi : (n : ℝ) * c ≤ 1 / V n := by simpa only [one_div] using hinv n le_rfl
  have h := (le_div_iff₀ hvn).mp hi
  simpa only [mul_comm (V n) ((n : ℝ) * c)] using h

/-! ### Perturbed descent -/

/-- **Telescoping a perturbed descent inequality**: if `V (t + 1) + a t ≤ V t + p t`, then
`∑_{t < T} a t + V T ≤ V 0 + ∑_{t < T} p t`. -/
theorem sum_range_add_le_of_add_le_add (h : ∀ t, V (t + 1) + a t ≤ V t + p t) (T : ℕ) :
    ∑ t ∈ range T, a t + V T ≤ V 0 + ∑ t ∈ range T, p t := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [sum_range_succ, sum_range_succ]
    linarith [h T]

/-- The accumulated progress of a perturbed descent inequality with `V ≥ 0` is at most
`V 0 + ∑_{t < T} p t`. -/
theorem sum_range_le_add_sum_of_add_le_add (hV : ∀ t, 0 ≤ V t)
    (h : ∀ t, V (t + 1) + a t ≤ V t + p t) (T : ℕ) :
    ∑ t ∈ range T, a t ≤ V 0 + ∑ t ∈ range T, p t := by
  linarith [sum_range_add_le_of_add_le_add h T, hV T]

/-- **Deterministic Robbins–Siegmund lemma, summability**: if `V, a, p ≥ 0`,
`V (t + 1) + a t ≤ V t + p t` and `p` is summable, then `a` is summable. -/
theorem summable_of_add_le_add (hV : ∀ t, 0 ≤ V t) (ha : ∀ t, 0 ≤ a t) (hp : ∀ t, 0 ≤ p t)
    (hps : Summable p) (h : ∀ t, V (t + 1) + a t ≤ V t + p t) : Summable a :=
  summable_of_sum_range_le ha fun T ↦ (sum_range_le_add_sum_of_add_le_add hV h T).trans
    (add_le_add_right (hps.sum_le_tsum _ fun t _ ↦ hp t) _)

/-- **Deterministic Robbins–Siegmund lemma, convergence**: if `V, a, p ≥ 0`,
`V (t + 1) + a t ≤ V t + p t` and `p` is summable, then `V t` converges. -/
@[main_result, folklore]
theorem deterministicRobbinsSiegmund_convergence (hV : ∀ t, 0 ≤ V t) (ha : ∀ t, 0 ≤ a t)
    (hp : ∀ t, 0 ≤ p t) (hps : Summable p) (h : ∀ t, V (t + 1) + a t ≤ V t + p t) :
    ∃ L, Tendsto V atTop (𝓝 L) := by
  set W : ℕ → ℝ := fun n ↦ V n - ∑ t ∈ range n, p t with hW
  have hanti : Antitone W := antitone_nat_of_succ_le fun n ↦ by
    simp only [hW, sum_range_succ]
    linarith [h n, ha n]
  have hbdd : BddBelow (Set.range W) := ⟨-∑' t, p t, by
    rintro _ ⟨n, rfl⟩
    have := hps.sum_le_tsum (range n) fun t _ ↦ hp t
    simp only [hW]
    linarith [hV n]⟩
  refine ⟨(⨅ n, W n) + ∑' t, p t, ?_⟩
  have hsum := (tendsto_atTop_ciInf hanti hbdd).add hps.hasSum.tendsto_sum_nat
  refine hsum.congr fun n ↦ ?_
  simp [hW]

/-! ### Descent with a multiplicative progress term -/

/-- Under `V (t + 1) ≤ V t - c a t` with `c ≥ 0` and `a ≥ 0`, the quantity `V` is
nonincreasing. -/
theorem antitone_of_le_sub_mul (hc : 0 ≤ c) (ha : ∀ t, 0 ≤ a t)
    (h : ∀ t, V (t + 1) ≤ V t - c * a t) : Antitone V :=
  antitone_nat_of_succ_le fun n ↦ by linarith [h n, mul_nonneg hc (ha n)]

/-- Under `V (t + 1) ≤ V t - c a t`, the progress telescopes:
`c ∑_{t < T} a t ≤ V 0 - V T`. -/
theorem mul_sum_range_le_sub_of_le_sub_mul (h : ∀ t, V (t + 1) ≤ V t - c * a t) (T : ℕ) :
    c * ∑ t ∈ range T, a t ≤ V 0 - V T := by
  have := sum_range_add_le_of_add_le_add (V := V) (a := fun t ↦ c * a t) (p := 0)
    (fun t ↦ by rw [Pi.zero_apply, add_zero]; linarith [h t]) T
  rw [mul_sum]
  simp only [Pi.zero_apply, sum_const_zero, add_zero] at this
  linarith

/-- Under `V (t + 1) ≤ V t - c a t` with `c > 0` and `V ≥ 0`, the partial sums of `a` are at
most `V 0 / c`. -/
theorem sum_range_le_div_of_le_sub_mul (hc : 0 < c) (hV : ∀ t, 0 ≤ V t)
    (h : ∀ t, V (t + 1) ≤ V t - c * a t) (T : ℕ) : ∑ t ∈ range T, a t ≤ V 0 / c := by
  rw [le_div_iff₀' hc]
  linarith [mul_sum_range_le_sub_of_le_sub_mul h T, hV T]

/-- Under `V (t + 1) ≤ V t - c a t` with `c > 0` and `V, a ≥ 0`, the sequence `a` is summable. -/
theorem summable_of_le_sub_mul (hc : 0 < c) (hV : ∀ t, 0 ≤ V t) (ha : ∀ t, 0 ≤ a t)
    (h : ∀ t, V (t + 1) ≤ V t - c * a t) : Summable a :=
  summable_of_sum_range_le ha (sum_range_le_div_of_le_sub_mul hc hV h)

/-- Under `V (t + 1) ≤ V t - c a t` with `c > 0` and `V, a ≥ 0`, `∑' t, a t ≤ V 0 / c`. -/
theorem tsum_le_div_of_le_sub_mul (hc : 0 < c) (hV : ∀ t, 0 ≤ V t) (ha : ∀ t, 0 ≤ a t)
    (h : ∀ t, V (t + 1) ≤ V t - c * a t) : ∑' t, a t ≤ V 0 / c :=
  Real.tsum_le_of_sum_range_le ha (sum_range_le_div_of_le_sub_mul hc hV h)

/-- Under `V (t + 1) ≤ V t - c a t` with `c > 0` and `V, a ≥ 0`, `a t → 0`. -/
theorem tendsto_zero_of_le_sub_mul (hc : 0 < c) (hV : ∀ t, 0 ≤ V t) (ha : ∀ t, 0 ≤ a t)
    (h : ∀ t, V (t + 1) ≤ V t - c * a t) : Tendsto a atTop (𝓝 0) :=
  (summable_of_le_sub_mul hc hV ha h).tendsto_atTop_zero

/-- **Best-iterate bound**: under `V (t + 1) ≤ V t - c a t` with `c > 0` and `V ≥ 0`, for every
`T > 0` some `t < T` has `a t ≤ V 0 / (c T)`. -/
theorem exists_lt_le_div_of_le_sub_mul (hc : 0 < c) (hV : ∀ t, 0 ≤ V t)
    (h : ∀ t, V (t + 1) ≤ V t - c * a t) {T : ℕ} (hT : 0 < T) :
    ∃ t < T, a t ≤ V 0 / (c * T) := by
  have hne : (range T).Nonempty := nonempty_range_iff.mpr hT.ne'
  obtain ⟨t, ht, hle⟩ := exists_le_of_sum_le hne (f := a) (g := fun _ ↦ V 0 / (c * T)) (by
    rw [sum_const, card_range, nsmul_eq_mul, mul_div_assoc', mul_comm c,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hT.ne')]
    exact sum_range_le_div_of_le_sub_mul hc hV h T)
  exact ⟨t, mem_range.mp ht, hle⟩

/-- **Best-iterate bound**, `Finset.inf'` form: `min_{t < T} a t ≤ V 0 / (c T)`. -/
theorem inf'_range_le_div_of_le_sub_mul (hc : 0 < c) (hV : ∀ t, 0 ≤ V t)
    (h : ∀ t, V (t + 1) ≤ V t - c * a t) {T : ℕ} (hT : 0 < T) :
    (range T).inf' (nonempty_range_iff.mpr hT.ne') a ≤ V 0 / (c * T) := by
  obtain ⟨t, htT, ht⟩ := exists_lt_le_div_of_le_sub_mul hc hV h hT
  exact (inf'_le a (mem_range.mpr htT)).trans ht

/-! ### Last iterate versus average -/

/-- **Last iterate versus weighted average**: if the last term is dominated by every earlier
term up to a variation, `r T ≤ r n + e n` for `n ≤ T`, then for nonnegative weights `w` with
positive total, `r T ≤ B / ∑_{n ≤ T} w n` whenever `∑_{n ≤ T} w n (r n + e n) ≤ B`. -/
theorem le_div_sum_of_forall_le_add {w r e : ℕ → ℝ} {T : ℕ} {B : ℝ}
    (hw : ∀ n ∈ range (T + 1), 0 ≤ w n) (hcompare : ∀ n ∈ range (T + 1), r T ≤ r n + e n)
    (hsum : ∑ n ∈ range (T + 1), w n * (r n + e n) ≤ B)
    (hwpos : 0 < ∑ n ∈ range (T + 1), w n) :
    r T ≤ B / ∑ n ∈ range (T + 1), w n := by
  rw [le_div_iff₀ hwpos, mul_sum]
  refine le_trans (sum_le_sum fun n hn ↦ ?_) hsum
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (hcompare n hn) (hw n hn)

/-- **Last iterate versus average**: if `r T ≤ r n + e n` for `n ≤ T`,
`∑_{n ≤ T} r n ≤ R` and `∑_{n ≤ T} e n ≤ B`, then `r T ≤ (R + B) / (T + 1)`. -/
theorem le_add_div_of_forall_le_add {r e : ℕ → ℝ} {T : ℕ} {R B : ℝ}
    (hcompare : ∀ n ∈ range (T + 1), r T ≤ r n + e n) (hr : ∑ n ∈ range (T + 1), r n ≤ R)
    (he : ∑ n ∈ range (T + 1), e n ≤ B) : r T ≤ (R + B) / (T + 1) := by
  have := le_div_sum_of_forall_le_add (w := fun _ ↦ 1) (fun _ _ ↦ zero_le_one) hcompare
    (B := R + B) (by simpa [sum_add_distrib] using add_le_add hr he)
    (by simp only [sum_const, card_range, nsmul_eq_mul, mul_one]; positivity)
  simpa using this

/-- A nonincreasing sequence is bounded by its running average: `r T ≤ B / (T + 1)` whenever
`∑_{n ≤ T} r n ≤ B`. -/
theorem _root_.Antitone.le_div_of_sum_range_le {r : ℕ → ℝ} (hr : Antitone r) {T : ℕ} {B : ℝ}
    (hsum : ∑ n ∈ range (T + 1), r n ≤ B) : r T ≤ B / (T + 1) := by
  simpa using le_add_div_of_forall_le_add (e := 0) (B := 0)
    (fun n hn ↦ by simpa using hr (Nat.le_of_lt_succ (mem_range.mp hn))) hsum (by simp)

@[deprecated (since := "2026-12-13")]
alias exists_tendsto_of_add_le_add := OptimizationDynamics.deterministicRobbinsSiegmund_convergence

end OptimizationDynamics
