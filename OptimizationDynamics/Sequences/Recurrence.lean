/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.ODE.DiscreteGronwall
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Affine recurrence inequalities

Convergence proofs of first-order methods reduce to scalar recurrence inequalities
`u (n + 1) ≤ c n * u n + b n` for a Lyapunov quantity `u` (a distance, a divergence, an
expected gap). This file collects their explicit solutions.

## Main results

* `le_of_le_mul_add_of_mul_add_le`: the comparison principle: a solution of the recurrence
  inequality stays below every super-solution that starts above it.
* `le_pow_mul_of_le_mul`: `u (n + 1) ≤ q u n` gives `u n ≤ q ^ n u 0`.
* `le_pow_mul_add_one_sub_pow_mul`: relaxation to a fixed point `a`:
  `u (n + 1) ≤ q u n + (1 - q) a` gives `u n ≤ q ^ n u 0 + (1 - q ^ n) a`;
  `le_pow_mul_add_one_sub_pow_mul_div` is the form with a constant forcing `b`.
* `le_pow_mul_add_sum_of_le_mul_add`: the variation-of-constants formula for a variable forcing,
  and `le_pow_mul_add_tsum_of_le_mul_add` for a summable forcing.
* `sum_pow_mul_le_sum_pow_mul`: a geometrically weighted sum of terms bounded by `w` is at most
  `(∑ k < N, ρ ^ k) w`.
* `le_pow_mul_add_of_le_mul_add_pow`: the resonant case `b n ≤ B q ^ n`.
* `discrete_gronwall_const`: the discrete Grönwall inequality with constant coefficients.
* `tendsto_zero_of_le_mul_add`: a contraction with vanishing forcing tends to zero.

The general discrete Grönwall inequality is mathlib's `discrete_gronwall` and
`discrete_gronwall_prod_general`.
-/

public section

open Filter Finset Topology

namespace OptimizationDynamics

variable {u v b c : ℕ → ℝ} {q a B : ℝ}

/-- **Comparison principle** for affine recurrence inequalities: if
`u (n + 1) ≤ c n u n + b n` with `c ≥ 0`, and `v` is a super-solution,
`c n v n + b n ≤ v (n + 1)`, with `u 0 ≤ v 0`, then `u ≤ v`. -/
theorem le_of_le_mul_add_of_mul_add_le (hc : ∀ n, 0 ≤ c n)
    (hu : ∀ n, u (n + 1) ≤ c n * u n + b n) (hv : ∀ n, c n * v n + b n ≤ v (n + 1))
    (h0 : u 0 ≤ v 0) : u ≤ v := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    exact (hu n).trans <| (add_le_add_left (mul_le_mul_of_nonneg_left ih (hc n)) _).trans (hv n)

/-- **Geometric decay**: `u (n + 1) ≤ q u n` with `q ≥ 0` gives `u n ≤ q ^ n u 0`. -/
theorem le_pow_mul_of_le_mul (hq : 0 ≤ q) (h : ∀ n, u (n + 1) ≤ q * u n) (n : ℕ) :
    u n ≤ q ^ n * u 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc u (n + 1) ≤ q * u n := h n
      _ ≤ q * (q ^ n * u 0) := mul_le_mul_of_nonneg_left ih hq
      _ = q ^ (n + 1) * u 0 := by ring

/-- **Relaxation to a fixed point**: `u (n + 1) ≤ q u n + (1 - q) a` with `q ≥ 0` gives
`u n ≤ q ^ n u 0 + (1 - q ^ n) a`. Equivalently `u n - a ≤ q ^ n (u 0 - a)`. -/
theorem le_pow_mul_add_one_sub_pow_mul (hq : 0 ≤ q) (h : ∀ n, u (n + 1) ≤ q * u n + (1 - q) * a)
    (n : ℕ) : u n ≤ q ^ n * u 0 + (1 - q ^ n) * a := by
  have := le_pow_mul_of_le_mul (u := fun n ↦ u n - a) hq (fun n ↦ by linarith [h n]) n
  linarith

/-- **Constant forcing**: `u (n + 1) ≤ q u n + b` with `0 ≤ q < 1` gives the geometric transient
plus the stationary floor, `u n ≤ q ^ n u 0 + (1 - q ^ n) b / (1 - q)`. -/
theorem le_pow_mul_add_one_sub_pow_mul_div (hq : 0 ≤ q) (hq1 : q < 1) {b : ℝ}
    (h : ∀ n, u (n + 1) ≤ q * u n + b) (n : ℕ) :
    u n ≤ q ^ n * u 0 + (1 - q ^ n) * (b / (1 - q)) :=
  le_pow_mul_add_one_sub_pow_mul hq (fun n ↦ by
    rw [mul_div_cancel₀ _ (sub_ne_zero.mpr hq1.ne')]; exact h n) n

/-- **Variation of constants**: `u (n + 1) ≤ q u n + b n` with `q ≥ 0` gives
`u n ≤ q ^ n u 0 + ∑_{k < n} q ^ (n - (k + 1)) b k`. -/
theorem le_pow_mul_add_sum_of_le_mul_add (hq : 0 ≤ q) (h : ∀ n, u (n + 1) ≤ q * u n + b n)
    (n : ℕ) : u n ≤ q ^ n * u 0 + ∑ k ∈ range n, q ^ (n - (k + 1)) * b k := by
  have := discrete_gronwall_prod_general (n₀ := 0) (u := u) (b := b) (c := fun _ ↦ q)
    (fun k _ ↦ h k) (fun _ _ ↦ hq) (Nat.zero_le n)
  simpa [prod_const, Nat.card_Ico, mul_comm, Nat.Ico_zero_eq_range] using this

/-- A geometrically weighted sum of terms bounded by `w` is at most `(∑ k < N, ρ ^ k) w`. -/
theorem sum_pow_mul_le_sum_pow_mul {ρ w : ℝ} (hρ : 0 ≤ ρ) {N : ℕ} {f : ℕ → ℝ}
    (hf : ∀ k < N, f k ≤ w) :
    ∑ k ∈ range N, ρ ^ (N - (k + 1)) * f k ≤ (∑ k ∈ range N, ρ ^ k) * w := by
  calc ∑ k ∈ range N, ρ ^ (N - (k + 1)) * f k ≤ ∑ k ∈ range N, ρ ^ (N - (k + 1)) * w :=
        sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left (hf k (mem_range.mp hk)) (pow_nonneg hρ _)
    _ = (∑ k ∈ range N, ρ ^ k) * w := by
        rw [← sum_mul]
        congr 1
        rw [← sum_range_reflect (fun k ↦ ρ ^ k) N]
        refine sum_congr rfl fun k _ ↦ ?_
        congr 1
        omega

/-- **Summable forcing**: `u (n + 1) ≤ q u n + b n` with `0 ≤ q ≤ 1` and a summable nonnegative
forcing gives `u n ≤ q ^ n u 0 + ∑' k, b k`. -/
theorem le_pow_mul_add_tsum_of_le_mul_add (hq : 0 ≤ q) (hq1 : q ≤ 1) (hb : ∀ n, 0 ≤ b n)
    (hsum : Summable b) (h : ∀ n, u (n + 1) ≤ q * u n + b n) (n : ℕ) :
    u n ≤ q ^ n * u 0 + ∑' k, b k := by
  refine (le_pow_mul_add_sum_of_le_mul_add hq h n).trans (add_le_add_right ?_ _)
  calc ∑ k ∈ range n, q ^ (n - (k + 1)) * b k ≤ ∑ k ∈ range n, b k :=
        sum_le_sum fun k _ ↦ mul_le_of_le_one_left (hb k) (pow_le_one₀ hq hq1)
    _ ≤ ∑' k, b k := hsum.sum_le_tsum _ fun k _ ↦ hb k

/-- **Resonant forcing**: if the forcing decays at the contraction rate, `b n ≤ B q ^ n`, then
`u (n + 1) ≤ q u n + b n` with `q > 0` gives `u n ≤ q ^ n (u 0 + n B / q)`. -/
theorem le_pow_mul_add_of_le_mul_add_pow (hq : 0 < q) (h : ∀ n, u (n + 1) ≤ q * u n + b n)
    (hb : ∀ n, b n ≤ B * q ^ n) (n : ℕ) : u n ≤ q ^ n * (u 0 + n * B / q) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc u (n + 1) ≤ q * u n + b n := h n
      _ ≤ q * (q ^ n * (u 0 + n * B / q)) + B * q ^ n :=
        add_le_add (mul_le_mul_of_nonneg_left ih hq.le) (hb n)
      _ = q ^ (n + 1) * (u 0 + ((n + 1 : ℕ) : ℝ) * B / q) := by
        push_cast
        field_simp
        ring

/-- **Discrete Grönwall inequality with constant coefficients**: if
`u (n + 1) ≤ (1 + c) u n + b` with `u 0, b, c ≥ 0`, then `u n ≤ (u 0 + n b) exp (n c)`. -/
theorem discrete_gronwall_const {c b : ℝ} (hu0 : 0 ≤ u 0) (hc : 0 ≤ c) (hb : 0 ≤ b)
    (h : ∀ n, u (n + 1) ≤ (1 + c) * u n + b) (n : ℕ) :
    u n ≤ (u 0 + n * b) * Real.exp (n * c) := by
  have := discrete_gronwall (n₀ := 0) (u := u) (b := fun _ ↦ b) (c := fun _ ↦ c) hu0
    (fun k _ ↦ h k) (fun _ _ ↦ hc) (fun _ _ ↦ hb) (Nat.zero_le n)
  simpa [Nat.card_Ico] using this

/-- **A contraction with vanishing forcing tends to zero**: if `0 ≤ u`,
`u (n + 1) ≤ q u n + b n` with `0 ≤ q < 1` and `b n → 0`, then `u n → 0`. -/
theorem tendsto_zero_of_le_mul_add (hq : 0 ≤ q) (hq1 : q < 1) (hu : ∀ n, 0 ≤ u n)
    (hb : Tendsto b atTop (𝓝 0)) (h : ∀ n, u (n + 1) ≤ q * u n + b n) :
    Tendsto u atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε' : 0 < ε * (1 - q) / 2 := by
    have : 0 < 1 - q := by linarith
    positivity
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hb _ hε'
  have hbN : ∀ n, N ≤ n → b n ≤ ε * (1 - q) / 2 := fun n hn ↦
    (le_abs_self _).trans (by simpa [Real.dist_eq] using (hN n hn).le)
  -- `u (N + k) ≤ q ^ k u N + ε / 2`
  have hind : ∀ k, u (N + k) ≤ q ^ k * u N + ε / 2 := by
    intro k
    induction k with
    | zero =>
      rw [add_zero, pow_zero, one_mul]
      linarith
    | succ k ih =>
      calc u (N + (k + 1)) ≤ q * u (N + k) + b (N + k) := h (N + k)
        _ ≤ q * (q ^ k * u N + ε / 2) + ε * (1 - q) / 2 :=
          add_le_add (mul_le_mul_of_nonneg_left ih hq) (hbN _ (Nat.le_add_right N k))
        _ = q ^ (k + 1) * u N + ε / 2 := by ring
  have hpow : Tendsto (fun k ↦ q ^ k * u N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq hq1).mul_const (u N)
  obtain ⟨K, hK⟩ := Metric.tendsto_atTop.mp hpow (ε / 2) (by positivity)
  refine ⟨N + K, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = N + k := ⟨n - N, by omega⟩
  have h1 := hind k
  have h2 := hK k (by omega)
  rw [Real.dist_eq, sub_zero] at h2 ⊢
  rw [abs_of_nonneg (hu _)]
  linarith [le_abs_self (q ^ k * u N)]

end OptimizationDynamics
