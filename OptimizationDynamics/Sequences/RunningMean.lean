/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Running means and fixed-gain filters

The stochastic-approximation recursion with gain `1/(n + 1)`,
`m_{n+1} = (1 - 1/(n + 1)) m_n + v_{n+1}/(n + 1)`, `m_0 = 0`, computes the arithmetic mean of
the observations `v 1, …, v n` exactly. With a fixed gain `λ ∈ (0, 1]` and a stationary
observation `r`, the recursion `μ ← λ r + (1 - λ) μ` (an exponentially weighted moving average)
forgets its initial value geometrically and converges to `r`.

## Main definitions

* `runningMean v n`: the recursion with gain `1/(n + 1)`.
* `ewma λ r μ₀ n`: the fixed-gain recursion.

## Main results

* `natCast_mul_runningMean`: `n · runningMean v n = ∑_{i < n} v (i + 1)`.
* `ewma_eq`, `abs_ewma_sub`, `ewma_tendsto`: closed form, error and convergence of the fixed-gain
  filter.

## References

Folklore.
-/

@[expose] public section

open Filter Topology

namespace OptimizationDynamics

/-- The running mean with gain `1/(n + 1)`: `m 0 = 0`,
`m (n + 1) = (1 - 1/(n + 1)) m n + v (n + 1)/(n + 1)`. -/
noncomputable def runningMean (v : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 - 1 / ((n : ℝ) + 1)) * runningMean v n + 1 / ((n : ℝ) + 1) * v (n + 1)

/-- **The running mean is the arithmetic mean**: `n · m n = ∑_{i < n} v (i + 1)`. -/
theorem natCast_mul_runningMean (v : ℕ → ℝ) (n : ℕ) :
    (n : ℝ) * runningMean v n = ∑ i ∈ Finset.range n, v (i + 1) := by
  induction n with
  | zero => simp [runningMean]
  | succ n ih =>
    rw [runningMean, Finset.sum_range_succ, ← ih]
    have hne : ((n : ℝ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero n
    rw [Nat.cast_succ]
    field_simp
    ring

/-- The running mean is the arithmetic mean of the first `n` observations. -/
theorem runningMean_eq_sum_div (v : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) :
    runningMean v n = (∑ i ∈ Finset.range n, v (i + 1)) / n := by
  rw [← natCast_mul_runningMean, mul_div_cancel_left₀ _ (by exact_mod_cast hn)]

/-! ### The fixed-gain filter -/

/-- `n` updates of the fixed-gain filter `μ ← λ r + (1 - λ) μ` against a stationary reward `r`,
from `μ₀` (an exponentially weighted moving average). -/
noncomputable def ewma (lam r μ₀ : ℝ) : ℕ → ℝ
  | 0 => μ₀
  | n + 1 => lam * r + (1 - lam) * ewma lam r μ₀ n

/-- The closed form: the truth plus a geometrically decaying memory of the initial value. -/
theorem ewma_eq (lam r μ₀ : ℝ) (n : ℕ) : ewma lam r μ₀ n = r + (1 - lam) ^ n * (μ₀ - r) := by
  induction n with
  | zero => simp [ewma]
  | succ n ih => rw [ewma, ih]; ring

/-- The error of the fixed-gain filter contracts by `|1 - λ|` per step. -/
theorem abs_ewma_sub (lam r μ₀ : ℝ) (n : ℕ) :
    |ewma lam r μ₀ n - r| = |1 - lam| ^ n * |μ₀ - r| := by
  rw [ewma_eq, add_sub_cancel_left, abs_mul, abs_pow]

/-- **Identification.** A tick sampled infinitely often has its belief converge to the true
reward, for every gain `λ ∈ (0, 1]` (the deployed `λ = 2/5` included). -/
theorem ewma_tendsto {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam ≤ 1) (r μ₀ : ℝ) :
    Tendsto (ewma lam r μ₀) atTop (𝓝 r) := by
  have hbase : |1 - lam| < 1 := by rw [abs_lt]; constructor <;> linarith
  have hpow : Tendsto (fun n : ℕ ↦ (1 - lam) ^ n * (μ₀ - r)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hbase).mul_const (μ₀ - r)
  have h : ewma lam r μ₀ = fun n ↦ r + (1 - lam) ^ n * (μ₀ - r) := funext (ewma_eq lam r μ₀)
  rw [h]
  simpa using hpow.const_add r

end OptimizationDynamics
