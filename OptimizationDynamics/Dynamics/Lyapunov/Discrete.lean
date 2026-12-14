/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Sequences.Recurrence
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Discrete Lyapunov recursions with weighted dissipation

Many discrete learning dynamics admit an energy `E n ≥ 0` (for instance a Bregman divergence or
Fenchel coupling to a target) satisfying the *Lyapunov recursion*

`E (n + 1) ≤ E n - w n * D n + r n`

with learning weights `w n ≥ 0`, a dissipation `D n ≥ 0` (for games, `F (x n) (x n - z)` at a
variationally stable state `z`) and remainders `r n ≥ 0` (discretization and inexactness errors).
The accumulated budget is `∑_{n < N} w n D n ≤ E 0 + ∑_{n < N} r n`
(`OptimizationDynamics.sum_range_add_le_of_add_le_add`). This file adds the consequences for the
*unweighted* dissipation under a positive lower bound `w n ≥ w₀ > 0`: summability, convergence to
`0`, best-iterate rates for detected observables, and geometric decay when the dissipation
controls the energy.

## Main results

* `summable_of_le_sub_mul_add`, `tendsto_zero_of_le_sub_mul_add`: summable remainders make the
  dissipation summable and vanishing.
* `best_iterate_bound`: best-iterate bound
  `min_{n < N} D n ≤ (E 0 + ∑_{n < N} r n) / (w₀ N)`.
* `exists_lt_le_mul_div_of_le_sub_mul_add`: the same for an observable detected by the
  dissipation.
* `geometric_decay_of_error_bound`: geometric decay of the energy when the dissipation
  dominates a quadratic error that in turn dominates the energy.
-/

public section

open Filter Finset Topology

namespace OptimizationDynamics

variable {E w D r : ℕ → ℝ} {w₀ : ℝ}

/-- **Summable dissipation.** Under the Lyapunov recursion
`E (n + 1) ≤ E n - w n D n + r n` with `E, D, r ≥ 0`, summable remainders and weights
`w n ≥ w₀ > 0`, the dissipation is summable. -/
theorem summable_of_le_sub_mul_add (hE : ∀ n, 0 ≤ E n) (hD : ∀ n, 0 ≤ D n) (hr : ∀ n, 0 ≤ r n)
    (hrs : Summable r) (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n)
    (hstep : ∀ n, E (n + 1) ≤ E n - w n * D n + r n) : Summable D := by
  have hwD : Summable fun n ↦ w n * D n :=
    summable_of_add_le_add hE (fun n ↦ mul_nonneg (hw₀.le.trans (hw n)) (hD n)) hr hrs
      fun n ↦ by linarith [hstep n]
  refine (hwD.mul_left w₀⁻¹).of_nonneg_of_le hD fun n ↦ ?_
  rw [le_inv_mul_iff₀ hw₀]
  exact mul_le_mul_of_nonneg_right (hw n) (hD n)

/-- **Vanishing dissipation.** Under the hypotheses of `summable_of_le_sub_mul_add`,
`D n → 0`. -/
theorem tendsto_zero_of_le_sub_mul_add (hE : ∀ n, 0 ≤ E n) (hD : ∀ n, 0 ≤ D n)
    (hr : ∀ n, 0 ≤ r n) (hrs : Summable r) (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n)
    (hstep : ∀ n, E (n + 1) ≤ E n - w n * D n + r n) : Tendsto D atTop (𝓝 0) :=
  (summable_of_le_sub_mul_add hE hD hr hrs hw₀ hw hstep).tendsto_atTop_zero

/-- **Best-iterate bound.** Under the Lyapunov recursion with `E, D ≥ 0` and `w n ≥ w₀ > 0`, for
every `N > 0` some `n < N` has `D n ≤ (E 0 + ∑_{k < N} r k) / (w₀ N)`. -/
@[main_result, folklore]
theorem best_iterate_bound (hE : ∀ n, 0 ≤ E n) (hD : ∀ n, 0 ≤ D n)
    (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n) (hstep : ∀ n, E (n + 1) ≤ E n - w n * D n + r n)
    {N : ℕ} (hN : 0 < N) : ∃ n < N, D n ≤ (E 0 + ∑ k ∈ range N, r k) / (w₀ * N) := by
  have hbudget := sum_range_le_add_sum_of_add_le_add (a := fun n ↦ w n * D n) (p := r) hE
    (fun n ↦ by linarith [hstep n]) N
  have hsum : w₀ * ∑ n ∈ range N, D n ≤ E 0 + ∑ k ∈ range N, r k := by
    rw [mul_sum]
    exact (sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_right (hw n) (hD n)).trans hbudget
  have hne : (range N).Nonempty := nonempty_range_iff.mpr hN.ne'
  obtain ⟨n, hn, hmin⟩ := (range N).exists_min_image D hne
  refine ⟨n, mem_range.mp hn, ?_⟩
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [le_div_iff₀ (mul_pos hw₀ hNpos)]
  calc D n * (w₀ * N) = w₀ * ∑ _k ∈ range N, D n := by
        rw [sum_const, card_range, nsmul_eq_mul]
        ring
    _ ≤ w₀ * ∑ k ∈ range N, D k :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun k hk ↦ hmin k hk) hw₀.le
    _ ≤ _ := hsum

/-- **Best-iterate bound for a detected observable.** If an observable is detected by the
dissipation, `o n ≤ K * D n` with `K ≥ 0`, then for every `N > 0` some `n < N` has
`o n ≤ K (E 0 + ∑_{k < N} r k) / (w₀ N)`. With `o n = |φ (x n)| ^ p` this is a rate for a selected
observable `φ` without any coercivity of the energy. -/
theorem exists_lt_le_mul_div_of_le_sub_mul_add {o : ℕ → ℝ} {K : ℝ} (hK : 0 ≤ K)
    (hE : ∀ n, 0 ≤ E n) (hD : ∀ n, 0 ≤ D n) (hw₀ : 0 < w₀) (hw : ∀ n, w₀ ≤ w n)
    (hstep : ∀ n, E (n + 1) ≤ E n - w n * D n + r n) (hdetect : ∀ n, o n ≤ K * D n) {N : ℕ}
    (hN : 0 < N) : ∃ n < N, o n ≤ K * (E 0 + ∑ k ∈ range N, r k) / (w₀ * N) := by
  obtain ⟨n, hn, hDn⟩ := best_iterate_bound hE hD hw₀ hw hstep hN
  refine ⟨n, hn, (hdetect n).trans ?_⟩
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left hDn hK

/-- **Geometric decay from a quadratic error bound.** If `E (n + 1) ≤ E n - η D n`, the dissipation
dominates a quadratic error, `c e n ^ 2 ≤ D n`, which in turn dominates the energy,
`E n ≤ C e n ^ 2`, with `η, c ≥ 0`, `C > 0` and `η c ≤ C`, then
`E n ≤ (1 - η c / C) ^ n E 0`. -/
@[main_result, folklore]
theorem geometric_decay_of_error_bound {e : ℕ → ℝ} {η c C : ℝ} (hη : 0 ≤ η) (hc : 0 ≤ c)
    (hC : 0 < C) (hq : 0 ≤ 1 - η * c / C) (hdescent : ∀ n, E (n + 1) ≤ E n - η * D n)
    (hdetect : ∀ n, c * e n ^ 2 ≤ D n) (hreverse : ∀ n, E n ≤ C * e n ^ 2) (n : ℕ) :
    E n ≤ (1 - η * c / C) ^ n * E 0 := by
  refine le_pow_mul_of_le_mul hq (fun n ↦ ?_) n
  have hDE : c / C * E n ≤ D n :=
    calc c / C * E n ≤ c / C * (C * e n ^ 2) :=
          mul_le_mul_of_nonneg_left (hreverse n) (div_nonneg hc hC.le)
      _ = c * e n ^ 2 := by field_simp
      _ ≤ D n := hdetect n
  have := mul_le_mul_of_nonneg_left hDE hη
  calc E (n + 1) ≤ E n - η * D n := hdescent n
    _ ≤ E n - η * (c / C * E n) := by linarith
    _ = (1 - η * c / C) * E n := by ring

@[deprecated (since := "2026-12-13")]
alias exists_lt_le_div_of_le_sub_mul_add := best_iterate_bound

@[deprecated (since := "2026-12-13")]
alias le_pow_mul_of_le_sub_mul_of_le_mul := geometric_decay_of_error_bound

@[deprecated (since := "2026-12-13")]
alias bestIterateBound := OptimizationDynamics.best_iterate_bound

@[deprecated (since := "2026-12-13")]
alias geometricDecay_of_errorBound := OptimizationDynamics.geometric_decay_of_error_bound

end OptimizationDynamics
