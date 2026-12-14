/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.Analysis.PSeries

/-!
# Pathwise Robbins–Siegmund recursions, budgets and vanishing residuals

Learning dynamics are often analysed through a pathwise Lyapunov recursion
`V (n + 1) + c n ≤ V n + (C (n + 1) - C n)` with a convergent compensator `C` (for instance a
martingale plus a summable error). This file collects the deterministic consequences:
convergence of `V`, summability of the decrease `c`, explicit finite-horizon budgets, best-iterate
rates for factorized decreases `c n = g n * D n` without a positive floor on the weights `g`, and
vanishing of the residual under non-summable weights (`∑ g = ∞`).

## Main results

* `OptimizationDynamics.tendsto_and_summable_of_le_add_sub`: the pathwise Robbins–Siegmund lemma.
* `OptimizationDynamics.ae_tendsto_and_summable_of_le_add_add_sub`: its almost sure form with a
  martingale-plus-error compensator.
* `OptimizationDynamics.sum_range_le_add_sub` and `OptimizationDynamics.exists_le_div_of_le_add_sub`
  give budgets and best-iterate bounds.
* `OptimizationDynamics.tendsto_zero_of_not_summable_of_summable_mul` shows that a convergent
  nonnegative residual with `∑ g n x n < ∞` and `∑ g n = ∞` tends to `0`.
* `OptimizationDynamics.eq_zero_of_not_summable_of_comparison`: the comparison version used when the
  summable quantity (a dissipation) differs from the convergent one (an energy).
* `OptimizationDynamics.not_summable_div_succ`: Robbins–Monro steps `η / (k + 1)` are not summable.

## References

* [robbins1971] for the stochastic almost-supermartingale theorem. The pathwise lemmas here
  assume convergence of the compensator directly.
* [robbins1951] for the stochastic approximation method associated with the step-size example.
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace OptimizationDynamics

/-- **Weighted best-iterate selection.** If `∑ n < N, g n D n ≤ B` with `g ≥ 0` and
`∑ n < N, g n > 0`, some `n < N` has `D n ≤ B / ∑ n < N, g n`. No positive lower bound on the
weights is needed. -/
theorem exists_le_div_of_weighted_sum_le {g D : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) {N : ℕ} {B : ℝ}
    (hsum : ∑ n ∈ range N, g n * D n ≤ B) (hpos : 0 < ∑ n ∈ range N, g n) :
    ∃ n ∈ range N, D n ≤ B / ∑ n ∈ range N, g n := by
  have hne : (range N).Nonempty := by
    rcases (range N).eq_empty_or_nonempty with h | h
    · simp [h] at hpos
    · exact h
  obtain ⟨n₀, hn₀, hmin⟩ := (range N).exists_min_image D hne
  refine ⟨n₀, hn₀, ?_⟩
  rw [le_div_iff₀ hpos]
  calc D n₀ * ∑ n ∈ range N, g n = ∑ n ∈ range N, g n * D n₀ := by rw [mul_sum]; simp [mul_comm]
    _ ≤ ∑ n ∈ range N, g n * D n :=
        sum_le_sum fun n hn ↦ mul_le_mul_of_nonneg_left (hmin n hn) (hg n)
    _ ≤ B := hsum

section Pathwise

variable {V c C : ℕ → ℝ}

/-- Telescoping a one-step decrease. -/
private theorem sum_add_le_of_succ_add_le {A B : ℕ → ℝ} (hstep : ∀ n, A (n + 1) + B n ≤ A n)
    (N : ℕ) : (∑ n ∈ range N, B n) + A N ≤ A 0 := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ]; linarith [hstep N]

/-- **Finite-horizon decrease budget**: `∑ n < N, c n ≤ V 0 + (C N - C 0)`. -/
theorem sum_range_le_add_sub (hV : ∀ n, 0 ≤ V n)
    (hstep : ∀ n, V (n + 1) + c n ≤ V n + (C (n + 1) - C n)) (N : ℕ) :
    ∑ n ∈ range N, c n ≤ V 0 + (C N - C 0) := by
  have := sum_add_le_of_succ_add_le (A := fun n ↦ V n - C n) (B := c)
    (fun n ↦ by linarith [hstep n]) N
  linarith [hV N]

/-- **Pathwise Robbins–Siegmund lemma.** If `V, c ≥ 0`,
`V (n + 1) + c n ≤ V n + (C (n + 1) - C n)` and the compensator `C` converges, then `V` converges
and `∑ c n < ∞`. -/
theorem tendsto_and_summable_of_le_add_sub (hV : ∀ n, 0 ≤ V n) (hc : ∀ n, 0 ≤ c n)
    (hstep : ∀ n, V (n + 1) + c n ≤ V n + (C (n + 1) - C n)) {L : ℝ}
    (hC : Tendsto C atTop (𝓝 L)) :
    (∃ l, Tendsto V atTop (𝓝 l)) ∧ Summable c := by
  obtain ⟨M, hM⟩ := hC.bddAbove_range
  have hCle : ∀ n, C n ≤ M := fun n ↦ hM ⟨n, rfl⟩
  have hanti : Antitone fun n ↦ V n - C n :=
    antitone_nat_of_succ_le fun n ↦ by linarith [hstep n, hc n]
  have hbdd : BddBelow (Set.range fun n ↦ V n - C n) :=
    ⟨-M, by rintro _ ⟨n, rfl⟩; linarith [hV n, hCle n]⟩
  refine ⟨⟨(⨅ n, (V n - C n)) + L, ?_⟩, ?_⟩
  · exact ((tendsto_atTop_ciInf hanti hbdd).add hC).congr fun n ↦ by ring
  · refine summable_of_sum_range_le (c := V 0 + (M - C 0)) hc fun N ↦ ?_
    linarith [sum_range_le_add_sub hV hstep N, hCle N]

/-- **Best-iterate certificate.** If the decrease factorizes as `c n = g n * D n` with
`g, D ≥ 0` and `∑ n < N, g n > 0`, some `n < N` has
`D n ≤ (V 0 + (C N - C 0)) / ∑ n < N, g n`. -/
theorem exists_le_div_of_le_add_sub {g D : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n) (hg : ∀ n, 0 ≤ g n)
    (hstep : ∀ n, V (n + 1) + g n * D n ≤ V n + (C (n + 1) - C n)) {N : ℕ}
    (hpos : 0 < ∑ n ∈ range N, g n) :
    ∃ n ∈ range N, D n ≤ (V 0 + (C N - C 0)) / ∑ n ∈ range N, g n :=
  exists_le_div_of_weighted_sum_le hg (sum_range_le_add_sub (c := fun n ↦ g n * D n) hV hstep N)
    hpos

/-- **Uniform best-iterate certificate.** If moreover the compensator is bounded above, a single
constant `K ≥ 0` works for every horizon: whenever `∑ n < N, g n > 0`, some `n < N` has
`D n ≤ K / ∑ n < N, g n`. -/
theorem exists_forall_exists_le_div {g D : ℕ → ℝ} (hV : ∀ n, 0 ≤ V n) (hg : ∀ n, 0 ≤ g n)
    (hstep : ∀ n, V (n + 1) + g n * D n ≤ V n + (C (n + 1) - C n)) {M : ℝ}
    (hM : ∀ n, C n ≤ M) :
    ∃ K, 0 ≤ K ∧ ∀ N, 0 < ∑ n ∈ range N, g n →
      ∃ n ∈ range N, D n ≤ K / ∑ n ∈ range N, g n := by
  refine ⟨V 0 + M - C 0, by linarith [hV 0, hM 0], fun N hpos ↦ ?_⟩
  obtain ⟨n, hn, hDn⟩ := exists_le_div_of_le_add_sub hV hg hstep hpos
  exact ⟨n, hn, hDn.trans (div_le_div_of_nonneg_right (by linarith [hM N]) hpos.le)⟩

end Pathwise

/-- **Almost sure pathwise Robbins–Siegmund lemma with a martingale-plus-error compensator.** If
almost surely `V, c ≥ 0`, `V (n + 1) + c n ≤ V n + e n + (M (n + 1) - M n)`, the error series
`∑ e n` converges and `M n` converges, then almost surely `V` converges and `∑ c n < ∞`. -/
theorem ae_tendsto_and_summable_of_le_add_add_sub {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {V c e M : ℕ → Ω → ℝ} (hV : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ V n ω)
    (hc : ∀ᵐ ω ∂μ, ∀ n, 0 ≤ c n ω)
    (hstep : ∀ᵐ ω ∂μ, ∀ n, V (n + 1) ω + c n ω ≤ V n ω + e n ω + (M (n + 1) ω - M n ω))
    (he : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun N ↦ ∑ n ∈ range N, e n ω) atTop (𝓝 l))
    (hM : ∀ᵐ ω ∂μ, ∃ l, Tendsto (fun n ↦ M n ω) atTop (𝓝 l)) :
    ∀ᵐ ω ∂μ, (∃ l, Tendsto (fun n ↦ V n ω) atTop (𝓝 l)) ∧ Summable fun n ↦ c n ω := by
  filter_upwards [hV, hc, hstep, he, hM] with ω hVω hcω hstepω ⟨le, hle⟩ ⟨lM, hlM⟩
  refine tendsto_and_summable_of_le_add_sub (C := fun N ↦ (∑ n ∈ range N, e n ω) + M N ω)
    hVω hcω (fun n ↦ ?_) (hle.add hlM)
  rw [sum_range_succ]
  linarith [hstepω n]

/-! ### Vanishing residuals under non-summable weights -/

/-- **No-spike principle.** If a nonnegative residual `x` converges, the weights `g ≥ 0` are not
summable and `∑ g n x n < ∞`, then `x n → 0`. -/
theorem tendsto_zero_of_not_summable_of_summable_mul {x g : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n)
    (hg : ∀ n, 0 ≤ g n) (hgs : ¬ Summable g) {L : ℝ} (hL : Tendsto x atTop (𝓝 L))
    (hsum : Summable fun n ↦ g n * x n) : Tendsto x atTop (𝓝 0) := by
  have hL0 : 0 ≤ L := ge_of_tendsto' hL hx
  suffices L = 0 by rwa [this] at hL
  by_contra hne
  have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually (Ioi_mem_nhds (half_lt_self hpos)))
  refine hgs ((summable_nat_add_iff N).mp ?_)
  refine (((summable_nat_add_iff N).mpr hsum).mul_left (2 / L)).of_nonneg_of_le
    (fun n ↦ hg (n + N)) fun n ↦ ?_
  have h := hN (n + N) (Nat.le_add_left N n)
  calc g (n + N) = 2 / L * (g (n + N) * (L / 2)) := by field_simp
    _ ≤ 2 / L * (g (n + N) * x (n + N)) := by gcongr; exact hg _

/-- **Comparison no-spike principle.** Let an energy `E n → L ≥ 0`, a dissipation `D` with
`∑ g n D n < ∞` for non-summable weights `g ≥ 0`, and suppose small dissipation forces small
energy: for every `ε > 0` there is `δ > 0` with `D n ≤ δ → E n ≤ ε`. Then `L = 0`. -/
theorem eq_zero_of_not_summable_of_comparison {E D g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n)
    (hgs : ¬ Summable g) {L : ℝ} (hL : Tendsto E atTop (𝓝 L)) (hL0 : 0 ≤ L)
    (hsum : Summable fun n ↦ g n * D n)
    (hcomp : ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧ ∀ n, D n ≤ δ → E n ≤ ε) : L = 0 := by
  by_contra hne
  have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
  obtain ⟨δ, hδ, hδE⟩ := hcomp (L / 2) (half_pos hpos)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hL.eventually (Ioi_mem_nhds (half_lt_self hpos)))
  have hD : ∀ n, δ < D (n + N) := fun n ↦ by
    by_contra h
    exact absurd (hδE _ (not_lt.mp h)) (not_le.mpr (hN (n + N) (Nat.le_add_left N n)))
  refine hgs ((summable_nat_add_iff N).mp ?_)
  refine (((summable_nat_add_iff N).mpr hsum).mul_left δ⁻¹).of_nonneg_of_le
    (fun n ↦ hg (n + N)) fun n ↦ ?_
  calc g (n + N) = δ⁻¹ * (g (n + N) * δ) := by field_simp
    _ ≤ δ⁻¹ * (g (n + N) * D (n + N)) := by gcongr; exacts [hg _, (hD n).le]

/-- **Pathwise vanishing residual.** Under the pathwise Robbins–Siegmund recursion with decrease
`g n * x n`, non-summable weights `g ≥ 0` and a convergent compensator, the residual tends to `0`.
-/
theorem tendsto_zero_of_le_add_sub {x g C : ℕ → ℝ} (hx : ∀ n, 0 ≤ x n) (hg : ∀ n, 0 ≤ g n)
    (hgs : ¬ Summable g) (hstep : ∀ n, x (n + 1) + g n * x n ≤ x n + (C (n + 1) - C n)) {L : ℝ}
    (hC : Tendsto C atTop (𝓝 L)) : Tendsto x atTop (𝓝 0) := by
  obtain ⟨⟨l, hl⟩, hsum⟩ :=
    tendsto_and_summable_of_le_add_sub hx (fun n ↦ mul_nonneg (hg n) (hx n)) hstep hC
  exact tendsto_zero_of_not_summable_of_summable_mul hx hg hgs hl hsum

/-- Constant positive weights are not summable. -/
theorem not_summable_const {a : ℝ} (ha : 0 < a) : ¬ Summable fun _ : ℕ ↦ a := fun h ↦
  ha.ne' (tendsto_nhds_unique tendsto_const_nhds h.tendsto_atTop_zero)

/-- **Robbins–Monro steps** `η / (k + 1)`, `η > 0`, are not summable. -/
theorem not_summable_div_succ {η : ℝ} (hη : 0 < η) : ¬ Summable fun k : ℕ ↦ η / (k + 1) := by
  intro h
  have h1 : Summable fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ :=
    (h.mul_left η⁻¹).congr fun k ↦ by field_simp
  have h2 : Summable fun k : ℕ ↦ (((k + 1 : ℕ) : ℝ))⁻¹ := by
    simpa only [Nat.cast_add, Nat.cast_one] using h1
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp h2)

end OptimizationDynamics
