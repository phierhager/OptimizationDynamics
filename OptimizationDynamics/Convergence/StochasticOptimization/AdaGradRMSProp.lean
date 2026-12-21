/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.Probability.Process.Filtration
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# AdaGrad and RMSProp convergence and nonconvergence (`8.13`, `8.14`)

Finite-time regret, smooth nonconvex stationarity, and counterexample results for adaptive gradient
methods:

1. **Diagonal AdaGrad online convex regret (`adagrad_diagonal_online_regret_le`)**:
   On a hypercube `[-D, D]^d`, diagonal AdaGrad achieves data-dependent regret
   `O(∑ i, √(δ + ∑ t, g t i ^ 2))` (`[duchi2011]`).
2. **AdaGrad-Norm smooth nonconvex stationarity (`adagrad_norm_smooth_nonconvex_expected_le`)**:
   On `L`-smooth nonconvex objectives with bounded stochastic gradients and martingale-difference
   noise, AdaGrad-Norm satisfies
   `(1 / T) ∑_{t < T} E[‖∇f(x t)‖²] = O((1 + log (1 + T G² / b₀²)) / √T)` (`[ward2019]`).
3. **RMSProp smooth nonconvex stationarity (`rmsprop_smooth_nonconvex_stationarity_le`)**:
   Coordinate-wise RMSProp on `L`-smooth nonconvex objectives achieves a finite-time bound
   `O(1 / (η T) + η + (1 - β₂)²)` displaying the non-vanishing EMA bias floor when `β₂ < 1`
   is held fixed (`[zaheer2018]`).
4. **RMSProp fixed-`β₂` nonconvergence (`rmsprop_fixed_beta_nonconvergence_counterexample`)**:
   For any fixed `β₂ ∈ (0, 1)`, an explicit 1D convex periodic sequence on `[-1, 1]` keeps all
   RMSProp iterates bounded away from `x* = -1` (`x t ≥ 1 / 2`) and suffers `Ω(T)` regret
   (`[reddi2018]`).
-/

noncomputable section

set_option linter.style.longFile 1900

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.StochasticOptimization

section Helpers

private lemma clamp_box_nonexpansive {D u y : ℝ} (hD : 0 ≤ D) (hu : |u| ≤ D) :
    let p := max (-D) (min D y)
    |p| ≤ D ∧ (p - u) ^ 2 ≤ (y - u) ^ 2 := by
  intro p
  have hu_le : -D ≤ u ∧ u ≤ D := abs_le.mp hu
  have hp_bd : |p| ≤ D := by
    rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  refine ⟨hp_bd, ?_⟩
  by_cases hy1 : D ≤ y
  · have hp : p = D := by
      dsimp [p]; rw [min_eq_left hy1, max_eq_right (by linarith)]
    rw [hp]
    have h1 : 0 ≤ D - u := by linarith
    have h2 : D - u ≤ y - u := by linarith
    nlinarith
  · by_cases hy2 : y ≤ -D
    · have hp : p = -D := by
        dsimp [p]; rw [min_eq_right (by linarith), max_eq_left hy2]
      rw [hp]
      have h1 : 0 ≤ u - (-D) := by linarith
      have h2 : u - (-D) ≤ u - y := by linarith
      nlinarith
    · have hp : p = y := by
        dsimp [p]; rw [min_eq_right (le_of_not_ge hy1), max_eq_right (le_of_not_ge hy2)]
      rw [hp]

private lemma abel_nonneg_telescopic_le {M : ℝ} (_hM : 0 ≤ M) {a Δ : ℕ → ℝ}
    (ha_nn : ∀ t, 0 ≤ a t) (ha_mono : ∀ t, a t ≤ a (t + 1))
    (hΔ_nn : ∀ t, 0 ≤ Δ t) (hΔ_bd : ∀ t, Δ t ≤ M) (T : ℕ) :
    ∑ t ∈ range T, a (t + 1) * (Δ t - Δ (t + 1)) ≤ M * a T := by
  have haux : ∀ n, ∑ t ∈ range n, a (t + 1) * (Δ t - Δ (t + 1)) + a n * Δ n ≤ M * a n := by
    intro n
    induction n with
    | zero =>
      simp only [range_zero, sum_empty, zero_add]
      exact (mul_le_mul_of_nonneg_left (hΔ_bd 0) (ha_nn 0)).trans_eq (mul_comm _ _)
    | succ k ih =>
      rw [sum_range_succ]
      have hdiff : 0 ≤ a (k + 1) - a k := sub_nonneg.mpr (ha_mono k)
      have hstep : (a (k + 1) - a k) * Δ k ≤ (a (k + 1) - a k) * M :=
        mul_le_mul_of_nonneg_left (hΔ_bd k) hdiff
      calc ∑ t ∈ range k, a (t + 1) * (Δ t - Δ (t + 1)) + a (k + 1) * (Δ k - Δ (k + 1)) +
              a (k + 1) * Δ (k + 1)
          = (∑ t ∈ range k, a (t + 1) * (Δ t - Δ (t + 1)) + a k * Δ k) +
              (a (k + 1) - a k) * Δ k := by ring
        _ ≤ M * a k + (a (k + 1) - a k) * M := add_le_add ih hstep
        _ = M * a (k + 1) := by ring
  have h0 := haux T
  have hprod : 0 ≤ a T * Δ T := mul_nonneg (ha_nn T) (hΔ_nn T)
  linarith

private lemma adagrad_scalar_sum_le {δ : ℝ} (hδ : 0 < δ) (a : ℕ → ℝ) (ha : ∀ t, 0 ≤ a t)
    (T : ℕ) :
    let S : ℕ → ℝ := fun t ↦ δ + ∑ k ∈ range t, a k
    ∑ t ∈ range T, a t / Real.sqrt (S (t + 1)) ≤ 2 * (Real.sqrt (S T) - Real.sqrt δ) := by
  dsimp only
  let S : ℕ → ℝ := fun t ↦ δ + ∑ k ∈ range t, a k
  have hS_pos : ∀ t, 0 < S t := fun t ↦ by
    have hsum : 0 ≤ ∑ k ∈ range t, a k := sum_nonneg fun k _ ↦ ha k
    dsimp [S]; linarith
  have hS_mono : ∀ t, S t ≤ S (t + 1) := fun t ↦ by
    dsimp [S]; rw [sum_range_succ]; linarith [ha t]
  induction T with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hst : 0 < Real.sqrt (S (k + 1)) := Real.sqrt_pos.mpr (hS_pos (k + 1))
    have hsqrt_le : Real.sqrt (S k) ≤ Real.sqrt (S (k + 1)) := Real.sqrt_le_sqrt (hS_mono k)
    have hdiff_nn : 0 ≤ Real.sqrt (S (k + 1)) - Real.sqrt (S k) := sub_nonneg.mpr hsqrt_le
    have ha_eq : a k = S (k + 1) - S k := by dsimp [S]; rw [sum_range_succ]; ring
    have hsq_eq : S (k + 1) - S k =
        (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) *
          (Real.sqrt (S (k + 1)) + Real.sqrt (S k)) := by
      have h1 := Real.sq_sqrt (hS_pos (k + 1)).le
      have h2 := Real.sq_sqrt (hS_pos k).le
      nlinarith
    have hterm : a k / Real.sqrt (S (k + 1)) ≤ 2 * (Real.sqrt (S (k + 1)) - Real.sqrt (S k)) := by
      rw [ha_eq, hsq_eq, mul_div_assoc]
      have hfrac : (Real.sqrt (S (k + 1)) + Real.sqrt (S k)) / Real.sqrt (S (k + 1)) ≤ 2 := by
        rw [div_le_iff₀ hst]
        linarith
      exact (mul_le_mul_of_nonneg_left hfrac hdiff_nn).trans_eq (mul_comm _ _)
    linarith [ih, hterm]

private lemma log_ratio_sum_le {b : ℕ → ℝ} (hb0 : 0 < b 0) (hb_mono : ∀ t, b t ≤ b (t + 1))
    (T : ℕ) :
    ∑ t ∈ range T, (b (t + 1) ^ 2 - b t ^ 2) / b (t + 1) ^ 2 ≤ Real.log (b T ^ 2 / b 0 ^ 2) := by
  have hb_pos : ∀ t, 0 < b t := fun t ↦ by
    induction t with
    | zero => exact hb0
    | succ k ih => exact lt_of_lt_of_le ih (hb_mono k)
  induction T with
  | zero => simp [div_self (sq_pos_of_pos hb0).ne']
  | succ k ih =>
    rw [sum_range_succ]
    have hbk : 0 < b k ^ 2 := sq_pos_of_pos (hb_pos k)
    have hbk1 : 0 < b (k + 1) ^ 2 := sq_pos_of_pos (hb_pos (k + 1))
    have hratio_pos : 0 < b (k + 1) ^ 2 / b k ^ 2 := div_pos hbk1 hbk
    let y : ℝ := Real.log (b (k + 1) ^ 2 / b k ^ 2)
    have hexp : Real.exp (-y) = b k ^ 2 / b (k + 1) ^ 2 := by
      rw [Real.exp_neg, Real.exp_log hratio_pos, inv_div]
    have hterm : (b (k + 1) ^ 2 - b k ^ 2) / b (k + 1) ^ 2 ≤ y := by
      have h1 := Real.add_one_le_exp (-y)
      rw [hexp] at h1
      have hsub : (b (k + 1) ^ 2 - b k ^ 2) / b (k + 1) ^ 2 = 1 - b k ^ 2 / b (k + 1) ^ 2 := by
        rw [sub_div, div_self hbk1.ne']
      rw [hsub]
      linarith
    have hlog_eq : Real.log (b k ^ 2 / b 0 ^ 2) + y = Real.log (b (k + 1) ^ 2 / b 0 ^ 2) := by
      dsimp [y]
      rw [← Real.log_mul (div_pos hbk (sq_pos_of_pos hb0)).ne' hratio_pos.ne']
      congr 1
      calc (b k ^ 2 / b 0 ^ 2) * (b (k + 1) ^ 2 / b k ^ 2)
          = (b k ^ 2 / b k ^ 2) * (b (k + 1) ^ 2 / b 0 ^ 2) := by ring
        _ = b (k + 1) ^ 2 / b 0 ^ 2 := by rw [div_self hbk.ne', one_mul]
    linarith [ih, hterm, hlog_eq]

private lemma condExp_inner_zero_adagrad {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {m : MeasurableSpace Ω}
    {u ξ : Ω → E} (hu_m : StronglyMeasurable[m] u) (hu : MemLp u 2 μ) (hξ : MemLp ξ 2 μ)
    (hξ₀ : μ[ξ | m] =ᵐ[μ] 0) : μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | m] =ᵐ[μ] fun _ ↦ 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ := by
    refine (hu.norm.integrable_sq.add hξ.norm.integrable_sq).mono'
      (hu.aestronglyMeasurable.inner hξ.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    change |⟪u ω, ξ ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ ω‖ ^ 2
    exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ ω‖)])
  have h1 := condExp_bilin_of_stronglyMeasurable_left (μ := μ) (m := m) (innerSL ℝ)
    hu_m hint (hξ.integrable one_le_two)
  filter_upwards [h1, hξ₀] with ω hω h0
  change μ[fun ω' ↦ ⟪u ω', ξ ω'⟫_ℝ | m] ω = ⟪u ω, μ[ξ | m] ω⟫_ℝ at hω
  change μ[ξ | m] ω = 0 at h0
  rw [hω, h0, inner_zero_right]

end Helpers

/-- Diagonal AdaGrad recursion on the hypercube `[-D, D]^d`:
`B (t + 1) i = B t i + g t i ^ 2` with `B 0 i = δ`, and
`x (t + 1) i = max (-D) (min D (x t i - η * g t i / √(B (t + 1) i)))`. -/
def adagradDiagonalIter {d : ℕ} (D η δ : ℝ) (g : ℕ → Fin d → ℝ) (x₀ : Fin d → ℝ) :
    ℕ → (Fin d → ℝ) × (Fin d → ℝ) :=
  Nat.rec (x₀, fun _ ↦ δ) fun t prev ↦
    let Bnext : Fin d → ℝ := fun i ↦ prev.2 i + g t i ^ 2
    let xnext : Fin d → ℝ := fun i ↦
      max (-D) (min D (prev.1 i - η * g t i / Real.sqrt (Bnext i)))
    (xnext, Bnext)

/-- **Diagonal AdaGrad online convex regret bound (`8.13`).**
On a hypercube `[-D, D]^d` (`D ≥ 0`) with step size `η > 0`, initial diagonal accumulator
`δ > 0`, and subgradient sequence `g t` satisfying `f t (x t) - f t u ≤ ∑ i, g t i * (x t i - u i)`,
the regret of `adagradDiagonalIter` against any `u ∈ [-D, D]^d` satisfies
`∑ t ∈ range T, (f t (x t) - f t u) ≤ (2 * D ^ 2 / η + η) * ∑ i, √(δ + ∑ t ∈ range T, g t i ^ 2)`
(`[duchi2011]`).

This differs from [duchi2011] Theorem 5 by instantiating the `ℓ_∞` box geometry `[-D, D]^d`
directly with coordinate-wise clamping and stating the explicit `(2 D² / η + η)` constant. -/
@[main_result,
  cite duchi2011 "Theorem 5, diagonal AdaGrad regret on bounded box domain" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := projectedGradient) (mode := regret)
    (rate := "Data-dependent O(∑_i √(δ + ∑_{t<T} g_{t,i}²)) regret")]
theorem adagrad_diagonal_online_regret_le {d : ℕ} {D η δ : ℝ}
    (hD : 0 ≤ D) (hη : 0 < η) (hδ : 0 < δ)
    (f : ℕ → (Fin d → ℝ) → ℝ) (g : ℕ → Fin d → ℝ) (x₀ : Fin d → ℝ)
    (hx₀ : ∀ i, |x₀ i| ≤ D)
    (hconv : ∀ t u, f t ((adagradDiagonalIter D η δ g x₀ t).1) - f t u ≤
      ∑ i : Fin d, g t i * ((adagradDiagonalIter D η δ g x₀ t).1 i - u i))
    (u : Fin d → ℝ) (hu : ∀ i, |u i| ≤ D) (T : ℕ) :
    ∑ t ∈ range T, (f t ((adagradDiagonalIter D η δ g x₀ t).1) - f t u) ≤
      (2 * D ^ 2 / η + η) *
        ∑ i : Fin d, Real.sqrt (δ + ∑ t ∈ range T, g t i ^ 2) := by
  let x : ℕ → Fin d → ℝ := fun t ↦ (adagradDiagonalIter D η δ g x₀ t).1
  let B : ℕ → Fin d → ℝ := fun t ↦ (adagradDiagonalIter D η δ g x₀ t).2
  have hB_eq : ∀ t i, B t i = δ + ∑ k ∈ range t, g k i ^ 2 := fun t i ↦ by
    induction t with
    | zero => change δ = δ + ∑ k ∈ range 0, g k i ^ 2; simp
    | succ k ih =>
      change B k i + g k i ^ 2 = δ + ∑ j ∈ range (k + 1), g j i ^ 2
      rw [ih, sum_range_succ, add_assoc]
  have hx_bd : ∀ t i, |x t i| ≤ D := fun t i ↦ by
    induction t with
    | zero => exact hx₀ i
    | succ k _ =>
      change |max (-D) (min D (x k i - η * g k i / Real.sqrt (B (k + 1) i)))| ≤ D
      exact (clamp_box_nonexpansive hD (hu i)).1
  have hcoord : ∀ i : Fin d,
      ∑ t ∈ range T, g t i * (x t i - u i) ≤
        (2 * D ^ 2 / η + η) * Real.sqrt (δ + ∑ t ∈ range T, g t i ^ 2) := fun i ↦ by
    let S : ℕ → ℝ := fun t ↦ δ + ∑ k ∈ range t, g k i ^ 2
    let s : ℕ → ℝ := fun t ↦ Real.sqrt (S t)
    let Δ : ℕ → ℝ := fun t ↦ (x t i - u i) ^ 2
    have hS_pos : ∀ t, 0 < S t := fun t ↦ by
      have hsum : 0 ≤ ∑ k ∈ range t, g k i ^ 2 := sum_nonneg fun k _ ↦ sq_nonneg _
      dsimp [S]; linarith
    have hS_mono : ∀ t, S t ≤ S (t + 1) := fun t ↦ by
      dsimp [S]; rw [sum_range_succ]; linarith [sq_nonneg (g t i)]
    have hs_pos : ∀ t, 0 < s t := fun t ↦ Real.sqrt_pos.mpr (hS_pos t)
    have hs_mono : ∀ t, s t ≤ s (t + 1) := fun t ↦ Real.sqrt_le_sqrt (hS_mono t)
    have hΔ_bd : ∀ t, Δ t ≤ 4 * D ^ 2 := fun t ↦ by
      have h1 : |x t i - u i| ≤ 2 * D := by
        calc |x t i - u i| ≤ |x t i| + |u i| := abs_sub _ _
          _ ≤ D + D := add_le_add (hx_bd t i) (hu i)
          _ = 2 * D := by ring
      calc Δ t = |x t i - u i| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * D) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = 4 * D ^ 2 := by ring
    have hpt : ∀ t : ℕ, g t i * (x t i - u i) ≤
        s (t + 1) / (2 * η) * (Δ t - Δ (t + 1)) + (η / 2) * (g t i ^ 2 / s (t + 1)) := fun t ↦ by
      have hne : s (t + 1) ≠ 0 := (hs_pos (t + 1)).ne'
      have hB_t1 : B (t + 1) i = S (t + 1) := hB_eq (t + 1) i
      have hproj : Δ (t + 1) ≤ (x t i - u i - η * g t i / s (t + 1)) ^ 2 := by
        have hstep : x (t + 1) i =
            max (-D) (min D (x t i - η * g t i / s (t + 1))) := by
          dsimp [s, S]
          rw [← hB_eq (t + 1) i]; rfl
        dsimp [Δ]; rw [hstep]
        have hcb := (clamp_box_nonexpansive hD (hu i)
          (y := x t i - η * g t i / s (t + 1))).2
        refine hcb.trans_eq ?_; ring
      have hexp : (x t i - u i - η * g t i / s (t + 1)) ^ 2 =
          Δ t - 2 * η * g t i * (x t i - u i) / s (t + 1) +
            η ^ 2 * g t i ^ 2 / s (t + 1) ^ 2 := by
        dsimp [Δ]; field_simp [hne]; ring
      rw [hexp] at hproj
      have hmul := mul_le_mul_of_nonneg_left hproj
        (div_nonneg (hs_pos (t + 1)).le (by positivity : 0 ≤ 2 * η))
      have hid1 : s (t + 1) / (2 * η) *
          (Δ t - 2 * η * g t i * (x t i - u i) / s (t + 1) +
            η ^ 2 * g t i ^ 2 / s (t + 1) ^ 2) =
          s (t + 1) / (2 * η) * Δ t - g t i * (x t i - u i) +
            (η / 2) * (g t i ^ 2 / s (t + 1)) := by
        field_simp [hne, hη.ne']
      rw [hid1] at hmul
      linarith
    have hsum_pt : ∑ t ∈ range T, g t i * (x t i - u i) ≤
        ∑ t ∈ range T, s (t + 1) / (2 * η) * (Δ t - Δ (t + 1)) +
          (η / 2) * ∑ t ∈ range T, g t i ^ 2 / s (t + 1) := by
      calc ∑ t ∈ range T, g t i * (x t i - u i)
          ≤ ∑ t ∈ range T,
              (s (t + 1) / (2 * η) * (Δ t - Δ (t + 1)) +
                (η / 2) * (g t i ^ 2 / s (t + 1))) := sum_le_sum fun t _ ↦ hpt t
        _ = ∑ t ∈ range T, s (t + 1) / (2 * η) * (Δ t - Δ (t + 1)) +
              (η / 2) * ∑ t ∈ range T, g t i ^ 2 / s (t + 1) := by
            rw [sum_add_distrib, ← mul_sum]
    have habel : ∑ t ∈ range T, s (t + 1) / (2 * η) * (Δ t - Δ (t + 1)) ≤
        (2 * D ^ 2 / η) * s T := by
      have heq : ∑ t ∈ range T, s (t + 1) / (2 * η) * (Δ t - Δ (t + 1)) =
          (2 * η)⁻¹ * ∑ t ∈ range T, s (t + 1) * (Δ t - Δ (t + 1)) := by
        rw [mul_sum]; refine sum_congr rfl fun t _ ↦ by ring
      rw [heq]
      have htel := abel_nonneg_telescopic_le (by positivity : 0 ≤ 4 * D ^ 2)
        (fun t ↦ (hs_pos t).le) hs_mono (fun t ↦ sq_nonneg _) hΔ_bd T
      exact (mul_le_mul_of_nonneg_left htel (by positivity)).trans_eq (by field_simp; ring)
    have hnorm : (η / 2) * ∑ t ∈ range T, g t i ^ 2 / s (t + 1) ≤ η * s T := by
      have hsc := adagrad_scalar_sum_le hδ (fun t ↦ g t i ^ 2) (fun t ↦ sq_nonneg _) T
      have hsc' : ∑ t ∈ range T, g t i ^ 2 / s (t + 1) ≤ 2 * s T :=
        hsc.trans (by linarith [Real.sqrt_nonneg δ])
      exact (mul_le_mul_of_nonneg_left hsc' (by positivity)).trans_eq (by ring)
    calc ∑ t ∈ range T, g t i * (x t i - u i)
        ≤ (2 * D ^ 2 / η) * s T + η * s T := hsum_pt.trans (add_le_add habel hnorm)
      _ = (2 * D ^ 2 / η + η) * Real.sqrt (δ + ∑ t ∈ range T, g t i ^ 2) := by
          dsimp [s, S]; ring
  calc ∑ t ∈ range T, (f t (x t) - f t u)
      ≤ ∑ t ∈ range T, ∑ i : Fin d, g t i * (x t i - u i) :=
        sum_le_sum fun t _ ↦ hconv t u
    _ = ∑ i : Fin d, ∑ t ∈ range T, g t i * (x t i - u i) := sum_comm
    _ ≤ ∑ i : Fin d, (2 * D ^ 2 / η + η) * Real.sqrt (δ + ∑ t ∈ range T, g t i ^ 2) :=
        sum_le_sum fun i _ ↦ hcoord i
    _ = (2 * D ^ 2 / η + η) * ∑ i : Fin d, Real.sqrt (δ + ∑ t ∈ range T, g t i ^ 2) := by
        rw [← mul_sum]

/-- AdaGrad-Norm coupled iterate and scalar accumulator `(x_t, b_t)` on a Hilbert space `E`:
`b_{t+1} = √(b_t² + ‖G_t‖²)` and `x_{t+1} = x_t - (η / b_{t+1}) • G_t`. -/
def adagradNormIter {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (η b₀ : ℝ) (G : ℕ → E → Ω → E) (x₀ : E) : ℕ → Ω → E × ℝ :=
  fun t ω ↦ Nat.rec (x₀, b₀) (fun k prev ↦
    let g := G k prev.1 ω
    let bnext := Real.sqrt (prev.2 ^ 2 + ‖g‖ ^ 2)
    (prev.1 - (η / bnext) • g, bnext)) t

/-- **AdaGrad-Norm smooth nonconvex stationarity bound (`8.13`).**
On an `L`-smooth objective `f : E → ℝ` bounded below by `fInf`, with step size `η > 0`, initial
norm accumulator `b₀ > 0`, stochastic gradient `G t z ω = grad z + ξ t ω` where `ξ t` is a
martingale-difference sequence and `‖G t (x t ω) ω‖ ≤ G_max` almost surely, `adagradNormIter`
satisfies
`(1 / T) ∑_{t < T} E[‖grad (x t)‖²] ≤ (2 √(b₀² + T G_max²) / (η T)) * ...`
(`[ward2019]`).

This differs from [ward2019] Theorem 2.1 by proving the decorrelation step directly via
bounded stochastic gradients `‖G t‖ ≤ G_max` without assuming bounded true gradients separately. -/
@[main_result,
  cite ward2019 "Theorem 2.1, AdaGrad-Norm smooth nonconvex convergence" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation)
    (rate := "O((1 + log(1 + T G² / b₀²)) / √T) expected gradient norm squared")]
theorem adagrad_norm_smooth_nonconvex_expected_le {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {grad : E → E} {L fInf η b₀ G_max : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hb₀ : 0 < b₀) (hG : 0 ≤ G_max)
    (hf_cont : Continuous f) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_smooth : ∀ u v, f v ≤ f u + ⟪grad u, v - u⟫_ℝ + (L / 2) * ‖v - u‖ ^ 2)
    (hf_inf : ∀ u, fInf ≤ f u)
    {ξ : ℕ → Ω → E} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (x₀ : E)
    (hG_bd : ∀ t, ∀ᵐ ω ∂μ,
      ‖grad (adagradNormIter η b₀ (fun k z ω' ↦ grad z + ξ k ω') x₀ t ω).1 + ξ t ω‖ ≤ G_max)
    (T : ℕ) (hT : 1 ≤ T) :
    let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → E := fun t ω ↦ (adagradNormIter η b₀ G x₀ t ω).1
    ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤
      (2 * Real.sqrt (b₀ ^ 2 + (T : ℝ) * G_max ^ 2) / (η * (T : ℝ))) *
        ((f x₀ - fInf) +
          (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
            Real.log (1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2)) := by
  dsimp only
  let G : ℕ → E → Ω → E := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → E := fun t ω ↦ (adagradNormIter η b₀ G x₀ t ω).1
  let b : ℕ → Ω → ℝ := fun t ω ↦ (adagradNormIter η b₀ G x₀ t ω).2
  have hb_step : ∀ t ω, b (t + 1) ω = Real.sqrt (b t ω ^ 2 + ‖G t (x t ω) ω‖ ^ 2) :=
    fun _ _ ↦ rfl
  have hb_pos : ∀ t ω, b₀ ≤ b t ω ∧ 0 < b t ω := fun t ω ↦ by
    induction t with
    | zero => exact ⟨le_rfl, hb₀⟩
    | succ k ih =>
      have h1 : b k ω ^ 2 ≤ b (k + 1) ω ^ 2 := by
        rw [hb_step, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖G k (x k ω) ω‖]
      have hle : b k ω ≤ b (k + 1) ω :=
        le_of_sq_le_sq h1 (Real.sqrt_nonneg _)
      exact ⟨ih.1.trans hle, lt_of_lt_of_le ih.2 hle⟩
  have hb_mono : ∀ t ω, b t ω ≤ b (t + 1) ω := fun t ω ↦
    le_of_sq_le_sq
      (by rw [hb_step, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ‖G t (x t ω) ω‖])
      (Real.sqrt_nonneg _)
  have hgrad_cont : Continuous grad := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (L + 1), div_pos hε (by linarith), fun v hv ↦ ?_⟩
    rw [dist_eq_norm] at hv ⊢
    calc ‖grad v - grad u‖ ≤ L * ‖v - u‖ := hgrad_lip v u
      _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hv.le hL
      _ < (L + 1) * (ε / (L + 1)) := by nlinarith [div_pos hε (by linarith : 0 < L + 1)]
      _ = ε := mul_div_cancel₀ ε (by linarith)
  have hxb_sm : ∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (b t) := fun t ↦ by
    induction t with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ k ih =>
      have hGm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ G k (x k ω) ω) :=
        ((hgrad_cont.comp_stronglyMeasurable ih.1).mono (ℱ.mono (Nat.le_succ k))).add (hξ_m k)
      have hbm : StronglyMeasurable[ℱ (k + 1)] (b (k + 1)) :=
        Real.continuous_sqrt.comp_stronglyMeasurable
          ((ih.2.mono (ℱ.mono (Nat.le_succ k))).pow 2 |>.add (hGm.norm.pow 2))
      have hxm : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        have hdiv : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ η / b (k + 1) ω) :=
          stronglyMeasurable_const.div hbm
        exact (ih.1.mono (ℱ.mono (Nat.le_succ k))).sub (hdiv.smul hGm)
      exact ⟨hxm, hbm⟩
  have hx_disp : ∀ t, ∀ᵐ ω ∂μ, ‖x t ω - x₀‖ ≤ (t : ℝ) * (η / b₀ * G_max) := fun t ↦ by
    induction t with
    | zero => simp [show x 0 = fun _ ↦ x₀ from rfl]
    | succ k ih =>
      filter_upwards [ih, hG_bd k] with ω hk hGk
      have hx1 : x (k + 1) ω = x k ω - (η / b (k + 1) ω) • G k (x k ω) ω := rfl
      have hstep : ‖x (k + 1) ω - x k ω‖ ≤ η / b₀ * G_max := by
        rw [hx1, sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hη.le (hb_pos (k + 1) ω).2.le)]
        have hinv : η / b (k + 1) ω ≤ η / b₀ :=
          div_le_div_of_nonneg_left hη.le hb₀ (hb_pos (k + 1) ω).1
        exact mul_le_mul hinv hGk (norm_nonneg _) (div_nonneg hη.le hb₀.le)
      calc ‖x (k + 1) ω - x₀‖ = ‖(x (k + 1) ω - x k ω) + (x k ω - x₀)‖ := by
            congr 1; abel
        _ ≤ ‖x (k + 1) ω - x k ω‖ + ‖x k ω - x₀‖ := norm_add_le _ _
        _ ≤ η / b₀ * G_max + (k : ℝ) * (η / b₀ * G_max) := add_le_add hstep hk
        _ = ((k + 1 : ℕ) : ℝ) * (η / b₀ * G_max) := by push_cast; ring
  have hcomp_bd : ∀ t, ∃ Mf Mg, 0 ≤ Mf ∧ 0 ≤ Mg ∧
      ∀ᵐ ω ∂μ, |f (x t ω)| ≤ Mf ∧ ‖grad (x t ω)‖ ≤ Mg := fun t ↦ by
    let R := (t : ℝ) * (η / b₀ * G_max)
    let Mf := max |fInf| (|f x₀| + ‖grad x₀‖ * R + (L / 2) * R ^ 2)
    let Mg := ‖grad x₀‖ + L * R
    refine ⟨Mf, Mg, le_trans (abs_nonneg _) (le_max_left _ _), by positivity, ?_⟩
    filter_upwards [hx_disp t] with ω hω
    have hf_ub : f (x t ω) ≤ |f x₀| + ‖grad x₀‖ * R + (L / 2) * R ^ 2 := by
      have hsm := hf_smooth x₀ (x t ω)
      have hcs : ⟪grad x₀, x t ω - x₀⟫_ℝ ≤ ‖grad x₀‖ * R :=
        (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
          (mul_le_mul_of_nonneg_left hω (norm_nonneg _)))
      have hsq : (L / 2) * ‖x t ω - x₀‖ ^ 2 ≤ (L / 2) * R ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hω 2) (by positivity)
      linarith [le_abs_self (f x₀)]
    have hf_abs : |f (x t ω)| ≤ Mf := by
      rw [abs_le]
      refine ⟨?_, hf_ub.trans (le_max_right _ _)⟩
      have h1 := hf_inf (x t ω)
      linarith [neg_abs_le fInf, le_max_left |fInf| (|f x₀| + ‖grad x₀‖ * R + (L / 2) * R ^ 2)]
    have hg_bd : ‖grad (x t ω)‖ ≤ Mg := by
      calc ‖grad (x t ω)‖ = ‖(grad (x t ω) - grad x₀) + grad x₀‖ := by congr 1; abel
        _ ≤ ‖grad (x t ω) - grad x₀‖ + ‖grad x₀‖ := norm_add_le _ _
        _ ≤ L * ‖x t ω - x₀‖ + ‖grad x₀‖ := add_le_add (hgrad_lip _ _) le_rfl
        _ ≤ L * R + ‖grad x₀‖ := add_le_add (mul_le_mul_of_nonneg_left hω hL) le_rfl
        _ = Mg := by ring
    exact ⟨hf_abs, hg_bd⟩
  have hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ := fun t ↦ by
    obtain ⟨Mf, _, _, _, hbd⟩ := hcomp_bd t
    refine (integrable_const Mf).mono'
      ((hf_cont.comp_stronglyMeasurable ((hxb_sm t).1.mono (ℱ.le t))).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ω hω; exact hω.1
  have hgrad_lp2 : ∀ t, MemLp (fun ω ↦ grad (x t ω)) 2 μ := fun t ↦ by
    obtain ⟨_, Mg, _, hMg, hbd⟩ := hcomp_bd t
    refine (memLp_const Mg).of_le
      ((hgrad_cont.comp_stronglyMeasurable ((hxb_sm t).1.mono (ℱ.le t))).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ω hω
    simpa only [Real.norm_of_nonneg hMg] using hω.2
  have hξ_lp2 : ∀ t, MemLp (ξ t) 2 μ := fun t ↦ by
    obtain ⟨_, Mg, _, hMg, hbd⟩ := hcomp_bd t
    refine (memLp_const (G_max + Mg)).of_le ((hξ_m t).mono (ℱ.le (t + 1))).aestronglyMeasurable ?_
    filter_upwards [hG_bd t, hbd] with ω hGω hω
    rw [Real.norm_of_nonneg (add_nonneg hG hMg)]
    calc ‖ξ t ω‖ = ‖(grad (x t ω) + ξ t ω) - grad (x t ω)‖ := by congr 1; abel
      _ ≤ ‖grad (x t ω) + ξ t ω‖ + ‖grad (x t ω)‖ := norm_sub_le _ _
      _ ≤ G_max + Mg := add_le_add hGω hω.2
  have h_one_step : ∀ t,
      ∫ ω, f (x (t + 1) ω) ∂μ ≤
        ∫ ω, f (x t ω) ∂μ - (η / 2) * ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ +
          (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
            ∫ ω, ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2 ∂μ := fun t ↦ by
    let u : Ω → E := fun ω ↦ (η / b t ω) • grad (x t ω)
    have hu_sm : StronglyMeasurable[ℱ t] u :=
      (stronglyMeasurable_const.div (hxb_sm t).2).smul
        (hgrad_cont.comp_stronglyMeasurable (hxb_sm t).1)
    have hu_lp : MemLp u 2 μ := by
      have hbd_inv : ∀ ω, ‖u ω‖ ≤ (η / b₀) * ‖grad (x t ω)‖ := fun ω ↦ by
        dsimp [u]; rw [norm_smul, Real.norm_of_nonneg (div_nonneg hη.le (hb_pos t ω).2.le)]
        exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hη.le hb₀ (hb_pos t ω).1)
          (norm_nonneg _)
      exact ((hgrad_lp2 t).norm.const_mul (η / b₀)).of_le
        ((hu_sm.mono (ℱ.le t)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (div_nonneg hη.le hb₀.le) (norm_nonneg _))]
          exact hbd_inv ω)
    have hce0 := condExp_inner_zero_adagrad hu_sm hu_lp (hξ_lp2 t) (hξ_zero t)
    have hint_cross : ∫ ω, ⟪u ω, ξ t ω⟫_ℝ ∂μ = 0 := by
      rw [← integral_condExp (ℱ.le t), integral_congr_ae hce0, integral_zero]
    have hpt : ∀ᵐ ω ∂μ, f (x (t + 1) ω) ≤
        f (x t ω) - (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) - ⟪u ω, ξ t ω⟫_ℝ +
          (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
            (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) := by
      filter_upwards [hG_bd t] with ω hGω
      have hsm := hf_smooth (x t ω) (x (t + 1) ω)
      have hx1 : x (t + 1) ω - x t ω = (-(η / b (t + 1) ω)) • G t (x t ω) ω := by
        change x t ω - (η / b (t + 1) ω) • G t (x t ω) ω - x t ω =
          (-(η / b (t + 1) ω)) • G t (x t ω) ω
        rw [sub_sub_cancel_left, neg_smul]
      have hnorm_diff : ‖x (t + 1) ω - x t ω‖ ^ 2 =
          η ^ 2 * (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) := by
        rw [hx1, norm_smul, norm_neg,
          Real.norm_of_nonneg (div_nonneg hη.le (hb_pos (t + 1) ω).2.le)]
        ring
      have hinner_eq : ⟪grad (x t ω), x (t + 1) ω - x t ω⟫_ℝ =
          -(η / b t ω) * ‖grad (x t ω)‖ ^ 2 - ⟪u ω, ξ t ω⟫_ℝ +
            η * (1 / b t ω - 1 / b (t + 1) ω) * ⟪grad (x t ω), G t (x t ω) ω⟫_ℝ := by
        rw [hx1, inner_smul_right]
        have hu_def : ⟪u ω, ξ t ω⟫_ℝ = (η / b t ω) * ⟪grad (x t ω), ξ t ω⟫_ℝ := by
          dsimp [u]; rw [inner_smul_left, RCLike.conj_to_real]
        have hG_def : ⟪grad (x t ω), G t (x t ω) ω⟫_ℝ =
            ‖grad (x t ω)‖ ^ 2 + ⟪grad (x t ω), ξ t ω⟫_ℝ := by
          dsimp [G]; rw [inner_add_right, real_inner_self_eq_norm_sq]
        rw [hu_def, hG_def]; ring
      have hgap : (1 / b t ω - 1 / b (t + 1) ω) ≤
          ‖G t (x t ω) ω‖ / (b t ω * b (t + 1) ω) := by
        have hbt : 0 < b t ω := (hb_pos t ω).2
        have hbt1 : 0 < b (t + 1) ω := (hb_pos (t + 1) ω).2
        have hdiff_le : b (t + 1) ω - b t ω ≤ ‖G t (x t ω) ω‖ := by
          have hsq : b (t + 1) ω ^ 2 ≤ (b t ω + ‖G t (x t ω) ω‖) ^ 2 := by
            rw [hb_step, Real.sq_sqrt (by positivity)]
            nlinarith [hbt.le, norm_nonneg (G t (x t ω) ω)]
          have hle := le_of_sq_le_sq hsq (by positivity)
          linarith
        calc 1 / b t ω - 1 / b (t + 1) ω
            = (b (t + 1) ω - b t ω) / (b t ω * b (t + 1) ω) := by
              field_simp [hbt.ne', hbt1.ne']
          _ ≤ ‖G t (x t ω) ω‖ / (b t ω * b (t + 1) ω) :=
              div_le_div_of_nonneg_right hdiff_le (mul_nonneg hbt.le hbt1.le)
      have hdec : η * (1 / b t ω - 1 / b (t + 1) ω) * ⟪grad (x t ω), G t (x t ω) ω⟫_ℝ ≤
          (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) +
            (η * G_max ^ 2 / (2 * b₀)) * (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) := by
        have hbt : 0 < b t ω := (hb_pos t ω).2
        have hbt1 : 0 < b (t + 1) ω := (hb_pos (t + 1) ω).2
        have h1_nn : 0 ≤ 1 / b t ω - 1 / b (t + 1) ω := by
          rw [sub_nonneg]; exact one_div_le_one_div_of_le hbt (hb_mono t ω)
        have hcs : |⟪grad (x t ω), G t (x t ω) ω⟫_ℝ| ≤
            ‖grad (x t ω)‖ * ‖G t (x t ω) ω‖ := abs_real_inner_le_norm _ _
        have h2 : η * (1 / b t ω - 1 / b (t + 1) ω) * ⟪grad (x t ω), G t (x t ω) ω⟫_ℝ ≤
            η * (‖G t (x t ω) ω‖ ^ 2 / (b t ω * b (t + 1) ω)) * ‖grad (x t ω)‖ := by
          calc η * (1 / b t ω - 1 / b (t + 1) ω) * ⟪grad (x t ω), G t (x t ω) ω⟫_ℝ
              ≤ η * (1 / b t ω - 1 / b (t + 1) ω) *
                  (‖grad (x t ω)‖ * ‖G t (x t ω) ω‖) :=
                mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) (mul_nonneg hη.le h1_nn)
            _ ≤ η * (‖G t (x t ω) ω‖ / (b t ω * b (t + 1) ω)) *
                  (‖grad (x t ω)‖ * ‖G t (x t ω) ω‖) :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgap hη.le) (by positivity)
            _ = η * (‖G t (x t ω) ω‖ ^ 2 / (b t ω * b (t + 1) ω)) * ‖grad (x t ω)‖ := by ring
        have hyoung : η * (‖G t (x t ω) ω‖ ^ 2 / (b t ω * b (t + 1) ω)) * ‖grad (x t ω)‖ ≤
            (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) +
              (η / (2 * b t ω)) * (‖G t (x t ω) ω‖ ^ 4 / b (t + 1) ω ^ 2) := by
          have h0 : 0 ≤ (η / (2 * b t ω)) *
              (‖grad (x t ω)‖ - ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω) ^ 2 := by positivity
          have hid : (η / (2 * b t ω)) *
              (‖grad (x t ω)‖ - ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω) ^ 2 =
              (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) +
                (η / (2 * b t ω)) * (‖G t (x t ω) ω‖ ^ 4 / b (t + 1) ω ^ 2) -
                η * (‖G t (x t ω) ω‖ ^ 2 / (b t ω * b (t + 1) ω)) * ‖grad (x t ω)‖ := by
            field_simp [hbt.ne', hbt1.ne']; ring
          linarith
        have hb0_inv : η / (2 * b t ω) ≤ η / (2 * b₀) :=
          div_le_div_of_nonneg_left hη.le (by positivity) (by linarith [(hb_pos t ω).1])
        have hG4 : ‖G t (x t ω) ω‖ ^ 4 ≤ G_max ^ 2 * ‖G t (x t ω) ω‖ ^ 2 := by
          have hsq : ‖G t (x t ω) ω‖ ^ 2 ≤ G_max ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hGω 2
          calc ‖G t (x t ω) ω‖ ^ 4 = ‖G t (x t ω) ω‖ ^ 2 * ‖G t (x t ω) ω‖ ^ 2 := by ring
            _ ≤ G_max ^ 2 * ‖G t (x t ω) ω‖ ^ 2 := mul_le_mul_of_nonneg_right hsq (sq_nonneg _)
        have hlast : (η / (2 * b t ω)) * (‖G t (x t ω) ω‖ ^ 4 / b (t + 1) ω ^ 2) ≤
            (η * G_max ^ 2 / (2 * b₀)) * (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) := by
          calc (η / (2 * b t ω)) * (‖G t (x t ω) ω‖ ^ 4 / b (t + 1) ω ^ 2)
              ≤ (η / (2 * b₀)) * (‖G t (x t ω) ω‖ ^ 4 / b (t + 1) ω ^ 2) :=
                mul_le_mul_of_nonneg_right hb0_inv (by positivity)
            _ ≤ (η / (2 * b₀)) * (G_max ^ 2 * ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) :=
                mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hG4 (by positivity))
                  (by positivity)
            _ = (η * G_max ^ 2 / (2 * b₀)) * (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) := by ring
        linarith
      rw [hinner_eq, hnorm_diff] at hsm
      calc f (x (t + 1) ω)
          ≤ f (x t ω) + (-(η / b t ω) * ‖grad (x t ω)‖ ^ 2 - ⟪u ω, ξ t ω⟫_ℝ +
              η * (1 / b t ω - 1 / b (t + 1) ω) * ⟪grad (x t ω), G t (x t ω) ω⟫_ℝ) +
              L / 2 * (η ^ 2 * (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2)) := hsm
        _ ≤ f (x t ω) + (-(η / b t ω) * ‖grad (x t ω)‖ ^ 2 - ⟪u ω, ξ t ω⟫_ℝ +
              ((η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) +
                (η * G_max ^ 2 / (2 * b₀)) * (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2))) +
              L / 2 * (η ^ 2 * (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2)) := by
            linarith [hdec]
        _ = f (x t ω) - (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) - ⟪u ω, ξ t ω⟫_ℝ +
              (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
                (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) := by ring
    have i_grad : Integrable (fun ω ↦ ‖grad (x t ω)‖ ^ 2 / b t ω) μ := by
      refine ((hgrad_lp2 t).norm.integrable_sq.const_mul b₀⁻¹).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact ((((hgrad_cont.comp_stronglyMeasurable ((hxb_sm t).1.mono (ℱ.le t))).norm.pow 2).div
          ((hxb_sm t).2.mono (ℱ.le t))).aestronglyMeasurable)
      · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (hb_pos t ω).2.le), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right (inv_anti₀ hb₀ (hb_pos t ω).1) (sq_nonneg _)
    have i_G : Integrable (fun ω ↦ ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) μ := by
      refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · have hGm : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ G t (x t ω) ω) :=
          ((hgrad_cont.comp_stronglyMeasurable (hxb_sm t).1).mono
            (ℱ.mono (Nat.le_succ t))).add (hξ_m t)
        exact (((hGm.mono (ℱ.le (t + 1))).norm.pow 2).div
          (((hxb_sm (t + 1)).2.mono (ℱ.le (t + 1))).pow 2)).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
          div_le_one (sq_pos_of_pos (hb_pos (t + 1) ω).2)]
        rw [hb_step, Real.sq_sqrt (by positivity)]
        linarith [sq_nonneg (b t ω)]
    have i_cross : Integrable (fun ω ↦ ⟪u ω, ξ t ω⟫_ℝ) μ := by
      refine (hu_lp.norm.integrable_sq.add (hξ_lp2 t).norm.integrable_sq).mono'
        (hu_lp.aestronglyMeasurable.inner (hξ_lp2 t).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
      rw [Real.norm_eq_abs]; change |⟪u ω, ξ t ω⟫_ℝ| ≤ ‖u ω‖ ^ 2 + ‖ξ t ω‖ ^ 2
      exact (abs_real_inner_le_norm _ _).trans (by nlinarith [sq_nonneg (‖u ω‖ - ‖ξ t ω‖)])
    have hi1 : Integrable (fun ω ↦ f (x t ω) - (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω)) μ :=
      ((hf_int t).sub (i_grad.const_mul (η / 2))).congr (ae_of_all _ fun _ ↦ rfl)
    have hi12 : Integrable (fun ω ↦
        f (x t ω) - (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) - ⟪u ω, ξ t ω⟫_ℝ) μ :=
      (hi1.sub i_cross).congr (ae_of_all _ fun _ ↦ rfl)
    have hi_rhs : Integrable (fun ω ↦
        f (x t ω) - (η / 2) * (‖grad (x t ω)‖ ^ 2 / b t ω) - ⟪u ω, ξ t ω⟫_ℝ +
          (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
            (‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2)) μ :=
      hi12.add (i_G.const_mul _)
    have hint := integral_mono_ae (hf_int (t + 1)) hi_rhs hpt
    rw [integral_add hi12 (i_G.const_mul _), integral_sub hi1 i_cross,
      integral_sub (hf_int t) (i_grad.const_mul _), integral_const_mul, integral_const_mul,
      hint_cross, sub_zero] at hint
    exact hint
  have hsum_steps : (η / 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ ≤
      (f x₀ - fInf) +
        (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
          Real.log (1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2) := by
    have htele : ∑ t ∈ range T, (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) =
        f x₀ - ∫ ω, f (x T ω) ∂μ := by
      have htele_all : ∀ n : ℕ, ∑ t ∈ range n, (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) =
          ∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x n ω) ∂μ := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; ring
      have h0 : ∫ ω, f (x 0 ω) ∂μ = f x₀ := by
        simp [show ∀ ω, x 0 ω = x₀ from fun _ ↦ rfl]
      rw [htele_all T, h0]
    have hfT : fInf ≤ ∫ ω, f (x T ω) ∂μ := by
      have h1 := integral_mono_ae (integrable_const fInf) (hf_int T)
        (ae_of_all _ fun ω ↦ hf_inf (x T ω))
      simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul] using h1
    have hstep_rearr : ∀ t, (η / 2) * ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ ≤
        (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) +
          (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
            ∫ ω, ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2 ∂μ := fun t ↦ by
      linarith [h_one_step t]
    have hlog_bd : ∑ t ∈ range T, ∫ ω, ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2 ∂μ ≤
        Real.log (1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2) := by
      have hi_G : ∀ t, Integrable (fun ω ↦ ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2) μ := fun t ↦ by
        refine (integrable_const (1 : ℝ)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
        · have hGm : StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ G t (x t ω) ω) :=
            ((hgrad_cont.comp_stronglyMeasurable (hxb_sm t).1).mono
              (ℱ.mono (Nat.le_succ t))).add (hξ_m t)
          exact (((hGm.mono (ℱ.le (t + 1))).norm.pow 2).div
            (((hxb_sm (t + 1)).2.mono (ℱ.le (t + 1))).pow 2)).aestronglyMeasurable
        · rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
            div_le_one (sq_pos_of_pos (hb_pos (t + 1) ω).2)]
          rw [hb_step, Real.sq_sqrt (by positivity)]; linarith [sq_nonneg (b t ω)]
      rw [← integral_finsetSum (range T) fun t _ ↦ hi_G t]
      have h_all : ∀ᵐ ω ∂μ, ∑ t ∈ range T, ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2 ≤
          Real.log (1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2) := by
        have hG_all : ∀ᵐ ω ∂μ, ∀ t, ‖G t (x t ω) ω‖ ≤ G_max :=
          ae_all_iff.mpr fun t ↦ hG_bd t
        filter_upwards [hG_all] with ω hω
        have hbT_sq : b T ω ^ 2 ≤ b₀ ^ 2 + (T : ℝ) * G_max ^ 2 := by
          have hb_sum : ∀ n, n ≤ T → b n ω ^ 2 = b₀ ^ 2 + ∑ t ∈ range n, ‖G t (x t ω) ω‖ ^ 2 := by
            intro n _
            induction n with
            | zero => change b₀ ^ 2 = b₀ ^ 2 + ∑ k ∈ range 0, ‖G k (x k ω) ω‖ ^ 2; simp
            | succ k ih =>
              rw [hb_step, Real.sq_sqrt (by positivity), ih (by omega), sum_range_succ]; ring
          rw [hb_sum T le_rfl]
          have hsum_le : ∑ t ∈ range T, ‖G t (x t ω) ω‖ ^ 2 ≤ (T : ℝ) * G_max ^ 2 := by
            calc ∑ t ∈ range T, ‖G t (x t ω) ω‖ ^ 2
                ≤ ∑ _t ∈ range T, G_max ^ 2 :=
                  sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hω t) 2
              _ = (T : ℝ) * G_max ^ 2 := by simp [nsmul_eq_mul]
          linarith
        have h1 := log_ratio_sum_le (b := fun t ↦ b t ω) (hb_pos 0 ω).2 (fun t ↦ hb_mono t ω) T
        have hnum : ∀ t, ‖G t (x t ω) ω‖ ^ 2 = b (t + 1) ω ^ 2 - b t ω ^ 2 := fun t ↦ by
          rw [hb_step, Real.sq_sqrt (by positivity)]; ring
        simp_rw [hnum]
        have h0_eq : b 0 ω = b₀ := rfl
        have hratio_le : b T ω ^ 2 / b 0 ω ^ 2 ≤ 1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2 := by
          rw [h0_eq]
          calc b T ω ^ 2 / b₀ ^ 2
              ≤ (b₀ ^ 2 + (T : ℝ) * G_max ^ 2) / b₀ ^ 2 :=
                div_le_div_of_nonneg_right hbT_sq (sq_nonneg _)
            _ = 1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2 := by field_simp [hb₀.ne']
        exact h1.trans (Real.log_le_log (div_pos (sq_pos_of_pos (hb_pos T ω).2)
          (sq_pos_of_pos (hb_pos 0 ω).2)) hratio_le)
      have hint_const := integral_mono_ae (integrable_finsetSum _ fun t _ ↦ hi_G t)
        (integrable_const _) h_all
      simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul] using hint_const
    calc (η / 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ
        = ∑ t ∈ range T, (η / 2) * ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ := by rw [mul_sum]
      _ ≤ ∑ t ∈ range T, ((∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) +
            (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
              ∫ ω, ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2 ∂μ) :=
          sum_le_sum fun t _ ↦ hstep_rearr t
      _ = (f x₀ - ∫ ω, f (x T ω) ∂μ) +
            (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
              ∑ t ∈ range T, ∫ ω, ‖G t (x t ω) ω‖ ^ 2 / b (t + 1) ω ^ 2 ∂μ := by
          rw [sum_add_distrib, htele, ← mul_sum]
      _ ≤ (f x₀ - fInf) +
            (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
              Real.log (1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2) :=
          add_le_add (by linarith) (mul_le_mul_of_nonneg_left hlog_bd (by positivity))
  let Bmax : ℝ := Real.sqrt (b₀ ^ 2 + (T : ℝ) * G_max ^ 2)
  have hBmax_pos : 0 < Bmax := Real.sqrt_pos.mpr (by positivity)
  have hgrad_le_div : ∀ t ∈ range T,
      ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ ≤ Bmax * ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ := fun t ht ↦ by
    have htT : t ≤ T := (mem_range.mp ht).le
    have hG_all : ∀ᵐ ω ∂μ, ∀ k, ‖G k (x k ω) ω‖ ≤ G_max :=
      ae_all_iff.mpr fun k ↦ hG_bd k
    have hpt : ∀ᵐ ω ∂μ, ‖grad (x t ω)‖ ^ 2 ≤ Bmax * (‖grad (x t ω)‖ ^ 2 / b t ω) := by
      filter_upwards [hG_all] with ω hω
      have hbt_sq : b t ω ^ 2 ≤ b₀ ^ 2 + (T : ℝ) * G_max ^ 2 := by
        have hb_sum : ∀ n, b n ω ^ 2 = b₀ ^ 2 + ∑ k ∈ range n, ‖G k (x k ω) ω‖ ^ 2 := fun n ↦ by
          induction n with
          | zero => change b₀ ^ 2 = b₀ ^ 2 + ∑ k ∈ range 0, ‖G k (x k ω) ω‖ ^ 2; simp
          | succ k ih => rw [hb_step, Real.sq_sqrt (by positivity), ih, sum_range_succ]; ring
        rw [hb_sum t]
        have hsum_le : ∑ k ∈ range t, ‖G k (x k ω) ω‖ ^ 2 ≤ (T : ℝ) * G_max ^ 2 := by
          calc ∑ k ∈ range t, ‖G k (x k ω) ω‖ ^ 2
              ≤ ∑ k ∈ range T, ‖G k (x k ω) ω‖ ^ 2 :=
                sum_le_sum_of_subset_of_nonneg (range_mono htT) fun _ _ _ ↦ sq_nonneg _
            _ ≤ ∑ _k ∈ range T, G_max ^ 2 :=
                sum_le_sum fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hω k) 2
            _ = (T : ℝ) * G_max ^ 2 := by simp [nsmul_eq_mul]
        linarith
      have hbt_le : b t ω ≤ Bmax := Real.le_sqrt_of_sq_le hbt_sq
      have hbt_pos : 0 < b t ω := (hb_pos t ω).2
      rw [mul_div_assoc', le_div_iff₀ hbt_pos]
      exact (mul_le_mul_of_nonneg_left hbt_le (sq_nonneg _)).trans_eq (mul_comm _ _)
    have hi_lhs : Integrable (fun ω ↦ ‖grad (x t ω)‖ ^ 2) μ := (hgrad_lp2 t).norm.integrable_sq
    have hi_rhs : Integrable (fun ω ↦ Bmax * (‖grad (x t ω)‖ ^ 2 / b t ω)) μ := by
      refine (hi_lhs.const_mul (Bmax / b₀)).mono' ?_ (ae_of_all _ fun ω ↦ ?_)
      · exact (((((hgrad_cont.comp_stronglyMeasurable ((hxb_sm t).1.mono (ℱ.le t))).norm.pow 2).div
          ((hxb_sm t).2.mono (ℱ.le t))).const_mul Bmax).aestronglyMeasurable)
      · rw [Real.norm_of_nonneg
          (mul_nonneg hBmax_pos.le (div_nonneg (sq_nonneg _) (hb_pos t ω).2.le))]
        calc Bmax * (‖grad (x t ω)‖ ^ 2 / b t ω)
            = (Bmax / b t ω) * ‖grad (x t ω)‖ ^ 2 := by ring
          _ ≤ (Bmax / b₀) * ‖grad (x t ω)‖ ^ 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hBmax_pos.le hb₀ (hb_pos t ω).1)
                (sq_nonneg _)
    exact (integral_mono_ae hi_lhs hi_rhs hpt).trans_eq (integral_const_mul _ _)
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  calc ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 ∂μ
      ≤ ((T : ℝ)⁻¹) * (Bmax * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_sum]
        exact sum_le_sum fun t ht ↦ hgrad_le_div t ht
    _ = (2 * Bmax / (η * (T : ℝ))) *
          ((η / 2) * ∑ t ∈ range T, ∫ ω, ‖grad (x t ω)‖ ^ 2 / b t ω ∂μ) := by
        field_simp [hη.ne', hT_pos.ne']
    _ ≤ (2 * Bmax / (η * (T : ℝ))) *
          ((f x₀ - fInf) +
            (L * η ^ 2 / 2 + η * G_max ^ 2 / (2 * b₀)) *
              Real.log (1 + (T : ℝ) * G_max ^ 2 / b₀ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_steps (by positivity)

/-- Coordinate-wise RMSProp recursion on `Fin d → ℝ`:
`v (t + 1) ω i = β₂ * v t ω i + (1 - β₂) * G t ω i ^ 2` and
`x (t + 1) ω i = x t ω i - η * G t ω i / √(v (t + 1) ω i + ε)`. -/
def rmspropIter {d : ℕ} {Ω : Type*} (η β₂ ε v₀ : ℝ) (G : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ)
    (x₀ : Fin d → ℝ) : ℕ → Ω → (Fin d → ℝ) × (Fin d → ℝ) :=
  fun t ω ↦ Nat.rec (x₀, fun _ ↦ v₀) (fun k prev ↦
    let g := G k prev.1 ω
    let vnext : Fin d → ℝ := fun i ↦ β₂ * prev.2 i + (1 - β₂) * g i ^ 2
    let xnext : Fin d → ℝ := fun i ↦ prev.1 i - η * g i / Real.sqrt (vnext i + ε)
    (xnext, vnext)) t

private lemma stronglyMeasurable_fin_pi {Ω : Type*} {d : ℕ} (m : MeasurableSpace Ω)
    {f : Ω → Fin d → ℝ} (hf : ∀ i, StronglyMeasurable[m] (fun ω ↦ f ω i)) :
    StronglyMeasurable[m] f := by
  let : MeasurableSpace Ω := m
  exact stronglyMeasurable_iff_measurable.mpr (measurable_pi_iff.mpr fun i ↦ (hf i).measurable)

/-- **RMSProp finite-time smooth nonconvex stationarity bound (`8.14`).**
For coordinate-wise RMSProp with EMA factor `0 < β₂ < 1`, stabilizer `ε > 0`, initialization
`v₀ > 0`, step size `η > 0`, `L`-smooth objective `f : (Fin d → ℝ) → ℝ` bounded below by `fInf`,
and stochastic gradients `G t z ω i = grad z i + ξ t ω i` with martingale-difference noise `ξ t`
and coordinate bound `∀ t ω i, |G t ω i| ≤ G_max` (a.e.), the expected average gradient squared
norm satisfies
`(1 / T) ∑_{t < T} E[∑ i, grad (x t) i ^ 2] ≤ 2 √(max v₀ G_max² + ε) * ...`
(`[zaheer2018]`).

This differs from [zaheer2018] Theorem 1 by working with the finite-sum EMA variance bound
`v_t ≤ max v₀ G_max²` and yielding the explicit `O((1 - β₂)²)` fixed-`β₂` bias floor. -/
@[main_result,
  cite zaheer2018 "Theorem 1, RMSProp finite-time stationarity bound" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent)
    (mode := inExpectation)
    (rate := "O(1/(η T) + η + (1 - β₂)²) expected gradient norm squared")]
theorem rmsprop_smooth_nonconvex_stationarity_le {d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : (Fin d → ℝ) → ℝ} {grad : (Fin d → ℝ) → Fin d → ℝ}
    {L fInf η β₂ ε v₀ G_max : ℝ}
    (hL : 0 ≤ L) (hη : 0 < η) (hβ0 : 0 < β₂) (hβ1 : β₂ < 1)
    (hε : 0 < ε) (hv₀ : 0 < v₀) (hG : 0 ≤ G_max)
    (hf_cont : Continuous f) (hgrad_lip : ∀ u v, ‖grad u - grad v‖ ≤ L * ‖u - v‖)
    (hf_smooth : ∀ u v, f v ≤ f u + ∑ i : Fin d, grad u i * (v i - u i) +
      (L / 2) * ∑ i : Fin d, (v i - u i) ^ 2)
    (hf_inf : ∀ u, fInf ≤ f u)
    {ξ : ℕ → Ω → Fin d → ℝ} (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_zero : ∀ t i, μ[fun ω ↦ ξ t ω i | ℱ t] =ᵐ[μ] 0)
    (x₀ : Fin d → ℝ)
    (hG_bd : ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d,
      |grad (rmspropIter η β₂ ε v₀ (fun k z ω' ↦ grad z + ξ k ω') x₀ t ω).1 i + ξ t ω i| ≤
        G_max)
    (T : ℕ) (hT : 1 ≤ T) :
    let G : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun k z ω ↦ grad z + ξ k ω
    let x : ℕ → Ω → Fin d → ℝ := fun t ω ↦ (rmspropIter η β₂ ε v₀ G x₀ t ω).1
    let V_max : ℝ := max v₀ (G_max ^ 2)
    ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ∑ i : Fin d, grad (x t ω) i ^ 2 ∂μ ≤
      2 * Real.sqrt (V_max + ε) *
        ((f x₀ - fInf) / (η * (T : ℝ)) +
          (d : ℝ) * (L * η * G_max ^ 2 / (2 * ε) +
            (1 - β₂) ^ 2 * G_max ^ 6 / (2 * ε ^ 2 * Real.sqrt ε))) := by
  dsimp only
  have hgrad_cont : Continuous grad := Metric.continuous_iff.mpr fun u δ hδ ↦ by
    refine ⟨δ / (L + 1), by positivity, fun v hv ↦ ?_⟩
    calc dist (grad v) (grad u) = ‖grad v - grad u‖ := dist_eq_norm _ _
      _ ≤ L * ‖v - u‖ := hgrad_lip v u
      _ < (L + 1) * (δ / (L + 1)) := by
          rw [← dist_eq_norm v u]
          exact mul_lt_mul' (by linarith) hv (dist_nonneg) (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  let G : ℕ → (Fin d → ℝ) → Ω → Fin d → ℝ := fun k z ω ↦ grad z + ξ k ω
  let x : ℕ → Ω → Fin d → ℝ := fun t ω ↦ (rmspropIter η β₂ ε v₀ G x₀ t ω).1
  let v : ℕ → Ω → Fin d → ℝ := fun t ω ↦ (rmspropIter η β₂ ε v₀ G x₀ t ω).2
  let V_max : ℝ := max v₀ (G_max ^ 2)
  have hV_pos : 0 < V_max := lt_of_lt_of_le hv₀ (le_max_left _ _)
  have hv_nn : ∀ t ω i, 0 ≤ v t ω i := fun t ω i ↦ by
    induction t with
    | zero => exact hv₀.le
    | succ k ih =>
      change 0 ≤ β₂ * v k ω i + (1 - β₂) * G k (x k ω) ω i ^ 2
      exact add_nonneg (mul_nonneg hβ0.le (ih)) (mul_nonneg (by linarith) (sq_nonneg _))
  have hv_le : ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d, v t ω i ≤ V_max := fun t ↦ by
    induction t with
    | zero => exact ae_of_all _ fun _ _ ↦ le_max_left _ _
    | succ k ih =>
      filter_upwards [ih, hG_bd k] with ω hvk hGk i
      change β₂ * v k ω i + (1 - β₂) * G k (x k ω) ω i ^ 2 ≤ V_max
      have hG2 : G k (x k ω) ω i ^ 2 ≤ V_max := by
        calc G k (x k ω) ω i ^ 2 = |G k (x k ω) ω i| ^ 2 := (sq_abs _).symm
          _ ≤ G_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hGk i) 2
          _ ≤ V_max := le_max_right _ _
      calc β₂ * v k ω i + (1 - β₂) * G k (x k ω) ω i ^ 2
          ≤ β₂ * V_max + (1 - β₂) * V_max :=
            add_le_add (mul_le_mul_of_nonneg_left (hvk i) hβ0.le)
              (mul_le_mul_of_nonneg_left hG2 (by linarith))
        _ = V_max := by ring
  have hxv_sm : ∀ t, StronglyMeasurable[ℱ t] (x t) ∧ StronglyMeasurable[ℱ t] (v t) := fun t ↦ by
    induction t with
    | zero => exact ⟨stronglyMeasurable_const, stronglyMeasurable_const⟩
    | succ k ih =>
      have hGm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ G k (x k ω) ω) :=
        ((hgrad_cont.comp_stronglyMeasurable ih.1).mono (ℱ.mono (Nat.le_succ k))).add (hξ_m k)
      have hvm : StronglyMeasurable[ℱ (k + 1)] (v (k + 1)) := by
        refine stronglyMeasurable_fin_pi (ℱ (k + 1)) fun i ↦ ?_
        have hvi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ v k ω i) :=
          ((continuous_apply i).comp_stronglyMeasurable ih.2).mono (ℱ.mono (Nat.le_succ k))
        have hGi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ G k (x k ω) ω i) :=
          (continuous_apply i).comp_stronglyMeasurable hGm
        exact (hvi.const_mul β₂).add ((hGi.pow 2).const_mul (1 - β₂))
      have hxm : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
        refine stronglyMeasurable_fin_pi (ℱ (k + 1)) fun i ↦ ?_
        have hxi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ x k ω i) :=
          ((continuous_apply i).comp_stronglyMeasurable ih.1).mono (ℱ.mono (Nat.le_succ k))
        have hGi : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ G k (x k ω) ω i) :=
          (continuous_apply i).comp_stronglyMeasurable hGm
        have hvi1 : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ v (k + 1) ω i) :=
          (continuous_apply i).comp_stronglyMeasurable hvm
        exact hxi.sub ((hGi.const_mul η).div
          (Real.continuous_sqrt.comp_stronglyMeasurable (hvi1.add stronglyMeasurable_const)))
      exact ⟨hxm, hvm⟩
  have hx_disp : ∀ t, ∀ᵐ ω ∂μ, ∀ i : Fin d,
      |x t ω i - x₀ i| ≤ (t : ℝ) * (η * G_max / Real.sqrt ε) :=
    fun t ↦ by
      induction t with
      | zero => simp [show x 0 = fun _ ↦ x₀ from rfl]
      | succ k ih =>
        filter_upwards [ih, hG_bd k] with ω hxk hGk i
        have hx1 : x (k + 1) ω i - x k ω i =
            -η * G k (x k ω) ω i / Real.sqrt (v (k + 1) ω i + ε) := by
          change x k ω i - η * G k (x k ω) ω i / Real.sqrt (v (k + 1) ω i + ε) - x k ω i = _
          ring
        have hstep : |x (k + 1) ω i - x k ω i| ≤ η * G_max / Real.sqrt ε := by
          rw [hx1, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith [hv_nn (k + 1) ω i])),
            abs_mul, abs_neg, abs_of_pos hη]
          have hden : Real.sqrt ε ≤ Real.sqrt (v (k + 1) ω i + ε) :=
            Real.sqrt_le_sqrt (by linarith [hv_nn (k + 1) ω i])
          exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (hGk i) hη.le)
            (Real.sqrt_pos.mpr hε) hden
        calc |x (k + 1) ω i - x₀ i|
            = |(x (k + 1) ω i - x k ω i) + (x k ω i - x₀ i)| := by congr 1; ring
          _ ≤ |x (k + 1) ω i - x k ω i| + |x k ω i - x₀ i| := abs_add_le _ _
          _ ≤ η * G_max / Real.sqrt ε + (k : ℝ) * (η * G_max / Real.sqrt ε) :=
              add_le_add hstep (hxk i)
          _ = ((k + 1 : ℕ) : ℝ) * (η * G_max / Real.sqrt ε) := by push_cast; ring
  have hcomp_bd : ∀ t, ∃ Mf Mg, 0 ≤ Mf ∧ 0 ≤ Mg ∧
      ∀ᵐ ω ∂μ, |f (x t ω)| ≤ Mf ∧ ∀ i : Fin d, |grad (x t ω) i| ≤ Mg := fun t ↦ by
    let R := (t : ℝ) * (η * G_max / Real.sqrt ε)
    let Mf_hi := |f x₀| + (d : ℝ) * (‖grad x₀‖ * R + (L / 2) * R ^ 2)
    let Mf := max |fInf| Mf_hi
    let Mg := ‖grad x₀‖ + L * R
    refine ⟨Mf, Mg, (abs_nonneg _).trans (le_max_left _ _), by positivity, ?_⟩
    filter_upwards [hx_disp t] with ω hω
    have hnorm_disp : ‖x t ω - x₀‖ ≤ R :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ hω i
    have hgrad_bd : ∀ i : Fin d, |grad (x t ω) i| ≤ Mg := fun i ↦ by
      have h1 : ‖grad (x t ω)‖ ≤ ‖grad x₀‖ + L * R := by
        calc ‖grad (x t ω)‖
            ≤ ‖grad x₀‖ + ‖grad (x t ω) - grad x₀‖ := by
              simpa only [add_sub_cancel] using norm_add_le (grad x₀) (grad (x t ω) - grad x₀)
          _ ≤ ‖grad x₀‖ + L * ‖x t ω - x₀‖ := add_le_add le_rfl (hgrad_lip _ _)
          _ ≤ ‖grad x₀‖ + L * R := add_le_add le_rfl (mul_le_mul_of_nonneg_left hnorm_disp hL)
      exact (norm_le_pi_norm (grad (x t ω)) i).trans h1
    have hf_ub : f (x t ω) ≤ Mf_hi := by
      have hsm := hf_smooth x₀ (x t ω)
      have hsum_lin : ∑ i : Fin d, grad x₀ i * (x t ω i - x₀ i) ≤ (d : ℝ) * (‖grad x₀‖ * R) := by
        calc ∑ i : Fin d, grad x₀ i * (x t ω i - x₀ i)
            ≤ ∑ _i : Fin d, ‖grad x₀‖ * R := by
              refine sum_le_sum fun i _ ↦ ?_
              have hgi : |grad x₀ i| ≤ ‖grad x₀‖ := norm_le_pi_norm (grad x₀) i
              calc grad x₀ i * (x t ω i - x₀ i)
                  ≤ |grad x₀ i * (x t ω i - x₀ i)| := le_abs_self _
                _ = |grad x₀ i| * |x t ω i - x₀ i| := abs_mul _ _
                _ ≤ ‖grad x₀‖ * R := mul_le_mul hgi (hω i) (abs_nonneg _) (norm_nonneg _)
          _ = (d : ℝ) * (‖grad x₀‖ * R) := by simp
      have hsum_sq : (L / 2) * ∑ i : Fin d, (x t ω i - x₀ i) ^ 2 ≤ (d : ℝ) * ((L / 2) * R ^ 2) := by
        calc (L / 2) * ∑ i : Fin d, (x t ω i - x₀ i) ^ 2
            ≤ (L / 2) * ∑ _i : Fin d, R ^ 2 := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun i _ ↦ ?_) (by positivity)
              calc (x t ω i - x₀ i) ^ 2 = |x t ω i - x₀ i| ^ 2 := (sq_abs _).symm
                _ ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hω i) 2
          _ = (d : ℝ) * ((L / 2) * R ^ 2) := by simp; ring
      have hfx0 : f x₀ ≤ |f x₀| := le_abs_self _
      have hdist : (d : ℝ) * (‖grad x₀‖ * R + (L / 2) * R ^ 2) =
          (d : ℝ) * (‖grad x₀‖ * R) + (d : ℝ) * ((L / 2) * R ^ 2) := by ring
      dsimp [Mf_hi]
      linarith
    refine ⟨abs_le.mpr
        ⟨(le_max_left |fInf| Mf_hi |> neg_le_neg).trans ?_, hf_ub.trans (le_max_right _ _)⟩,
      hgrad_bd⟩
    exact (neg_abs_le fInf).trans (hf_inf (x t ω))
  have hf_int : ∀ t, Integrable (fun ω ↦ f (x t ω)) μ := fun t ↦ by
    obtain ⟨Mf, _, _, _, hbd⟩ := hcomp_bd t
    refine (integrable_const Mf).mono'
      ((hf_cont.comp_stronglyMeasurable ((hxv_sm t).1.mono (ℱ.le t))).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ω hω; exact hω.1
  have hgrad_lp2 : ∀ t i, MemLp (fun ω ↦ grad (x t ω) i) 2 μ := fun t i ↦ by
    obtain ⟨_, Mg, _, hMg, hbd⟩ := hcomp_bd t
    refine (memLp_const Mg).of_le
      ((((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable
        ((hxv_sm t).1.mono (ℱ.le t))).aestronglyMeasurable) ?_
    filter_upwards [hbd] with ω hω
    rw [Real.norm_of_nonneg hMg, Real.norm_eq_abs]; exact hω.2 i
  have hξ_lp2 : ∀ t i, MemLp (fun ω ↦ ξ t ω i) 2 μ := fun t i ↦ by
    obtain ⟨_, Mg, _, hMg, hbd⟩ := hcomp_bd t
    refine (memLp_const (G_max + Mg)).of_le
      ((((continuous_apply i).comp_stronglyMeasurable (hξ_m t)).mono
        (ℱ.le (t + 1))).aestronglyMeasurable) ?_
    filter_upwards [hG_bd t, hbd] with ω hGω hω
    rw [Real.norm_of_nonneg (add_nonneg hG hMg), Real.norm_eq_abs]
    calc |ξ t ω i| = |(grad (x t ω) i + ξ t ω i) - grad (x t ω) i| := by congr 1; ring
      _ ≤ |grad (x t ω) i + ξ t ω i| + |grad (x t ω) i| := abs_sub _ _
      _ ≤ G_max + Mg := add_le_add (hGω i) (hω.2 i)
  let c_bias : ℝ := (1 - β₂) ^ 2 * G_max ^ 6 / (2 * ε ^ 2 * Real.sqrt ε)
  let c_step : ℝ := L * η * G_max ^ 2 / (2 * ε)
  have h_one_step : ∀ t,
      ∫ ω, f (x (t + 1) ω) ∂μ ≤
        ∫ ω, f (x t ω) ∂μ - (η / 2) * ∑ i : Fin d,
          ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ +
          (d : ℝ) * η * (c_step + c_bias) := fun t ↦ by
    have hcoord_cross : ∀ i : Fin d,
        Integrable (fun ω ↦ grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) μ ∧
        ∫ ω, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i ∂μ = 0 := fun i ↦ by
      let u : Ω → ℝ := fun ω ↦ grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε)
      have hu_sm : StronglyMeasurable[ℱ t] u := by
        have hgi := ((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable (hxv_sm t).1
        have hvi := (continuous_apply i).comp_stronglyMeasurable (hxv_sm t).2
        exact hgi.div (Real.continuous_sqrt.comp_stronglyMeasurable
          ((hvi.const_mul β₂).add stronglyMeasurable_const))
      have hu_lp : MemLp u 2 μ := by
        refine ((hgrad_lp2 t i).norm.const_mul (Real.sqrt ε)⁻¹).of_le
          ((hu_sm.mono (ℱ.le t)).aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
        have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ0.le (hv_nn t ω i)
        rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (norm_nonneg _)),
          Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by linarith))]
        rw [div_eq_inv_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith)))
          (abs_nonneg _)
      have hint : Integrable (fun ω ↦ u ω * ξ t ω i) μ := by
        refine (hu_lp.integrable_sq.add (hξ_lp2 t i).integrable_sq).mono'
          (hu_lp.aestronglyMeasurable.mul (hξ_lp2 t i).aestronglyMeasurable)
          (ae_of_all _ fun ω ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        change |u ω| * |ξ t ω i| ≤ u ω ^ 2 + ξ t ω i ^ 2
        nlinarith [sq_nonneg (|u ω| - |ξ t ω i|), sq_abs (u ω), sq_abs (ξ t ω i)]
      have hce := condExp_mul_of_stronglyMeasurable_left hu_sm hint
        ((hξ_lp2 t i).integrable one_le_two)
      have hce0 : μ[fun ω ↦ u ω * ξ t ω i | ℱ t] =ᵐ[μ] fun _ ↦ 0 := by
        filter_upwards [hce, hξ_zero t i] with ω hω h0
        change μ[fun ω' ↦ u ω' * ξ t ω' i | ℱ t] ω = u ω * μ[fun ω' ↦ ξ t ω' i | ℱ t] ω at hω
        change μ[fun ω' ↦ ξ t ω' i | ℱ t] ω = 0 at h0
        rw [hω, h0, mul_zero]
      exact ⟨hint, by rw [← integral_condExp (ℱ.le t), integral_congr_ae hce0, integral_zero]⟩
    have hpt : ∀ᵐ ω ∂μ, f (x (t + 1) ω) ≤
        f (x t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
          η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i +
          (d : ℝ) * η * (c_step + c_bias) := by
      filter_upwards [hG_bd t] with ω hGω
      have hsm := hf_smooth (x t ω) (x (t + 1) ω)
      have hx1 : ∀ i : Fin d,
          x (t + 1) ω i - x t ω i = -η * G t (x t ω) ω i / Real.sqrt (v (t + 1) ω i + ε) :=
        fun i ↦ by
          change x t ω i - η * G t (x t ω) ω i / Real.sqrt (v (t + 1) ω i + ε) - x t ω i = _
          ring
      have hcoord_step : ∀ i : Fin d,
          grad (x t ω) i * (x (t + 1) ω i - x t ω i) + (L / 2) * (x (t + 1) ω i - x t ω i) ^ 2 ≤
            -(η / 2) * (grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) -
              η * (grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) +
              η * (c_step + c_bias) := fun i ↦ by
        let w : ℝ := (Real.sqrt (β₂ * v t ω i + ε))⁻¹
        let w' : ℝ := (Real.sqrt (v (t + 1) ω i + ε))⁻¹
        have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ0.le (hv_nn t ω i)
        have hA : 0 < β₂ * v t ω i + ε := by linarith
        have hv1_eq : v (t + 1) ω i + ε = (β₂ * v t ω i + ε) + (1 - β₂) * G t (x t ω) ω i ^ 2 := by
          change (β₂ * v t ω i + (1 - β₂) * G t (x t ω) ω i ^ 2) + ε = _
          ring
        have hAB : β₂ * v t ω i + ε ≤ v (t + 1) ω i + ε := by
          rw [hv1_eq]; linarith [mul_nonneg (sub_nonneg.mpr hβ1.le) (sq_nonneg (G t (x t ω) ω i))]
        have hw_pos : 0 < w := inv_pos.mpr (Real.sqrt_pos.mpr hA)
        have hw'_pos : 0 < w' := inv_pos.mpr (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB))
        have hw_le_eps : w ≤ (Real.sqrt ε)⁻¹ :=
          inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith))
        have hw'_le_eps : w' ^ 2 ≤ ε⁻¹ := by
          dsimp [w']; rw [inv_pow, Real.sq_sqrt (lt_of_lt_of_le hA hAB).le]
          exact inv_anti₀ hε (by linarith [hv_nn (t + 1) ω i])
        have hquad : (L / 2) * (x (t + 1) ω i - x t ω i) ^ 2 ≤ η * c_step := by
          rw [hx1 i]
          have hG2 : G t (x t ω) ω i ^ 2 ≤ G_max ^ 2 := by
            calc G t (x t ω) ω i ^ 2 = |G t (x t ω) ω i| ^ 2 := (sq_abs _).symm
              _ ≤ G_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hGω i) 2
          calc (L / 2) * (-η * G t (x t ω) ω i / Real.sqrt (v (t + 1) ω i + ε)) ^ 2
              = (L / 2) * η ^ 2 * G t (x t ω) ω i ^ 2 * w' ^ 2 := by dsimp [w']; ring
            _ ≤ (L / 2) * η ^ 2 * G_max ^ 2 * ε⁻¹ :=
                mul_le_mul (mul_le_mul_of_nonneg_left hG2 (by positivity)) hw'_le_eps
                  (by positivity)
                  (by positivity)
            _ = η * c_step := by dsimp [c_step]; ring
        have hlin_eq : grad (x t ω) i * (x (t + 1) ω i - x t ω i) =
            -η * w * grad (x t ω) i ^ 2 - η * (grad (x t ω) i * w * ξ t ω i) +
              η * (w - w') * (grad (x t ω) i * G t (x t ω) ω i) := by
          rw [hx1 i]; dsimp [w, w', G]; ring
        have hbias_diff : 0 ≤ w - w' ∧
            w - w' ≤ ((1 - β₂) * G_max ^ 2 / ε) * w := by
          have hw_ge : w' ≤ w := inv_anti₀ (Real.sqrt_pos.mpr hA) (Real.sqrt_le_sqrt hAB)
          refine ⟨sub_nonneg.mpr hw_ge, ?_⟩
          have hr_nn : 0 ≤ Real.sqrt (β₂ * v t ω i + ε) / Real.sqrt (v (t + 1) ω i + ε) := by
            positivity
          have hr_le1 : Real.sqrt (β₂ * v t ω i + ε) / Real.sqrt (v (t + 1) ω i + ε) ≤ 1 :=
            (div_le_one (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB))).mpr (Real.sqrt_le_sqrt hAB)
          have h1mr : 1 - Real.sqrt (β₂ * v t ω i + ε) / Real.sqrt (v (t + 1) ω i + ε) ≤
              1 - (β₂ * v t ω i + ε) / (v (t + 1) ω i + ε) := by
            have hsq : (β₂ * v t ω i + ε) / (v (t + 1) ω i + ε) ≤
                Real.sqrt (β₂ * v t ω i + ε) / Real.sqrt (v (t + 1) ω i + ε) := by
              have hq : (Real.sqrt (β₂ * v t ω i + ε) / Real.sqrt (v (t + 1) ω i + ε)) ^ 2 =
                  (β₂ * v t ω i + ε) / (v (t + 1) ω i + ε) := by
                rw [div_pow, Real.sq_sqrt hA.le, Real.sq_sqrt (lt_of_lt_of_le hA hAB).le]
              nlinarith [hr_nn, hr_le1]
            linarith
          have hdiff_eq : w - w' =
              (1 - Real.sqrt (β₂ * v t ω i + ε) / Real.sqrt (v (t + 1) ω i + ε)) * w := by
            dsimp [w, w']; field_simp [(Real.sqrt_pos.mpr hA).ne',
              (Real.sqrt_pos.mpr (lt_of_lt_of_le hA hAB)).ne']
          have hfrac_le : 1 - (β₂ * v t ω i + ε) / (v (t + 1) ω i + ε) ≤
              (1 - β₂) * G_max ^ 2 / ε := by
            have hB : 0 < v (t + 1) ω i + ε := lt_of_lt_of_le hA hAB
            have hfrac_eq : 1 - (β₂ * v t ω i + ε) / (v (t + 1) ω i + ε) =
                ((1 - β₂) * G t (x t ω) ω i ^ 2) / (v (t + 1) ω i + ε) := by
              rw [eq_div_iff hB.ne']
              calc (1 - (β₂ * v t ω i + ε) / (v (t + 1) ω i + ε)) * (v (t + 1) ω i + ε)
                  = (v (t + 1) ω i + ε) - (β₂ * v t ω i + ε) := by
                    rw [sub_mul, one_mul, div_mul_cancel₀ _ hB.ne']
                _ = (1 - β₂) * G t (x t ω) ω i ^ 2 := by rw [hv1_eq]; ring
            rw [hfrac_eq]
            have hG2 : G t (x t ω) ω i ^ 2 ≤ G_max ^ 2 := by
              calc G t (x t ω) ω i ^ 2 = |G t (x t ω) ω i| ^ 2 := (sq_abs _).symm
                _ ≤ G_max ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hGω i) 2
            exact div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_left hG2 (sub_nonneg.mpr hβ1.le)) hε
              (by linarith [hv_nn (t + 1) ω i])
          rw [hdiff_eq]
          exact mul_le_mul_of_nonneg_right (h1mr.trans hfrac_le) hw_pos.le
        have hbias : η * (w - w') * (grad (x t ω) i * G t (x t ω) ω i) ≤
            (η / 2) * (w * grad (x t ω) i ^ 2) + η * c_bias := by
          let δ_b := (1 - β₂) * G_max ^ 2 / ε
          have hδb_nn : 0 ≤ δ_b :=
            div_nonneg (mul_nonneg (sub_nonneg.mpr hβ1.le) (sq_nonneg _)) hε.le
          have h1 : η * (w - w') * (grad (x t ω) i * G t (x t ω) ω i) ≤
              η * (δ_b * w) * (|grad (x t ω) i| * G_max) := by
            calc η * (w - w') * (grad (x t ω) i * G t (x t ω) ω i)
                ≤ η * (w - w') * (|grad (x t ω) i| * |G t (x t ω) ω i|) :=
                  mul_le_mul_of_nonneg_left
                    ((le_abs_self _).trans (abs_mul _ _).le) (mul_nonneg hη.le hbias_diff.1)
              _ ≤ η * (δ_b * w) * (|grad (x t ω) i| * G_max) :=
                  mul_le_mul (mul_le_mul_of_nonneg_left hbias_diff.2 hη.le)
                    (mul_le_mul_of_nonneg_left (hGω i) (abs_nonneg _))
                    (by positivity) (by positivity)
          have hyoung : η * (δ_b * w) * (|grad (x t ω) i| * G_max) ≤
              (η / 2) * (w * grad (x t ω) i ^ 2) +
                (η / 2) * (w * (δ_b ^ 2 * G_max ^ 2)) := by
            have h0 : 0 ≤ (η / 2) * w * (|grad (x t ω) i| - δ_b * G_max) ^ 2 := by positivity
            have hsq : |grad (x t ω) i| ^ 2 = grad (x t ω) i ^ 2 := sq_abs _
            have hexp : (η / 2) * (w * grad (x t ω) i ^ 2) + (η / 2) * (w * (δ_b ^ 2 * G_max ^ 2)) -
                η * (δ_b * w) * (|grad (x t ω) i| * G_max) =
                (η / 2) * w * (|grad (x t ω) i| - δ_b * G_max) ^ 2 := by
              rw [← hsq]; ring
            linarith
          have htail : (η / 2) * (w * (δ_b ^ 2 * G_max ^ 2)) ≤ η * c_bias := by
            have h1 : (η / 2) * (w * (δ_b ^ 2 * G_max ^ 2)) ≤
                (η / 2) * ((Real.sqrt ε)⁻¹ * (δ_b ^ 2 * G_max ^ 2)) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right hw_le_eps (by positivity)) (by positivity)
            exact h1.trans_eq (by dsimp [c_bias, δ_b]; ring)
          linarith
        rw [hlin_eq,
          show η * (grad (x t ω) i * w * ξ t ω i) =
              η * (grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) by dsimp [w]; ring,
          show -η * w * grad (x t ω) i ^ 2 =
              -(η / 2) * (grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) -
                (η / 2) * (w * grad (x t ω) i ^ 2) by dsimp [w]; ring]
        linarith [hquad, hbias]
      calc f (x (t + 1) ω)
          ≤ f (x t ω) + ∑ i : Fin d, (grad (x t ω) i * (x (t + 1) ω i - x t ω i) +
              (L / 2) * (x (t + 1) ω i - x t ω i) ^ 2) := by
            have h1 := hsm
            rw [mul_sum, add_assoc, ← sum_add_distrib] at h1
            exact h1
        _ ≤ f (x t ω) + ∑ i : Fin d,
              (-(η / 2) * (grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) -
                η * (grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) +
                η * (c_step + c_bias)) :=
            add_le_add le_rfl (sum_le_sum fun i _ ↦ hcoord_step i)
        _ = f (x t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
              η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i +
              (d : ℝ) * η * (c_step + c_bias) := by
            simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_fin,
              nsmul_eq_mul]
            ring
    have i_grad : ∀ i : Fin d,
        Integrable (fun ω ↦ grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ := fun i ↦ by
      refine (((hgrad_lp2 t i).integrable_sq).const_mul (Real.sqrt ε)⁻¹).mono' ?_
        (ae_of_all _ fun ω ↦ ?_)
      · have hgi := ((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable
          ((hxv_sm t).1.mono (ℱ.le t))
        have hvi := ((continuous_apply i).comp_stronglyMeasurable
          ((hxv_sm t).2.mono (ℱ.le t)))
        exact ((hgi.pow 2).div (Real.continuous_sqrt.comp_stronglyMeasurable
          ((hvi.const_mul β₂).add stronglyMeasurable_const))).aestronglyMeasurable
      · have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ0.le (hv_nn t ω i)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith)))
          (sq_nonneg _)
    have i_sum_grad : Integrable
        (fun ω ↦ ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ :=
      integrable_finsetSum univ fun i _ ↦ i_grad i
    have i_sum_cross : Integrable
        (fun ω ↦ ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) μ :=
      integrable_finsetSum univ fun i _ ↦ (hcoord_cross i).1
    have hi1 : Integrable (fun ω ↦ f (x t ω) - (η / 2) *
        ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ :=
      ((hf_int t).sub (i_sum_grad.const_mul (η / 2))).congr (ae_of_all _ fun _ ↦ rfl)
    have hi12 : Integrable (fun ω ↦
        f (x t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
          η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i) μ :=
      (hi1.sub (i_sum_cross.const_mul η)).congr (ae_of_all _ fun _ ↦ rfl)
    have hi_rhs : Integrable (fun ω ↦
        f (x t ω) - (η / 2) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) -
          η * ∑ i : Fin d, grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i +
          (d : ℝ) * η * (c_step + c_bias)) μ :=
      hi12.add (integrable_const _)
    have hint := integral_mono_ae (hf_int (t + 1)) hi_rhs hpt
    have hcross0 : ∫ ω, ∑ i : Fin d,
        grad (x t ω) i / Real.sqrt (β₂ * v t ω i + ε) * ξ t ω i ∂μ = 0 := by
      rw [integral_finsetSum univ fun i _ ↦ (hcoord_cross i).1]
      exact sum_eq_zero fun i _ ↦ (hcoord_cross i).2
    rw [integral_add hi12 (integrable_const _), integral_sub hi1 (i_sum_cross.const_mul η),
      integral_sub (hf_int t) (i_sum_grad.const_mul (η / 2)), integral_const_mul,
      integral_const_mul, hcross0, mul_zero, sub_zero, integral_const, smul_eq_mul,
      Measure.real_def, measure_univ, ENNReal.toReal_one, one_mul,
      integral_finsetSum univ fun i _ ↦ i_grad i] at hint
    exact hint
  have hsum_steps : (η / 2) * ∑ t ∈ range T, ∑ i : Fin d,
      ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ ≤
      (f x₀ - fInf) + (T : ℝ) * ((d : ℝ) * η * (c_step + c_bias)) := by
    have htele : ∑ t ∈ range T, (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) =
        f x₀ - ∫ ω, f (x T ω) ∂μ := by
      have htele_all : ∀ n : ℕ, ∑ t ∈ range n, (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) =
          ∫ ω, f (x 0 ω) ∂μ - ∫ ω, f (x n ω) ∂μ := fun n ↦ by
        induction n with
        | zero => simp
        | succ k ih => rw [sum_range_succ, ih]; ring
      have h0 : ∫ ω, f (x 0 ω) ∂μ = f x₀ := by
        simp [show ∀ ω, x 0 ω = x₀ from fun _ ↦ rfl]
      rw [htele_all T, h0]
    have hfT : fInf ≤ ∫ ω, f (x T ω) ∂μ := by
      have h1 := integral_mono_ae (integrable_const fInf) (hf_int T)
        (ae_of_all _ fun ω ↦ hf_inf (x T ω))
      simpa only [integral_const, smul_eq_mul, Measure.real_def, measure_univ, ENNReal.toReal_one,
        one_mul] using h1
    have hstep_rearr : ∀ t, (η / 2) * ∑ i : Fin d,
        ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ ≤
        (∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) + (d : ℝ) * η * (c_step + c_bias) :=
      fun t ↦ by linarith [h_one_step t]
    calc (η / 2) * ∑ t ∈ range T, ∑ i : Fin d,
          ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ
        = ∑ t ∈ range T, (η / 2) * ∑ i : Fin d,
            ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ := by rw [mul_sum]
      _ ≤ ∑ t ∈ range T, ((∫ ω, f (x t ω) ∂μ - ∫ ω, f (x (t + 1) ω) ∂μ) +
            (d : ℝ) * η * (c_step + c_bias)) := sum_le_sum fun t _ ↦ hstep_rearr t
      _ = (f x₀ - ∫ ω, f (x T ω) ∂μ) + (T : ℝ) * ((d : ℝ) * η * (c_step + c_bias)) := by
          rw [sum_add_distrib, htele, sum_const, card_range, nsmul_eq_mul]
      _ ≤ (f x₀ - fInf) + (T : ℝ) * ((d : ℝ) * η * (c_step + c_bias)) := by linarith
  have hden_le : ∀ t, ∫ ω, ∑ i : Fin d, grad (x t ω) i ^ 2 ∂μ ≤
      Real.sqrt (V_max + ε) * ∑ i : Fin d,
        ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ := fun t ↦ by
    have hi_lhs : Integrable (fun ω ↦ ∑ i : Fin d, grad (x t ω) i ^ 2) μ :=
      integrable_finsetSum univ fun i _ ↦ (hgrad_lp2 t i).integrable_sq
    have hi_coord : ∀ i : Fin d,
        Integrable (fun ω ↦ grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ := fun i ↦ by
      refine (((hgrad_lp2 t i).integrable_sq).const_mul (Real.sqrt ε)⁻¹).mono' ?_
        (ae_of_all _ fun ω ↦ ?_)
      · have hgi := ((continuous_apply i).comp hgrad_cont).comp_stronglyMeasurable
          ((hxv_sm t).1.mono (ℱ.le t))
        have hvi := (continuous_apply i).comp_stronglyMeasurable ((hxv_sm t).2.mono (ℱ.le t))
        exact ((hgi.pow 2).div (Real.continuous_sqrt.comp_stronglyMeasurable
          ((hvi.const_mul β₂).add stronglyMeasurable_const))).aestronglyMeasurable
      · have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ0.le (hv_nn t ω i)
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)), div_eq_inv_mul]
        exact mul_le_mul_of_nonneg_right
          (inv_anti₀ (Real.sqrt_pos.mpr hε) (Real.sqrt_le_sqrt (by linarith)))
          (sq_nonneg _)
    have hi_rhs : Integrable (fun ω ↦ Real.sqrt (V_max + ε) *
        ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε)) μ :=
      (integrable_finsetSum univ fun i _ ↦ hi_coord i).const_mul _
    have hpt : ∀ᵐ ω ∂μ, ∑ i : Fin d, grad (x t ω) i ^ 2 ≤
        Real.sqrt (V_max + ε) * ∑ i : Fin d, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) := by
      filter_upwards [hv_le t] with ω hω
      rw [mul_sum]
      refine sum_le_sum fun i _ ↦ ?_
      have hbv : 0 ≤ β₂ * v t ω i := mul_nonneg hβ0.le (hv_nn t ω i)
      have hden_pos : 0 < Real.sqrt (β₂ * v t ω i + ε) := Real.sqrt_pos.mpr (by linarith)
      have hsqrt_le : Real.sqrt (β₂ * v t ω i + ε) ≤ Real.sqrt (V_max + ε) :=
        Real.sqrt_le_sqrt (by nlinarith [hω i, hV_pos])
      rw [mul_div_assoc', le_div_iff₀ hden_pos]
      exact (mul_le_mul_of_nonneg_left hsqrt_le (sq_nonneg _)).trans_eq (mul_comm _ _)
    refine (integral_mono_ae hi_lhs hi_rhs hpt).trans_eq ?_
    rw [integral_const_mul, integral_finsetSum univ fun i _ ↦ hi_coord i]
  have hT_pos : (0 : ℝ) < T := by exact_mod_cast hT
  calc ((T : ℝ)⁻¹) * ∑ t ∈ range T, ∫ ω, ∑ i : Fin d, grad (x t ω) i ^ 2 ∂μ
      ≤ ((T : ℝ)⁻¹) * (Real.sqrt (V_max + ε) *
          ∑ t ∈ range T, ∑ i : Fin d,
            ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [mul_sum]
        exact sum_le_sum fun t _ ↦ hden_le t
    _ = (2 * Real.sqrt (V_max + ε) / (η * (T : ℝ))) *
          ((η / 2) * ∑ t ∈ range T, ∑ i : Fin d,
            ∫ ω, grad (x t ω) i ^ 2 / Real.sqrt (β₂ * v t ω i + ε) ∂μ) := by
        field_simp [hη.ne', hT_pos.ne']
    _ ≤ (2 * Real.sqrt (V_max + ε) / (η * (T : ℝ))) *
          ((f x₀ - fInf) + (T : ℝ) * ((d : ℝ) * η * (c_step + c_bias))) :=
        mul_le_mul_of_nonneg_left hsum_steps (by positivity)
    _ = 2 * Real.sqrt (V_max + ε) *
          ((f x₀ - fInf) / (η * (T : ℝ)) +
            (d : ℝ) * (L * η * G_max ^ 2 / (2 * ε) +
              (1 - β₂) ^ 2 * G_max ^ 6 / (2 * ε ^ 2 * Real.sqrt ε))) := by
        dsimp [c_step, c_bias]; field_simp [hη.ne', hT_pos.ne']

private lemma rmsprop1D_poly_tendsto_zero {β₂ : ℝ} (hβ0 : 0 < β₂) (hβ1 : β₂ < 1) (N : ℕ) :
    Tendsto (fun k : ℕ ↦ β₂ ^ k * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2)
      atTop (𝓝 0) := by
  let p : ℝ := (1 + β₂) / 2
  have hp0 : 0 ≤ p := by dsimp [p]; linarith
  have hp1 : p < 1 := by dsimp [p]; linarith
  let f : ℕ → ℝ := fun k ↦ β₂ ^ k * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have hratio : Tendsto (fun k : ℕ ↦
      ((((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1)) ^ 2)
      atTop (𝓝 1) := by
    have h1 : ∀ᶠ k : ℕ in atTop,
        (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) =
          1 + ((N : ℝ) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) := by
      refine eventually_atTop.mpr ⟨0, fun k _ ↦ ?_⟩
      have hd : (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ≠ 0 := by positivity
      field_simp [hd]; ring
    have hlin : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_mul_const
        (by positivity : 0 < (N : ℝ) + 1)).atTop_add tendsto_const_nhds
    have hdiv : Tendsto (fun k : ℕ ↦ ((N : ℝ) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hlin
    have hbase : Tendsto (fun k : ℕ ↦
        (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) / (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1))
        atTop (𝓝 1) := by
      have h0 := (tendsto_const_nhds (x := (1 : ℝ))).add hdiv
      rw [add_zero] at h0
      exact h0.congr' (EventuallyEq.symm h1)
    simpa only [one_pow] using hbase.pow 2
  have hthr : (1 : ℝ) < p / β₂ := (one_lt_div hβ0).mpr (by dsimp [p]; linarith)
  obtain ⟨k₁, hk₁⟩ := eventually_atTop.mp (hratio.eventually_le_const hthr)
  have hstep : ∀ k ≥ k₁, f (k + 1) ≤ p * f k := fun k hk ↦ by
    have h1 := hk₁ k hk
    have hd : 0 < (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2 := by positivity
    have hnum : (((k + 1 : ℕ) : ℝ) + 1) * ((N : ℝ) + 1) + 1 =
        ((k : ℝ) + 2) * ((N : ℝ) + 1) + 1 := by push_cast; ring
    have hmul : (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) ^ 2 ≤
        (p / β₂) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2 := by
      rwa [div_pow, div_le_iff₀ hd] at h1
    calc f (k + 1) = β₂ ^ (k + 1) * (((k : ℝ) + 2) * ((N : ℝ) + 1) + 1) ^ 2 := by
          dsimp [f]; rw [hnum]
      _ ≤ β₂ ^ (k + 1) * ((p / β₂) * (((k : ℝ) + 1) * ((N : ℝ) + 1) + 1) ^ 2) :=
          mul_le_mul_of_nonneg_left hmul (pow_nonneg hβ0.le _)
      _ = p * f k := by
          dsimp [f]; rw [pow_succ]; field_simp [hβ0.ne']
  have hgeom : ∀ m : ℕ, f (k₁ + m) ≤ p ^ m * f k₁ := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← add_assoc]
      calc f (k₁ + m + 1) ≤ p * f (k₁ + m) := hstep _ (by omega)
        _ ≤ p * (p ^ m * f k₁) := mul_le_mul_of_nonneg_left ih hp0
        _ = p ^ (m + 1) * f k₁ := by rw [pow_succ]; ring
  have htop : Tendsto (fun m : ℕ ↦ p ^ m * f k₁) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hp0 hp1).mul_const (f k₁)
  have ht_shift : Tendsto (fun m : ℕ ↦ f (k₁ + m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
      (fun m ↦ hf_nn _) hgeom
  dsimp [f] at ht_shift
  simp_rw [Nat.add_comm k₁] at ht_shift
  exact (tendsto_add_atTop_iff_nat k₁).mp ht_shift

private lemma rmsprop1D_clamp_accum (s : ℝ) (u d : ℕ → ℝ) (n : ℕ)
    (hs2 : s ≤ 2) (hu0_lo : 1 - s ≤ u 0) (hu0_hi : u 0 ≤ 1)
    (hd_nn : ∀ j < n, 0 ≤ d j)
    (hu_step : ∀ j < n, u (j + 1) = max (-1) (min 1 (u j + d j)))
    (hsum : s ≤ ∑ j ∈ range n, d j) :
    (∀ j ≤ n, 1 - s ≤ u j ∧ u j ≤ 1) ∧ u n = 1 := by
  have hbd : ∀ j ≤ n, 1 - s ≤ u j ∧ u j ≤ 1 := fun j hj ↦ by
    induction j with
    | zero => exact ⟨hu0_lo, hu0_hi⟩
    | succ k ih =>
      have hk : k < n := hj
      have hih := ih hk.le
      rw [hu_step k hk]
      refine ⟨le_max_of_le_right
        (le_min (by linarith [hih.1, hd_nn k hk]) (by linarith [hih.1, hd_nn k hk])),
        max_le (by norm_num) (min_le_left _ _)⟩
  refine ⟨hbd, ?_⟩
  by_contra hne
  have hlt : u n < 1 := lt_of_le_of_ne (hbd n le_rfl).2 hne
  have h_all_lt : ∀ j ≤ n, u j < 1 := fun j hj ↦ by
    have hmono : ∀ a b, b ≤ n → a ≤ b → u a ≤ u b := fun a b hb hab ↦ by
      induction hab with
      | refl => exact le_rfl
      | @step m hm ih =>
        have hmn : m < n := hb
        refine (ih hmn.le).trans ?_
        rw [hu_step m hmn]
        exact le_max_of_le_right (le_min (hbd m hmn.le).2 (by linarith [hd_nn m hmn]))
    exact lt_of_le_of_lt (hmono j n le_rfl hj) hlt
  have h_eq : ∀ j ≤ n, u j = u 0 + ∑ k ∈ range j, d k := fun j hj ↦ by
    induction j with
    | zero => simp
    | succ m ih =>
      have hm : m < n := hj
      have hstep := hu_step m hm
      have hmin : min 1 (u m + d m) = u m + d m := by
        by_cases h : u m + d m ≤ 1
        · exact min_eq_right h
        · exfalso
          have hm1 : 1 ≤ min 1 (u m + d m) := le_min le_rfl (le_of_not_ge h)
          have hu1 : 1 ≤ u (m + 1) := by rw [hstep]; exact le_max_of_le_right hm1
          linarith [h_all_lt (m + 1) hj]
      rw [hmin, max_eq_right (by linarith [(hbd m hm.le).1, hd_nn m hm])] at hstep
      rw [hstep, ih hm.le, sum_range_succ]; ring
  linarith [h_eq n le_rfl, h_all_lt n le_rfl]

private lemma rmsprop1D_period_step {β₂ ε α C_grad : ℝ} {N k₀ K : ℕ}
    {x v g : ℕ → ℝ}
    (hβ0 : 0 < β₂) (hβ1 : β₂ < 1) (hε : 0 < ε) (hN4 : 4 ≤ N) (hK_eq : K = (k₀ + 1) * (N + 1))
    (hC_ge4 : 4 ≤ C_grad) (hk₀_bd : β₂ ^ k₀ * C_grad ^ 2 ≤ 1)
    (hα_pos : 0 < α) (hα_eq : α = Real.sqrt (1 - β₂) / 2)
    (hN_gt : 4 * (2 + ε) * (1 / (1 - β₂)) < (N : ℝ))
    (hN_ge_2AB : 2 * Real.sqrt (2 + ε) * (1 / Real.sqrt (1 - β₂)) ≤ (N : ℝ))
    (hv_nn : ∀ t, 0 ≤ v t)
    (hx_step : ∀ t, x (t + 1) =
      max (-1) (min 1 (x t - (α / Real.sqrt ((t : ℝ) + 1)) * g t / Real.sqrt (v (t + 1) + ε))))
    (hv_step : ∀ t, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2)
    (hg0_fn : ∀ m, g (m * K) = C_grad)
    (hg_neg_fn : ∀ m j, j + 1 < K → g (m * K + (j + 1)) = -1)
    (m : ℕ) (hxm : x (m * K) = 1) (hvm : v (m * K) ≤ C_grad ^ 2) :
    (∀ j, j < K → 1 / 2 ≤ x (m * K + j) ∧ x (m * K + j) ≤ 1) ∧
    x ((m + 1) * K) = 1 ∧ v ((m + 1) * K) ≤ C_grad ^ 2 := by
  let A : ℝ := Real.sqrt (2 + ε)
  let B : ℝ := 1 / Real.sqrt (1 - β₂)
  let η : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hB_pos : 0 < B := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hC_pos : 0 < C_grad := by linarith
  have hαB : α * B = 1 / 2 := by
    dsimp [B]; rw [hα_eq]
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 - β₂)).ne']
  have hK3 : 3 ≤ K := by rw [hK_eq]; nlinarith [Nat.zero_le k₀, hN4]
  have hη_pos : ∀ t, 0 < η t := fun t ↦ div_pos hα_pos (Real.sqrt_pos.mpr (by positivity))
  have hη_le_α : ∀ t, η t ≤ α := fun t ↦ by
    dsimp [η]
    have h0t : (0 : ℝ) ≤ (t : ℝ) := Nat.cast_nonneg t
    have h1t : (1 : ℝ) ≤ (t : ℝ) + 1 := by linarith
    have h1 : (1 : ℝ) ≤ Real.sqrt ((t : ℝ) + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt ((t : ℝ) + 1) := Real.sqrt_le_sqrt h1t
    exact div_le_self hα_pos.le h1
  have hg0 : g (m * K) = C_grad := hg0_fn m
  have hbv : 0 ≤ β₂ * v (m * K) := mul_nonneg hβ0.le (hv_nn (m * K))
  have hv1_lb : (1 - β₂) * C_grad ^ 2 ≤ v (m * K + 1) := by
    rw [hv_step, hg0]; linarith
  have hv1_ub : v (m * K + 1) ≤ C_grad ^ 2 := by
    rw [hv_step, hg0]
    calc β₂ * v (m * K) + (1 - β₂) * C_grad ^ 2
        ≤ β₂ * C_grad ^ 2 + (1 - β₂) * C_grad ^ 2 :=
          add_le_add (mul_le_mul_of_nonneg_left hvm hβ0.le) le_rfl
      _ = C_grad ^ 2 := by ring
  have hdrop : η (m * K) * C_grad / Real.sqrt (v (m * K + 1) + ε) ≤ η (m * K) * B := by
    have hden : Real.sqrt (1 - β₂) * C_grad ≤ Real.sqrt (v (m * K + 1) + ε) := by
      have h1 : (Real.sqrt (1 - β₂) * C_grad) ^ 2 ≤ v (m * K + 1) + ε := by
        rw [mul_pow, Real.sq_sqrt (by linarith)]; linarith
      exact Real.le_sqrt_of_sq_le h1
    have hsqrt_pos : 0 < Real.sqrt (1 - β₂) * C_grad :=
      mul_pos (Real.sqrt_pos.mpr (by linarith)) hC_pos
    calc η (m * K) * C_grad / Real.sqrt (v (m * K + 1) + ε)
        ≤ η (m * K) * C_grad / (Real.sqrt (1 - β₂) * C_grad) :=
          div_le_div_of_nonneg_left (mul_nonneg (hη_pos _).le hC_pos.le) hsqrt_pos hden
      _ = η (m * K) * B := by dsimp [B]; field_simp [hC_pos.ne']
  have hx1_lo : 1 - η (m * K) * B ≤ x (m * K + 1) := by
    rw [hx_step, hxm, hg0]
    change 1 - η (m * K) * B ≤
      max (-1) (min 1 (1 - η (m * K) * C_grad / Real.sqrt (v (m * K + 1) + ε)))
    have hstep_le : η (m * K) * C_grad / Real.sqrt (v (m * K + 1) + ε) ≤ 1 / 2 :=
      hdrop.trans ((mul_le_mul_of_nonneg_right (hη_le_α _) hB_pos.le).trans_eq hαB)
    have hle1 : 1 - η (m * K) * C_grad / Real.sqrt (v (m * K + 1) + ε) ≤ 1 := by
      have hpos : 0 ≤ η (m * K) * C_grad / Real.sqrt (v (m * K + 1) + ε) :=
        div_nonneg (mul_nonneg (hη_pos (m * K)).le hC_pos.le) (Real.sqrt_nonneg _)
      linarith
    rw [min_eq_right hle1, max_eq_right (by linarith)]
    linarith
  have hx1_hi : x (m * K + 1) ≤ 1 := by
    rw [hx_step]; exact max_le (by norm_num) (min_le_left _ _)
  have hv_tail : ∀ j, j < K → v (m * K + j + 1) ≤ β₂ ^ j * C_grad ^ 2 + 1 ∧
      v (m * K + j + 1) ≤ C_grad ^ 2 := fun j hj ↦ by
    induction j with
    | zero => exact ⟨by linarith, hv1_ub⟩
    | succ j ihj =>
      have hj' : j < K := by omega
      have hih := ihj hj'
      have hgj : g (m * K + (j + 1)) = -1 := hg_neg_fn m j hj
      have hv_eq : v (m * K + (j + 1) + 1) = β₂ * v (m * K + j + 1) + (1 - β₂) := by
        rw [show m * K + (j + 1) + 1 = (m * K + j + 1) + 1 by ring, hv_step,
          show m * K + j + 1 = m * K + (j + 1) by ring, hgj]; ring
      refine ⟨?_, ?_⟩
      · rw [hv_eq]
        calc β₂ * v (m * K + j + 1) + (1 - β₂)
            ≤ β₂ * (β₂ ^ j * C_grad ^ 2 + 1) + (1 - β₂) :=
              add_le_add (mul_le_mul_of_nonneg_left hih.1 hβ0.le) le_rfl
          _ = β₂ ^ (j + 1) * C_grad ^ 2 + 1 := by rw [pow_succ]; ring
      · rw [hv_eq]
        have hC2 : 1 ≤ C_grad ^ 2 := by nlinarith [hC_ge4]
        calc β₂ * v (m * K + j + 1) + (1 - β₂)
            ≤ β₂ * C_grad ^ 2 + (1 - β₂) * C_grad ^ 2 :=
              add_le_add (mul_le_mul_of_nonneg_left hih.2 hβ0.le)
                (by simpa only [mul_one] using
                  mul_le_mul_of_nonneg_left hC2 (by linarith : 0 ≤ 1 - β₂))
          _ = C_grad ^ 2 := by ring
  have hu_step : ∀ j, j < K - 1 →
      x (m * K + 1 + (j + 1)) = max (-1) (min 1 (x (m * K + 1 + j) +
        η (m * K + 1 + j) / Real.sqrt (v (m * K + 1 + j + 1) + ε))) := fun j hj ↦ by
    have hj1 : j + 1 < K := by omega
    have hgj : g (m * K + 1 + j) = -1 := by
      rw [show m * K + 1 + j = m * K + (j + 1) by ring]
      exact hg_neg_fn m j hj1
    rw [show m * K + 1 + (j + 1) = (m * K + 1 + j) + 1 by ring, hx_step, hgj]
    change max (-1) (min 1 (x (m * K + 1 + j) -
      η (m * K + 1 + j) * (-1) / Real.sqrt (v (m * K + 1 + j + 1) + ε))) = _
    congr 2; ring_nf
  let d : ℕ → ℝ := fun j ↦
    if j < K - 1 then η (m * K + 1 + j) / Real.sqrt (v (m * K + 1 + j + 1) + ε) else 0
  have hsum_budget : η (m * K) * B ≤ ∑ j ∈ range (K - 1), d j := by
    have hk0_lt : k₀ < K - 1 := by
      have : K = k₀ * N + k₀ + N + 1 := by rw [hK_eq]; ring
      omega
    have hsub : ∑ j ∈ range (K - 1), d j ≥ ∑ j ∈ Finset.Ico k₀ (K - 1), d j :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj ↦ Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2)
        fun j _ _ ↦ by dsimp [d]; split_ifs <;> positivity
    have hterm_ge : ∀ j ∈ Finset.Ico k₀ (K - 1), η ((m + 1) * K) / A ≤ d j := fun j hj ↦ by
      obtain ⟨hj0, hjK⟩ := Finset.mem_Ico.mp hj
      have hj1 : j + 1 < K := by omega
      dsimp [d]; simp only [hjK, ↓reduceIte]
      have hv_le2 : v (m * K + 1 + j + 1) ≤ 2 := by
        have h1 := (hv_tail (j + 1) hj1).1
        have hidx : m * K + 1 + j + 1 = m * K + (j + 1) + 1 := by ring
        rw [hidx]
        have hpow_le : β₂ ^ (j + 1) ≤ β₂ ^ k₀ :=
          pow_le_pow_of_le_one hβ0.le hβ1.le (by omega)
        have h2 : β₂ ^ (j + 1) * C_grad ^ 2 ≤ 1 :=
          (mul_le_mul_of_nonneg_right hpow_le (sq_nonneg _)).trans hk₀_bd
        linarith
      have hden_le : Real.sqrt (v (m * K + 1 + j + 1) + ε) ≤ A :=
        Real.sqrt_le_sqrt (by linarith)
      have hη_ge : η ((m + 1) * K) ≤ η (m * K + 1 + j) := by
        dsimp [η]
        refine div_le_div_of_nonneg_left hα_pos.le (Real.sqrt_pos.mpr (by positivity)) ?_
        apply Real.sqrt_le_sqrt
        have hle : m * K + 1 + j ≤ (m + 1) * K := by nlinarith
        exact_mod_cast Nat.add_le_add_right hle 1
      exact div_le_div₀ (by positivity) hη_ge
        (Real.sqrt_pos.mpr (by linarith [hv_nn (m * K + 1 + j + 1)])) hden_le
    have hsum_ico : ((K - 1 - k₀ : ℕ) : ℝ) * (η ((m + 1) * K) / A) ≤
        ∑ j ∈ Finset.Ico k₀ (K - 1), d j := by
      calc ((K - 1 - k₀ : ℕ) : ℝ) * (η ((m + 1) * K) / A)
          = ∑ _j ∈ Finset.Ico k₀ (K - 1), (η ((m + 1) * K) / A) := by
            rw [sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ ∑ j ∈ Finset.Ico k₀ (K - 1), d j := sum_le_sum hterm_ge
    have hcompare : η (m * K) * B ≤ ((K - 1 - k₀ : ℕ) : ℝ) * (η ((m + 1) * K) / A) := by
      by_cases hm0 : m = 0
      · subst hm0
        simp only [zero_mul, zero_add, one_mul]
        have hlen : ((k₀ : ℝ) + 1) * (N : ℝ) ≤ ((K - 1 - k₀ : ℕ) : ℝ) := by
          have hnat : (k₀ + 1) * N ≤ K - 1 - k₀ := by
            rw [hK_eq]
            have : (k₀ + 1) * (N + 1) = (k₀ + 1) * N + k₀ + 1 := by ring
            omega
          exact_mod_cast hnat
        have hη0_eq : η 0 = α := by simp [η]
        have hsqrtK : Real.sqrt ((K : ℝ) + 1) ≤
            Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2) := by
          rw [← Real.sqrt_mul (by positivity)]
          apply Real.sqrt_le_sqrt
          have hK_nat : K + 1 ≤ (k₀ + 1) * (N + 2) := by
            rw [hK_eq]
            have : (k₀ + 1) * (N + 2) = (k₀ + 1) * (N + 1) + k₀ + 1 := by ring
            omega
          exact_mod_cast hK_nat
        have hN_ratio : B ≤ (N : ℝ) / (A * Real.sqrt ((N : ℝ) + 2)) := by
          rw [le_div_iff₀ (mul_pos hA_pos (Real.sqrt_pos.mpr (by positivity)))]
          have hsq : (B * (A * Real.sqrt ((N : ℝ) + 2))) ^ 2 ≤ (N : ℝ) ^ 2 := by
            have hA2 : A ^ 2 = 2 + ε := Real.sq_sqrt (by linarith)
            have hB2 : B ^ 2 = 1 / (1 - β₂) := by
              dsimp [B]; rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
            calc (B * (A * Real.sqrt ((N : ℝ) + 2))) ^ 2
                = B ^ 2 * (A ^ 2 * Real.sqrt ((N : ℝ) + 2) ^ 2) := by ring
              _ = (1 / (1 - β₂)) * ((2 + ε) * ((N : ℝ) + 2)) := by
                  rw [hA2, hB2, Real.sq_sqrt (by positivity)]
              _ = ((2 + ε) * (1 / (1 - β₂))) * ((N : ℝ) + 2) := by ring
              _ ≤ ((N : ℝ) / 4) * ((N : ℝ) + 2) :=
                  mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ ≤ ((N : ℝ) / 4) * (2 * (N : ℝ)) := by
                  have h4N : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN4
                  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
              _ ≤ (N : ℝ) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) N]
          exact le_of_sq_le_sq hsq (by positivity)
        have hk0_ge1 : (1 : ℝ) ≤ Real.sqrt ((k₀ : ℝ) + 1) := by
          have h1k : (1 : ℝ) ≤ (k₀ : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k₀]
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt ((k₀ : ℝ) + 1) := Real.sqrt_le_sqrt h1k
        calc η 0 * B = α * B := by rw [hη0_eq]
          _ ≤ α * ((N : ℝ) / (A * Real.sqrt ((N : ℝ) + 2))) :=
              mul_le_mul_of_nonneg_left hN_ratio hα_pos.le
          _ ≤ α * (Real.sqrt ((k₀ : ℝ) + 1) * ((N : ℝ) / (A * Real.sqrt ((N : ℝ) + 2)))) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hk0_ge1) hα_pos.le
          _ = (((k₀ : ℝ) + 1) * (N : ℝ)) *
                (α / (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2)) / A) := by
              have hsk : Real.sqrt ((k₀ : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
              have hsqk : Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((k₀ : ℝ) + 1) = (k₀ : ℝ) + 1 :=
                Real.mul_self_sqrt (by positivity)
              calc α * (Real.sqrt ((k₀ : ℝ) + 1) * ((N : ℝ) / (A * Real.sqrt ((N : ℝ) + 2))))
                  = (α * ((N : ℝ) / (A * Real.sqrt ((N : ℝ) + 2)))) *
                      (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((k₀ : ℝ) + 1) /
                        Real.sqrt ((k₀ : ℝ) + 1)) := by
                    rw [mul_div_cancel_right₀ _ hsk]; ring
                _ = ((Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((k₀ : ℝ) + 1)) * (N : ℝ)) *
                      (α / (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2)) / A) := by
                    ring
                _ = (((k₀ : ℝ) + 1) * (N : ℝ)) *
                      (α / (Real.sqrt ((k₀ : ℝ) + 1) * Real.sqrt ((N : ℝ) + 2)) / A) := by
                    rw [hsqk]
          _ ≤ ((K - 1 - k₀ : ℕ) : ℝ) * (η K / A) := by
              refine mul_le_mul hlen ?_ (by positivity) (by positivity)
              dsimp [η]
              refine div_le_div_of_nonneg_right ?_ hA_pos.le
              exact div_le_div_of_nonneg_left hα_pos.le (Real.sqrt_pos.mpr (by positivity)) hsqrtK
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hlen : (N : ℝ) ≤ ((K - 1 - k₀ : ℕ) : ℝ) := by
          have hnat : N ≤ K - 1 - k₀ := by
            rw [hK_eq]
            have : (k₀ + 1) * (N + 1) = k₀ * N + k₀ + N + 1 := by ring
            omega
          exact_mod_cast hnat
        have hratio_m : Real.sqrt (((m + 1) * K : ℕ) + 1) ≤
            2 * Real.sqrt ((m * K : ℕ) + 1) := by
          have h2 : (2 : ℝ) * Real.sqrt ((m * K : ℕ) + 1) =
              Real.sqrt (4 * ((m * K : ℕ) + 1)) := by
            have h4 : (2 : ℝ) = Real.sqrt 4 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
            rw [h4, ← Real.sqrt_mul (by norm_num)]
          rw [h2]
          apply Real.sqrt_le_sqrt
          have hle : (m + 1) * K + 1 ≤ 4 * (m * K + 1) := by nlinarith [hm1, hK3]
          exact_mod_cast hle
        calc η (m * K) * B
            = (2 * A * B) * (η (m * K) / (2 * A)) := by field_simp [hA_pos.ne']
          _ ≤ (N : ℝ) * (η (m * K) / (2 * A)) :=
              mul_le_mul_of_nonneg_right hN_ge_2AB (by positivity)
          _ ≤ ((K - 1 - k₀ : ℕ) : ℝ) * (η ((m + 1) * K) / A) := by
              refine mul_le_mul hlen ?_ (by positivity) (by positivity)
              dsimp [η]
              rw [div_div, div_div]
              refine div_le_div_of_nonneg_left hα_pos.le (by positivity) ?_
              calc Real.sqrt (((m + 1) * K : ℕ) + 1) * A
                  ≤ (2 * Real.sqrt ((m * K : ℕ) + 1)) * A :=
                    mul_le_mul_of_nonneg_right hratio_m hA_pos.le
                _ = Real.sqrt ((m * K : ℕ) + 1) * (2 * A) := by ring
    exact hcompare.trans (hsum_ico.trans hsub)
  have hdrop_le : η (m * K) * B ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right (hη_le_α _) hB_pos.le).trans_eq hαB
  have hacc := rmsprop1D_clamp_accum (η (m * K) * B) (fun j ↦ x (m * K + 1 + j)) d (K - 1)
    (by linarith) hx1_lo hx1_hi (fun j _ ↦ by dsimp [d]; split_ifs; positivity)
    (fun j hj ↦ by dsimp [d]; simp only [hj, ↓reduceIte]; exact hu_step j hj) hsum_budget
  have hmulK : (m + 1) * K = m * K + K := by ring
  refine ⟨fun j hj ↦ ?_, ?_, ?_⟩
  · cases j with
    | zero => simp only [add_zero, hxm]; norm_num
    | succ j' =>
      have hj' : j' ≤ K - 1 := by omega
      have h1 := hacc.1 j' hj'
      have hidx : m * K + (j' + 1) = m * K + 1 + j' := by ring
      rw [hidx]
      exact ⟨by linarith [h1.1], h1.2⟩
  · have hidx : (m + 1) * K = m * K + 1 + (K - 1) := by rw [hmulK]; omega
    rw [hidx]; exact hacc.2
  · have hidx : (m + 1) * K = m * K + (K - 1) + 1 := by rw [hmulK]; omega
    rw [hidx]; exact (hv_tail (K - 1) (by omega)).2

/-- Projected 1D RMSProp recursion on `[-1, 1]`:
`v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2` and
`x (t + 1) = max (-1) (min 1 (x t - η t * g t / √(v (t + 1) + ε)))`. -/
def rmsprop1DProjIter (β₂ ε v₀ : ℝ) (η g : ℕ → ℝ) (x₀ : ℝ) : ℕ → ℝ × ℝ :=
  Nat.rec (x₀, v₀) fun t prev ↦
    let vnext := β₂ * prev.2 + (1 - β₂) * g t ^ 2
    let xnext := max (-1) (min 1 (prev.1 - η t * g t / Real.sqrt (vnext + ε)))
    (xnext, vnext)

/-- **RMSProp fixed-`β₂` nonconvergence counterexample (`8.14`).**
For any fixed `0 < β₂ < 1` and `ε > 0`, there exist an integer period `K ≥ 3`, spike gradient
`C_grad > K - 1`, diminishing step size `η t = α / √(t + 1)` (`α > 0`), and initial condition
`x₀ = 1` on the convex linear periodic losses `f t x = g t * x` on `[-1, 1]` (whose time-average
has positive slope `(C_grad - (K - 1)) / K > 0`, uniquely minimized at `x* = -1`), such that:
1. Every iterate stays bounded away from `x* = -1` (`1 / 2 ≤ x t` for all `t`), and
2. Cumulative regret grows linearly:
   `∑ t ∈ range (m * K), (f t (x t) - f t (-1)) ≥ (m : ℝ) * (3 / 2)` (`[reddi2018]`).

This differs from [reddi2018] Theorem 3 by explicitly bounding the initial stabilizer `v₀ = 1` and
proving the invariant `x (m * K) = 1` for every period `m`. -/
@[main_result,
  cite reddi2018 "Theorem 3, nonconvergence of RMSProp with fixed beta_2" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := gradientDescent)
    (mode := nonConvergence)
    (rate := "Linear Ω(T) regret and x_t ≥ 1/2 away from x* = -1")]
theorem rmsprop_fixed_beta_nonconvergence_counterexample {β₂ ε : ℝ}
    (hβ0 : 0 < β₂) (hβ1 : β₂ < 1) (hε : 0 < ε) :
    ∃ (K : ℕ) (C_grad α : ℝ) (g : ℕ → ℝ),
      3 ≤ K ∧ (K : ℝ) < C_grad ∧ 0 < α ∧
      let η : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
      let x : ℕ → ℝ := fun t ↦ (rmsprop1DProjIter β₂ ε 1 η g 1 t).1
      (∀ t, 1 / 2 ≤ x t) ∧
      (∀ m : ℕ, ∑ t ∈ range (m * K), (g t * x t - g t * (-1 : ℝ)) ≥ (m : ℝ) * (3 / 2)) := by
  let A : ℝ := Real.sqrt (2 + ε)
  let B : ℝ := 1 / Real.sqrt (1 - β₂)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by linarith)
  have hB_pos : 0 < B := div_pos one_pos (Real.sqrt_pos.mpr (by linarith))
  have hA1 : 1 ≤ A := by
    have : (1 : ℝ) ≤ 2 + ε := by linarith
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt this
  have hB1 : 1 ≤ B := by
    have h1 : Real.sqrt (1 - β₂) ≤ 1 := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by linarith : 1 - β₂ ≤ 1)
    exact (one_le_div (Real.sqrt_pos.mpr (by linarith))).mpr h1
  let N : ℕ := max 4 (Nat.ceil (4 * A ^ 2 * B ^ 2) + 1)
  have hN4 : 4 ≤ N := le_max_left _ _
  have hN_gt : 4 * A ^ 2 * B ^ 2 < (N : ℝ) := by
    have h1 : 4 * A ^ 2 * B ^ 2 ≤ Nat.ceil (4 * A ^ 2 * B ^ 2) := Nat.le_ceil _
    have h2 : (Nat.ceil (4 * A ^ 2 * B ^ 2) : ℝ) + 1 ≤ N := by exact_mod_cast le_max_right 4 _
    linarith
  have hN_ge_2AB : 2 * A * B ≤ (N : ℝ) := by
    have hAB1 : 1 ≤ A * B := one_le_mul_of_one_le_of_one_le hA1 hB1
    have h1 : 2 * A * B ≤ 4 * A ^ 2 * B ^ 2 := by nlinarith
    linarith
  have htend_poly := rmsprop1D_poly_tendsto_zero hβ0 hβ1 N
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp (htend_poly.eventually_le_const zero_lt_one)
  let K : ℕ := (k₀ + 1) * (N + 1)
  have hK3 : 3 ≤ K := by dsimp [K]; nlinarith [Nat.zero_le k₀, hN4]
  let C_grad : ℝ := (K : ℝ) + 1
  have hCK : (K : ℝ) < C_grad := by dsimp [C_grad]; linarith
  have hC_pos : 0 < C_grad := by positivity
  have hC_ge4 : 4 ≤ C_grad := by
    have : (3 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK3
    dsimp [C_grad]; linarith
  have hk₀_bd : β₂ ^ k₀ * C_grad ^ 2 ≤ 1 := by
    have h := hk₀ k₀ le_rfl
    have hCeq : C_grad = ((k₀ : ℝ) + 1) * ((N : ℝ) + 1) + 1 := by
      dsimp [C_grad, K]; push_cast; ring
    rwa [← hCeq] at h
  let α : ℝ := Real.sqrt (1 - β₂) / 2
  have hα_pos : 0 < α := div_pos (Real.sqrt_pos.mpr (by linarith)) two_pos
  let g : ℕ → ℝ := fun t ↦ if t % K = 0 then C_grad else -1
  refine ⟨K, C_grad, α, g, hK3, hCK, hα_pos, ?_⟩
  dsimp only
  let η : ℕ → ℝ := fun t ↦ α / Real.sqrt ((t : ℝ) + 1)
  let x : ℕ → ℝ := fun t ↦ (rmsprop1DProjIter β₂ ε 1 η g 1 t).1
  let v : ℕ → ℝ := fun t ↦ (rmsprop1DProjIter β₂ ε 1 η g 1 t).2
  have hv_nn : ∀ t, 0 ≤ v t := fun t ↦ by
    induction t with
    | zero => norm_num [v, rmsprop1DProjIter]
    | succ k ih =>
      change 0 ≤ β₂ * v k + (1 - β₂) * g k ^ 2
      exact add_nonneg (mul_nonneg hβ0.le ih) (mul_nonneg (by linarith) (sq_nonneg _))
  have hx_step : ∀ t, x (t + 1) =
      max (-1) (min 1 (x t - (α / Real.sqrt ((t : ℝ) + 1)) * g t / Real.sqrt (v (t + 1) + ε))) :=
    fun _ ↦ rfl
  have hv_step : ∀ t, v (t + 1) = β₂ * v t + (1 - β₂) * g t ^ 2 := fun _ ↦ rfl
  have hg0_fn : ∀ m, g (m * K) = C_grad := fun m ↦ by simp [g]
  have hg_neg_fn : ∀ m j, j + 1 < K → g (m * K + (j + 1)) = -1 := fun m j hj ↦ by
    have hmod : (m * K + (j + 1)) % K = j + 1 := by
      rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
    simp [g, hmod]
  have hN_gt' : 4 * (2 + ε) * (1 / (1 - β₂)) < (N : ℝ) := by
    calc 4 * (2 + ε) * (1 / (1 - β₂))
        = 4 * A ^ 2 * B ^ 2 := by
          dsimp [A, B]
          rw [div_pow, one_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]
      _ < (N : ℝ) := hN_gt
  have h_period_step : ∀ m : ℕ, x (m * K) = 1 → v (m * K) ≤ C_grad ^ 2 →
      (∀ j, j < K → 1 / 2 ≤ x (m * K + j) ∧ x (m * K + j) ≤ 1) ∧
      x ((m + 1) * K) = 1 ∧ v ((m + 1) * K) ≤ C_grad ^ 2 :=
    rmsprop1D_period_step hβ0 hβ1 hε hN4 rfl hC_ge4 hk₀_bd hα_pos rfl hN_gt' hN_ge_2AB
      hv_nn hx_step hv_step hg0_fn hg_neg_fn
  have hperiod : ∀ m : ℕ, x (m * K) = 1 ∧ v (m * K) ≤ C_grad ^ 2 := fun m ↦ by
    induction m with
    | zero =>
      refine ⟨by simp only [zero_mul]; rfl, ?_⟩
      simp only [zero_mul]
      change (1 : ℝ) ≤ C_grad ^ 2
      nlinarith [hC_ge4]
    | succ m ih => exact (h_period_step m ih.1 ih.2).2
  refine ⟨fun t ↦ ?_, fun m ↦ ?_⟩
  · have ht : t = (t / K) * K + t % K := by
      rw [mul_comm, Nat.div_add_mod]
    rw [ht]
    have hper := (h_period_step (t / K) (hperiod (t / K)).1 (hperiod (t / K)).2).1
      (t % K) (Nat.mod_lt t (by omega))
    exact hper.1
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [show (m + 1) * K = m * K + K by ring, sum_range_add]
      have hper := h_period_step m (hperiod m).1 (hperiod m).2
      have hblock : (4 : ℝ) ≤
          ∑ j ∈ range K, (g (m * K + j) * x (m * K + j) - g (m * K + j) * (-1 : ℝ)) := by
        nth_rw 1 [show K = (K - 1) + 1 by omega]
        rw [sum_range_succ']
        have hg0 : g (m * K + 0) = C_grad := by simp [g]
        have hx0 : x (m * K + 0) = 1 := by simp [(hperiod m).1]
        have hhead : g (m * K + 0) * x (m * K + 0) - g (m * K + 0) * (-1 : ℝ) = 2 * C_grad := by
          rw [hg0, hx0]; ring
        have htail : -2 * ((K - 1 : ℕ) : ℝ) ≤ ∑ j ∈ range (K - 1),
            (g (m * K + (j + 1)) * x (m * K + (j + 1)) - g (m * K + (j + 1)) * (-1 : ℝ)) := by
          calc -2 * ((K - 1 : ℕ) : ℝ)
              = ∑ _j ∈ range (K - 1), (-2 : ℝ) := by
                rw [sum_const, card_range, nsmul_eq_mul]; ring
            _ ≤ ∑ j ∈ range (K - 1),
                  (g (m * K + (j + 1)) * x (m * K + (j + 1)) -
                    g (m * K + (j + 1)) * (-1 : ℝ)) := by
                refine sum_le_sum fun j hj ↦ ?_
                have hjK : j + 1 < K := by rw [Finset.mem_range] at hj; omega
                have hgj : g (m * K + (j + 1)) = -1 := hg_neg_fn m j hjK
                have hxj := (hper.1 (j + 1) hjK).2
                rw [hgj]; linarith
        have hK_eq : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by
          simpa only [Nat.cast_one] using Nat.cast_sub (by omega : 1 ≤ K)
        rw [hhead]
        dsimp [C_grad]
        linarith
      push_cast
      linarith

end OptimizationDynamics.StochasticOptimization
