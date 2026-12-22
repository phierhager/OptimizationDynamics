/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Foundations.Probability.Martingale.RobbinsSiegmund
public import Mathlib.Probability.Process.Filtration

/-!
# Two-timescale stochastic approximation (`8.05`)

Finite-time mean-square bounds and almost-sure convergence for coupled fast–slow stochastic
approximation updates on real Hilbert spaces `E₁, E₂`:
* Slow iterate: `x (n + 1) = x n - α n • (F₁ (x n) (y n) + ξ₁ n)`
* Fast iterate: `y (n + 1) = y n - β n • (F₂ (x n) (y n) + ξ₂ n)`

around a slow equilibrium `xStar` and `L_y`-Lipschitz fast equilibrium map `yStar : E₁ → E₂`:

1. **Constant-step finite-time bound (`two_timescale_const_step_mean_square_le`)**:
   Geometric decay `(1 - ρ)^n` of the coupled Lyapunov function
   `E[‖x n - xStar‖²] + (8 L₁₂² / (κ₁ κ₂)) (α₀ / β₀) E[‖y n - yStar (x n)‖²]`
   up to an `O(α₀ + β₀)` noise floor (`[kaledin2020]`).
2. **Diminishing-step finite-time bound (`two_timescale_diminishing_mean_square_le`)**:
   With two-timescale stepsizes `α n = c_α / (n + γ)` and `β n = c_β / (n + γ)^(2/3)`,
   both the slow error `E[‖x n - xStar‖²]` and fast tracking error `E[‖y n - yStar (x n)‖²]`
   converge at rate `O(1 / (n + γ)^(2/3))` (`[kaledin2020]`).
3. **Almost-sure convergence (`two_timescale_almost_sure_convergence`)**:
   Under standard Borkar conditions `∑ α n = ∞`, `∑ β n = ∞`, `∑ (α n² + β n²) < ∞`,
   `∑ (α n² / β n) < ∞`, and `α n / β n → 0`, both `x n → xStar` and `y n → yStar xStar`
   hold almost surely via `MeasureTheory.robbinsSiegmund` (`[borkar1997]`).
-/

noncomputable section

set_option linter.style.longFile 2300

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

section Recursion

/-- Coupled two-timescale stochastic approximation recursion:
`x (n + 1) = x n - α n • (F₁ (x n) (y n) + ξ₁ n)` and
`y (n + 1) = y n - β n • (F₂ (x n) (y n) + ξ₂ n)`. -/
def twoTimescaleSA {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [SMul ℝ E₁]
    [NormedAddCommGroup E₂] [SMul ℝ E₂]
    (F₁ : E₁ → E₂ → E₁) (F₂ : E₁ → E₂ → E₂)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂)
    (x₀ : E₁) (y₀ : E₂) : ℕ → Ω → E₁ × E₂
  | 0, _ => (x₀, y₀)
  | n + 1, ω =>
    let cur := twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω
    (cur.1 - α n • (F₁ cur.1 cur.2 + ξ₁ n ω),
     cur.2 - β n • (F₂ cur.1 cur.2 + ξ₂ n ω))

@[simp, nolint provenance taxonomy]
theorem twoTimescaleSA_zero {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [SMul ℝ E₁] [NormedAddCommGroup E₂] [SMul ℝ E₂]
    (F₁ : E₁ → E₂ → E₁) (F₂ : E₁ → E₂ → E₂)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂)
    (x₀ : E₁) (y₀ : E₂) (ω : Ω) :
    twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ 0 ω = (x₀, y₀) := rfl

@[simp, nolint provenance taxonomy]
theorem twoTimescaleSA_succ_fst {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [SMul ℝ E₁] [NormedAddCommGroup E₂] [SMul ℝ E₂]
    (F₁ : E₁ → E₂ → E₁) (F₂ : E₁ → E₂ → E₂)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂)
    (x₀ : E₁) (y₀ : E₂) (n : ℕ) (ω : Ω) :
    (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ (n + 1) ω).1 =
      (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1 -
        α n • (F₁ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
          (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2 + ξ₁ n ω) := rfl

@[simp, nolint provenance taxonomy]
theorem twoTimescaleSA_succ_snd {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [SMul ℝ E₁] [NormedAddCommGroup E₂] [SMul ℝ E₂]
    (F₁ : E₁ → E₂ → E₁) (F₂ : E₁ → E₂ → E₂)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂)
    (x₀ : E₁) (y₀ : E₂) (n : ℕ) (ω : Ω) :
    (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ (n + 1) ω).2 =
      (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2 -
        β n • (F₂ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
          (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2 + ξ₂ n ω) := rfl

end Recursion

section Helpers

private lemma young_two_timescale_slow {κ₁ α dx dy c_inner : ℝ}
    (hκ₁ : 0 < κ₁) (hα : 0 ≤ α) (L₁₂ : ℝ)
    (hc : c_inner ≤ L₁₂ * dy * dx) :
    2 * α * c_inner ≤ (κ₁ * α / 2) * dx ^ 2 + (2 * L₁₂ ^ 2 / κ₁) * α * dy ^ 2 := by
  have hsq : 0 ≤ (κ₁ * dx - 2 * L₁₂ * dy) ^ 2 := sq_nonneg _
  have h1 : 2 * L₁₂ * dy * dx ≤ (κ₁ / 2) * dx ^ 2 + (2 * L₁₂ ^ 2 / κ₁) * dy ^ 2 := by
    have hk : 0 < 2 * κ₁ := by positivity
    have hk0 : κ₁ ≠ 0 := hκ₁.ne'
    have e1 : 2 * κ₁ * ((κ₁ / 2) * dx ^ 2) = (κ₁ * dx) ^ 2 := by ring
    have e2 : 2 * κ₁ * ((2 * L₁₂ ^ 2 / κ₁) * dy ^ 2) = (2 * L₁₂ * dy) ^ 2 := by
      field_simp
    have e3 : 2 * κ₁ * (2 * L₁₂ * dy * dx) = 2 * (κ₁ * dx) * (2 * L₁₂ * dy) := by ring
    have hmul : 2 * κ₁ * (2 * L₁₂ * dy * dx) ≤
        2 * κ₁ * ((κ₁ / 2) * dx ^ 2 + (2 * L₁₂ ^ 2 / κ₁) * dy ^ 2) := by
      rw [mul_add]
      nlinarith
    exact le_of_mul_le_mul_left hmul hk
  have h2 : 2 * α * c_inner ≤ α * (2 * L₁₂ * dy * dx) := by
    have := mul_le_mul_of_nonneg_left hc hα
    linarith
  have h3 := mul_le_mul_of_nonneg_left h1 hα
  linarith

private lemma young_norm_add_sq_fast {E : Type*} [NormedAddCommGroup E]
    {βκ : ℝ} (hpos : 0 < βκ) (hle : βκ ≤ 1) (a b : E) :
    ‖a + b‖ ^ 2 ≤ (1 + βκ / 2) * ‖a‖ ^ 2 + (3 / βκ) * ‖b‖ ^ 2 := by
  have htri : ‖a + b‖ ^ 2 ≤ ‖a‖ ^ 2 + 2 * ‖a‖ * ‖b‖ + ‖b‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
    linarith
  have hyoung : 2 * ‖a‖ * ‖b‖ ≤ (βκ / 2) * ‖a‖ ^ 2 + (2 / βκ) * ‖b‖ ^ 2 := by
    have hsq : 0 ≤ (βκ * ‖a‖ - 2 * ‖b‖) ^ 2 := sq_nonneg _
    have hk : 0 < 2 * βκ := by positivity
    have hk0 : βκ ≠ 0 := hpos.ne'
    have e1 : 2 * βκ * ((βκ / 2) * ‖a‖ ^ 2) = (βκ * ‖a‖) ^ 2 := by ring
    have e2 : 2 * βκ * ((2 / βκ) * ‖b‖ ^ 2) = (2 * ‖b‖) ^ 2 := by field_simp
    have e3 : 2 * βκ * (2 * ‖a‖ * ‖b‖) = 2 * (βκ * ‖a‖) * (2 * ‖b‖) := by ring
    have hmul : 2 * βκ * (2 * ‖a‖ * ‖b‖) ≤
        2 * βκ * ((βκ / 2) * ‖a‖ ^ 2 + (2 / βκ) * ‖b‖ ^ 2) := by
      rw [mul_add]; nlinarith
    exact le_of_mul_le_mul_left hmul hk
  have h3 : (1 + 2 / βκ) * ‖b‖ ^ 2 ≤ (3 / βκ) * ‖b‖ ^ 2 := by
    have hk0 : βκ ≠ 0 := hpos.ne'
    have hdiv : 1 + 2 / βκ ≤ 3 / βκ := by
      rw [show 1 + 2 / βκ = (βκ + 2) / βκ by field_simp]
      exact div_le_div_of_nonneg_right (by linarith) hpos.le
    exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  linarith

private lemma integrable_inner_two_timescale {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans ?_
  change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2
  nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma condExp_inner_zero_two_timescale {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {u ξ : Ω → E} {n : ℕ}
    (hum : StronglyMeasurable[ℱ n] u) (hu2 : MemLp u 2 μ)
    (hξ2 : MemLp ξ 2 μ) (hξ_zero : μ[ξ | ℱ n] =ᵐ[μ] 0) :
    μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ :=
    integrable_inner_two_timescale hu2 hξ2
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hum hint
    (hξ2.integrable one_le_two)
  filter_upwards [hpull, hξ_zero] with ω h1 h2
  change μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | ℱ n] ω = _ at h1
  change μ[ξ | ℱ n] ω = 0 at h2
  rw [h1, h2, map_zero, Pi.zero_apply]

private lemma twoTimescaleSA_regularity {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {yStar : E₁ → E₂} {xStar : E₁}
    {L₁ L₁₂ L₂ L_y : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hF₁_cont : Continuous (Function.uncurry F₁))
    (hF₂_cont : Continuous (Function.uncurry F₂))
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ) :
    let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
    let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
    (∀ n, StronglyMeasurable[ℱ n] (x n)) ∧
    (∀ n, StronglyMeasurable[ℱ n] (y n)) ∧
    (∀ n, MemLp (x n) 2 μ) ∧
    (∀ n, MemLp (y n) 2 μ) ∧
    (∀ n, MemLp (fun ω ↦ F₁ (x n ω) (y n ω)) 2 μ) ∧
    (∀ n, MemLp (fun ω ↦ F₂ (x n ω) (y n ω)) 2 μ) ∧
    (∀ n, MemLp (fun ω ↦ yStar (x n ω)) 2 μ) := by
  let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
  let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
  have hyStar_cont : Continuous yStar := by
    rw [continuous_iff_continuousAt]
    intro u
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (L_y + 1), by positivity, fun {v} hv ↦ ?_⟩
    calc dist (yStar v) (yStar u) = ‖yStar v - yStar u‖ := dist_eq_norm _ _
      _ ≤ L_y * ‖v - u‖ := hyStar_lip v u
      _ ≤ (L_y + 1) * dist v u := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_y + 1) * (ε / (L_y + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hyStar_memLp : ∀ {u : Ω → E₁}, AEStronglyMeasurable u μ → MemLp u 2 μ →
      MemLp (fun ω ↦ yStar (u ω)) 2 μ := by
    intro u hum hu2
    have hG : MemLp (fun ω ↦ L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖) 2 μ :=
      ((hu2.norm.add (memLp_const ‖xStar‖)).const_mul L_y).add (memLp_const ‖yStar xStar‖)
    refine hG.of_le (hyStar_cont.comp_aestronglyMeasurable hum) (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖ := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc ‖yStar (u ω)‖ = ‖(yStar (u ω) - yStar xStar) + yStar xStar‖ := by abel_nf
      _ ≤ ‖yStar (u ω) - yStar xStar‖ + ‖yStar xStar‖ := norm_add_le _ _
      _ ≤ L_y * ‖u ω - xStar‖ + ‖yStar xStar‖ := by gcongr; exact hyStar_lip _ _
      _ ≤ L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖ := by gcongr; exact norm_sub_le _ _
  have hF₁_memLp : ∀ {u : Ω → E₁} {v : Ω → E₂},
      AEStronglyMeasurable u μ → AEStronglyMeasurable v μ →
      MemLp u 2 μ → MemLp v 2 μ →
      MemLp (fun ω ↦ F₁ (u ω) (v ω)) 2 μ := by
    intro u v hum hvm hu2 hv2
    have hG : MemLp (fun ω ↦ L₁ * (‖u ω‖ + ‖xStar‖) +
        L₁₂ * (‖v ω‖ + L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖)) 2 μ :=
      ((hu2.norm.add (memLp_const ‖xStar‖)).const_mul L₁).add
        ((((hv2.norm.add ((hu2.norm.add (memLp_const ‖xStar‖)).const_mul L_y)).add
          (memLp_const ‖yStar xStar‖))).const_mul L₁₂)
    refine hG.of_le (hF₁_cont.comp_aestronglyMeasurable (hum.prodMk hvm)) (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ L₁ * (‖u ω‖ + ‖xStar‖) +
        L₁₂ * (‖v ω‖ + L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hy_norm : ‖yStar (u ω)‖ ≤ L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖ := by
      calc ‖yStar (u ω)‖ = ‖(yStar (u ω) - yStar xStar) + yStar xStar‖ := by abel_nf
        _ ≤ ‖yStar (u ω) - yStar xStar‖ + ‖yStar xStar‖ := norm_add_le _ _
        _ ≤ L_y * ‖u ω - xStar‖ + ‖yStar xStar‖ := by gcongr; exact hyStar_lip _ _
        _ ≤ L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖ := by gcongr; exact norm_sub_le _ _
    calc ‖F₁ (u ω) (v ω)‖
        = ‖(F₁ (u ω) (v ω) - F₁ (u ω) (yStar (u ω))) + F₁ (u ω) (yStar (u ω))‖ := by abel_nf
      _ ≤ ‖F₁ (u ω) (v ω) - F₁ (u ω) (yStar (u ω))‖ + ‖F₁ (u ω) (yStar (u ω))‖ := norm_add_le _ _
      _ ≤ L₁₂ * ‖v ω - yStar (u ω)‖ + L₁ * ‖u ω - xStar‖ :=
          add_le_add (hF₁_coup _ _) (hF₁_bar_lip _)
      _ ≤ L₁₂ * (‖v ω‖ + ‖yStar (u ω)‖) + L₁ * (‖u ω‖ + ‖xStar‖) := by
          gcongr <;> exact norm_sub_le _ _
      _ ≤ L₁ * (‖u ω‖ + ‖xStar‖) +
          L₁₂ * (‖v ω‖ + L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖) := by
          linarith [mul_le_mul_of_nonneg_left hy_norm hL₁₂]
  have hF₂_memLp : ∀ {u : Ω → E₁} {v : Ω → E₂},
      AEStronglyMeasurable u μ → AEStronglyMeasurable v μ →
      MemLp u 2 μ → MemLp v 2 μ →
      MemLp (fun ω ↦ F₂ (u ω) (v ω)) 2 μ := by
    intro u v hum hvm hu2 hv2
    have hG : MemLp (fun ω ↦ L₂ * (‖v ω‖ + L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖)) 2 μ :=
      (((hv2.norm.add ((hu2.norm.add (memLp_const ‖xStar‖)).const_mul L_y)).add
        (memLp_const ‖yStar xStar‖))).const_mul L₂
    refine hG.of_le (hF₂_cont.comp_aestronglyMeasurable (hum.prodMk hvm)) (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ L₂ * (‖v ω‖ + L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖) := by positivity
    rw [Real.norm_of_nonneg hnn]
    have hy_norm : ‖yStar (u ω)‖ ≤ L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖ := by
      calc ‖yStar (u ω)‖ = ‖(yStar (u ω) - yStar xStar) + yStar xStar‖ := by abel_nf
        _ ≤ ‖yStar (u ω) - yStar xStar‖ + ‖yStar xStar‖ := norm_add_le _ _
        _ ≤ L_y * ‖u ω - xStar‖ + ‖yStar xStar‖ := by gcongr; exact hyStar_lip _ _
        _ ≤ L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖ := by gcongr; exact norm_sub_le _ _
    calc ‖F₂ (u ω) (v ω)‖ ≤ L₂ * ‖v ω - yStar (u ω)‖ := hF₂_bound _ _
      _ ≤ L₂ * (‖v ω‖ + ‖yStar (u ω)‖) := by gcongr; exact norm_sub_le _ _
      _ ≤ L₂ * (‖v ω‖ + L_y * (‖u ω‖ + ‖xStar‖) + ‖yStar xStar‖) := by
          linarith [mul_le_mul_of_nonneg_left hy_norm hL₂]
  have hmain : ∀ n, StronglyMeasurable[ℱ n] (x n) ∧ StronglyMeasurable[ℱ n] (y n) ∧
      MemLp (x n) 2 μ ∧ MemLp (y n) 2 μ := by
    intro n
    induction n with
    | zero =>
      exact ⟨stronglyMeasurable_const, stronglyMeasurable_const, memLp_const x₀, memLp_const y₀⟩
    | succ k ih =>
      rcases ih with ⟨hxk_m, hyk_m, hxk_lp, hyk_lp⟩
      have hxk1 : StronglyMeasurable[ℱ (k + 1)] (x k) := hxk_m.mono (ℱ.mono (Nat.le_succ k))
      have hyk1 : StronglyMeasurable[ℱ (k + 1)] (y k) := hyk_m.mono (ℱ.mono (Nat.le_succ k))
      have hF₁m : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F₁ (x k ω) (y k ω)) :=
        hF₁_cont.comp_stronglyMeasurable (hxk1.prodMk hyk1)
      have hF₂m : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F₂ (x k ω) (y k ω)) :=
        hF₂_cont.comp_stronglyMeasurable (hxk1.prodMk hyk1)
      have hF₁lp := hF₁_memLp (hxk_m.mono (ℱ.le k)).aestronglyMeasurable
        (hyk_m.mono (ℱ.le k)).aestronglyMeasurable hxk_lp hyk_lp
      have hF₂lp := hF₂_memLp (hxk_m.mono (ℱ.le k)).aestronglyMeasurable
        (hyk_m.mono (ℱ.le k)).aestronglyMeasurable hxk_lp hyk_lp
      refine ⟨?_, ?_, ?_, ?_⟩
      · change StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ x k ω - α k • (F₁ (x k ω) (y k ω) + ξ₁ k ω))
        exact hxk1.sub ((hF₁m.add (hξ₁_m k)).const_smul (α k))
      · change StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ y k ω - β k • (F₂ (x k ω) (y k ω) + ξ₂ k ω))
        exact hyk1.sub ((hF₂m.add (hξ₂_m k)).const_smul (β k))
      · change MemLp (fun ω ↦ x k ω - α k • (F₁ (x k ω) (y k ω) + ξ₁ k ω)) 2 μ
        exact hxk_lp.sub ((hF₁lp.add (hξ₁_lp k)).const_smul (α k))
      · change MemLp (fun ω ↦ y k ω - β k • (F₂ (x k ω) (y k ω) + ξ₂ k ω)) 2 μ
        exact hyk_lp.sub ((hF₂lp.add (hξ₂_lp k)).const_smul (β k))
  refine ⟨fun n ↦ (hmain n).1, fun n ↦ (hmain n).2.1, fun n ↦ (hmain n).2.2.1,
    fun n ↦ (hmain n).2.2.2, ?_, ?_, ?_⟩
  · intro n
    exact hF₁_memLp ((hmain n).1.mono (ℱ.le n)).aestronglyMeasurable
      ((hmain n).2.1.mono (ℱ.le n)).aestronglyMeasurable (hmain n).2.2.1 (hmain n).2.2.2
  · intro n
    exact hF₂_memLp ((hmain n).1.mono (ℱ.le n)).aestronglyMeasurable
      ((hmain n).2.1.mono (ℱ.le n)).aestronglyMeasurable (hmain n).2.2.1 (hmain n).2.2.2
  · intro n
    exact hyStar_memLp ((hmain n).1.mono (ℱ.le n)).aestronglyMeasurable (hmain n).2.2.1

private lemma twoTimescaleSA_cond_slow {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {yStar : E₁ → E₂} {xStar : E₁}
    {L₁ L₁₂ L₂ L_y κ₁ σ₁ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁)
    (hF₁_cont : Continuous (Function.uncurry F₁))
    (hF₂_cont : Continuous (Function.uncurry F₂))
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_mono : ∀ u, κ₁ * ‖u - xStar‖ ^ 2 ≤ ⟪F₁ u (yStar u), u - xStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (k : ℕ) (hαk : 0 ≤ α k) :
    let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
    let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
    μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
        (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        α k ^ 2 * σ₁ ^ 2 := by
  let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
  let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
  obtain ⟨hx_sm, hy_sm, hx_lp, hy_lp, hF₁_lp, _hF₂_lp, hyStar_lp⟩ :=
    twoTimescaleSA_regularity hL₁ hL₁₂ hL₂ hL_y hF₁_cont hF₂_cont hyStar_lip
      hF₁_bar_lip hF₁_coup hF₂_bound α β ξ₁ ξ₂ x₀ y₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp
  have hyStar_cont : Continuous yStar := by
    rw [continuous_iff_continuousAt]
    intro u
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (L_y + 1), by positivity, fun {v} hv ↦ ?_⟩
    calc dist (yStar v) (yStar u) = ‖yStar v - yStar u‖ := dist_eq_norm _ _
      _ ≤ L_y * ‖v - u‖ := hyStar_lip v u
      _ ≤ (L_y + 1) * dist v u := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_y + 1) * (ε / (L_y + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hF₁m : StronglyMeasurable[ℱ k] (fun ω ↦ F₁ (x k ω) (y k ω)) :=
    hF₁_cont.comp_stronglyMeasurable ((hx_sm k).prodMk (hy_sm k))
  have hyStar_m : StronglyMeasurable[ℱ k] (fun ω ↦ yStar (x k ω)) :=
    hyStar_cont.comp_stronglyMeasurable (hx_sm k)
  have hce_xξ : μ[fun ω ↦ ⟪x k ω - xStar, ξ₁ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
    condExp_inner_zero_two_timescale ((hx_sm k).sub stronglyMeasurable_const)
      ((hx_lp k).sub (memLp_const xStar)) (hξ₁_lp k) (hξ₁_zero k)
  have hce_F₁ξ : μ[fun ω ↦ ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
    condExp_inner_zero_two_timescale hF₁m (hF₁_lp k) (hξ₁_lp k) (hξ₁_zero k)
  have ix_next : Integrable (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) μ :=
    ((hx_lp (k + 1)).sub (memLp_const xStar)).norm.integrable_sq
  have ix_cur : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
    ((hx_lp k).sub (memLp_const xStar)).norm.integrable_sq
  have iy_err : Integrable (fun ω ↦ ‖y k ω - yStar (x k ω)‖ ^ 2) μ :=
    ((hy_lp k).sub (hyStar_lp k)).norm.integrable_sq
  have iF₁ : Integrable (fun ω ↦ ‖F₁ (x k ω) (y k ω)‖ ^ 2) μ := (hF₁_lp k).norm.integrable_sq
  have iξ₁ : Integrable (fun ω ↦ ‖ξ₁ k ω‖ ^ 2) μ := (hξ₁_lp k).norm.integrable_sq
  have hslow : μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
        (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        α k ^ 2 * σ₁ ^ 2 := by
    have hpt (ω : Ω) : ‖x (k + 1) ω - xStar‖ ^ 2 ≤
        (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
          (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 +
          α k ^ 2 * ‖ξ₁ k ω‖ ^ 2 - 2 * α k * ⟪x k ω - xStar, ξ₁ k ω⟫_ℝ +
          2 * α k ^ 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ := by
      have hsucc : x (k + 1) ω - xStar =
          (x k ω - xStar) - α k • (F₁ (x k ω) (y k ω) + ξ₁ k ω) := by
        dsimp [x, y]; rw [sub_right_comm]
      rw [hsucc, norm_sub_sq_real, real_inner_smul_right, inner_add_right,
        norm_smul, Real.norm_of_nonneg hαk, mul_pow, norm_add_sq_real]
      have hsplit : ⟪x k ω - xStar, F₁ (x k ω) (y k ω)⟫_ℝ =
          ⟪x k ω - xStar, F₁ (x k ω) (yStar (x k ω))⟫_ℝ +
          ⟪x k ω - xStar, F₁ (x k ω) (y k ω) - F₁ (x k ω) (yStar (x k ω))⟫_ℝ := by
        rw [← inner_add_right, add_sub_cancel]
      have hm := hF₁_mono (x k ω)
      rw [real_inner_comm] at hm
      have hm_α : 2 * α k * (κ₁ * ‖x k ω - xStar‖ ^ 2) ≤
          2 * α k * ⟪x k ω - xStar, F₁ (x k ω) (yStar (x k ω))⟫_ℝ :=
        mul_le_mul_of_nonneg_left hm (by positivity)
      have hc : -⟪x k ω - xStar, F₁ (x k ω) (y k ω) - F₁ (x k ω) (yStar (x k ω))⟫_ℝ ≤
          L₁₂ * ‖y k ω - yStar (x k ω)‖ * ‖x k ω - xStar‖ :=
        (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans
          ((mul_le_mul_of_nonneg_left (hF₁_coup _ _) (norm_nonneg _)).trans_eq (by ring)))
      have hy := young_two_timescale_slow hκ₁ hαk L₁₂ hc
      have hF₁_sq : ‖F₁ (x k ω) (y k ω)‖ ^ 2 ≤
          2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 := by
        have htri : ‖F₁ (x k ω) (y k ω)‖ ≤
            L₁ * ‖x k ω - xStar‖ + L₁₂ * ‖y k ω - yStar (x k ω)‖ := by
          calc ‖F₁ (x k ω) (y k ω)‖
              = ‖(F₁ (x k ω) (y k ω) - F₁ (x k ω) (yStar (x k ω))) +
                  F₁ (x k ω) (yStar (x k ω))‖ := by abel_nf
            _ ≤ ‖F₁ (x k ω) (y k ω) - F₁ (x k ω) (yStar (x k ω))‖ +
                  ‖F₁ (x k ω) (yStar (x k ω))‖ := norm_add_le _ _
            _ ≤ L₁₂ * ‖y k ω - yStar (x k ω)‖ + L₁ * ‖x k ω - xStar‖ :=
                  add_le_add (hF₁_coup _ _) (hF₁_bar_lip _)
            _ = L₁ * ‖x k ω - xStar‖ + L₁₂ * ‖y k ω - yStar (x k ω)‖ := add_comm _ _
        have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have hd : (L₁ * ‖x k ω - xStar‖ + L₁₂ * ‖y k ω - yStar (x k ω)‖) ^ 2 ≤
            2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 := by
          nlinarith [sq_nonneg (L₁ * ‖x k ω - xStar‖ - L₁₂ * ‖y k ω - yStar (x k ω)‖)]
        exact hsq.trans hd
      have hα_F₁ : α k ^ 2 * ‖F₁ (x k ω) (y k ω)‖ ^ 2 ≤
          2 * α k ^ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
            2 * α k * L₁₂ ^ 2 * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 := by
        have hm1 := mul_le_mul_of_nonneg_left hF₁_sq (sq_nonneg (α k))
        exact hm1.trans_eq (by ring)
      rw [hsplit]
      have hκ_nn : 0 ≤ κ₁ * α k * ‖x k ω - xStar‖ ^ 2 := by positivity
      ring_nf at hm_α hy hα_F₁ hκ_nn ⊢
      linarith [hm_α, hy, hα_F₁, hκ_nn]
    let r₁ (ω : Ω) : ℝ := (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2
    let r₂ (ω : Ω) : ℝ :=
      (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2
    let r₃ (ω : Ω) : ℝ := α k ^ 2 * ‖ξ₁ k ω‖ ^ 2
    let r₄ (ω : Ω) : ℝ := 2 * α k * ⟪x k ω - xStar, ξ₁ k ω⟫_ℝ
    let r₅ (ω : Ω) : ℝ := 2 * α k ^ 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ
    have i₁ : Integrable r₁ μ := ix_cur.const_mul _
    have i₂ : Integrable r₂ μ := iy_err.const_mul _
    have i₃ : Integrable r₃ μ := iξ₁.const_mul _
    have i₄ : Integrable r₄ μ :=
      (integrable_inner_two_timescale ((hx_lp k).sub (memLp_const xStar)) (hξ₁_lp k)).const_mul _
    have i₅ : Integrable r₅ μ := (integrable_inner_two_timescale (hF₁_lp k) (hξ₁_lp k)).const_mul _
    have hm := condExp_mono (m := ℱ k) ix_next ((((i₁.add i₂).add i₃).sub i₄).add i₅)
      (ae_of_all _ hpt)
    have hr₁_m : StronglyMeasurable[ℱ k] r₁ :=
      ((hx_sm k).sub stronglyMeasurable_const).norm.pow 2 |>.const_mul _
    have hr₂_m : StronglyMeasurable[ℱ k] r₂ :=
      ((hy_sm k).sub hyStar_m).norm.pow 2 |>.const_mul _
    have hce_12 : μ[fun ω ↦ r₁ ω + r₂ ω | ℱ k] =ᵐ[μ] fun ω ↦ r₁ ω + r₂ ω :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le k) (hr₁_m.add hr₂_m) (i₁.add i₂))
    have hce_3 : μ[r₃ | ℱ k] =ᵐ[μ] fun ω ↦ α k ^ 2 * μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω :=
      condExp_smul (α k ^ 2) (fun ω ↦ ‖ξ₁ k ω‖ ^ 2) (ℱ k)
    have hce_4 : μ[r₄ | ℱ k] =ᵐ[μ] 0 := by
      have hs : μ[fun ω ↦ (2 * α k) * ⟪x k ω - xStar, ξ₁ k ω⟫_ℝ | ℱ k] =ᵐ[μ]
          fun ω ↦ (2 * α k) * μ[fun ω' ↦ ⟪x k ω' - xStar, ξ₁ k ω'⟫_ℝ | ℱ k] ω :=
        condExp_smul (2 * α k) (fun ω ↦ ⟪x k ω - xStar, ξ₁ k ω⟫_ℝ) (ℱ k)
      filter_upwards [hs, hce_xξ] with ω hsω h0ω
      change μ[r₄ | ℱ k] ω = (2 * α k) * μ[fun ω' ↦ ⟪x k ω' - xStar, ξ₁ k ω'⟫_ℝ | ℱ k] ω at hsω
      change μ[fun ω' ↦ ⟪x k ω' - xStar, ξ₁ k ω'⟫_ℝ | ℱ k] ω = 0 at h0ω
      rw [hsω, h0ω, mul_zero]; rfl
    have hce_5 : μ[r₅ | ℱ k] =ᵐ[μ] 0 := by
      have hs : μ[fun ω ↦ (2 * α k ^ 2) * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ | ℱ k] =ᵐ[μ]
          fun ω ↦ (2 * α k ^ 2) * μ[fun ω' ↦ ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω :=
        condExp_smul (2 * α k ^ 2) (fun ω ↦ ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ) (ℱ k)
      filter_upwards [hs, hce_F₁ξ] with ω hsω h0ω
      change μ[r₅ | ℱ k] ω = (2 * α k ^ 2) *
        μ[fun ω' ↦ ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω at hsω
      change μ[fun ω' ↦ ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω = 0 at h0ω
      rw [hsω, h0ω, mul_zero]; rfl
    have hadd1 := condExp_add ((((i₁.add i₂).add i₃).sub i₄)) i₅ (ℱ k)
    have hadd2 := condExp_sub ((i₁.add i₂).add i₃) i₄ (ℱ k)
    have hadd3 := condExp_add (i₁.add i₂) i₃ (ℱ k)
    filter_upwards [hm, hadd1, hadd2, hadd3, hce_12, hce_3, hce_4, hce_5, hξ₁_var k] with
      ω hmω ha1 ha2 ha3 h12 h3 h4 h5 hvω
    have hv' : μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω ≤ σ₁ ^ 2 := hvω
    have hα2_nn : 0 ≤ α k ^ 2 := sq_nonneg (α k)
    have ha1_eq : μ[fun ω' ↦ (((r₁ ω' + r₂ ω') + r₃ ω') - r₄ ω') + r₅ ω' | ℱ k] ω =
        μ[fun ω' ↦ ((r₁ ω' + r₂ ω') + r₃ ω') - r₄ ω' | ℱ k] ω + μ[r₅ | ℱ k] ω := ha1
    have ha2_eq : μ[fun ω' ↦ ((r₁ ω' + r₂ ω') + r₃ ω') - r₄ ω' | ℱ k] ω =
        μ[fun ω' ↦ (r₁ ω' + r₂ ω') + r₃ ω' | ℱ k] ω - μ[r₄ | ℱ k] ω := ha2
    have ha3_eq : μ[fun ω' ↦ (r₁ ω' + r₂ ω') + r₃ ω' | ℱ k] ω =
        μ[fun ω' ↦ r₁ ω' + r₂ ω' | ℱ k] ω + μ[r₃ | ℱ k] ω := ha3
    have h12_eq : μ[fun ω' ↦ r₁ ω' + r₂ ω' | ℱ k] ω = r₁ ω + r₂ ω := h12
    have h3_eq : μ[r₃ | ℱ k] ω = α k ^ 2 * μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω := h3
    have h4_eq : μ[r₄ | ℱ k] ω = 0 := h4
    have h5_eq : μ[r₅ | ℱ k] ω = 0 := h5
    dsimp [r₁, r₂] at h12_eq
    have hm_eq : μ[fun ω' ↦ ‖x (k + 1) ω' - xStar‖ ^ 2 | ℱ k] ω ≤
        μ[fun ω' ↦ (((r₁ ω' + r₂ ω') + r₃ ω') - r₄ ω') + r₅ ω' | ℱ k] ω := hmω
    have hv_mul : α k ^ 2 * μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω ≤ α k ^ 2 * σ₁ ^ 2 :=
      mul_le_mul_of_nonneg_left hv' hα2_nn
    linarith [hm_eq, ha1_eq, ha2_eq, ha3_eq, h12_eq, h3_eq, h4_eq, h5_eq, hv_mul]
  exact hslow

private lemma twoTimescaleSA_cond_fast {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {yStar : E₁ → E₂} {xStar : E₁}
    {L₁ L₁₂ L₂ L_y κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous (Function.uncurry F₁))
    (hF₂_cont : Continuous (Function.uncurry F₂))
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_mono : ∀ u v, κ₂ * ‖v - yStar u‖ ^ 2 ≤ ⟪F₂ u v, v - yStar u⟫_ℝ)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2)
    (k : ℕ) (hαk : 0 ≤ α k) (hβk : 0 < β k)
    (hβL : β k * L₂ ^ 2 ≤ κ₂) (hβκ : β k * κ₂ ≤ 1) :
    let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
    let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
    μ[fun ω ↦ ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - β k * κ₂ / 2) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        (3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) *
          (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 + σ₁ ^ 2) +
        2 * β k ^ 2 * σ₂ ^ 2 := by
  let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
  let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
  obtain ⟨hx_sm, hy_sm, hx_lp, hy_lp, hF₁_lp, hF₂_lp, hyStar_lp⟩ :=
    twoTimescaleSA_regularity hL₁ hL₁₂ hL₂ hL_y hF₁_cont hF₂_cont hyStar_lip
      hF₁_bar_lip hF₁_coup hF₂_bound α β ξ₁ ξ₂ x₀ y₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp
  have hyStar_cont : Continuous yStar := by
    rw [continuous_iff_continuousAt]
    intro u
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (L_y + 1), by positivity, fun {v} hv ↦ ?_⟩
    calc dist (yStar v) (yStar u) = ‖yStar v - yStar u‖ := dist_eq_norm _ _
      _ ≤ L_y * ‖v - u‖ := hyStar_lip v u
      _ ≤ (L_y + 1) * dist v u := by
          rw [dist_eq_norm]; exact mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _ < (L_y + 1) * (ε / (L_y + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := mul_div_cancel₀ ε (by positivity)
  have hF₁m : StronglyMeasurable[ℱ k] (fun ω ↦ F₁ (x k ω) (y k ω)) :=
    hF₁_cont.comp_stronglyMeasurable ((hx_sm k).prodMk (hy_sm k))
  have hF₂m : StronglyMeasurable[ℱ k] (fun ω ↦ F₂ (x k ω) (y k ω)) :=
    hF₂_cont.comp_stronglyMeasurable ((hx_sm k).prodMk (hy_sm k))
  have hyStar_m : StronglyMeasurable[ℱ k] (fun ω ↦ yStar (x k ω)) :=
    hyStar_cont.comp_stronglyMeasurable (hx_sm k)
  have hce_F₁ξ : μ[fun ω ↦ ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
    condExp_inner_zero_two_timescale hF₁m (hF₁_lp k) (hξ₁_lp k) (hξ₁_zero k)
  have hce_yξ : μ[fun ω ↦ ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
    condExp_inner_zero_two_timescale ((hy_sm k).sub hyStar_m)
      ((hy_lp k).sub (hyStar_lp k)) (hξ₂_lp k) (hξ₂_zero k)
  have hce_F₂ξ : μ[fun ω ↦ ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 :=
    condExp_inner_zero_two_timescale hF₂m (hF₂_lp k) (hξ₂_lp k) (hξ₂_zero k)
  have ix_cur : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
    ((hx_lp k).sub (memLp_const xStar)).norm.integrable_sq
  have iy_err : Integrable (fun ω ↦ ‖y k ω - yStar (x k ω)‖ ^ 2) μ :=
    ((hy_lp k).sub (hyStar_lp k)).norm.integrable_sq
  have iξ₁ : Integrable (fun ω ↦ ‖ξ₁ k ω‖ ^ 2) μ := (hξ₁_lp k).norm.integrable_sq
  have iξ₂ : Integrable (fun ω ↦ ‖ξ₂ k ω‖ ^ 2) μ := (hξ₂_lp k).norm.integrable_sq
  have hfast : μ[fun ω ↦ ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - β k * κ₂ / 2) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        (3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) *
          (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 + σ₁ ^ 2) +
        2 * β k ^ 2 * σ₂ ^ 2 := by
    have hβκ_pos : 0 < β k * κ₂ := mul_pos hβk hκ₂
    have hpt (ω : Ω) : ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 ≤
        (1 + β k * κ₂ / 2) * ((1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω‖ ^ 2 - 2 * β k * ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ +
          2 * β k ^ 2 * ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ) +
        (3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) *
          (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
            ‖ξ₁ k ω‖ ^ 2 + 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ) := by
      have hy_split : y (k + 1) ω - yStar (x (k + 1) ω) =
          ((y k ω - yStar (x k ω)) - β k • (F₂ (x k ω) (y k ω) + ξ₂ k ω)) +
          (yStar (x k ω) - yStar (x (k + 1) ω)) := by
        dsimp [x, y]; abel
      rw [hy_split]
      have hyoung := young_norm_add_sq_fast hβκ_pos hβκ
        ((y k ω - yStar (x k ω)) - β k • (F₂ (x k ω) (y k ω) + ξ₂ k ω))
        (yStar (x k ω) - yStar (x (k + 1) ω))
      have ha_bound : ‖(y k ω - yStar (x k ω)) - β k • (F₂ (x k ω) (y k ω) + ξ₂ k ω)‖ ^ 2 ≤
          (1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
            β k ^ 2 * ‖ξ₂ k ω‖ ^ 2 - 2 * β k * ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ +
            2 * β k ^ 2 * ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ := by
        rw [norm_sub_sq_real, real_inner_smul_right, inner_add_right, norm_smul,
          Real.norm_of_nonneg hβk.le, mul_pow, norm_add_sq_real]
        have hm := hF₂_mono (x k ω) (y k ω)
        rw [real_inner_comm] at hm
        have hF₂sq : ‖F₂ (x k ω) (y k ω)‖ ^ 2 ≤ L₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hF₂_bound _ _) 2).trans_eq (by ring)
        have hβ2_F : β k ^ 2 * ‖F₂ (x k ω) (y k ω)‖ ^ 2 ≤
            β k * κ₂ * ‖y k ω - yStar (x k ω)‖ ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hF₂sq (sq_nonneg (β k))
          have h2 : β k ^ 2 * L₂ ^ 2 ≤ β k * κ₂ := by nlinarith [hβk.le, hβL]
          exact h1.trans (by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
        nlinarith [hβk.le, sq_nonneg (β k)]
      have hb_bound : ‖yStar (x k ω) - yStar (x (k + 1) ω)‖ ^ 2 ≤
          L_y ^ 2 * α k ^ 2 * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
            2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
            ‖ξ₁ k ω‖ ^ 2 + 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ) := by
        have hlip : ‖yStar (x k ω) - yStar (x (k + 1) ω)‖ ^ 2 ≤
            L_y ^ 2 * ‖x k ω - x (k + 1) ω‖ ^ 2 :=
          (pow_le_pow_left₀ (norm_nonneg _) (hyStar_lip _ _) 2).trans_eq (by ring)
        have hdx : x k ω - x (k + 1) ω = α k • (F₁ (x k ω) (y k ω) + ξ₁ k ω) := by
          dsimp [x, y]; abel
        have hF₁_sq : ‖F₁ (x k ω) (y k ω)‖ ^ 2 ≤
            2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 := by
          have htri : ‖F₁ (x k ω) (y k ω)‖ ≤
              L₁ * ‖x k ω - xStar‖ + L₁₂ * ‖y k ω - yStar (x k ω)‖ := by
            calc ‖F₁ (x k ω) (y k ω)‖
                = ‖(F₁ (x k ω) (y k ω) - F₁ (x k ω) (yStar (x k ω))) +
                    F₁ (x k ω) (yStar (x k ω))‖ := by abel_nf
              _ ≤ ‖F₁ (x k ω) (y k ω) - F₁ (x k ω) (yStar (x k ω))‖ +
                    ‖F₁ (x k ω) (yStar (x k ω))‖ := norm_add_le _ _
              _ ≤ L₁₂ * ‖y k ω - yStar (x k ω)‖ + L₁ * ‖x k ω - xStar‖ :=
                    add_le_add (hF₁_coup _ _) (hF₁_bar_lip _)
              _ = L₁ * ‖x k ω - xStar‖ + L₁₂ * ‖y k ω - yStar (x k ω)‖ := add_comm _ _
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          nlinarith [sq_nonneg (L₁ * ‖x k ω - xStar‖ - L₁₂ * ‖y k ω - yStar (x k ω)‖)]
        rw [hdx, norm_smul, Real.norm_of_nonneg hαk, mul_pow] at hlip
        have hstep2 : ‖F₁ (x k ω) (y k ω) + ξ₁ k ω‖ ^ 2 ≤
            2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
              ‖ξ₁ k ω‖ ^ 2 + 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ := by
          rw [norm_add_sq_real]; linarith [hF₁_sq]
        have hm := mul_le_mul_of_nonneg_left hstep2 (mul_nonneg (sq_nonneg L_y) (sq_nonneg (α k)))
        nlinarith
      have hc1 : 0 ≤ 1 + β k * κ₂ / 2 := by positivity
      have hc2 : 0 ≤ 3 / (β k * κ₂) := by positivity
      have hcomb := hyoung.trans (add_le_add
        (mul_le_mul_of_nonneg_left ha_bound hc1)
        (mul_le_mul_of_nonneg_left hb_bound hc2))
      refine hcomb.trans_eq ?_; ring
    let c_a : ℝ := 1 + β k * κ₂ / 2
    let c_b : ℝ := 3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)
    let f_a (ω : Ω) : ℝ := c_a * ((1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
      β k ^ 2 * ‖ξ₂ k ω‖ ^ 2 - 2 * β k * ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ +
      2 * β k ^ 2 * ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ)
    let f_b (ω : Ω) : ℝ := c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
      2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
      ‖ξ₁ k ω‖ ^ 2 + 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ)
    have iy_next : Integrable (fun ω ↦ ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2) μ :=
      ((hy_lp (k + 1)).sub (hyStar_lp (k + 1))).norm.integrable_sq
    have ia1 : Integrable (fun ω ↦ (1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2) μ :=
      iy_err.const_mul _
    have ia2 : Integrable (fun ω ↦ β k ^ 2 * ‖ξ₂ k ω‖ ^ 2) μ := iξ₂.const_mul _
    have ia3 : Integrable (fun ω ↦ 2 * β k * ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ) μ :=
      (integrable_inner_two_timescale ((hy_lp k).sub (hyStar_lp k)) (hξ₂_lp k)).const_mul _
    have ia4 : Integrable (fun ω ↦ 2 * β k ^ 2 * ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ) μ :=
      (integrable_inner_two_timescale (hF₂_lp k) (hξ₂_lp k)).const_mul _
    have ib1 : Integrable (fun ω ↦ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2) μ := ix_cur.const_mul _
    have ib2 : Integrable (fun ω ↦ 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2) μ :=
      iy_err.const_mul _
    have ib4 : Integrable (fun ω ↦ 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ) μ :=
      (integrable_inner_two_timescale (hF₁_lp k) (hξ₁_lp k)).const_mul _
    have if_a : Integrable f_a μ := (((ia1.add ia2).sub ia3).add ia4).const_mul c_a
    have if_b : Integrable f_b μ := (((ib1.add ib2).add iξ₁).add ib4).const_mul c_b
    have hm : μ[fun ω ↦ ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        μ[f_a + f_b | ℱ k] :=
      condExp_mono iy_next (if_a.add if_b) (ae_of_all μ hpt)
    have hce_sum := condExp_add if_a if_b (ℱ k)
    have hce_a_sm : μ[f_a | ℱ k] =ᵐ[μ]
        fun ω ↦ c_a * μ[fun ω' ↦ (1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2 - 2 * β k * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ +
          2 * β k ^ 2 * ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω :=
      condExp_smul c_a
        (fun ω ↦ (1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω‖ ^ 2 - 2 * β k * ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ +
          2 * β k ^ 2 * ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ) (ℱ k)
    have hce_b_sm : μ[f_b | ℱ k] =ᵐ[μ]
        fun ω ↦ c_b * μ[fun ω' ↦ 2 * L₁ ^ 2 * ‖x k ω' - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          ‖ξ₁ k ω'‖ ^ 2 + 2 * ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω :=
      condExp_smul c_b
        (fun ω ↦ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
          ‖ξ₁ k ω‖ ^ 2 + 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ) (ℱ k)
    have hce_a1 : μ[fun ω ↦ (1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
        fun ω ↦ (1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 :=
      EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (ℱ.le k)
        ((continuous_const.mul (continuous_pow 2)).comp_stronglyMeasurable
          ((hy_sm k).sub hyStar_m).norm) ia1
    have hce_a2 : μ[fun ω ↦ β k ^ 2 * ‖ξ₂ k ω‖ ^ 2 | ℱ k] =ᵐ[μ]
        fun ω ↦ β k ^ 2 * μ[fun ω' ↦ ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω :=
      condExp_smul (β k ^ 2) (fun ω ↦ ‖ξ₂ k ω‖ ^ 2) (ℱ k)
    have hce_a3 : μ[fun ω ↦ 2 * β k * ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
      have hs := condExp_smul (μ := μ) (2 * β k) (fun ω ↦ ⟪y k ω - yStar (x k ω), ξ₂ k ω⟫_ℝ) (ℱ k)
      filter_upwards [hs, hce_yξ] with ω hsω h0ω
      change μ[fun ω' ↦ (2 * β k) * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = _ at hsω
      change μ[fun ω' ↦ ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = 0 at h0ω
      rw [hsω]
      change (2 * β k) * μ[fun ω' ↦ ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = 0
      rw [h0ω, mul_zero]
    have hce_a4 : μ[fun ω ↦ 2 * β k ^ 2 * ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
      have hs := condExp_smul (μ := μ) (2 * β k ^ 2) (fun ω ↦ ⟪F₂ (x k ω) (y k ω), ξ₂ k ω⟫_ℝ) (ℱ k)
      filter_upwards [hs, hce_F₂ξ] with ω hsω h0ω
      change μ[fun ω' ↦ (2 * β k ^ 2) * ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = _ at hsω
      change μ[fun ω' ↦ ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = 0 at h0ω
      rw [hsω]
      change (2 * β k ^ 2) * μ[fun ω' ↦ ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = 0
      rw [h0ω, mul_zero]
    have hce_b1 : μ[fun ω ↦ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 | ℱ k] =ᵐ[μ]
        fun ω ↦ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 :=
      EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (ℱ.le k)
        ((continuous_const.mul (continuous_pow 2)).comp_stronglyMeasurable
          ((hx_sm k).sub stronglyMeasurable_const).norm) ib1
    have hce_b2 : μ[fun ω ↦ 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
        fun ω ↦ 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 :=
      EventuallyEq.of_eq <| condExp_of_stronglyMeasurable (ℱ.le k)
        ((continuous_const.mul (continuous_pow 2)).comp_stronglyMeasurable
          ((hy_sm k).sub hyStar_m).norm) ib2
    have hce_b12 : μ[fun ω ↦ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 | ℱ k] =ᵐ[μ]
        fun ω ↦ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 := by
      have ha := condExp_add ib1 ib2 (ℱ k)
      filter_upwards [ha, hce_b1, hce_b2] with ω haω hb1ω hb2ω
      exact haω.trans (congrArg₂ (· + ·) hb1ω hb2ω)
    have hce_b4 : μ[fun ω ↦ 2 * ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ | ℱ k] =ᵐ[μ] 0 := by
      have hs := condExp_smul (μ := μ) (2 : ℝ) (fun ω ↦ ⟪F₁ (x k ω) (y k ω), ξ₁ k ω⟫_ℝ) (ℱ k)
      filter_upwards [hs, hce_F₁ξ] with ω hsω h0ω
      change μ[fun ω' ↦ (2 : ℝ) * ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω = _ at hsω
      change μ[fun ω' ↦ ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω = 0 at h0ω
      rw [hsω]
      change (2 : ℝ) * μ[fun ω' ↦ ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω = 0
      rw [h0ω, mul_zero]
    have ha_s1 := condExp_add ((ia1.add ia2).sub ia3) ia4 (ℱ k)
    have ha_s2 := condExp_sub (ia1.add ia2) ia3 (ℱ k)
    have ha_s3 := condExp_add ia1 ia2 (ℱ k)
    have hb_s1 := condExp_add ((ib1.add ib2).add iξ₁) ib4 (ℱ k)
    have hb_s2 := condExp_add (ib1.add ib2) iξ₁ (ℱ k)
    filter_upwards [hm, hce_sum, hce_a_sm, hce_b_sm, ha_s1, ha_s2, ha_s3, hce_a1, hce_a2, hce_a3,
      hce_a4, hb_s1, hb_s2, hce_b12, hce_b4, hξ₁_var k, hξ₂_var k] with
      ω hmω hsum ha_sm hb_sm has1 has2 has3 ha1 ha2 ha3 ha4 hbs1 hbs2 hb12 hb4 hv1ω hv2ω
    have hca_nn : 0 ≤ c_a := by dsimp [c_a]; positivity
    have hcb_nn : 0 ≤ c_b := by dsimp [c_b]; positivity
    have hca_le : c_a * (1 - β k * κ₂) ≤ 1 - β k * κ₂ / 2 := by
      dsimp [c_a]
      rw [show (1 + β k * κ₂ / 2) * (1 - β k * κ₂) =
        (1 - β k * κ₂ / 2) - (β k * κ₂) ^ 2 / 2 by ring]
      exact sub_le_self _ (div_nonneg (sq_nonneg _) (by norm_num))
    have hca_σ : c_a * (β k ^ 2 * μ[fun ω' ↦ ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω) ≤
        c_a * (β k ^ 2 * σ₂ ^ 2) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv2ω (sq_nonneg (β k))) hca_nn
    have hca_σ2 : c_a * (β k ^ 2 * σ₂ ^ 2) ≤ 2 * β k ^ 2 * σ₂ ^ 2 := by
      have hca_2 : c_a ≤ 2 := by dsimp [c_a]; linarith only [hβκ]
      refine (mul_le_mul_of_nonneg_right hca_2 ?_).trans_eq (by ring)
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    have hca_bd :
        c_a * ((1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
          β k ^ 2 * μ[fun ω' ↦ ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω) ≤
          (1 - β k * κ₂ / 2) * ‖y k ω - yStar (x k ω)‖ ^ 2 + 2 * β k ^ 2 * σ₂ ^ 2 := by
      rw [mul_add, ← mul_assoc c_a]
      exact add_le_add (mul_le_mul_of_nonneg_right hca_le (sq_nonneg _)) (hca_σ.trans hca_σ2)
    have hv1' : μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω ≤ σ₁ ^ 2 := hv1ω
    have hcb_bd :
        c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
          μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω) ≤
          c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
            σ₁ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hv1') hcb_nn
    have ha_sm_eq : μ[f_a | ℱ k] ω =
        c_a * μ[fun ω' ↦ (((1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2) - 2 * β k * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ) +
          2 * β k ^ 2 * ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω := ha_sm
    have hb_sm_eq : μ[f_b | ℱ k] ω =
        c_b * μ[fun ω' ↦ ((2 * L₁ ^ 2 * ‖x k ω' - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω' - yStar (x k ω')‖ ^ 2) + ‖ξ₁ k ω'‖ ^ 2) +
          2 * ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω := hb_sm
    have hm_eq : μ[fun ω' ↦ ‖y (k + 1) ω' - yStar (x (k + 1) ω')‖ ^ 2 | ℱ k] ω ≤
        μ[fun ω' ↦ f_a ω' + f_b ω' | ℱ k] ω := hmω
    have hsum_eq : μ[fun ω' ↦ f_a ω' + f_b ω' | ℱ k] ω =
        μ[f_a | ℱ k] ω + μ[f_b | ℱ k] ω := hsum
    have has1_eq : μ[fun ω' ↦ (((1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2) - 2 * β k * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ) +
          2 * β k ^ 2 * ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω =
        μ[fun ω' ↦ ((1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2) - 2 * β k * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω +
          μ[fun ω' ↦ 2 * β k ^ 2 * ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω := has1
    have has2_eq : μ[fun ω' ↦ ((1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2) - 2 * β k * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω =
        μ[fun ω' ↦ (1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω -
          μ[fun ω' ↦ 2 * β k * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω := has2
    have has3_eq : μ[fun ω' ↦ (1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 +
          β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω =
        μ[fun ω' ↦ (1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 | ℱ k] ω +
          μ[fun ω' ↦ β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω := has3
    have ha1_eq : μ[fun ω' ↦ (1 - β k * κ₂) * ‖y k ω' - yStar (x k ω')‖ ^ 2 | ℱ k] ω =
        (1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 := ha1
    have ha2_eq : μ[fun ω' ↦ β k ^ 2 * ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω =
        β k ^ 2 * μ[fun ω' ↦ ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω := ha2
    have ha3_eq : μ[fun ω' ↦ 2 * β k * ⟪y k ω' - yStar (x k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = 0 := ha3
    have ha4_eq : μ[fun ω' ↦ 2 * β k ^ 2 * ⟪F₂ (x k ω') (y k ω'), ξ₂ k ω'⟫_ℝ | ℱ k] ω = 0 := ha4
    have hbs1_eq : μ[fun ω' ↦ ((2 * L₁ ^ 2 * ‖x k ω' - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω' - yStar (x k ω')‖ ^ 2) + ‖ξ₁ k ω'‖ ^ 2) +
          2 * ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω =
        μ[fun ω' ↦ (2 * L₁ ^ 2 * ‖x k ω' - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω' - yStar (x k ω')‖ ^ 2) + ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω +
          μ[fun ω' ↦ 2 * ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω := hbs1
    have hbs2_eq : μ[fun ω' ↦ (2 * L₁ ^ 2 * ‖x k ω' - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω' - yStar (x k ω')‖ ^ 2) + ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω =
        μ[fun ω' ↦ 2 * L₁ ^ 2 * ‖x k ω' - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω' - yStar (x k ω')‖ ^ 2 | ℱ k] ω +
          μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω := hbs2
    have hb12_eq : μ[fun ω' ↦ 2 * L₁ ^ 2 * ‖x k ω' - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω' - yStar (x k ω')‖ ^ 2 | ℱ k] ω =
        2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 := hb12
    have hb4_eq : μ[fun ω' ↦ 2 * ⟪F₁ (x k ω') (y k ω'), ξ₁ k ω'⟫_ℝ | ℱ k] ω = 0 := hb4
    have ha_val : μ[f_a | ℱ k] ω = c_a * ((1 - β k * κ₂) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        β k ^ 2 * μ[fun ω' ↦ ‖ξ₂ k ω'‖ ^ 2 | ℱ k] ω) := by
      rw [ha_sm_eq, has1_eq, has2_eq, has3_eq, ha1_eq, ha2_eq, ha3_eq, ha4_eq]; ring
    have hb_val : μ[f_b | ℱ k] ω = c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
        2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        μ[fun ω' ↦ ‖ξ₁ k ω'‖ ^ 2 | ℱ k] ω) := by
      rw [hb_sm_eq, hbs1_eq, hbs2_eq, hb12_eq, hb4_eq]; ring
    rw [hsum_eq, ha_val, hb_val] at hm_eq
    refine hm_eq.trans ((add_le_add hca_bd hcb_bd).trans_eq ?_)
    ring
  exact hfast

private lemma twoTimescaleSA_cond_steps {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {yStar : E₁ → E₂} {xStar : E₁}
    {L₁ L₁₂ L₂ L_y κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous (Function.uncurry F₁))
    (hF₂_cont : Continuous (Function.uncurry F₂))
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_mono : ∀ u, κ₁ * ‖u - xStar‖ ^ 2 ≤ ⟪F₁ u (yStar u), u - xStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_mono : ∀ u v, κ₂ * ‖v - yStar u‖ ^ 2 ≤ ⟪F₂ u v, v - yStar u⟫_ℝ)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2)
    (k : ℕ) (hαk : 0 ≤ α k) (hβk : 0 < β k)
    (hβL : β k * L₂ ^ 2 ≤ κ₂) (hβκ : β k * κ₂ ≤ 1) :
    let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
    let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
    (μ[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
        (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        α k ^ 2 * σ₁ ^ 2) ∧
    (μ[fun ω ↦ ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun ω ↦
      (1 - β k * κ₂ / 2) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
        (3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) *
          (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 + σ₁ ^ 2) +
        2 * β k ^ 2 * σ₂ ^ 2) :=
  ⟨twoTimescaleSA_cond_slow hL₁ hL₁₂ hL₂ hL_y hκ₁ hF₁_cont hF₂_cont hyStar_lip hF₁_mono
      hF₁_bar_lip hF₁_coup hF₂_bound α β ξ₁ ξ₂ x₀ y₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp
      hξ₁_zero hξ₁_var k hαk,
   twoTimescaleSA_cond_fast hL₁ hL₁₂ hL₂ hL_y hκ₂ hF₁_cont hF₂_cont hyStar_lip
      hF₁_bar_lip hF₁_coup hF₂_mono hF₂_bound α β ξ₁ ξ₂ x₀ y₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp
      hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var k hαk hβk hβL hβκ⟩

private lemma twoTimescaleSA_expected_steps {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {xStar : E₁} {yStar : E₁ → E₂}
    {L₁ L₁₂ L₂ L_y κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hF₂_cont : Continuous fun p : E₁ × E₂ ↦ F₂ p.1 p.2)
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - xStar‖ ^ 2 ≤ ⟪F₁ u (yStar u), u - xStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_mono : ∀ u v, κ₂ * ‖v - yStar u‖ ^ 2 ≤ ⟪F₂ u v, v - yStar u⟫_ℝ)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    (α β : ℕ → ℝ) (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2)
    (k : ℕ) (hαk : 0 ≤ α k) (hβk : 0 < β k)
    (hβL : β k * L₂ ^ 2 ≤ κ₂) (hβκ : β k * κ₂ ≤ 1) :
    let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
    let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
    (∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ ≤
      (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
        (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) +
        α k ^ 2 * σ₁ ^ 2) ∧
    (∫ ω, ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 ∂μ ≤
      (1 - β k * κ₂ / 2 + 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂)) *
          (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) +
        (6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂)) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
        (3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) * σ₁ ^ 2 + 2 * β k ^ 2 * σ₂ ^ 2) := by
  let x := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).1
  let y := fun n ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ n ω).2
  obtain ⟨_, _, hx_lp, hy_lp, _, _, hyStar_lp⟩ :=
    twoTimescaleSA_regularity hL₁ hL₁₂ hL₂ hL_y hF₁_cont hF₂_cont hyStar_lip
      hF₁_bar_lip hF₁_coup hF₂_bound α β ξ₁ ξ₂ x₀ y₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp
  obtain ⟨hslow, hfast⟩ :=
    twoTimescaleSA_cond_steps hL₁ hL₁₂ hL₂ hL_y hκ₁ hκ₂ hF₁_cont hF₂_cont hyStar_lip
      hF₁_bar_mono hF₁_bar_lip hF₁_coup hF₂_mono hF₂_bound α β ξ₁ ξ₂ x₀ y₀
      hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var k hαk hβk hβL hβκ
  have ix_k : Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) μ :=
    ((hx_lp k).sub (memLp_const xStar)).norm.integrable_sq
  have iy_k : Integrable (fun ω ↦ ‖y k ω - yStar (x k ω)‖ ^ 2) μ :=
    ((hy_lp k).sub (hyStar_lp k)).norm.integrable_sq
  constructor
  · have ia :
        Integrable (fun ω ↦ (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2) μ :=
      ix_k.const_mul _
    have ib : Integrable
        (fun ω ↦ (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2) μ :=
      iy_k.const_mul _
    have ic : Integrable (fun _ : Ω ↦ α k ^ 2 * σ₁ ^ 2) μ := integrable_const _
    have hm := integral_mono_ae integrable_condExp ((ia.add ib).add ic) hslow
    rw [integral_condExp (ℱ.le k)] at hm
    have ec : ∫ _ : Ω, α k ^ 2 * σ₁ ^ 2 ∂μ = α k ^ 2 * σ₁ ^ 2 := by
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
    calc ∫ ω, ‖x (k + 1) ω - xStar‖ ^ 2 ∂μ
        ≤ ∫ ω, ((1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
            (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 +
            α k ^ 2 * σ₁ ^ 2) ∂μ := hm
      _ = (∫ ω, (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 +
            (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) +
            ∫ _ : Ω, α k ^ 2 * σ₁ ^ 2 ∂μ := integral_add (ia.add ib) ic
      _ = (∫ ω, (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * ‖x k ω - xStar‖ ^ 2 ∂μ) +
            (∫ ω, (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) +
            α k ^ 2 * σ₁ ^ 2 := by rw [integral_add ia ib, ec]
      _ = (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
            (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k * (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) +
            α k ^ 2 * σ₁ ^ 2 := by rw [integral_const_mul, integral_const_mul]
  · let c_b : ℝ := 3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)
    have ia0 : Integrable (fun ω ↦ (1 - β k * κ₂ / 2) * ‖y k ω - yStar (x k ω)‖ ^ 2) μ :=
      iy_k.const_mul _
    have ib1 : Integrable (fun ω ↦ 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2) μ := ix_k.const_mul _
    have ib2 : Integrable (fun ω ↦ 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2) μ := iy_k.const_mul _
    have ibc : Integrable (fun _ : Ω ↦ σ₁ ^ 2) μ := integrable_const _
    have ib_all : Integrable (fun ω ↦ c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
        2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 + σ₁ ^ 2)) μ :=
      ((ib1.add ib2).add ibc).const_mul c_b
    have ic2 : Integrable (fun _ : Ω ↦ 2 * β k ^ 2 * σ₂ ^ 2) μ := integrable_const _
    have hm := integral_mono_ae integrable_condExp ((ia0.add ib_all).add ic2) hfast
    rw [integral_condExp (ℱ.le k)] at hm
    have ec1 : ∫ _ : Ω, σ₁ ^ 2 ∂μ = σ₁ ^ 2 := by
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
    have ec2 : ∫ _ : Ω, 2 * β k ^ 2 * σ₂ ^ 2 ∂μ = 2 * β k ^ 2 * σ₂ ^ 2 := by
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
    have hm_cb : ∫ ω, c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
          2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 + σ₁ ^ 2) ∂μ =
        c_b * (2 * L₁ ^ 2 * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
          2 * L₁₂ ^ 2 * (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) + σ₁ ^ 2) := by
      have ha12 : ∫ ω, (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
            2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2) + σ₁ ^ 2 ∂μ =
          (∫ ω, 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
            2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) + ∫ _ : Ω, σ₁ ^ 2 ∂μ :=
        integral_add (ib1.add ib2) ibc
      have ha1 : ∫ ω, 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
            2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ =
          (∫ ω, 2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 ∂μ) +
            (∫ ω, 2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) := integral_add ib1 ib2
      rw [integral_const_mul]
      change c_b * ∫ ω, (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
        2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2) + σ₁ ^ 2 ∂μ = _
      rw [ha12, ha1, ec1, integral_const_mul, integral_const_mul]
    have hm' : ∫ ω, ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 ∂μ ≤
        (1 - β k * κ₂ / 2) * (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) +
          c_b * (2 * L₁ ^ 2 * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
            2 * L₁₂ ^ 2 * (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) + σ₁ ^ 2) +
          2 * β k ^ 2 * σ₂ ^ 2 := by
      calc ∫ ω, ‖y (k + 1) ω - yStar (x (k + 1) ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, ((1 - β k * κ₂ / 2) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
              c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
                2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 + σ₁ ^ 2) +
              2 * β k ^ 2 * σ₂ ^ 2) ∂μ := hm
        _ = (∫ ω, (1 - β k * κ₂ / 2) * ‖y k ω - yStar (x k ω)‖ ^ 2 +
              c_b * (2 * L₁ ^ 2 * ‖x k ω - xStar‖ ^ 2 +
                2 * L₁₂ ^ 2 * ‖y k ω - yStar (x k ω)‖ ^ 2 + σ₁ ^ 2) ∂μ) +
              ∫ _ : Ω, 2 * β k ^ 2 * σ₂ ^ 2 ∂μ := integral_add (ia0.add ib_all) ic2
        _ = (1 - β k * κ₂ / 2) * (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) +
              c_b * (2 * L₁ ^ 2 * (∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ) +
                2 * L₁₂ ^ 2 * (∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ) + σ₁ ^ 2) +
              2 * β k ^ 2 * σ₂ ^ 2 := by
            rw [integral_add ia0 ib_all, ec2, integral_const_mul, hm_cb]
    exact hm'.trans_eq (by dsimp [c_b]; ring)

private lemma rpow23_step_le {s d : ℕ → ℝ} {γ C_n : ℝ}
    (hγ : 3 ≤ γ) (hCn : 0 ≤ C_n) (hs_nn : ∀ k, 0 ≤ s k)
    (hd_ge : ∀ k, 2 ≤ d k) (hd_le : ∀ k, d k ≤ (k : ℝ) + γ)
    (hstep : ∀ k, s (k + 1) ≤ (1 - 2 / d k) * s k + C_n / (d k * ((k : ℝ) + γ) ^ (2 / 3 : ℝ))) :
    ∀ n, s n ≤ max (γ ^ (2 / 3 : ℝ) * s 0) (2 * C_n) / ((n : ℝ) + γ) ^ (2 / 3 : ℝ) := by
  let C : ℝ := max (γ ^ (2 / 3 : ℝ) * s 0) (2 * C_n)
  have hZ : ∀ k : ℕ, ((k : ℝ) + γ) ^ (2 / 3 : ℝ) * s k ≤ C := by
    intro k
    induction k with
    | zero => dsimp [C]; simp only [Nat.cast_zero, zero_add]; exact le_max_left _ _
    | succ k ih =>
      let t : ℝ := (k : ℝ) + γ
      have ht3 : 3 ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have ht1 : 1 ≤ t := by linarith
      have ht0 : 0 < t := by linarith
      have htr : 0 < t ^ (2 / 3 : ℝ) := Real.rpow_pos_of_pos ht0 _
      have hd0 : 0 < d k := by linarith [hd_ge k]
      have h1d_nn : 0 ≤ 1 - 1 / d k := sub_nonneg.mpr ((div_le_one hd0).mpr (by linarith [hd_ge k]))
      have h2d_nn : 0 ≤ 1 - 2 / d k := sub_nonneg.mpr ((div_le_one hd0).mpr (hd_ge k))
      have hpow_le : ((t + 1) / t) ^ (2 / 3 : ℝ) ≤ 1 + 1 / t := by
        have hge1 : 1 ≤ (t + 1) / t := (one_le_div ht0).mpr (by linarith)
        calc ((t + 1) / t) ^ (2 / 3 : ℝ)
            ≤ ((t + 1) / t) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hge1 (by norm_num)
          _ = 1 + 1 / t := by rw [Real.rpow_one]; field_simp
      have hratio : (t + 1) ^ (2 / 3 : ℝ) ≤ (1 + 1 / d k) * t ^ (2 / 3 : ℝ) := by
        have hinv : 1 / t ≤ 1 / d k := one_div_le_one_div_of_le hd0 (hd_le k)
        have h1 : (t + 1) ^ (2 / 3 : ℝ) ≤ (1 + 1 / t) * t ^ (2 / 3 : ℝ) := by
          have hm := mul_le_mul_of_nonneg_right hpow_le htr.le
          have hdiv : ((t + 1) / t) ^ (2 / 3 : ℝ) * t ^ (2 / 3 : ℝ) = (t + 1) ^ (2 / 3 : ℝ) := by
            rw [Real.div_rpow (by linarith) ht0.le, div_mul_cancel₀ _ htr.ne']
          linarith [hm, hdiv]
        exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) htr.le)
      have hcoef : (1 + 1 / d k) * (1 - 2 / d k) ≤ 1 - 1 / d k := by
        have hid : (1 + 1 / d k) * (1 - 2 / d k) = (1 - 1 / d k) - 2 / (d k) ^ 2 := by
          field_simp; ring
        have h2nn : 0 ≤ 2 / (d k) ^ 2 := by positivity
        linarith
      have hmul1 : (t + 1) ^ (2 / 3 : ℝ) * ((1 - 2 / d k) * s k) ≤
          (1 - 1 / d k) * (t ^ (2 / 3 : ℝ) * s k) := by
        calc (t + 1) ^ (2 / 3 : ℝ) * ((1 - 2 / d k) * s k)
            ≤ ((1 + 1 / d k) * t ^ (2 / 3 : ℝ)) * ((1 - 2 / d k) * s k) :=
              mul_le_mul_of_nonneg_right hratio (mul_nonneg h2d_nn (hs_nn k))
          _ = ((1 + 1 / d k) * (1 - 2 / d k)) * (t ^ (2 / 3 : ℝ) * s k) := by ring
          _ ≤ (1 - 1 / d k) * (t ^ (2 / 3 : ℝ) * s k) :=
              mul_le_mul_of_nonneg_right hcoef (mul_nonneg htr.le (hs_nn k))
      have hmul2 : (t + 1) ^ (2 / 3 : ℝ) * (C_n / (d k * t ^ (2 / 3 : ℝ))) ≤ 2 * C_n / d k := by
        have hdiv_le : ((t + 1) / t) ^ (2 / 3 : ℝ) ≤ 2 :=
          hpow_le.trans (by have : 1 / t ≤ 1 := (div_le_one ht0).mpr ht1; linarith)
        have hcalc : (t + 1) ^ (2 / 3 : ℝ) * (C_n / (d k * t ^ (2 / 3 : ℝ))) =
            ((t + 1) / t) ^ (2 / 3 : ℝ) * (C_n / d k) := by
          rw [Real.div_rpow (by linarith) ht0.le]; field_simp
        rw [hcalc]
        exact (mul_le_mul_of_nonneg_right hdiv_le (div_nonneg hCn hd0.le)).trans_eq (by ring)
      have hst := mul_le_mul_of_nonneg_left (hstep k)
        (Real.rpow_nonneg (by linarith : 0 ≤ t + 1) (2 / 3 : ℝ))
      have h2C : 2 * C_n ≤ C := le_max_right _ _
      have ht1_r : ((k + 1 : ℕ) : ℝ) + γ = t + 1 := by dsimp [t]; push_cast; ring
      rw [ht1_r]
      calc (t + 1) ^ (2 / 3 : ℝ) * s (k + 1)
          ≤ (1 - 1 / d k) * (t ^ (2 / 3 : ℝ) * s k) + 2 * C_n / d k := by
            linarith [hst, hmul1, hmul2]
        _ ≤ (1 - 1 / d k) * C + C / d k := by gcongr
        _ = C := by field_simp; ring
  intro n
  have htr : 0 < ((n : ℝ) + γ) ^ (2 / 3 : ℝ) :=
    Real.rpow_pos_of_pos (by linarith [Nat.cast_nonneg (α := ℝ) n]) _
  exact (le_div_iff₀' htr).mpr (hZ n)

private lemma two_timescale_diminishing_slow_abstract
    {L₁ L₁₂ L₂ L_y κ₁ κ₂ σ₁ σ₂ c_α c_β γ : ℝ}
    (_hL₁ : 0 ≤ L₁) (_hL₁₂ : 0 ≤ L₁₂) (_hL₂ : 0 ≤ L₂) (_hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hc_α : 0 < c_α) (hc_β : 0 < c_β) (hγ : 3 ≤ γ)
    (hκ_α : 8 ≤ κ₁ * c_α) (hκ_β : 16 ≤ c_β * κ₂)
    (hα_stab : 2 * (c_α / γ) * L₁ ^ 2 +
      24 * (2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2) * L_y ^ 2 * L₁ ^ 2 *
        ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 / κ₂ ^ 2 ≤ κ₁ / 4)
    (hαβ_stab : 6 * L_y ^ 2 * L₁₂ ^ 2 * ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 ≤ κ₂ ^ 2 / 8)
    (u v : ℕ → ℝ) (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (h_rec : ∀ k : ℕ,
      let α := c_α / ((k : ℝ) + γ)
      let β := c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)
      (u (k + 1) ≤ (1 - κ₁ * α / 2 + 2 * α ^ 2 * L₁ ^ 2) * u k +
        (2 * L₁₂ ^ 2 / κ₁ + 2 * α * L₁₂ ^ 2) * α * v k + α ^ 2 * σ₁ ^ 2) ∧
      (v (k + 1) ≤ (1 - β * κ₂ / 2 + 6 * L_y ^ 2 * α ^ 2 * L₁₂ ^ 2 / (β * κ₂)) * v k +
        (6 * L_y ^ 2 * α ^ 2 * L₁ ^ 2 / (β * κ₂)) * u k +
        (3 * L_y ^ 2 * α ^ 2 / (β * κ₂)) * σ₁ ^ 2 + 2 * β ^ 2 * σ₂ ^ 2)) :
    let C₁₂ := 2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2
    let w0 := 4 * C₁₂ * (c_α / γ) / ((c_β / γ ^ (2 / 3 : ℝ)) * κ₂)
    let C_noise_V :=
      (c_α ^ 2 / γ ^ (1 / 3 : ℝ) + 12 * C₁₂ * L_y ^ 2 * c_α ^ 3 / (c_β ^ 2 * κ₂ ^ 2)) * σ₁ ^ 2 +
        (8 * C₁₂ * c_α * c_β / κ₂) * σ₂ ^ 2
    let C_x := max (γ ^ (2 / 3 : ℝ) * (u 0 + w0 * v 0)) (2 * C_noise_V)
    ∀ n, u n ≤ C_x / ((n : ℝ) + γ) ^ (2 / 3 : ℝ) := by
  intro C₁₂ w0 C_noise_V C_x
  let α : ℕ → ℝ := fun k ↦ c_α / ((k : ℝ) + γ)
  let β : ℕ → ℝ := fun k ↦ c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)
  let w : ℕ → ℝ := fun k ↦ 4 * C₁₂ * α k / (β k * κ₂)
  let V : ℕ → ℝ := fun k ↦ u k + w k * v k
  have hC₁₂_nn : 0 ≤ C₁₂ := by dsimp [C₁₂]; positivity
  have hγ_pos : 0 < γ := by linarith
  have ht_ge2 : ∀ k : ℕ, (2 : ℝ) ≤ (k : ℝ) + γ := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_pos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + γ := fun k ↦ by linarith [ht_ge2 k]
  have ht_ge1 : ∀ k : ℕ, (1 : ℝ) ≤ (k : ℝ) + γ := fun k ↦ by linarith [ht_ge2 k]
  have ht_rpow_pos : ∀ k : ℕ, 0 < ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := fun k ↦
    Real.rpow_pos_of_pos (ht_pos k) _
  have hα_pos : ∀ k, 0 < α k := fun k ↦ div_pos hc_α (ht_pos k)
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ div_pos hc_β (ht_rpow_pos k)
  have hα_mono : ∀ k, α k ≤ α 0 := fun k ↦ by
    dsimp [α]; simp only [Nat.cast_zero, zero_add]
    exact div_le_div_of_nonneg_left hc_α.le hγ_pos (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hratio_eq : ∀ k : ℕ, α k / β k = (c_α / c_β) / ((k : ℝ) + γ) ^ (1 / 3 : ℝ) := by
    intro k; dsimp [α, β]
    have hpow : ((k : ℝ) + γ) = ((k : ℝ) + γ) ^ (1 / 3 : ℝ) * ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (ht_pos k)]; norm_num
    have hne1 : ((k : ℝ) + γ) ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (ht_pos k) _).ne'
    have hne2 : ((k : ℝ) + γ) ^ (2 / 3 : ℝ) ≠ 0 := (ht_rpow_pos k).ne'
    have hcβ0 : c_β ≠ 0 := hc_β.ne'
    field_simp; rw [← Real.rpow_add (ht_pos k)]; norm_num
  let r0 : ℝ := (c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))
  have hr0_eq : r0 = α 0 / β 0 := by dsimp [r0, α, β]; simp
  have hratio_mono : ∀ k, α k / β k ≤ r0 := by
    intro k; rw [hratio_eq k, hr0_eq, hratio_eq 0]; simp only [Nat.cast_zero, zero_add]
    exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos hγ_pos _)
      (Real.rpow_le_rpow hγ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num))
  have hw_anti : ∀ k, w (k + 1) ≤ w k := by
    intro k; dsimp [w]
    have hratio : α (k + 1) / β (k + 1) ≤ α k / β k := by
      rw [hratio_eq (k + 1), hratio_eq k]
      exact div_le_div_of_nonneg_left (by positivity) (Real.rpow_pos_of_pos (ht_pos k) _)
        (Real.rpow_le_rpow (ht_pos k).le (by push_cast; linarith) (by norm_num))
    calc 4 * C₁₂ * α (k + 1) / (β (k + 1) * κ₂)
        = (4 * C₁₂ / κ₂) * (α (k + 1) / β (k + 1)) := by ring
      _ ≤ (4 * C₁₂ / κ₂) * (α k / β k) := mul_le_mul_of_nonneg_left hratio (by positivity)
      _ = 4 * C₁₂ * α k / (β k * κ₂) := by ring
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by dsimp [w]; positivity
  have ht23_le_t (t : ℝ) (ht : 1 ≤ t) : t ^ (2 / 3 : ℝ) ≤ t := by
    calc t ^ (2 / 3 : ℝ) ≤ t ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
      _ = t := Real.rpow_one t
  have h_a3b2 (k : ℕ) : α k ^ 3 / β k ^ 2 = (c_α ^ 3 / c_β ^ 2) / ((k : ℝ) + γ) ^ (5 / 3 : ℝ) := by
    let t : ℝ := (k : ℝ) + γ
    have ht0 : 0 < t := ht_pos k
    have hpow' : t ^ 3 = (t ^ (2 / 3 : ℝ)) ^ 2 * t ^ (5 / 3 : ℝ) := by
      rw [← Real.rpow_natCast t 3, ← Real.rpow_natCast (t ^ (2 / 3 : ℝ)) 2,
        ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]; norm_num
    have htr : t ^ (2 / 3 : ℝ) ≠ 0 := (ht_rpow_pos k).ne'
    have ht53 : t ^ (5 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    have hcβ0 : c_β ≠ 0 := hc_β.ne'
    dsimp [α, β]
    change (c_α / t) ^ 3 / (c_β / t ^ (2 / 3 : ℝ)) ^ 2 = (c_α ^ 3 / c_β ^ 2) / t ^ (5 / 3 : ℝ)
    field_simp; rw [hpow']
  have h_a2b (k : ℕ) : α k ^ 2 / β k = (c_α ^ 2 / c_β) / ((k : ℝ) + γ) ^ (4 / 3 : ℝ) := by
    let t : ℝ := (k : ℝ) + γ
    have ht0 : 0 < t := ht_pos k
    have hpow' : t ^ 2 = t ^ (2 / 3 : ℝ) * t ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
    have htr : t ^ (2 / 3 : ℝ) ≠ 0 := (ht_rpow_pos k).ne'
    have ht43 : t ^ (4 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht0 _).ne'
    have hcβ0 : c_β ≠ 0 := hc_β.ne'
    dsimp [α, β]
    change (c_α / t) ^ 2 / (c_β / t ^ (2 / 3 : ℝ)) = (c_α ^ 2 / c_β) / t ^ (4 / 3 : ℝ)
    field_simp; rw [hpow']
  have hV_nn : ∀ k, 0 ≤ V k := fun k ↦ add_nonneg (hu_nn k) (mul_nonneg (hw_nn k) (hv_nn k))
  have hC_noise_V_nn : 0 ≤ C_noise_V := by dsimp [C_noise_V]; positivity
  have hV_step (k : ℕ) :
      V (k + 1) ≤ (1 - 2 / ((k : ℝ) + γ)) * V k +
        C_noise_V / (((k : ℝ) + γ) * ((k : ℝ) + γ) ^ (2 / 3 : ℝ)) := by
    have h53 : ((k : ℝ) + γ) ^ (5 / 3 : ℝ) = ((k : ℝ) + γ) * ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_one_add' (ht_pos k).le (by norm_num : (1 : ℝ) + 2 / 3 ≠ 0)]; norm_num
    rw [← h53]
    obtain ⟨hs, hf⟩ := h_rec k
    have hV_mon : V (k + 1) ≤ u (k + 1) + w k * v (k + 1) := by
      dsimp [V]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (hw_anti k) (hv_nn (k + 1)))
    have hC₁₂_k : 2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2 ≤ C₁₂ := by
      dsimp [C₁₂]; have hα0 : α k ≤ c_α / γ := by simpa [α] using hα_mono k
      nlinarith [sq_nonneg L₁₂]
    have hs' : u (k + 1) ≤ (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * u k +
        C₁₂ * α k * v k + α k ^ 2 * σ₁ ^ 2 := by
      have hm := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₁₂_k (hα_pos k).le) (hv_nn k)
      exact hs.trans (by linarith)
    have hcomb := hV_mon.trans (add_le_add hs' (mul_le_mul_of_nonneg_left hf (hw_nn k)))
    have hcu : 1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2 +
        w k * (6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂)) ≤ 1 - 2 / ((k : ℝ) + γ) := by
      have h1 : 2 * α k ^ 2 * L₁ ^ 2 + w k * (6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂)) =
          α k * (2 * α k * L₁ ^ 2 + 24 * C₁₂ * L_y ^ 2 * L₁ ^ 2 * (α k / β k) ^ 2 / κ₂ ^ 2) := by
        have hβk0 : β k ≠ 0 := (hβ_pos k).ne'
        have hκ₂0 : κ₂ ≠ 0 := hκ₂.ne'
        dsimp [w]; field_simp; ring
      have h2 : 2 * α k * L₁ ^ 2 + 24 * C₁₂ * L_y ^ 2 * L₁ ^ 2 * (α k / β k) ^ 2 / κ₂ ^ 2 ≤
          κ₁ / 4 := by
        have hαk0 : α k ≤ c_α / γ := by simpa [α] using hα_mono k
        have hrat0 : (α k / β k) ^ 2 ≤ r0 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (hα_pos k).le (hβ_pos k).le) (hratio_mono k) 2
        have hbnd : 2 * α k * L₁ ^ 2 + 24 * C₁₂ * L_y ^ 2 * L₁ ^ 2 * (α k / β k) ^ 2 / κ₂ ^ 2 ≤
            2 * (c_α / γ) * L₁ ^ 2 + 24 * C₁₂ * L_y ^ 2 * L₁ ^ 2 * r0 ^ 2 / κ₂ ^ 2 := by gcongr
        exact hbnd.trans (by simpa [C₁₂, r0] using hα_stab)
      have h3 : 2 / ((k : ℝ) + γ) ≤ κ₁ * α k / 4 := by
        dsimp [α]
        rw [mul_div_assoc', div_div, div_le_div_iff₀ (ht_pos k) (mul_pos (ht_pos k) (by norm_num))]
        have h8 : (2 : ℝ) * 4 ≤ κ₁ * c_α := by linarith [hκ_α]
        calc 2 * (((k : ℝ) + γ) * 4) = 2 * 4 * ((k : ℝ) + γ) := by ring
          _ ≤ κ₁ * c_α * ((k : ℝ) + γ) := mul_le_mul_of_nonneg_right h8 (ht_pos k).le
      rw [add_assoc, h1]
      have h4 := mul_le_mul_of_nonneg_left h2 (hα_pos k).le
      calc 1 - κ₁ * α k / 2 + α k * (2 * α k * L₁ ^ 2 +
              24 * C₁₂ * L_y ^ 2 * L₁ ^ 2 * (α k / β k) ^ 2 / κ₂ ^ 2)
          ≤ 1 - κ₁ * α k / 2 + α k * (κ₁ / 4) := add_le_add le_rfl h4
        _ = 1 - κ₁ * α k / 4 := by ring
        _ ≤ 1 - 2 / ((k : ℝ) + γ) := sub_le_sub_left h3 1
    have hcv : C₁₂ * α k + w k * (1 - β k * κ₂ / 2 +
        6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂)) ≤ (1 - 2 / ((k : ℝ) + γ)) * w k := by
      have hid_C : C₁₂ * α k = w k * (β k * κ₂ / 4) := by
        have hβk0 : β k ≠ 0 := (hβ_pos k).ne'
        have hκ₂0 : κ₂ ≠ 0 := hκ₂.ne'
        dsimp [w]; field_simp
      have h1 : 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂) ≤ β k * κ₂ / 8 := by
        rw [div_le_iff₀ (mul_pos (hβ_pos k) hκ₂)]
        have hrat0 : (α k / β k) ^ 2 ≤ r0 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (hα_pos k).le (hβ_pos k).le) (hratio_mono k) 2
        have h6 : 6 * L_y ^ 2 * L₁₂ ^ 2 * (α k / β k) ^ 2 ≤ κ₂ ^ 2 / 8 :=
          (mul_le_mul_of_nonneg_left hrat0 (by positivity)).trans (by simpa [r0] using hαβ_stab)
        have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (β k))
        have hne : β k ≠ 0 := (hβ_pos k).ne'
        calc 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2
            = β k ^ 2 * (6 * L_y ^ 2 * L₁₂ ^ 2 * (α k / β k) ^ 2) := by field_simp
          _ ≤ β k ^ 2 * (κ₂ ^ 2 / 8) := h7
          _ = β k * κ₂ / 8 * (β k * κ₂) := by ring
      have h2 : 2 / ((k : ℝ) + γ) ≤ β k * κ₂ / 8 := by
        have ht_le := ht23_le_t _ (ht_ge1 k)
        have h16 : (16 : ℝ) ≤ c_β * κ₂ := hκ_β
        have hprod : 2 * (((k : ℝ) + γ) ^ (2 / 3 : ℝ) * 8) ≤ c_β * κ₂ * ((k : ℝ) + γ) :=
          calc 2 * (((k : ℝ) + γ) ^ (2 / 3 : ℝ) * 8)
              = 16 * ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := by ring
            _ ≤ c_β * κ₂ * ((k : ℝ) + γ) ^ (2 / 3 : ℝ) :=
                mul_le_mul_of_nonneg_right h16 (ht_rpow_pos k).le
            _ ≤ c_β * κ₂ * ((k : ℝ) + γ) :=
                mul_le_mul_of_nonneg_left ht_le (by positivity)
        dsimp [β]
        rw [div_mul_eq_mul_div, div_div,
          div_le_div_iff₀ (ht_pos k) (mul_pos (ht_rpow_pos k) (by norm_num))]
        exact hprod
      have hcoef : 1 - β k * κ₂ / 2 + β k * κ₂ / 4 +
          6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂) ≤ 1 - 2 / ((k : ℝ) + γ) :=
        calc 1 - β k * κ₂ / 2 + β k * κ₂ / 4 + 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂)
            ≤ 1 - β k * κ₂ / 2 + β k * κ₂ / 4 + β k * κ₂ / 8 := add_le_add le_rfl h1
          _ = 1 - β k * κ₂ / 8 := by ring
          _ ≤ 1 - 2 / ((k : ℝ) + γ) := sub_le_sub_left h2 1
      calc C₁₂ * α k + w k * (1 - β k * κ₂ / 2 +
              6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂))
          = w k * (1 - β k * κ₂ / 2 + β k * κ₂ / 4 +
              6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂)) := by rw [hid_C]; ring
        _ ≤ w k * (1 - 2 / ((k : ℝ) + γ)) := mul_le_mul_of_nonneg_left hcoef (hw_nn k)
        _ = (1 - 2 / ((k : ℝ) + γ)) * w k := mul_comm _ _
    have hnoise : α k ^ 2 * σ₁ ^ 2 +
        w k * ((3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) * σ₁ ^ 2 + 2 * β k ^ 2 * σ₂ ^ 2) ≤
        C_noise_V / ((k : ℝ) + γ) ^ (5 / 3 : ℝ) := by
      let t : ℝ := (k : ℝ) + γ
      have ht0 : 0 < t := ht_pos k
      have ht_geγ : γ ≤ t := by dsimp [t]; linarith [Nat.cast_nonneg (α := ℝ) k]
      have ht2 : t ^ 2 = t ^ (1 / 3 : ℝ) * t ^ (5 / 3 : ℝ) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_add ht0]; norm_num
      have ha2 : α k ^ 2 ≤ (c_α ^ 2 / γ ^ (1 / 3 : ℝ)) / t ^ (5 / 3 : ℝ) := by
        dsimp [α]; rw [div_pow]
        rw [ht2, div_le_div_iff₀ (mul_pos (Real.rpow_pos_of_pos ht0 _)
          (Real.rpow_pos_of_pos ht0 _)) (Real.rpow_pos_of_pos ht0 _)]
        have h_t13 : γ ^ (1 / 3 : ℝ) ≤ t ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hγ_pos.le ht_geγ (by norm_num)
        have hγ0 : γ ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hγ_pos _).ne'
        calc c_α ^ 2 * t ^ (5 / 3 : ℝ)
            = c_α ^ 2 * γ ^ (1 / 3 : ℝ) * t ^ (5 / 3 : ℝ) / γ ^ (1 / 3 : ℝ) := by field_simp
          _ ≤ c_α ^ 2 * t ^ (1 / 3 : ℝ) * t ^ (5 / 3 : ℝ) / γ ^ (1 / 3 : ℝ) := by
              gcongr
          _ = c_α ^ 2 / γ ^ (1 / 3 : ℝ) * (t ^ (1 / 3 : ℝ) * t ^ (5 / 3 : ℝ)) := by ring
      have hab : α k * β k = c_α * c_β / t ^ (5 / 3 : ℝ) := by
        dsimp [α, β]
        rw [show (c_α / t) * (c_β / t ^ (2 / 3 : ℝ)) = (c_α * c_β) / (t * t ^ (2 / 3 : ℝ)) from
          div_mul_div_comm c_α t c_β (t ^ (2 / 3 : ℝ))]
        rw [show t * t ^ (2 / 3 : ℝ) = t ^ (5 / 3 : ℝ) from h53.symm]
      have hrew : α k ^ 2 * σ₁ ^ 2 +
          w k * ((3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) * σ₁ ^ 2 + 2 * β k ^ 2 * σ₂ ^ 2) =
          (α k ^ 2 + 12 * C₁₂ * L_y ^ 2 / κ₂ ^ 2 * (α k ^ 3 / β k ^ 2)) * σ₁ ^ 2 +
            (8 * C₁₂ / κ₂ * (α k * β k)) * σ₂ ^ 2 := by
        have hβk0 : β k ≠ 0 := (hβ_pos k).ne'
        have hκ₂0 : κ₂ ≠ 0 := hκ₂.ne'
        dsimp [w]; field_simp; ring
      rw [hrew, h_a3b2 k, hab]
      calc (α k ^ 2 + 12 * C₁₂ * L_y ^ 2 / κ₂ ^ 2 * ((c_α ^ 3 / c_β ^ 2) / t ^ (5 / 3 : ℝ))) *
            σ₁ ^ 2 + (8 * C₁₂ / κ₂ * (c_α * c_β / t ^ (5 / 3 : ℝ))) * σ₂ ^ 2
          ≤ ((c_α ^ 2 / γ ^ (1 / 3 : ℝ)) / t ^ (5 / 3 : ℝ) +
              12 * C₁₂ * L_y ^ 2 / κ₂ ^ 2 * ((c_α ^ 3 / c_β ^ 2) / t ^ (5 / 3 : ℝ))) * σ₁ ^ 2 +
              (8 * C₁₂ / κ₂ * (c_α * c_β / t ^ (5 / 3 : ℝ))) * σ₂ ^ 2 := by gcongr
        _ = C_noise_V / t ^ (5 / 3 : ℝ) := by dsimp [C_noise_V]; ring
    have hV_comb :
        (1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2 +
            w k * (6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂))) * u k +
          (C₁₂ * α k + w k * (1 - β k * κ₂ / 2 + 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂))) *
            v k ≤ (1 - 2 / ((k : ℝ) + γ)) * (u k + w k * v k) := by
      have h1 := mul_le_mul_of_nonneg_right hcu (hu_nn k)
      have h2 := mul_le_mul_of_nonneg_right hcv (hv_nn k)
      linarith
    have hsplit_res :
        ((1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2) * u k + C₁₂ * α k * v k + α k ^ 2 * σ₁ ^ 2) +
          w k * ((1 - β k * κ₂ / 2 + 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂)) * v k +
            (6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂)) * u k +
            (3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) * σ₁ ^ 2 + 2 * β k ^ 2 * σ₂ ^ 2) =
        ((1 - κ₁ * α k / 2 + 2 * α k ^ 2 * L₁ ^ 2 +
            w k * (6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂))) * u k +
          (C₁₂ * α k + w k * (1 - β k * κ₂ / 2 + 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂))) *
            v k) +
          (α k ^ 2 * σ₁ ^ 2 +
            w k * ((3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) * σ₁ ^ 2 + 2 * β k ^ 2 * σ₂ ^ 2)) := by
      ring
    exact hcomb.trans (hsplit_res.le.trans (add_le_add hV_comb hnoise))
  have hV_bd := rpow23_step_le hγ hC_noise_V_nn hV_nn ht_ge2 (fun _ ↦ le_rfl) hV_step
  have hV0_eq : V 0 = u 0 + w0 * v 0 := by
    dsimp [V, w, w0, α, β]; simp only [Nat.cast_zero, zero_add]
  exact fun n ↦ by
    have h1 := (le_add_of_nonneg_right (mul_nonneg (hw_nn n) (hv_nn n))).trans (hV_bd n)
    dsimp only [C_x]
    rw [← hV0_eq]
    exact h1

private lemma two_timescale_diminishing_fast_abstract
    {u v : ℕ → ℝ} {L₁ L₁₂ L_y κ₂ σ₁ σ₂ c_α c_β γ C_x : ℝ}
    (hκ₂ : 0 < κ₂) (hc_α : 0 < c_α) (hc_β : 0 < c_β) (hγ : 3 ≤ γ) (hCx_nn : 0 ≤ C_x)
    (hκ_β : 16 ≤ c_β * κ₂)
    (hαβ_stab : 6 * L_y ^ 2 * L₁₂ ^ 2 * ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 ≤ κ₂ ^ 2 / 8)
    (hv_nn : ∀ k, 0 ≤ v k)
    (hu_bd : ∀ n, u n ≤ C_x / ((n : ℝ) + γ) ^ (2 / 3 : ℝ))
    (hf_rec : ∀ k : ℕ,
      let α : ℝ := c_α / ((k : ℝ) + γ)
      let β : ℝ := c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)
      v (k + 1) ≤ (1 - β * κ₂ / 2 + 6 * L_y ^ 2 * α ^ 2 * L₁₂ ^ 2 / (β * κ₂)) * v k +
        (6 * L_y ^ 2 * α ^ 2 * L₁ ^ 2 / (β * κ₂)) * u k +
        (3 * L_y ^ 2 * α ^ 2 / (β * κ₂)) * σ₁ ^ 2 + 2 * β ^ 2 * σ₂ ^ 2) :
    ∀ n, v n ≤
      max (γ ^ (2 / 3 : ℝ) * v 0)
        (2 * (6 * L_y ^ 2 * L₁ ^ 2 * c_α ^ 2 / (c_β * κ₂) * C_x / γ ^ (2 / 3 : ℝ) +
          3 * L_y ^ 2 * c_α ^ 2 / (c_β * κ₂) * σ₁ ^ 2 + 2 * c_β ^ 2 * σ₂ ^ 2)) /
        ((n : ℝ) + γ) ^ (2 / 3 : ℝ) := by
  have hγ_pos : 0 < γ := by linarith
  let α : ℕ → ℝ := fun k ↦ c_α / ((k : ℝ) + γ)
  let β : ℕ → ℝ := fun k ↦ c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)
  let r0 : ℝ := (c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))
  let C_noise_y : ℝ :=
    6 * L_y ^ 2 * L₁ ^ 2 * c_α ^ 2 / (c_β * κ₂) * C_x / γ ^ (2 / 3 : ℝ) +
      3 * L_y ^ 2 * c_α ^ 2 / (c_β * κ₂) * σ₁ ^ 2 + 2 * c_β ^ 2 * σ₂ ^ 2
  have ht_pos : ∀ k : ℕ, 0 < (k : ℝ) + γ := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_ge1 : ∀ k : ℕ, 1 ≤ (k : ℝ) + γ := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
  have ht_rpow_pos : ∀ k : ℕ, 0 < ((k : ℝ) + γ) ^ (2 / 3 : ℝ) :=
    fun k ↦ Real.rpow_pos_of_pos (ht_pos k) _
  have hα_pos : ∀ k, 0 < α k := fun k ↦ div_pos hc_α (ht_pos k)
  have hβ_pos : ∀ k, 0 < β k := fun k ↦ div_pos hc_β (ht_rpow_pos k)
  have h_a2b : ∀ k, α k ^ 2 / β k = (c_α ^ 2 / c_β) / ((k : ℝ) + γ) ^ (4 / 3 : ℝ) := fun k ↦ by
    have ht0 : 0 < (k : ℝ) + γ := ht_pos k
    have h43 : ((k : ℝ) + γ) ^ (2 : ℕ) / ((k : ℝ) + γ) ^ (2 / 3 : ℝ) =
        ((k : ℝ) + γ) ^ (4 / 3 : ℝ) := by
      rw [← Real.rpow_natCast ((k : ℝ) + γ) 2, ← Real.rpow_sub ht0]; norm_num
    have h_ne1 : ((k : ℝ) + γ) ^ (2 / 3 : ℝ) ≠ 0 := (ht_rpow_pos k).ne'
    have h_ne2 : (k : ℝ) + γ ≠ 0 := ht0.ne'
    dsimp [α, β]
    calc (c_α / ((k : ℝ) + γ)) ^ 2 / (c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ))
        = (c_α ^ 2 / c_β) / (((k : ℝ) + γ) ^ 2 / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)) := by
          field_simp
      _ = (c_α ^ 2 / c_β) / ((k : ℝ) + γ) ^ (4 / 3 : ℝ) := by rw [h43]
  have hratio_mono : ∀ k, α k / β k ≤ r0 := fun k ↦ by
    have ht0 : 0 < (k : ℝ) + γ := ht_pos k
    have h_ab : ∀ t : ℝ, 0 < t →
        (c_α / t) / (c_β / t ^ (2 / 3 : ℝ)) = c_α / (c_β * t ^ (1 / 3 : ℝ)) :=
      fun t ht ↦ by
        have hsub : t / t ^ (2 / 3 : ℝ) = t ^ (1 / 3 : ℝ) := by
          conv_lhs => enter [1]; rw [← Real.rpow_one t]
          rw [← Real.rpow_sub ht]; norm_num
        have ht23 : t ^ (2 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        have ht13 : t ^ (1 / 3 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos ht _).ne'
        calc (c_α / t) / (c_β / t ^ (2 / 3 : ℝ))
            = c_α / (c_β * (t / t ^ (2 / 3 : ℝ))) := by field_simp
          _ = c_α / (c_β * t ^ (1 / 3 : ℝ)) := by rw [hsub]
    dsimp [α, β, r0]
    rw [h_ab _ ht0, h_ab _ hγ_pos]
    refine div_le_div_of_nonneg_left hc_α.le (mul_pos hc_β (Real.rpow_pos_of_pos hγ_pos _)) ?_
    refine mul_le_mul_of_nonneg_left ?_ hc_β.le
    exact Real.rpow_le_rpow hγ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
  have ht23_le_t : ∀ t : ℝ, 1 ≤ t → t ^ (2 / 3 : ℝ) ≤ t := fun t ht1 ↦ by
    conv_rhs => rw [← Real.rpow_one t]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hv_step (k : ℕ) :
      v (k + 1) ≤ (1 - 2 / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)) * v k +
        C_noise_y / (((k : ℝ) + γ) ^ (2 / 3 : ℝ) * ((k : ℝ) + γ) ^ (2 / 3 : ℝ)) := by
    have h43 : ((k : ℝ) + γ) ^ (4 / 3 : ℝ) =
        ((k : ℝ) + γ) ^ (2 / 3 : ℝ) * ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_add (ht_pos k)]; norm_num
    rw [← h43]
    have hf := hf_rec k
    let t : ℝ := (k : ℝ) + γ
    have ht0 : 0 < t := ht_pos k
    have htr : 0 < t ^ (2 / 3 : ℝ) := ht_rpow_pos k
    have hcoef_v : 1 - β k * κ₂ / 2 + 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂) ≤
        1 - 2 / t ^ (2 / 3 : ℝ) := by
      have h1 : 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂) ≤ β k * κ₂ / 4 := by
        rw [div_le_iff₀ (mul_pos (hβ_pos k) hκ₂)]
        have hrat0 : (α k / β k) ^ 2 ≤ r0 ^ 2 :=
          pow_le_pow_left₀ (div_nonneg (hα_pos k).le (hβ_pos k).le) (hratio_mono k) 2
        have h6 : 6 * L_y ^ 2 * L₁₂ ^ 2 * (α k / β k) ^ 2 ≤ κ₂ ^ 2 / 4 := by
          have h8 : 6 * L_y ^ 2 * L₁₂ ^ 2 * r0 ^ 2 ≤ κ₂ ^ 2 / 8 := hαβ_stab
          have h16 : κ₂ ^ 2 / 8 ≤ κ₂ ^ 2 / 4 :=
            div_le_div_of_nonneg_left (sq_nonneg κ₂) (by norm_num) (by norm_num)
          have hnn6 : 0 ≤ 6 * L_y ^ 2 * L₁₂ ^ 2 :=
            mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg L_y)) (sq_nonneg L₁₂)
          exact (mul_le_mul_of_nonneg_left hrat0 hnn6).trans (h8.trans h16)
        have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (β k))
        have hne : β k ≠ 0 := (hβ_pos k).ne'
        calc 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2
            = β k ^ 2 * (6 * L_y ^ 2 * L₁₂ ^ 2 * (α k / β k) ^ 2) := by field_simp
          _ ≤ β k ^ 2 * (κ₂ ^ 2 / 4) := h7
          _ = β k * κ₂ / 4 * (β k * κ₂) := by ring
      have h2 : 2 / t ^ (2 / 3 : ℝ) ≤ β k * κ₂ / 4 := by
        dsimp [β]
        rw [div_mul_eq_mul_div, div_div, div_le_div_iff₀ htr (mul_pos htr (by norm_num))]
        have h8 : (2 : ℝ) * 4 ≤ c_β * κ₂ := by
          calc (2 : ℝ) * 4 = 8 := by norm_num
            _ ≤ 16 := by norm_num
            _ ≤ c_β * κ₂ := hκ_β
        calc 2 * (t ^ (2 / 3 : ℝ) * 4) = 2 * 4 * t ^ (2 / 3 : ℝ) := by ring
          _ ≤ c_β * κ₂ * t ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_right h8 htr.le
      calc 1 - β k * κ₂ / 2 + 6 * L_y ^ 2 * α k ^ 2 * L₁₂ ^ 2 / (β k * κ₂)
          ≤ 1 - β k * κ₂ / 2 + β k * κ₂ / 4 := add_le_add le_rfl h1
        _ = 1 - β k * κ₂ / 4 := by ring
        _ ≤ 1 - 2 / t ^ (2 / 3 : ℝ) := sub_le_sub_left h2 1
    have hterm_u : (6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂)) * u k ≤
        (6 * L_y ^ 2 * L₁ ^ 2 * c_α ^ 2 / (c_β * κ₂) * C_x / γ ^ (2 / 3 : ℝ)) /
          t ^ (4 / 3 : ℝ) := by
      have hγ_le_t : γ ^ (2 / 3 : ℝ) ≤ t ^ (2 / 3 : ℝ) :=
        Real.rpow_le_rpow hγ_pos.le (le_add_of_nonneg_left (Nat.cast_nonneg k)) (by norm_num)
      have hu_γ : u k ≤ C_x / γ ^ (2 / 3 : ℝ) :=
        (hu_bd k).trans (div_le_div_of_nonneg_left hCx_nn (Real.rpow_pos_of_pos hγ_pos _) hγ_le_t)
      have heq : 6 * L_y ^ 2 * α k ^ 2 * L₁ ^ 2 / (β k * κ₂) =
          (6 * L_y ^ 2 * L₁ ^ 2 / κ₂) * (α k ^ 2 / β k) := by ring
      rw [heq, h_a2b k]
      have hmul := mul_le_mul_of_nonneg_left hu_γ
        (by positivity : 0 ≤ (6 * L_y ^ 2 * L₁ ^ 2 / κ₂) * ((c_α ^ 2 / c_β) / t ^ (4 / 3 : ℝ)))
      exact hmul.trans_eq (by ring)
    have hβ2 : β k ^ 2 = c_β ^ 2 / t ^ (4 / 3 : ℝ) := by
      dsimp [β]; change (c_β / t ^ (2 / 3 : ℝ)) ^ 2 = _
      have hpow : (t ^ (2 / 3 : ℝ)) ^ 2 = t ^ (4 / 3 : ℝ) := by
        rw [← Real.rpow_natCast (t ^ (2 / 3 : ℝ)) 2, ← Real.rpow_mul ht0.le]; norm_num
      rw [div_pow, hpow]
    have hterm_noise :
        (3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂)) * σ₁ ^ 2 + 2 * β k ^ 2 * σ₂ ^ 2 =
          (3 * L_y ^ 2 * c_α ^ 2 / (c_β * κ₂) * σ₁ ^ 2 + 2 * c_β ^ 2 * σ₂ ^ 2) /
            t ^ (4 / 3 : ℝ) := by
      have heq : 3 * L_y ^ 2 * α k ^ 2 / (β k * κ₂) =
          (3 * L_y ^ 2 / κ₂) * (α k ^ 2 / β k) := by ring
      rw [heq, h_a2b k, hβ2]; ring
    have hv_m := mul_le_mul_of_nonneg_right hcoef_v (hv_nn k)
    have htot := hf.trans (add_le_add (add_le_add (add_le_add hv_m hterm_u) le_rfl) le_rfl)
    refine htot.trans_eq ?_
    dsimp [C_noise_y]; rw [add_assoc _ _ (2 * β k ^ 2 * σ₂ ^ 2), hterm_noise]; ring
  have hC_noise_y_nn : 0 ≤ C_noise_y := by dsimp [C_noise_y]; positivity
  have hd_ge2 : ∀ k : ℕ, (2 : ℝ) ≤ ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := fun k ↦ by
    have ht3 : (3 : ℝ) ≤ (k : ℝ) + γ := by linarith [Nat.cast_nonneg (α := ℝ) k, hγ]
    have hr3 : (((k : ℝ) + γ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = ((k : ℝ) + γ) ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (ht_pos k).le]; norm_num
    by_contra! hlt
    have h8 : (((k : ℝ) + γ) ^ (2 / 3 : ℝ)) ^ (3 : ℕ) < 2 ^ 3 :=
      pow_lt_pow_left₀ hlt (Real.rpow_nonneg (ht_pos k).le _) (by norm_num)
    rw [hr3] at h8
    nlinarith
  exact rpow23_step_le hγ hC_noise_y_nn hv_nn hd_ge2 (fun k ↦ ht23_le_t _ (ht_ge1 k)) hv_step

private lemma two_timescale_diminishing_abstract
    {L₁ L₁₂ L₂ L_y κ₁ κ₂ σ₁ σ₂ c_α c_β γ : ℝ}
    (_hL₁ : 0 ≤ L₁) (_hL₁₂ : 0 ≤ L₁₂) (_hL₂ : 0 ≤ L₂) (_hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) (hc_α : 0 < c_α) (hc_β : 0 < c_β) (hγ : 3 ≤ γ)
    (hκ_α : 8 ≤ κ₁ * c_α) (hκ_β : 16 ≤ c_β * κ₂)
    (hα_stab : 2 * (c_α / γ) * L₁ ^ 2 +
      24 * (2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2) * L_y ^ 2 * L₁ ^ 2 *
        ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 / κ₂ ^ 2 ≤ κ₁ / 4)
    (hαβ_stab : 6 * L_y ^ 2 * L₁₂ ^ 2 * ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 ≤ κ₂ ^ 2 / 8)
    (u v : ℕ → ℝ) (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (h_rec : ∀ k : ℕ,
      let α := c_α / ((k : ℝ) + γ)
      let β := c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)
      (u (k + 1) ≤ (1 - κ₁ * α / 2 + 2 * α ^ 2 * L₁ ^ 2) * u k +
        (2 * L₁₂ ^ 2 / κ₁ + 2 * α * L₁₂ ^ 2) * α * v k + α ^ 2 * σ₁ ^ 2) ∧
      (v (k + 1) ≤ (1 - β * κ₂ / 2 + 6 * L_y ^ 2 * α ^ 2 * L₁₂ ^ 2 / (β * κ₂)) * v k +
        (6 * L_y ^ 2 * α ^ 2 * L₁ ^ 2 / (β * κ₂)) * u k +
        (3 * L_y ^ 2 * α ^ 2 / (β * κ₂)) * σ₁ ^ 2 + 2 * β ^ 2 * σ₂ ^ 2)) :
    let C₁₂ := 2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2
    let w0 := 4 * C₁₂ * (c_α / γ) / ((c_β / γ ^ (2 / 3 : ℝ)) * κ₂)
    let C_noise_V :=
      (c_α ^ 2 / γ ^ (1 / 3 : ℝ) + 12 * C₁₂ * L_y ^ 2 * c_α ^ 3 / (c_β ^ 2 * κ₂ ^ 2)) * σ₁ ^ 2 +
        (8 * C₁₂ * c_α * c_β / κ₂) * σ₂ ^ 2
    let C_x := max (γ ^ (2 / 3 : ℝ) * (u 0 + w0 * v 0)) (2 * C_noise_V)
    let C_noise_y :=
      6 * L_y ^ 2 * L₁ ^ 2 * c_α ^ 2 / (c_β * κ₂) * C_x / γ ^ (2 / 3 : ℝ) +
        3 * L_y ^ 2 * c_α ^ 2 / (c_β * κ₂) * σ₁ ^ 2 + 2 * c_β ^ 2 * σ₂ ^ 2
    let C_y := max (γ ^ (2 / 3 : ℝ) * v 0) (2 * C_noise_y)
    ∀ n,
      (u n ≤ C_x / ((n : ℝ) + γ) ^ (2 / 3 : ℝ)) ∧
      (v n ≤ C_y / ((n : ℝ) + γ) ^ (2 / 3 : ℝ)) := by
  intro C₁₂ w0 C_noise_V C_x C_noise_y C_y
  have hu_only := two_timescale_diminishing_slow_abstract _hL₁ _hL₁₂ _hL₂ _hL_y hκ₁ hκ₂ hc_α hc_β hγ
    hκ_α hκ_β hα_stab hαβ_stab u v hu_nn hv_nn h_rec
  have hγ_pos : 0 < γ := by linarith
  have hCx_nn : 0 ≤ C_x := by
    have hcn : 0 ≤ C_noise_V := by dsimp [C_noise_V, C₁₂]; positivity
    exact (mul_nonneg (by norm_num) hcn).trans (le_max_right _ _)
  have hv_only := two_timescale_diminishing_fast_abstract hκ₂ hc_α hc_β hγ hCx_nn hκ_β
    hαβ_stab hv_nn hu_only (fun k ↦ (h_rec k).2)
  exact fun n ↦ ⟨hu_only n, hv_only n⟩

end Helpers

/-- **Constant-stepsize finite-time mean-square bound for two-timescale SA (`8.05`).**
With constant stepsizes `α₀, β₀ > 0` satisfying fast-step stability (`β₀ L₂² ≤ κ₂`, `β₀ κ₂ ≤ 1`)
and small timescale separation ratio `α₀ / β₀`, the coupled Lyapunov function
`E[‖x n - xStar‖²] + w * E[‖y n - yStar (x n)‖²]` decays geometrically at rate `(1 - ρ)^n`
up to an explicit `O(α₀ + β₀)` variance floor. This differs from [kaledin2020] by proving the
finite-time coupled Lyapunov bound for general nonlinear Lipschitz-monotone operators with
martingale difference noise rather than linear Markovian SA. -/
@[main_result,
  cite kaledin2020 "Theorem 1, constant-step finite-time two-timescale SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "Geometric decay (1 - ρ)^n plus O(α₀ + β₀) noise floor")]
theorem two_timescale_const_step_mean_square_le
    {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {xStar : E₁} {yStar : E₁ → E₂}
    {L₁ L₁₂ L₂ L_y κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hF₂_cont : Continuous fun p : E₁ × E₂ ↦ F₂ p.1 p.2)
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - xStar‖ ^ 2 ≤ ⟪F₁ u (yStar u), u - xStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_mono : ∀ u v, κ₂ * ‖v - yStar u‖ ^ 2 ≤ ⟪F₂ u v, v - yStar u⟫_ℝ)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    {α₀ β₀ : ℝ} (hα₀ : 0 < α₀) (hβ₀ : 0 < β₀)
    (hβL : β₀ * L₂ ^ 2 ≤ κ₂) (hβκ : β₀ * κ₂ ≤ 1)
    (hα_stab : 2 * α₀ * L₁ ^ 2 +
      24 * (2 * L₁₂ ^ 2 / κ₁ + 2 * α₀ * L₁₂ ^ 2) * L_y ^ 2 * L₁ ^ 2 *
        (α₀ / β₀) ^ 2 / κ₂ ^ 2 ≤ κ₁ / 4)
    (hαβ_stab : 6 * L_y ^ 2 * L₁₂ ^ 2 * α₀ ^ 2 ≤ β₀ ^ 2 * κ₂ ^ 2 / 8)
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2)
    (n : ℕ) :
    let x := fun m ω ↦ (twoTimescaleSA F₁ F₂ (fun _ ↦ α₀) (fun _ ↦ β₀) ξ₁ ξ₂ x₀ y₀ m ω).1
    let y := fun m ω ↦ (twoTimescaleSA F₁ F₂ (fun _ ↦ α₀) (fun _ ↦ β₀) ξ₁ ξ₂ x₀ y₀ m ω).2
    let C₁₂ := 2 * L₁₂ ^ 2 / κ₁ + 2 * α₀ * L₁₂ ^ 2
    let w := 4 * C₁₂ * α₀ / (β₀ * κ₂)
    let ρ := min (κ₁ * α₀ / 4) (β₀ * κ₂ / 8)
    let η_noise :=
      (α₀ ^ 2 + 12 * C₁₂ * L_y ^ 2 * α₀ ^ 3 / (β₀ ^ 2 * κ₂ ^ 2)) * σ₁ ^ 2 +
        (8 * C₁₂ * α₀ * β₀ / κ₂) * σ₂ ^ 2
    (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ) + w * (∫ ω, ‖y n ω - yStar (x n ω)‖ ^ 2 ∂μ) ≤
      (1 - ρ) ^ n * (‖x₀ - xStar‖ ^ 2 + w * ‖y₀ - yStar x₀‖ ^ 2) + η_noise / ρ := by
  intro x y C₁₂ w ρ η_noise
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  let v : ℕ → ℝ := fun k ↦ ∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ
  let V : ℕ → ℝ := fun k ↦ u k + w * v k
  have hu_nn : ∀ k, 0 ≤ u k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hv_nn : ∀ k, 0 ≤ v k := fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hC₁₂_nn : 0 ≤ C₁₂ := by dsimp [C₁₂]; positivity
  have hw_nn : 0 ≤ w := by dsimp [w]; positivity
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hρ_le : ρ ≤ 1 := (min_le_right _ _).trans (by linarith [hβκ])
  have h1ρ_nn : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ_le
  have hη_nn : 0 ≤ η_noise := by dsimp [η_noise]; positivity
  have hstep : ∀ k, V (k + 1) ≤ (1 - ρ) * V k + η_noise := by
    intro k
    obtain ⟨hs, hf⟩ :=
      twoTimescaleSA_expected_steps hL₁ hL₁₂ hL₂ hL_y hκ₁ hκ₂ hF₁_cont hF₂_cont hyStar_lip
        hF₁_bar_mono hF₁_bar_lip hF₁_coup hF₂_mono hF₂_bound
        (fun _ ↦ α₀) (fun _ ↦ β₀) ξ₁ ξ₂ x₀ y₀
        hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var k hα₀.le hβ₀ hβL hβκ
    have hV_add : V (k + 1) ≤
        ((1 - κ₁ * α₀ / 2 + 2 * α₀ ^ 2 * L₁ ^ 2 +
            w * (6 * L_y ^ 2 * α₀ ^ 2 * L₁ ^ 2 / (β₀ * κ₂))) * u k) +
          ((C₁₂ * α₀ + w * (1 - β₀ * κ₂ / 2 + 6 * L_y ^ 2 * α₀ ^ 2 * L₁₂ ^ 2 / (β₀ * κ₂))) *
            v k) +
          (α₀ ^ 2 * σ₁ ^ 2 + w * ((3 * L_y ^ 2 * α₀ ^ 2 / (β₀ * κ₂)) * σ₁ ^ 2 +
            2 * β₀ ^ 2 * σ₂ ^ 2)) := by
      have hm := add_le_add hs (mul_le_mul_of_nonneg_left hf hw_nn)
      refine hm.trans_eq ?_; dsimp [C₁₂, u, v]; ring
    have hcu : 1 - κ₁ * α₀ / 2 + 2 * α₀ ^ 2 * L₁ ^ 2 +
        w * (6 * L_y ^ 2 * α₀ ^ 2 * L₁ ^ 2 / (β₀ * κ₂)) ≤ 1 - ρ := by
      have h1 : 2 * α₀ ^ 2 * L₁ ^ 2 + w * (6 * L_y ^ 2 * α₀ ^ 2 * L₁ ^ 2 / (β₀ * κ₂)) =
          α₀ * (2 * α₀ * L₁ ^ 2 +
            24 * C₁₂ * L_y ^ 2 * L₁ ^ 2 * (α₀ / β₀) ^ 2 / κ₂ ^ 2) := by
        dsimp [w]; field_simp; ring
      have h2 := mul_le_mul_of_nonneg_left hα_stab hα₀.le
      have h3 : ρ ≤ κ₁ * α₀ / 4 := min_le_left _ _
      linarith [h1, h2, h3]
    have hcv : C₁₂ * α₀ + w * (1 - β₀ * κ₂ / 2 + 6 * L_y ^ 2 * α₀ ^ 2 * L₁₂ ^ 2 / (β₀ * κ₂)) ≤
        (1 - ρ) * w := by
      have hid_C : C₁₂ * α₀ = w * (β₀ * κ₂ / 4) := by dsimp [w]; field_simp
      have h1 : 6 * L_y ^ 2 * α₀ ^ 2 * L₁₂ ^ 2 / (β₀ * κ₂) ≤ β₀ * κ₂ / 8 := by
        rw [div_le_iff₀ (mul_pos hβ₀ hκ₂)]
        linarith [hαβ_stab]
      have h2 : ρ ≤ β₀ * κ₂ / 8 := min_le_right _ _
      have hcoef : 1 - β₀ * κ₂ / 2 + β₀ * κ₂ / 4 + 6 * L_y ^ 2 * α₀ ^ 2 * L₁₂ ^ 2 / (β₀ * κ₂) ≤
          1 - ρ := by linarith
      calc C₁₂ * α₀ + w * (1 - β₀ * κ₂ / 2 + 6 * L_y ^ 2 * α₀ ^ 2 * L₁₂ ^ 2 / (β₀ * κ₂))
          = w * (1 - β₀ * κ₂ / 2 + β₀ * κ₂ / 4 +
              6 * L_y ^ 2 * α₀ ^ 2 * L₁₂ ^ 2 / (β₀ * κ₂)) := by rw [hid_C]; ring
        _ ≤ w * (1 - ρ) := mul_le_mul_of_nonneg_left hcoef hw_nn
        _ = (1 - ρ) * w := mul_comm _ _
    have hnoise_eq :
        α₀ ^ 2 * σ₁ ^ 2 + w * ((3 * L_y ^ 2 * α₀ ^ 2 / (β₀ * κ₂)) * σ₁ ^ 2 +
          2 * β₀ ^ 2 * σ₂ ^ 2) = η_noise := by
      dsimp [η_noise, w]; field_simp; ring
    have hV_comb :
        (1 - κ₁ * α₀ / 2 + 2 * α₀ ^ 2 * L₁ ^ 2 +
            w * (6 * L_y ^ 2 * α₀ ^ 2 * L₁ ^ 2 / (β₀ * κ₂))) * u k +
          (C₁₂ * α₀ + w * (1 - β₀ * κ₂ / 2 + 6 * L_y ^ 2 * α₀ ^ 2 * L₁₂ ^ 2 / (β₀ * κ₂))) *
            v k ≤ (1 - ρ) * (u k + w * v k) := by
      have h1 := mul_le_mul_of_nonneg_right hcu (hu_nn k)
      have h2 := mul_le_mul_of_nonneg_right hcv (hv_nn k)
      linarith
    linarith [hV_add, hV_comb, hnoise_eq]
  have hgeom : ∀ m, V m ≤ (1 - ρ) ^ m * V 0 + η_noise / ρ := by
    intro m
    induction m with
    | zero =>
      simp only [pow_zero, one_mul, le_add_iff_nonneg_right]
      exact div_nonneg hη_nn hρ_pos.le
    | succ m ih =>
      have h1 := (hstep m).trans (add_le_add (mul_le_mul_of_nonneg_left ih h1ρ_nn) le_rfl)
      have hid : (1 - ρ) * ((1 - ρ) ^ m * V 0 + η_noise / ρ) + η_noise =
          (1 - ρ) ^ (m + 1) * V 0 + η_noise / ρ := by
        have hρ0 : ρ ≠ 0 := hρ_pos.ne'
        field_simp; ring
      exact h1.trans_eq hid
  have hV0_eq : V 0 = ‖x₀ - xStar‖ ^ 2 + w * ‖y₀ - yStar x₀‖ ^ 2 := by
    have hx0 : ∀ ω, x 0 ω = x₀ := fun _ ↦ rfl
    have hy0 : ∀ ω, y 0 ω = y₀ := fun _ ↦ rfl
    dsimp [V, u, v]
    simp only [hx0, hy0, integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, one_mul]
  simpa only [V, u, v, hV0_eq] using hgeom n

/-- **Diminishing-stepsize finite-time `O(n^{-2/3})` mean-square bound for two-timescale SA
(`8.05`).** With stepsizes `α k = c_α / (k + γ)` and `β k = c_β / (k + γ)^(2/3)` satisfying
`κ₁ c_α ≥ 8`, `c_β κ₂ ≥ 16`, `γ ≥ 3`, and fast/slow stability conditions at `k = 0`, both the
slow iterate error `E[‖x n - xStar‖²]` and fast tracking error `E[‖y n - yStar (x n)‖²]`
decay at rate `O(1 / (n + γ)^(2/3))`. This differs from [kaledin2020] by establishing the
`O(n^{-2/3})` finite-time bound for nonlinear Lipschitz-monotone operators with martingale
difference noise via elementary power-weight induction without logarithmic factors. -/
@[main_result,
  cite kaledin2020 "Theorem 2, diminishing-step O(n^{-2/3}) two-timescale SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O((n + γ)^(-2/3)) slow and fast mean-square decay")]
theorem two_timescale_diminishing_mean_square_le
    {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {xStar : E₁} {yStar : E₁ → E₂}
    {L₁ L₁₂ L₂ L_y κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hF₂_cont : Continuous fun p : E₁ × E₂ ↦ F₂ p.1 p.2)
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - xStar‖ ^ 2 ≤ ⟪F₁ u (yStar u), u - xStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_mono : ∀ u v, κ₂ * ‖v - yStar u‖ ^ 2 ≤ ⟪F₂ u v, v - yStar u⟫_ℝ)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    {c_α c_β γ : ℝ} (hc_α : 0 < c_α) (hc_β : 0 < c_β) (hγ : 3 ≤ γ)
    (hκ_α : 8 ≤ κ₁ * c_α) (hκ_β : 16 ≤ c_β * κ₂)
    (hβL : (c_β / γ ^ (2 / 3 : ℝ)) * L₂ ^ 2 ≤ κ₂)
    (hβκ : (c_β / γ ^ (2 / 3 : ℝ)) * κ₂ ≤ 1)
    (hα_stab : 2 * (c_α / γ) * L₁ ^ 2 +
      24 * (2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2) * L_y ^ 2 * L₁ ^ 2 *
        ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 / κ₂ ^ 2 ≤ κ₁ / 4)
    (hαβ_stab : 6 * L_y ^ 2 * L₁₂ ^ 2 * ((c_α / γ) / (c_β / γ ^ (2 / 3 : ℝ))) ^ 2 ≤ κ₂ ^ 2 / 8)
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) :
    let α := fun k : ℕ ↦ c_α / ((k : ℝ) + γ)
    let β := fun k : ℕ ↦ c_β / ((k : ℝ) + γ) ^ (2 / 3 : ℝ)
    let x := fun m ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ m ω).1
    let y := fun m ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ m ω).2
    let C₁₂ := 2 * L₁₂ ^ 2 / κ₁ + 2 * (c_α / γ) * L₁₂ ^ 2
    let w0 := 4 * C₁₂ * (c_α / γ) / ((c_β / γ ^ (2 / 3 : ℝ)) * κ₂)
    let C_noise_V :=
      (c_α ^ 2 / γ ^ (1 / 3 : ℝ) +
        12 * C₁₂ * L_y ^ 2 * c_α ^ 3 / (c_β ^ 2 * κ₂ ^ 2)) * σ₁ ^ 2 +
        (8 * C₁₂ * c_α * c_β / κ₂) * σ₂ ^ 2
    let C_x := max (γ ^ (2 / 3 : ℝ) * (‖x₀ - xStar‖ ^ 2 + w0 * ‖y₀ - yStar x₀‖ ^ 2))
      (2 * C_noise_V)
    let C_noise_y :=
      6 * L_y ^ 2 * L₁ ^ 2 * c_α ^ 2 / (c_β * κ₂) * C_x / γ ^ (2 / 3 : ℝ) +
        3 * L_y ^ 2 * c_α ^ 2 / (c_β * κ₂) * σ₁ ^ 2 + 2 * c_β ^ 2 * σ₂ ^ 2
    let C_y := max (γ ^ (2 / 3 : ℝ) * ‖y₀ - yStar x₀‖ ^ 2) (2 * C_noise_y)
    ∀ n,
      (∫ ω, ‖x n ω - xStar‖ ^ 2 ∂μ ≤ C_x / ((n : ℝ) + γ) ^ (2 / 3 : ℝ)) ∧
      (∫ ω, ‖y n ω - yStar (x n ω)‖ ^ 2 ∂μ ≤ C_y / ((n : ℝ) + γ) ^ (2 / 3 : ℝ)) := by
  intro α β x y C₁₂ w0 C_noise_V C_x C_noise_y C_y
  let u : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂μ
  let v : ℕ → ℝ := fun k ↦ ∫ ω, ‖y k ω - yStar (x k ω)‖ ^ 2 ∂μ
  have hγ_pos : 0 < γ := by linarith
  have ht_pos : ∀ k : ℕ, (0 : ℝ) < (k : ℝ) + γ := fun k ↦ by
    linarith [Nat.cast_nonneg (α := ℝ) k, hγ]
  have ht_rpow_pos : ∀ k : ℕ, 0 < ((k : ℝ) + γ) ^ (2 / 3 : ℝ) := fun k ↦
    Real.rpow_pos_of_pos (ht_pos k) _
  have hβ_mono : ∀ k, β k ≤ β 0 := fun k ↦ by
    dsimp [β]; simp only [Nat.cast_zero, zero_add]
    exact div_le_div_of_nonneg_left hc_β.le (Real.rpow_pos_of_pos hγ_pos _)
      (Real.rpow_le_rpow hγ_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num))
  have h_abs := two_timescale_diminishing_abstract hL₁ hL₁₂ hL₂ hL_y hκ₁ hκ₂ hc_α hc_β hγ
    hκ_α hκ_β hα_stab hαβ_stab u v
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun k ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (fun (k : ℕ) ↦ by
      have hαk : 0 ≤ α k := div_nonneg hc_α.le (ht_pos k).le
      have hβk : 0 < β k := div_pos hc_β (ht_rpow_pos k)
      have hβL_k : β k * L₂ ^ 2 ≤ κ₂ :=
        (mul_le_mul_of_nonneg_right (hβ_mono k) (sq_nonneg L₂)).trans (by simpa [β] using hβL)
      have hβκ_k : β k * κ₂ ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hβ_mono k) hκ₂.le).trans (by simpa [β] using hβκ)
      exact twoTimescaleSA_expected_steps hL₁ hL₁₂ hL₂ hL_y hκ₁ hκ₂ hF₁_cont hF₂_cont hyStar_lip
        hF₁_bar_mono hF₁_bar_lip hF₁_coup hF₂_mono hF₂_bound
        α β ξ₁ ξ₂ x₀ y₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var
        k hαk hβk hβL_k hβκ_k)
  have hu0 : u 0 = ‖x₀ - xStar‖ ^ 2 := by
    have hx0 : ∀ ω, x 0 ω = x₀ := fun _ ↦ rfl
    dsimp [u]; simp only [hx0, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  have hv0 : v 0 = ‖y₀ - yStar x₀‖ ^ 2 := by
    have hx0 : ∀ ω, x 0 ω = x₀ := fun _ ↦ rfl
    have hy0 : ∀ ω, y 0 ω = y₀ := fun _ ↦ rfl
    dsimp [v]; simp only [hx0, hy0, integral_const, measureReal_def, measure_univ,
      ENNReal.toReal_one, smul_eq_mul, one_mul]
  simpa only [u, v, hu0, hv0] using h_abs

private lemma borkar_tendsto_zero_of_robbinsSiegmund
    {κ₁ κ₂ : ℝ} (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) {K₀ : ℕ}
    {α β u v c : ℕ → ℝ} (hα_pos : ∀ k, 0 < α k) (_hβ_pos : ∀ k, 0 < β k)
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hK₀ : ∀ k ≥ K₀, α k ≤ β k) (hα_div : ¬ Summable α)
    (hc_lb : ∀ k, (κ₁ * α k / 2) * u k + (β k * κ₂ / 4) * v k ≤ c k)
    (hsc : Summable c) {l : ℝ} (hl : Tendsto (fun n ↦ u n + v n) atTop (𝓝 l)) :
    Tendsto u atTop (𝓝 0) ∧ Tendsto v atTop (𝓝 0) := by
  have hl_nn : 0 ≤ l :=
    ge_of_tendsto hl (Eventually.of_forall fun n ↦ add_nonneg (hu_nn n) (hv_nn n))
  have hl0 : l = 0 := by
    by_contra hlne
    have hl_pos : 0 < l := lt_of_le_of_ne hl_nn (Ne.symm hlne)
    let r : ℝ := min (κ₁ / 2) (κ₂ / 4)
    have hr_pos : 0 < r := by dsimp [r]; positivity
    have h_ev_V : ∀ᶠ n in atTop, l / 2 ≤ u n + v n := hl (Ici_mem_nhds (half_lt_self hl_pos))
    obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp h_ev_V
    let N : ℕ := max K₀ N₁
    have hsum_α_shift : Summable fun k ↦ α (k + N) := by
      have hcomp : ∀ k, α (k + N) * (l / 2) ≤ (1 / r) * c (k + N) := by
        intro k
        have hkK : K₀ ≤ k + N := le_trans (le_max_left _ _) (Nat.le_add_left _ _)
        have hkN : N₁ ≤ k + N := le_trans (le_max_right _ _) (Nat.le_add_left _ _)
        have hle_V := hN₁ (k + N) hkN
        have hαβ := hK₀ (k + N) hkK
        have hc_lb' : r * α (k + N) * (u (k + N) + v (k + N)) ≤ c (k + N) := by
          have hr1 : r ≤ κ₁ / 2 := min_le_left _ _
          have hr2 : r ≤ κ₂ / 4 := min_le_right _ _
          have hα0 : 0 ≤ α (k + N) := (hα_pos _).le
          have h1 : r * α (k + N) * u (k + N) ≤ (κ₁ * α (k + N) / 2) * u (k + N) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_right hr1 hα0).trans_eq (by ring)) (hu_nn _)
          have h3 : r * α (k + N) ≤ β (k + N) * κ₂ / 4 :=
            ((mul_le_mul_of_nonneg_right hr2 hα0).trans
              (mul_le_mul_of_nonneg_left hαβ (by positivity))).trans_eq (by ring)
          have h2 : r * α (k + N) * v (k + N) ≤ (β (k + N) * κ₂ / 4) * v (k + N) :=
            mul_le_mul_of_nonneg_right h3 (hv_nn _)
          exact (mul_add _ _ _).le.trans ((add_le_add h1 h2).trans (hc_lb _))
        have hrc : r * (α (k + N) * (l / 2)) ≤ c (k + N) := by
          calc r * (α (k + N) * (l / 2)) = r * α (k + N) * (l / 2) := by ring
            _ ≤ r * α (k + N) * (u (k + N) + v (k + N)) :=
                mul_le_mul_of_nonneg_left hle_V (mul_nonneg hr_pos.le (hα_pos (k + N)).le)
            _ ≤ c (k + N) := hc_lb'
        have := mul_le_mul_of_nonneg_left hrc (inv_nonneg.mpr hr_pos.le)
        rw [one_div]; rwa [inv_mul_cancel_left₀ hr_pos.ne'] at this
      have hsc_shift : Summable fun k ↦ (1 / r) * c (k + N) :=
        Summable.mul_left (1 / r) ((summable_nat_add_iff N).mpr hsc)
      have h_mul : Summable fun k ↦ α (k + N) * (l / 2) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg (hα_pos _).le (half_pos hl_pos).le)
          hcomp hsc_shift
      exact (h_mul.mul_right (2 / l)).congr fun k ↦ by field_simp [hl_pos.ne']
    exact hα_div ((summable_nat_add_iff N).mp hsum_α_shift)
  rw [hl0] at hl
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    hu_nn (fun n ↦ le_add_of_nonneg_right (hv_nn n)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    hv_nn (fun n ↦ le_add_of_nonneg_left (hu_nn n))⟩

/-- **Almost-sure convergence for two-timescale SA (`8.05`).** Under standard Borkar
two-timescale step-size assumptions (`0 < α k`, `0 < β k`, `∑ α k = ∞`, `∑ (α k² + β k²) < ∞`,
`∑ (α k² / β k) < ∞`, and `α k / β k → 0`), both the slow iterate `x n` and fast iterate `y n`
converge almost surely to `(xStar, yStar xStar)` via `MeasureTheory.robbinsSiegmund`.
This differs from [borkar1997] by assuming uniform strong monotonicity, global Lipschitz
regularity, and finite second-moment martingale difference noise instead of an a-priori
almost-sure iterate boundedness hypothesis and ODE attractor stability. -/
@[main_result,
  cite borkar1997 "Theorem 1.1, almost-sure convergence of two-timescale SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "Almost-sure convergence to (xStar, yStar xStar)")]
theorem two_timescale_almost_sure_convergence
    {E₁ E₂ Ω : Type*}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [InnerProductSpace ℝ E₂] [CompleteSpace E₂]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F₁ : E₁ → E₂ → E₁} {F₂ : E₁ → E₂ → E₂} {xStar : E₁} {yStar : E₁ → E₂}
    {L₁ L₁₂ L₂ L_y κ₁ κ₂ σ₁ σ₂ : ℝ}
    (hL₁ : 0 ≤ L₁) (hL₁₂ : 0 ≤ L₁₂) (hL₂ : 0 ≤ L₂) (hL_y : 0 ≤ L_y)
    (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂)
    (hF₁_cont : Continuous fun p : E₁ × E₂ ↦ F₁ p.1 p.2)
    (hF₂_cont : Continuous fun p : E₁ × E₂ ↦ F₂ p.1 p.2)
    (hyStar_lip : ∀ u v, ‖yStar u - yStar v‖ ≤ L_y * ‖u - v‖)
    (hF₁_bar_mono : ∀ u, κ₁ * ‖u - xStar‖ ^ 2 ≤ ⟪F₁ u (yStar u), u - xStar⟫_ℝ)
    (hF₁_bar_lip : ∀ u, ‖F₁ u (yStar u)‖ ≤ L₁ * ‖u - xStar‖)
    (hF₁_coup : ∀ u v, ‖F₁ u v - F₁ u (yStar u)‖ ≤ L₁₂ * ‖v - yStar u‖)
    (hF₂_mono : ∀ u v, κ₂ * ‖v - yStar u‖ ^ 2 ≤ ⟪F₂ u v, v - yStar u⟫_ℝ)
    (hF₂_bound : ∀ u v, ‖F₂ u v‖ ≤ L₂ * ‖v - yStar u‖)
    (α β : ℕ → ℝ) (hα_pos : ∀ k, 0 < α k) (hβ_pos : ∀ k, 0 < β k)
    (hβL : ∀ k, β k * L₂ ^ 2 ≤ κ₂) (hβκ : ∀ k, β k * κ₂ ≤ 1)
    (hα_div : ¬ Summable α)
    (hα_sq : Summable fun k ↦ α k ^ 2)
    (hβ_sq : Summable fun k ↦ β k ^ 2)
    (hα2_β : Summable fun k ↦ α k ^ 2 / β k)
    (hα_β_tend : Tendsto (fun k ↦ α k / β k) atTop (𝓝 0))
    (ξ₁ : ℕ → Ω → E₁) (ξ₂ : ℕ → Ω → E₂) (x₀ : E₁) (y₀ : E₂)
    (hξ₁_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₁ n))
    (hξ₂_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ₂ n))
    (hξ₁_lp : ∀ n, MemLp (ξ₁ n) 2 μ)
    (hξ₂_lp : ∀ n, MemLp (ξ₂ n) 2 μ)
    (hξ₁_zero : ∀ n, μ[ξ₁ n | ℱ n] =ᵐ[μ] 0)
    (hξ₂_zero : ∀ n, μ[ξ₂ n | ℱ n] =ᵐ[μ] 0)
    (hξ₁_var : ∀ n, μ[fun ω ↦ ‖ξ₁ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₁ ^ 2)
    (hξ₂_var : ∀ n, μ[fun ω ↦ ‖ξ₂ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ₂ ^ 2) :
    let x := fun m ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ m ω).1
    let y := fun m ω ↦ (twoTimescaleSA F₁ F₂ α β ξ₁ ξ₂ x₀ y₀ m ω).2
    ∀ᵐ ω ∂μ,
      Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) ∧
      Tendsto (fun n ↦ y n ω) atTop (𝓝 (yStar xStar)) := by
  intro x y
  obtain ⟨hx_sm, hy_sm, hx_lp, hy_lp, _, _, hyStar_lp⟩ :=
    twoTimescaleSA_regularity hL₁ hL₁₂ hL₂ hL_y hF₁_cont hF₂_cont hyStar_lip
      hF₁_bar_lip hF₁_coup hF₂_bound α β ξ₁ ξ₂ x₀ y₀ hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp
  have hyStar_cont : Continuous yStar := by
    rw [continuous_iff_continuousAt]
    intro u
    refine Metric.continuousAt_iff.mpr fun ε hε ↦ ⟨ε / (L_y + 1), by positivity, fun {v} hv ↦ ?_⟩
    calc dist (yStar v) (yStar u) = ‖yStar v - yStar u‖ := dist_eq_norm _ _
      _ ≤ L_y * ‖v - u‖ := hyStar_lip v u
      _ ≤ (L_y + 1) * dist v u := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg (v - u)]
      _ < (L_y + 1) * (ε / (L_y + 1)) := mul_lt_mul_of_pos_left hv (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  have hα_le1_ev : ∀ᶠ k in atTop, α k ≤ 1 := by
    have h0 := hα_sq.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at h0
    obtain ⟨K, hK⟩ := h0 1 zero_lt_one
    refine eventually_atTop.mpr ⟨K, fun k hk ↦ ?_⟩
    have hd := hK k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg (α k))] at hd
    nlinarith
  have hcoup_ev : ∀ᶠ k in atTop,
      (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k ≤ β k * κ₂ / 4 ∧ α k ≤ β k := by
    have h0 : Tendsto (fun k ↦ (2 * L₁₂ ^ 2 / κ₁ + 2 * L₁₂ ^ 2) * (α k / β k)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hα_β_tend.const_mul (2 * L₁₂ ^ 2 / κ₁ + 2 * L₁₂ ^ 2)
    have h1 : ∀ᶠ k in atTop, (2 * L₁₂ ^ 2 / κ₁ + 2 * L₁₂ ^ 2) * (α k / β k) ≤ κ₂ / 4 :=
      h0 (Iic_mem_nhds (by positivity))
    have h2 : ∀ᶠ k in atTop, α k / β k ≤ 1 := hα_β_tend (Iic_mem_nhds zero_lt_one)
    filter_upwards [hα_le1_ev, h1, h2] with k hα1 hk1 hk2
    have hβ0 : 0 < β k := hβ_pos k
    constructor
    · have hC : 2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2 ≤ 2 * L₁₂ ^ 2 / κ₁ + 2 * L₁₂ ^ 2 := by
        nlinarith [sq_nonneg L₁₂]
      have hratio : (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * (α k / β k) ≤ κ₂ / 4 :=
        (mul_le_mul_of_nonneg_right hC (div_nonneg (hα_pos k).le hβ0.le)).trans hk1
      calc (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * α k
          = (2 * L₁₂ ^ 2 / κ₁ + 2 * α k * L₁₂ ^ 2) * (α k / β k) * β k := by
            field_simp [hβ0.ne']
        _ ≤ (κ₂ / 4) * β k := mul_le_mul_of_nonneg_right hratio hβ0.le
        _ = β k * κ₂ / 4 := by ring
    · exact (div_le_one hβ0).mp hk2
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp hcoup_ev
  let V : ℕ → Ω → ℝ := fun n ω ↦ ‖x n ω - xStar‖ ^ 2 + ‖y n ω - yStar (x n ω)‖ ^ 2
  let a : ℕ → Ω → ℝ := fun n _ ↦
    2 * α n ^ 2 * L₁ ^ 2 + 6 * L_y ^ 2 * (L₁ ^ 2 + L₁₂ ^ 2) * α n ^ 2 / (β n * κ₂)
  let b : ℕ → Ω → ℝ := fun n ω ↦
    (if n < K₀ then
      ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) *
        ‖y n ω - yStar (x n ω)‖ ^ 2 else 0) +
    ((α n ^ 2 + 3 * L_y ^ 2 * α n ^ 2 / (β n * κ₂)) * σ₁ ^ 2 + 2 * β n ^ 2 * σ₂ ^ 2)
  let c : ℕ → Ω → ℝ := fun n ω ↦
    (κ₁ * α n / 2) * ‖x n ω - xStar‖ ^ 2 + (β n * κ₂ / 4) * ‖y n ω - yStar (x n ω)‖ ^ 2
  have hx_err_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ ‖x n ω - xStar‖ ^ 2) := fun n ↦
    ((hx_sm n).sub stronglyMeasurable_const).norm.pow 2
  have hy_err_m : ∀ n, StronglyMeasurable[ℱ n] (fun ω ↦ ‖y n ω - yStar (x n ω)‖ ^ 2) := fun n ↦
    ((hy_sm n).sub (hyStar_cont.comp_stronglyMeasurable (hx_sm n))).norm.pow 2
  have hVm : StronglyAdapted ℱ V := fun n ↦ (hx_err_m n).add (hy_err_m n)
  have ham : StronglyAdapted ℱ a := fun _ ↦ stronglyMeasurable_const
  have hbm : StronglyAdapted ℱ b := fun n ↦ by
    refine StronglyMeasurable.add ?_ stronglyMeasurable_const
    by_cases hn : n < K₀
    · simp only [hn, ↓reduceIte]; exact (hy_err_m n).const_mul _
    · simp only [hn, ↓reduceIte]; exact stronglyMeasurable_const
  have hcm : StronglyAdapted ℱ c := fun n ↦
    ((hx_err_m n).const_mul _).add ((hy_err_m n).const_mul _)
  have hV_nn : 0 ≤ V := fun n ω ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have ha_nn : 0 ≤ a := fun n ω ↦ by
    dsimp [a]; have := (hα_pos n).le; have := (hβ_pos n).le; positivity
  have hb_nn : 0 ≤ b := fun n ω ↦ by
    dsimp [b]
    refine add_nonneg ?_ ?_
    · split_ifs
      · have := (hα_pos n).le; have := (hβ_pos n).le; positivity
      · exact le_rfl
    · have := (hα_pos n).le; have := (hβ_pos n).le; positivity
  have hc_nn : 0 ≤ c := fun n ω ↦ by
    dsimp [c]; have := (hα_pos n).le; have := (hβ_pos n).le; positivity
  have hVi : ∀ n, Integrable (V n) μ := fun n ↦
    ((hx_lp n).sub (memLp_const xStar)).norm.integrable_sq.add
      ((hy_lp n).sub (hyStar_lp n)).norm.integrable_sq
  have hstep : ∀ n, μ[V (n + 1) | ℱ n] ≤ᵐ[μ] fun ω ↦ (1 + a n ω) * V n ω + b n ω - c n ω := by
    intro n
    obtain ⟨hslow, hfast⟩ :=
      twoTimescaleSA_cond_steps hL₁ hL₁₂ hL₂ hL_y hκ₁ hκ₂ hF₁_cont hF₂_cont hyStar_lip
        hF₁_bar_mono hF₁_bar_lip hF₁_coup hF₂_mono hF₂_bound α β ξ₁ ξ₂ x₀ y₀
        hξ₁_m hξ₂_m hξ₁_lp hξ₂_lp hξ₁_zero hξ₂_zero hξ₁_var hξ₂_var
        n (hα_pos n).le (hβ_pos n) (hβL n) (hβκ n)
    have ix_next : Integrable (fun ω ↦ ‖x (n + 1) ω - xStar‖ ^ 2) μ :=
      ((hx_lp (n + 1)).sub (memLp_const xStar)).norm.integrable_sq
    have iy_next : Integrable (fun ω ↦ ‖y (n + 1) ω - yStar (x (n + 1) ω)‖ ^ 2) μ :=
      ((hy_lp (n + 1)).sub (hyStar_lp (n + 1))).norm.integrable_sq
    have hce_sum := condExp_add ix_next iy_next (ℱ n)
    filter_upwards [hce_sum, hslow, hfast] with ω hsum hsω hfω
    have hV_eq : μ[V (n + 1) | ℱ n] ω =
        μ[fun ω' ↦ ‖x (n + 1) ω' - xStar‖ ^ 2 | ℱ n] ω +
          μ[fun ω' ↦ ‖y (n + 1) ω' - yStar (x (n + 1) ω')‖ ^ 2 | ℱ n] ω := hsum
    have hadd := add_le_add hsω hfω
    rw [← hV_eq] at hadd
    have h1a : (2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n * ‖y n ω - yStar (x n ω)‖ ^ 2 -
        (β n * κ₂ / 4) * ‖y n ω - yStar (x n ω)‖ ^ 2 ≤
        if n < K₀ then
          ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) *
            ‖y n ω - yStar (x n ω)‖ ^ 2
        else 0 := by
      split_ifs with hn
      · have hpos : 0 ≤ (β n * κ₂ / 4) * ‖y n ω - yStar (x n ω)‖ ^ 2 := by
          have := (hβ_pos n).le; positivity
        linarith
      · have hle := (hK₀ n (Nat.not_lt.mp hn)).1
        nlinarith [sq_nonneg ‖y n ω - yStar (x n ω)‖]
    have h_rew :
        ((1 - κ₁ * α n / 2 + 2 * α n ^ 2 * L₁ ^ 2) * ‖x n ω - xStar‖ ^ 2 +
            (2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n * ‖y n ω - yStar (x n ω)‖ ^ 2 +
            α n ^ 2 * σ₁ ^ 2) +
          ((1 - β n * κ₂ / 2) * ‖y n ω - yStar (x n ω)‖ ^ 2 +
            (3 * L_y ^ 2 * α n ^ 2 / (β n * κ₂)) *
              (2 * L₁ ^ 2 * ‖x n ω - xStar‖ ^ 2 + 2 * L₁₂ ^ 2 * ‖y n ω - yStar (x n ω)‖ ^ 2 +
                σ₁ ^ 2) +
            2 * β n ^ 2 * σ₂ ^ 2) ≤
          (1 + a n ω) * V n ω + b n ω - c n ω := by
      let dx : ℝ := ‖x n ω - xStar‖ ^ 2
      let dy : ℝ := ‖y n ω - yStar (x n ω)‖ ^ 2
      have hdx_nn : 0 ≤ dx := sq_nonneg _
      have hdy_nn : 0 ≤ dy := sq_nonneg _
      have hV_eq : V n ω = dx + dy := rfl
      have hβ0 : 0 < β n := hβ_pos n
      have hc1 : 0 ≤ 6 * L_y ^ 2 * L₁₂ ^ 2 * α n ^ 2 / (β n * κ₂) * dx := by positivity
      have hc2 : 0 ≤ 6 * L_y ^ 2 * L₁ ^ 2 * α n ^ 2 / (β n * κ₂) * dy := by positivity
      have hc3 : 0 ≤ 2 * α n ^ 2 * L₁ ^ 2 * dy := by positivity
      have h1a' : (2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n * dy - (β n * κ₂ / 4) * dy ≤
          if n < K₀ then
            ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) * dy
          else 0 := h1a
      have hc4 : 0 ≤ 6 * L_y ^ 2 * L₁₂ ^ 2 * α n ^ 2 / (β n * κ₂) * dx +
          6 * L_y ^ 2 * L₁ ^ 2 * α n ^ 2 / (β n * κ₂) * dy +
          2 * α n ^ 2 * L₁ ^ 2 * dy := add_nonneg (add_nonneg hc1 hc2) hc3
      have ha_eq : (1 + a n ω) * V n ω + b n ω - c n ω =
          ((1 - κ₁ * α n / 2 + 2 * α n ^ 2 * L₁ ^ 2) * dx +
            (β n * κ₂ / 4) * dy + α n ^ 2 * σ₁ ^ 2) +
          ((1 - β n * κ₂ / 2) * dy +
            (3 * L_y ^ 2 * α n ^ 2 / (β n * κ₂)) * (2 * L₁ ^ 2 * dx + 2 * L₁₂ ^ 2 * dy + σ₁ ^ 2) +
            2 * β n ^ 2 * σ₂ ^ 2) +
          (if n < K₀ then
            ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) * dy
          else 0) +
          (6 * L_y ^ 2 * L₁₂ ^ 2 * α n ^ 2 / (β n * κ₂) * dx +
            6 * L_y ^ 2 * L₁ ^ 2 * α n ^ 2 / (β n * κ₂) * dy +
            2 * α n ^ 2 * L₁ ^ 2 * dy) := by
        dsimp [V, a, b, c, hV_eq]; ring
      change ((1 - κ₁ * α n / 2 + 2 * α n ^ 2 * L₁ ^ 2) * dx +
          (2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n * dy + α n ^ 2 * σ₁ ^ 2) +
        ((1 - β n * κ₂ / 2) * dy +
          (3 * L_y ^ 2 * α n ^ 2 / (β n * κ₂)) * (2 * L₁ ^ 2 * dx + 2 * L₁₂ ^ 2 * dy + σ₁ ^ 2) +
          2 * β n ^ 2 * σ₂ ^ 2) ≤ (1 + a n ω) * V n ω + b n ω - c n ω
      rw [ha_eq]
      have h_cpl' :
          ((1 - κ₁ * α n / 2 + 2 * α n ^ 2 * L₁ ^ 2) * dx +
              (2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n * dy + α n ^ 2 * σ₁ ^ 2) +
            ((1 - β n * κ₂ / 2) * dy +
              (3 * L_y ^ 2 * α n ^ 2 / (β n * κ₂)) *
                (2 * L₁ ^ 2 * dx + 2 * L₁₂ ^ 2 * dy + σ₁ ^ 2) +
              2 * β n ^ 2 * σ₂ ^ 2) ≤
          ((1 - κ₁ * α n / 2 + 2 * α n ^ 2 * L₁ ^ 2) * dx +
              (β n * κ₂ / 4) * dy + α n ^ 2 * σ₁ ^ 2) +
            ((1 - β n * κ₂ / 2) * dy +
              (3 * L_y ^ 2 * α n ^ 2 / (β n * κ₂)) *
                (2 * L₁ ^ 2 * dx + 2 * L₁₂ ^ 2 * dy + σ₁ ^ 2) +
              2 * β n ^ 2 * σ₂ ^ 2) +
            (if n < K₀ then
              ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) * dy
            else 0) := by
        have hstep1 : (2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n * dy ≤
            (β n * κ₂ / 4) * dy +
            (if n < K₀ then
              ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) * dy
            else 0) := sub_le_iff_le_add'.mp h1a'
        have hstep2 : (1 - κ₁ * α n / 2 + 2 * α n ^ 2 * L₁ ^ 2) * dx +
              (2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n * dy + α n ^ 2 * σ₁ ^ 2 ≤
            (1 - κ₁ * α n / 2 + 2 * α n ^ 2 * L₁ ^ 2) * dx +
              (β n * κ₂ / 4) * dy + α n ^ 2 * σ₁ ^ 2 +
              (if n < K₀ then
                ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) * dy
              else 0) := by
          linarith [hstep1]
        linarith [hstep2]
      exact h_cpl'.trans (le_add_of_nonneg_right hc4)
    exact hadd.trans h_rew
  have hsa : ∀ ω, Summable fun n ↦ a n ω := by
    intro ω
    have h1 : Summable fun n ↦ 2 * L₁ ^ 2 * α n ^ 2 := Summable.mul_left _ hα_sq
    have h2 : Summable fun n ↦ (6 * L_y ^ 2 * (L₁ ^ 2 + L₁₂ ^ 2) / κ₂) * (α n ^ 2 / β n) :=
      Summable.mul_left _ hα2_β
    simpa only [a, mul_assoc, div_eq_mul_inv, mul_inv] using
      (h1.add h2).congr fun n ↦ by ring
  have hsb : ∀ ω, Summable fun n ↦ b n ω := by
    intro ω
    have hfin : Summable fun n ↦
        if n < K₀ then
          ((2 * L₁₂ ^ 2 / κ₁ + 2 * α n * L₁₂ ^ 2) * α n + β n * κ₂ / 4) *
            ‖y n ω - yStar (x n ω)‖ ^ 2
        else 0 := by
      refine summable_of_ne_finset_zero (s := Finset.range K₀) fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hn
    have hn1 : Summable fun n ↦ α n ^ 2 * σ₁ ^ 2 := Summable.mul_right _ hα_sq
    have hn2 : Summable fun n ↦ (3 * L_y ^ 2 / κ₂ * σ₁ ^ 2) * (α n ^ 2 / β n) :=
      Summable.mul_left _ hα2_β
    have hn3 : Summable fun n ↦ (2 * σ₂ ^ 2) * β n ^ 2 := Summable.mul_left _ hβ_sq
    exact hfin.add (((hn1.add hn2).add hn3).congr fun n ↦ by ring)
  have hRS := MeasureTheory.robbinsSiegmund hVm ham hbm hcm hV_nn ha_nn hb_nn hc_nn hVi hstep
  filter_upwards [hRS] with ω hω
  obtain ⟨⟨l, hl⟩, hsc⟩ := hω (hsa ω) (hsb ω)
  obtain ⟨hx_sq_tend, hy_sq_tend⟩ := borkar_tendsto_zero_of_robbinsSiegmund hκ₁ hκ₂ hα_pos hβ_pos
    (fun _ ↦ sq_nonneg _) (fun _ ↦ sq_nonneg _) (fun k hk ↦ (hK₀ k hk).2) hα_div
    (fun _ ↦ le_rfl) hsc hl
  have hx_norm_tend : Tendsto (fun n ↦ ‖x n ω - xStar‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hx_sq_tend ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hx_sq_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hnd := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hnd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (x n ω - xStar)]
  have hy_diff_tend : Tendsto (fun n ↦ ‖y n ω - yStar (x n ω)‖) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop] at hy_sq_tend ⊢
    intro ε hε
    obtain ⟨M, hM⟩ := hy_sq_tend (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hnd := hM n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hnd
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)]
    nlinarith [norm_nonneg (y n ω - yStar (x n ω))]
  have hx_tend : Tendsto (fun n ↦ x n ω) atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hx_norm_tend
  have hy_tend : Tendsto (fun n ↦ y n ω) atTop (𝓝 (yStar xStar)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsum_tend : Tendsto (fun n ↦ ‖y n ω - yStar (x n ω)‖ + L_y * ‖x n ω - xStar‖)
        atTop (𝓝 0) := by
      simpa only [mul_zero, add_zero] using hy_diff_tend.add (hx_norm_tend.const_mul L_y)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_tend
      (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    calc ‖y n ω - yStar xStar‖
        = ‖(y n ω - yStar (x n ω)) + (yStar (x n ω) - yStar xStar)‖ := by abel_nf
      _ ≤ ‖y n ω - yStar (x n ω)‖ + ‖yStar (x n ω) - yStar xStar‖ := norm_add_le _ _
      _ ≤ ‖y n ω - yStar (x n ω)‖ + L_y * ‖x n ω - xStar‖ := add_le_add le_rfl (hyStar_lip _ _)
  exact ⟨hx_tend, hy_tend⟩

end OptimizationDynamics.StochasticOptimization
