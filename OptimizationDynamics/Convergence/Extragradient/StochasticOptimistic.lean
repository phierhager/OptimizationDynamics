/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Probability.MartingaleDifference
public import OptimizationDynamics.Dynamics.MirrorProx.Stochastic.Ergodic
public import OptimizationDynamics.Probability.OracleNoise
public import OptimizationDynamics.Prox.Euclidean
import OptimizationDynamics.Convergence.MirrorProx.Stochastic.Ergodic
import OptimizationDynamics.Dynamics.MirrorProx.Extragradient

/-!
# Stochastic optimistic gradient (Popov) and extragradient rates in Hilbert spaces

This module proves finite-time `O(1/√T)` expected convergence rates in arbitrary complete real
Hilbert spaces `H` for:

* **Single-call projected stochastic Popov / optimistic gradient (`IsProjectedStochasticPopov`):**
  `x̄_t = Π_K (x_t - η g_t)`, `g_{t+1} = T x̄_t + ξ_t`, `x_{t+1} = Π_K (x_t - η g_{t+1})`,
  initialized with `g_0 = T x_0` on any nonempty closed convex set `K ⊆ H`:
  - `stochastic_popov_expected_minty_dissipation_rate`: explicit `O(L R² / T + R σ / √T)`
    expected Minty dissipation bound with step size `η = min (1 / (4 L)) (R / (σ √T))`.
  - `stochastic_popov_expected_ergodic_gap_rate`: explicit `O(L R² / T + R σ / √T)` expected
    *uniform* `MintyGapLE` bound for monotone `L`-Lipschitz `T` via an adapted ghost iterate.
  - `stochastic_popov_expected_residual_rate`: unconstrained `O(1 / (η² T) + σ²)` average squared
    operator residual bound for Minty operators (giving `O(1/√T)` under `B = ⌈√T⌉` batching).
* **Two-call projected stochastic extragradient**
  (`stochastic_extragradient_expected_minty_gap_rate`):
  explicit Euclidean specialization of `IsStochasticMirrorProxOn.expected_ergodic_gap_le` yielding
  the finite-time `O(L R² / T + R σ / √T)` expected uniform Minty gap rate.

## References

* [popov1980] and [hsieh2019] for single-call stochastic extragradient / Popov.
* [juditsky2011] for the ghost-iterate uniform ergodic Minty gap argument and stochastic
  mirror-prox.
* [mertikopoulos2019] for stochastic optimistic gradient methods.
-/

@[expose] public section

open Finset MeasureTheory
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

/-! ### Helper lemmas for Hilbert-space martingale noise -/

section NoiseHelpers

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {m mΩ : MeasurableSpace Ω} {μ : Measure Ω}

private theorem integral_inner_eq_zero_of_condExp_zero [CompleteSpace H] [IsFiniteMeasure μ]
    (hm : m ≤ mΩ) {d ξ : Ω → H} (hd : StronglyMeasurable[m] d)
    (hpair : Integrable (fun ω ↦ ⟪ξ ω, d ω⟫_ℝ) μ) (hξ : Integrable ξ μ)
    (hzero : μ[ξ | m] =ᵐ[μ] 0) : ∫ ω, ⟪ξ ω, d ω⟫_ℝ ∂μ = 0 := by
  have hξ_dual : Integrable (fun ω ↦ innerSL ℝ (ξ ω)) μ :=
    (innerSL ℝ : H →L[ℝ] StrongDual ℝ H).integrable_comp hξ
  have hzero_dual : μ[fun ω ↦ innerSL ℝ (ξ ω) | m] =ᵐ[μ] 0 := by
    have hcomm := (innerSL ℝ : H →L[ℝ] StrongDual ℝ H).comp_condExp_comm (m := m) hξ
    filter_upwards [hcomm, hzero] with ω h1 h2
    simp only [Function.comp_apply, Pi.zero_apply] at h1 h2 ⊢
    change μ[⇑(innerSL ℝ) ∘ ξ | m] ω = 0
    rw [← h1, h2, map_zero]
  simpa only [innerSL_apply_apply] using
    integral_apply_eq_zero hm hd (by simpa only [innerSL_apply_apply] using hpair)
      hξ_dual hzero_dual

private theorem integrable_inner_of_sq {a b : Ω → H}
    (ha_m : AEStronglyMeasurable a μ) (hb_m : AEStronglyMeasurable b μ)
    (ha : Integrable (fun ω ↦ ‖a ω‖ ^ 2) μ) (hb : Integrable (fun ω ↦ ‖b ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪a ω, b ω⟫_ℝ) μ := by
  have hdom : Integrable (fun ω ↦ (‖a ω‖ ^ 2 + ‖b ω‖ ^ 2) / 2) μ := (ha.add hb).div_const 2
  refine hdom.mono' (ha_m.inner hb_m) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs := abs_real_inner_le_norm (a ω) (b ω)
  nlinarith [sq_nonneg (‖a ω‖ - ‖b ω‖)]

private theorem min_step_rate_bound {L R σ : ℝ} (hL : 0 < L) (hR : 0 < R) (hσ : 0 < σ)
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) {T : ℕ} (hT : 0 < T) :
    let η := min (1 / (c₁ * L)) (R / (σ * Real.sqrt T))
    R ^ 2 / (η * T) + c₂ * η * σ ^ 2 ≤
      c₁ * L * R ^ 2 / T + (1 + c₂) * R * σ / Real.sqrt T := by
  intro η
  have hNR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hNR
  have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
  have hη_le : η ≤ R / (σ * Real.sqrt T) := min_le_right _ _
  have hinv : 1 / η ≤ c₁ * L + σ * Real.sqrt T / R := by
    rcases min_cases (1 / (c₁ * L)) (R / (σ * Real.sqrt T)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
    · rw [show η = 1 / (c₁ * L) from hmin]
      have : 1 / (1 / (c₁ * L)) = c₁ * L := by field_simp [(mul_pos hc₁ hL).ne']
      rw [this]
      linarith [show 0 ≤ σ * Real.sqrt T / R by positivity]
    · rw [show η = R / (σ * Real.sqrt T) from hmin]
      have : 1 / (R / (σ * Real.sqrt T)) = σ * Real.sqrt T / R := by
        field_simp [hR.ne', (mul_pos hσ hsqT).ne']
      rw [this]
      linarith [mul_nonneg hc₁.le hL.le]
  have hterm1 : R ^ 2 / (η * T) ≤ c₁ * L * R ^ 2 / T + R * σ / Real.sqrt T := by
    have hmul : (R ^ 2 / T) * (1 / η) ≤ (R ^ 2 / T) * (c₁ * L + σ * Real.sqrt T / R) :=
      mul_le_mul_of_nonneg_left hinv (by positivity)
    have hlhs : (R ^ 2 / T) * (1 / η) = R ^ 2 / (η * T) := by ring
    have hrhs : (R ^ 2 / T) * (c₁ * L + σ * Real.sqrt T / R) =
        c₁ * L * R ^ 2 / T + R * σ / Real.sqrt T := by
      have hsq : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hNR.le
      field_simp [hNR.ne', hR.ne', hsqT.ne']
      nlinarith [hsq]
    linarith
  have hterm2 : c₂ * η * σ ^ 2 ≤ c₂ * R * σ / Real.sqrt T := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hη_le (sq_nonneg σ)) hc₂.le
    have hrhs : c₂ * (R / (σ * Real.sqrt T) * σ ^ 2) = c₂ * R * σ / Real.sqrt T := by
      field_simp [hσ.ne', hsqT.ne']
    linarith
  have hcomb : c₁ * L * R ^ 2 / T + R * σ / Real.sqrt T + c₂ * R * σ / Real.sqrt T =
      c₁ * L * R ^ 2 / T + (1 + c₂) * R * σ / Real.sqrt T := by ring
  linarith

private theorem isMetricProjection_sub_sq_le [CompleteSpace H] {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {x g u : H} (hu : u ∈ K) :
    ‖metricProjection K (x - g) - u‖ ^ 2 ≤
      ‖x - u‖ ^ 2 - ‖metricProjection K (x - g) - x‖ ^ 2 -
        2 * ⟪g, metricProjection K (x - g) - u⟫_ℝ := by
  set p := metricProjection K (x - g)
  have hvi := (isMetricProjection_metricProjection hne hclosed.isComplete hconv)
    |>.inner_sub_apply_le_zero (x - g) hu
  have hexp : ‖x - u‖ ^ 2 = ‖x - p‖ ^ 2 + ‖p - u‖ ^ 2 + 2 * ⟪x - p, p - u⟫_ℝ := by
    have : x - u = (x - p) + (p - u) := by abel
    rw [this, norm_add_sq_real]
    ring
  have hrew : ⟪x - g - p, u - p⟫_ℝ = -⟪x - p, p - u⟫_ℝ + ⟪g, p - u⟫_ℝ := by
    rw [show x - g - p = (x - p) - g by abel, show u - p = -(p - u) by abel,
      inner_neg_right, inner_sub_left]
    ring
  rw [norm_sub_rev x p] at hexp
  linarith

end NoiseHelpers

/-! ### Projected stochastic Popov / optimistic gradient -/

section StochasticPopov

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The processes `(x, x̄, g)` follow *projected stochastic Popov / optimistic gradient* on `K`
for operator `T`, constant step size `η`, and additive noise `ξ`, initialized with `g_0 = T x_0`:
* `x̄_t = Π_K (x_t - η • g_t)`
* `g_{t+1} = T x̄_t + ξ_t`
* `x_{t+1} = Π_K (x_t - η • g_{t+1})`. -/
structure IsProjectedStochasticPopov (K : Set H) (T : H → H) (η : ℝ)
    (ξ : ℕ → Ω → H) (x xbar g : ℕ → Ω → H) : Prop where
  /-- The initial iterate lies in `K`. -/
  mem_zero : ∀ ω, x 0 ω ∈ K
  /-- Standard single-call initialization `g_0 = T x_0`. -/
  init_grad : ∀ ω, g 0 ω = T (x 0 ω)
  /-- Extrapolation step using the previous noisy operator evaluation `g_t`. -/
  predictor_eq : ∀ t ω, xbar t ω = metricProjection K (x t ω - η • g t ω)
  /-- Single noisy oracle evaluation at the extrapolated point `x̄_t`. -/
  grad_succ : ∀ t ω, g (t + 1) ω = T (xbar t ω) + ξ t ω
  /-- Update step anchored at `x_t` using the new evaluation `g_{t+1}`. -/
  succ_eq : ∀ t ω, x (t + 1) ω = metricProjection K (x t ω - η • g (t + 1) ω)

attribute [nolint provenance taxonomy]
  IsProjectedStochasticPopov.mem_zero
  IsProjectedStochasticPopov.init_grad
  IsProjectedStochasticPopov.predictor_eq
  IsProjectedStochasticPopov.grad_succ
  IsProjectedStochasticPopov.succ_eq

/-- Auxiliary ghost iterate `y_{t+1} = Π_K (y_t - η • ξ_t)` for projected stochastic Popov. -/
noncomputable def projectedGhostIterate (K : Set H) (η : ℝ) (ξ : ℕ → Ω → H) (y₀ : Ω → H) :
    ℕ → Ω → H
  | 0 => y₀
  | t + 1 => fun ω ↦ metricProjection K (projectedGhostIterate K η ξ y₀ t ω - η • ξ t ω)

private theorem projectedGhostIterate_mem {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {η : ℝ} {ξ : ℕ → Ω → H} {y₀ : Ω → H} (hy₀ : ∀ ω, y₀ ω ∈ K)
    (t : ℕ) (ω : Ω) : projectedGhostIterate K η ξ y₀ t ω ∈ K := by
  induction t with
  | zero => exact hy₀ ω
  | succ t _ =>
    exact (isMetricProjection_metricProjection hne hclosed.isComplete hconv).mem _

private theorem stronglyAdapted_projectedGhostIterate {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {η : ℝ} {ξ : ℕ → Ω → H} {y₀ : Ω → H}
    (hy₀ : StronglyMeasurable[ℱ 0] y₀) (hξ : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) :
    StronglyAdapted ℱ (projectedGhostIterate K η ξ y₀) := by
  have hcont : Continuous (metricProjection K) :=
    (isMetricProjection_metricProjection hne hclosed.isComplete hconv).continuous
  intro t
  induction t with
  | zero => exact hy₀
  | succ t ih =>
    have harg : StronglyMeasurable[ℱ (t + 1)]
        fun ω ↦ projectedGhostIterate K η ξ y₀ t ω - η • ξ t ω :=
      (ih.mono (ℱ.mono t.le_succ)).sub ((hξ t).const_smul η)
    exact hcont.comp_stronglyMeasurable harg

private theorem projectedGhostIterate_step_le {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K)
    (hconv : Convex ℝ K) {η : ℝ} {ξ : ℕ → Ω → H} {y₀ : Ω → H} {u : H} (hu : u ∈ K)
    (t : ℕ) (ω : Ω) :
    2 * η * ⟪ξ t ω, projectedGhostIterate K η ξ y₀ t ω - u⟫_ℝ ≤
      ‖projectedGhostIterate K η ξ y₀ t ω - u‖ ^ 2 -
        ‖projectedGhostIterate K η ξ y₀ (t + 1) ω - u‖ ^ 2 +
        η ^ 2 * ‖ξ t ω‖ ^ 2 := by
  set y := projectedGhostIterate K η ξ y₀ t ω
  set y' := projectedGhostIterate K η ξ y₀ (t + 1) ω
  have hproj : ‖y' - u‖ ^ 2 ≤ ‖y - u‖ ^ 2 - ‖y' - y‖ ^ 2 - 2 * ⟪η • ξ t ω, y' - u⟫_ℝ :=
    isMetricProjection_sub_sq_le hne hclosed hconv hu
  rw [real_inner_smul_left] at hproj
  have hsplit : ⟪ξ t ω, y' - u⟫_ℝ = ⟪ξ t ω, y - u⟫_ℝ + ⟪ξ t ω, y' - y⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hyoung : -2 * η * ⟪ξ t ω, y' - y⟫_ℝ ≤ ‖y' - y‖ ^ 2 + η ^ 2 * ‖ξ t ω‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (ξ t ω) (y' - y)
    have h1 : η * (-⟪ξ t ω, y' - y⟫_ℝ) ≤ |η| * (‖ξ t ω‖ * ‖y' - y‖) := by
      calc η * (-⟪ξ t ω, y' - y⟫_ℝ)
          ≤ |η * (-⟪ξ t ω, y' - y⟫_ℝ)| := le_abs_self _
        _ = |η| * |⟪ξ t ω, y' - y⟫_ℝ| := by rw [abs_mul, abs_neg]
        _ ≤ |η| * (‖ξ t ω‖ * ‖y' - y‖) := mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
    have h2 : 2 * |η| * (‖ξ t ω‖ * ‖y' - y‖) ≤ ‖y' - y‖ ^ 2 + |η| ^ 2 * ‖ξ t ω‖ ^ 2 := by
      nlinarith [sq_nonneg (|η| * ‖ξ t ω‖ - ‖y' - y‖)]
    have hsq : |η| ^ 2 = η ^ 2 := sq_abs η
    have hmul : -2 * η * ⟪ξ t ω, y' - y⟫_ℝ = 2 * (η * (-⟪ξ t ω, y' - y⟫_ℝ)) := by ring
    nlinarith [h1, h2, hsq, hmul]
  linear_combination hproj - 2 * η * hsplit + hyoung

/-- **One-step pathwise estimate for projected stochastic Popov.** For any `u ∈ K` and sample `ω`,
`‖x_{t+1} - u‖² + (1/2) ‖x_{t+1} - x̄_t‖² ≤ ‖x_t - u‖² - ‖x̄_t - x_t‖² - 2 η ⟪T x̄_t, x̄_t - u⟫
  + 2 η ⟪ξ_t, u - x̄_t⟫ + 2 η² ‖T x̄_t - g_t‖² + 4 η² ⟪T x̄_t - g_t, ξ_t⟫ + 2 η² ‖ξ_t‖²`. -/
private theorem IsProjectedStochasticPopov.one_step_pathwise {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {T : H → H} {η : ℝ} {ξ : ℕ → Ω → H} {x xbar g : ℕ → Ω → H}
    (h : IsProjectedStochasticPopov K T η ξ x xbar g) {u : H} (hu : u ∈ K) (t : ℕ) (ω : Ω) :
    ‖x (t + 1) ω - u‖ ^ 2 + (1 / 2 : ℝ) * ‖x (t + 1) ω - xbar t ω‖ ^ 2 ≤
      ‖x t ω - u‖ ^ 2 - ‖xbar t ω - x t ω‖ ^ 2 -
        2 * η * ⟪T (xbar t ω), xbar t ω - u⟫_ℝ +
        2 * η * ⟪ξ t ω, u - xbar t ω⟫_ℝ +
        2 * η ^ 2 * ‖T (xbar t ω) - g t ω‖ ^ 2 +
        4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
        2 * η ^ 2 * ‖ξ t ω‖ ^ 2 := by
  have hx1_mem : x (t + 1) ω ∈ K := by
    rw [h.succ_eq]
    exact (isMetricProjection_metricProjection hne hclosed.isComplete hconv).mem _
  have hp1 : ‖x (t + 1) ω - u‖ ^ 2 ≤
      ‖x t ω - u‖ ^ 2 - ‖x (t + 1) ω - x t ω‖ ^ 2 -
        2 * η * ⟪g (t + 1) ω, x (t + 1) ω - u⟫_ℝ := by
    have h0 := isMetricProjection_sub_sq_le hne hclosed hconv (x := x t ω)
      (g := η • g (t + 1) ω) hu
    rw [← h.succ_eq, real_inner_smul_left] at h0
    linarith
  have hvi : ⟪x t ω - η • g t ω - xbar t ω, x (t + 1) ω - xbar t ω⟫_ℝ ≤ 0 := by
    have h0 := (isMetricProjection_metricProjection hne hclosed.isComplete hconv)
      |>.inner_sub_apply_le_zero (x t ω - η • g t ω) hx1_mem
    rwa [← h.predictor_eq] at h0
  have hsplit_norm : ‖x (t + 1) ω - x t ω‖ ^ 2 =
      ‖x (t + 1) ω - xbar t ω‖ ^ 2 + ‖xbar t ω - x t ω‖ ^ 2 +
        2 * ⟪xbar t ω - x t ω, x (t + 1) ω - xbar t ω⟫_ℝ := by
    have : x (t + 1) ω - x t ω = (x (t + 1) ω - xbar t ω) + (xbar t ω - x t ω) := by abel
    rw [this, norm_add_sq_real, real_inner_comm (x (t + 1) ω - xbar t ω)]
    ring
  have hvi' : -2 * ⟪xbar t ω - x t ω, x (t + 1) ω - xbar t ω⟫_ℝ ≤
      2 * η * ⟪g t ω, x (t + 1) ω - xbar t ω⟫_ℝ := by
    have : ⟪x t ω - η • g t ω - xbar t ω, x (t + 1) ω - xbar t ω⟫_ℝ =
        -⟪xbar t ω - x t ω, x (t + 1) ω - xbar t ω⟫_ℝ -
          η * ⟪g t ω, x (t + 1) ω - xbar t ω⟫_ℝ := by
      rw [show x t ω - η • g t ω - xbar t ω = -(xbar t ω - x t ω) - η • g t ω by abel,
        inner_sub_left, inner_neg_left, real_inner_smul_left]
    linarith
  have hsplit_in : ⟪g (t + 1) ω, x (t + 1) ω - u⟫_ℝ =
      ⟪g (t + 1) ω, xbar t ω - u⟫_ℝ + ⟪g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ := by
    rw [← inner_add_right]; congr 1; abel
  have hbase : ‖x (t + 1) ω - u‖ ^ 2 ≤
      ‖x t ω - u‖ ^ 2 - ‖x (t + 1) ω - xbar t ω‖ ^ 2 - ‖xbar t ω - x t ω‖ ^ 2 -
        2 * η * ⟪g (t + 1) ω, xbar t ω - u⟫_ℝ +
        2 * η * ⟪g t ω - g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ := by
    have hsub : ⟪g t ω - g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ =
        ⟪g t ω, x (t + 1) ω - xbar t ω⟫_ℝ - ⟪g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ :=
      inner_sub_left _ _ _
    linear_combination hp1 - hsplit_norm + hvi' - 2 * η * hsplit_in - 2 * η * hsub
  have hyoung : 2 * η * ⟪g t ω - g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ ≤
      (1 / 2 : ℝ) * ‖x (t + 1) ω - xbar t ω‖ ^ 2 + 2 * η ^ 2 * ‖g (t + 1) ω - g t ω‖ ^ 2 := by
    have hcs := abs_real_inner_le_norm (g t ω - g (t + 1) ω) (x (t + 1) ω - xbar t ω)
    have hrev : ‖g t ω - g (t + 1) ω‖ = ‖g (t + 1) ω - g t ω‖ := norm_sub_rev _ _
    have h1 : η * ⟪g t ω - g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ ≤
        |η| * (‖g (t + 1) ω - g t ω‖ * ‖x (t + 1) ω - xbar t ω‖) := by
      calc η * ⟪g t ω - g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ
          ≤ |η * ⟪g t ω - g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ| := le_abs_self _
        _ = |η| * |⟪g t ω - g (t + 1) ω, x (t + 1) ω - xbar t ω⟫_ℝ| := abs_mul _ _
        _ ≤ |η| * (‖g t ω - g (t + 1) ω‖ * ‖x (t + 1) ω - xbar t ω‖) :=
            mul_le_mul_of_nonneg_left hcs (abs_nonneg _)
        _ = |η| * (‖g (t + 1) ω - g t ω‖ * ‖x (t + 1) ω - xbar t ω‖) := by rw [hrev]
    nlinarith [sq_nonneg (2 * |η| * ‖g (t + 1) ω - g t ω‖ - ‖x (t + 1) ω - xbar t ω‖),
      sq_abs η]
  have hgn : -⟪g (t + 1) ω, xbar t ω - u⟫_ℝ =
      -⟪T (xbar t ω), xbar t ω - u⟫_ℝ + ⟪ξ t ω, u - xbar t ω⟫_ℝ := by
    rw [h.grad_succ, inner_add_left, show u - xbar t ω = -(xbar t ω - u) by abel,
      inner_neg_right]
    ring
  have hgsq : ‖g (t + 1) ω - g t ω‖ ^ 2 =
      ‖T (xbar t ω) - g t ω‖ ^ 2 + 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ + ‖ξ t ω‖ ^ 2 := by
    rw [h.grad_succ, show T (xbar t ω) + ξ t ω - g t ω = (T (xbar t ω) - g t ω) + ξ t ω by abel,
      norm_add_sq_real]
  have hgn' := congrArg (fun r ↦ 2 * η * r) hgn
  have hgsq' := congrArg (fun r ↦ 2 * η ^ 2 * r) hgsq
  linarith

/-- **Telescoped pathwise estimate for projected stochastic Popov.** For `L`-Lipschitz `T`,
`0 < η ≤ 1 / (4 L)`, any `u ∈ K`, any `ω`, and any `T_len : ℕ`,
`2 η ∑_{t < T_len} ⟪T x̄_t, x̄_t - u⟫ + (1 / 2) ∑_{t < T_len} ‖x̄_t - x_t‖²
  ≤ ‖x_0 - u‖² + ∑_{t < T_len} (2 η ⟪ξ_t, u - x̄_t⟫ + 4 η² ⟪T x̄_t - g_t, ξ_t⟫)
    + 6 η² ∑_{t < T_len} ‖ξ_t‖²`. -/
private theorem IsProjectedStochasticPopov.sum_pathwise_le {K : Set H}
    (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {T : H → H} {L : ℝ≥0} {η : ℝ} {ξ : ℕ → Ω → H} {x xbar g : ℕ → Ω → H}
    (h : IsProjectedStochasticPopov K T η ξ x xbar g)
    (hT : LipschitzWith L T) (hη : 0 < η) (hηL : 4 * (L : ℝ) * η ≤ 1)
    {u : H} (hu : u ∈ K) (ω : Ω) (N : ℕ) :
    2 * η * ∑ t ∈ range N, ⟪T (xbar t ω), xbar t ω - u⟫_ℝ +
        (1 / 2 : ℝ) * ∑ t ∈ range N, ‖xbar t ω - x t ω‖ ^ 2 ≤
      ‖x 0 ω - u‖ ^ 2 +
        ∑ t ∈ range N, 2 * η * ⟪ξ t ω, u - xbar t ω⟫_ℝ +
        ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
        6 * η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2 := by
  have h16 : 16 * (L : ℝ) ^ 2 * η ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg L.coe_nonneg hη.le]
  have hdiff0 : 2 * η ^ 2 * ‖T (xbar 0 ω) - g 0 ω‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖xbar 0 ω - x 0 ω‖ ^ 2 := by
    rw [h.init_grad]
    have hlip : ‖T (xbar 0 ω) - T (x 0 ω)‖ ≤ L * ‖xbar 0 ω - x 0 ω‖ :=
      hT.norm_sub_le _ _
    have hsq : ‖T (xbar 0 ω) - T (x 0 ω)‖ ^ 2 ≤ (L : ℝ) ^ 2 * ‖xbar 0 ω - x 0 ω‖ ^ 2 := by
      calc ‖T (xbar 0 ω) - T (x 0 ω)‖ ^ 2
          ≤ (L * ‖xbar 0 ω - x 0 ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        _ = (L : ℝ) ^ 2 * ‖xbar 0 ω - x 0 ω‖ ^ 2 := by ring
    nlinarith [sq_nonneg ‖xbar 0 ω - x 0 ω‖]
  have hdiff_succ : ∀ k, 2 * η ^ 2 * ‖T (xbar (k + 1) ω) - g (k + 1) ω‖ ^ 2 ≤
      (1 / 2 : ℝ) * ‖xbar (k + 1) ω - x (k + 1) ω‖ ^ 2 +
        (1 / 2 : ℝ) * ‖x (k + 1) ω - xbar k ω‖ ^ 2 +
        4 * η ^ 2 * ‖ξ k ω‖ ^ 2 := fun k ↦ by
    rw [h.grad_succ]
    have htri1 : ‖T (xbar (k + 1) ω) - (T (xbar k ω) + ξ k ω)‖ ≤
        ‖T (xbar (k + 1) ω) - T (xbar k ω)‖ + ‖ξ k ω‖ := by
      calc ‖T (xbar (k + 1) ω) - (T (xbar k ω) + ξ k ω)‖
          = ‖(T (xbar (k + 1) ω) - T (xbar k ω)) - ξ k ω‖ := by abel_nf
        _ ≤ ‖T (xbar (k + 1) ω) - T (xbar k ω)‖ + ‖ξ k ω‖ := norm_sub_le _ _
    have hsq1 : ‖T (xbar (k + 1) ω) - (T (xbar k ω) + ξ k ω)‖ ^ 2 ≤
        2 * ‖T (xbar (k + 1) ω) - T (xbar k ω)‖ ^ 2 + 2 * ‖ξ k ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖T (xbar (k + 1) ω) - T (xbar k ω)‖ - ‖ξ k ω‖),
        norm_nonneg (T (xbar (k + 1) ω) - (T (xbar k ω) + ξ k ω)),
        norm_nonneg (T (xbar (k + 1) ω) - T (xbar k ω)), norm_nonneg (ξ k ω)]
    have hlip : ‖T (xbar (k + 1) ω) - T (xbar k ω)‖ ≤ L * ‖xbar (k + 1) ω - xbar k ω‖ :=
      hT.norm_sub_le _ _
    have htri2 : ‖xbar (k + 1) ω - xbar k ω‖ ≤
        ‖xbar (k + 1) ω - x (k + 1) ω‖ + ‖x (k + 1) ω - xbar k ω‖ := by
      calc ‖xbar (k + 1) ω - xbar k ω‖
          = ‖(xbar (k + 1) ω - x (k + 1) ω) + (x (k + 1) ω - xbar k ω)‖ := by abel_nf
        _ ≤ ‖xbar (k + 1) ω - x (k + 1) ω‖ + ‖x (k + 1) ω - xbar k ω‖ := norm_add_le _ _
    have hsq2 : ‖T (xbar (k + 1) ω) - T (xbar k ω)‖ ^ 2 ≤
        2 * (L : ℝ) ^ 2 * (‖xbar (k + 1) ω - x (k + 1) ω‖ ^ 2 + ‖x (k + 1) ω - xbar k ω‖ ^ 2) := by
      have h1 : ‖T (xbar (k + 1) ω) - T (xbar k ω)‖ ^ 2 ≤
          (L : ℝ) ^ 2 * ‖xbar (k + 1) ω - xbar k ω‖ ^ 2 := by
        calc ‖T (xbar (k + 1) ω) - T (xbar k ω)‖ ^ 2
            ≤ (L * ‖xbar (k + 1) ω - xbar k ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
          _ = (L : ℝ) ^ 2 * ‖xbar (k + 1) ω - xbar k ω‖ ^ 2 := by ring
      have h2 : ‖xbar (k + 1) ω - xbar k ω‖ ^ 2 ≤
          2 * (‖xbar (k + 1) ω - x (k + 1) ω‖ ^ 2 + ‖x (k + 1) ω - xbar k ω‖ ^ 2) := by
        nlinarith [sq_nonneg (‖xbar (k + 1) ω - x (k + 1) ω‖ - ‖x (k + 1) ω - xbar k ω‖),
          norm_nonneg (xbar (k + 1) ω - xbar k ω),
          norm_nonneg (xbar (k + 1) ω - x (k + 1) ω), norm_nonneg (x (k + 1) ω - xbar k ω)]
      nlinarith [sq_nonneg (L : ℝ)]
    nlinarith [sq_nonneg ‖xbar (k + 1) ω - x (k + 1) ω‖, sq_nonneg ‖x (k + 1) ω - xbar k ω‖]
  -- Stronger inductive invariant with the boundary terms `+ ‖x N - u‖² + (1/2) ‖x N - x̄ (N-1)‖²`
  have hstrong : ∀ N : ℕ, 0 < N →
      ‖x N ω - u‖ ^ 2 + (1 / 2 : ℝ) * ‖x N ω - xbar (N - 1) ω‖ ^ 2 +
        2 * η * ∑ t ∈ range N, ⟪T (xbar t ω), xbar t ω - u⟫_ℝ +
        (1 / 2 : ℝ) * ∑ t ∈ range N, ‖xbar t ω - x t ω‖ ^ 2 ≤
      ‖x 0 ω - u‖ ^ 2 +
        ∑ t ∈ range N, 2 * η * ⟪ξ t ω, u - xbar t ω⟫_ℝ +
        ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
        2 * η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2 +
        4 * η ^ 2 * ∑ t ∈ range (N - 1), ‖ξ t ω‖ ^ 2 := by
    intro N hN
    induction N with
    | zero => omega
    | succ N ih =>
      cases N with
      | zero =>
        simp only [Nat.zero_add, Nat.sub_self, sum_range_one, sum_range_zero, mul_zero, add_zero]
        have hs := h.one_step_pathwise hne hclosed hconv hu 0 ω
        linarith [hs, hdiff0]
      | succ k =>
        have hih := ih (Nat.succ_pos k)
        change ‖x (k + 1) ω - u‖ ^ 2 + (1 / 2 : ℝ) * ‖x (k + 1) ω - xbar k ω‖ ^ 2 +
            2 * η * ∑ t ∈ range (k + 1), ⟪T (xbar t ω), xbar t ω - u⟫_ℝ +
            (1 / 2 : ℝ) * ∑ t ∈ range (k + 1), ‖xbar t ω - x t ω‖ ^ 2 ≤
          ‖x 0 ω - u‖ ^ 2 +
            ∑ t ∈ range (k + 1), 2 * η * ⟪ξ t ω, u - xbar t ω⟫_ℝ +
            ∑ t ∈ range (k + 1), 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
            2 * η ^ 2 * ∑ t ∈ range (k + 1), ‖ξ t ω‖ ^ 2 +
            4 * η ^ 2 * ∑ t ∈ range k, ‖ξ t ω‖ ^ 2 at hih
        have hs := h.one_step_pathwise hne hclosed hconv hu (k + 1) ω
        have hd := hdiff_succ k
        rw [show k + 1 + 1 - 1 = k + 1 by omega]
        rw [sum_range_succ (fun t ↦ ⟪T (xbar t ω), xbar t ω - u⟫_ℝ) (k + 1),
          sum_range_succ (fun t ↦ ‖xbar t ω - x t ω‖ ^ 2) (k + 1),
          sum_range_succ (fun t ↦ 2 * η * ⟪ξ t ω, u - xbar t ω⟫_ℝ) (k + 1),
          sum_range_succ (fun t ↦ 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) (k + 1),
          sum_range_succ (fun t ↦ ‖ξ t ω‖ ^ 2) (k + 1),
          sum_range_succ (fun t ↦ ‖ξ t ω‖ ^ 2) k]
        rw [sum_range_succ (fun t ↦ ‖ξ t ω‖ ^ 2) k] at hih
        linarith [hih, hs, hd]
  cases N with
  | zero => simp
  | succ k =>
    have hs := hstrong (k + 1) (Nat.succ_pos k)
    simp only [Nat.add_sub_cancel] at hs
    have htail : ∑ t ∈ range k, ‖ξ t ω‖ ^ 2 ≤ ∑ t ∈ range (k + 1), ‖ξ t ω‖ ^ 2 := by
      rw [sum_range_succ]; linarith [sq_nonneg ‖ξ k ω‖]
    nlinarith [sq_nonneg ‖x (k + 1) ω - u‖, sq_nonneg ‖x (k + 1) ω - xbar k ω‖, sq_nonneg η]

/-- **Expected `O(1/√T)` Minty dissipation rate for projected stochastic Popov.** On any nonempty
closed convex set `K ⊆ H` in a complete real Hilbert space `H`, let `T` be `L`-Lipschitz with a
Minty solution `z ∈ K`, let `ξ_t` be `ℱ (t + 1)`-measurable, conditionally centered given `ℱ t`
with `E[‖ξ_t‖²] ≤ σ²`, and let `x̄_t, g_t` be `ℱ t`-measurable. For `L, R, σ > 0`,
`E[‖x₀ - z‖²] ≤ R²`, `T_len > 0`, and `η = min (1 / (4 L)) (R / (σ √T_len))`:
`T_len⁻¹ * ∑_{t < T_len} E[⟪T x̄_t, x̄_t - z⟫] ≤ 4 L R² / T_len + 4 R σ / √T_len`.

Adapted from [hsieh2019] and [mertikopoulos2019]: differs from the sources by giving an explicit
constant-step `O(L R² / T + R σ / √T)` non-asymptotic bound on arbitrary nonempty closed convex
sets in any complete real Hilbert space. -/
@[main_result, cite hsieh2019 "Single-call stochastic extragradient" (relation := adapted),
  convergence (problem := minty) (algorithm := optimisticGradient) (mode := inExpectation)
    (rate := "O(L R² / T + R σ / √T)")]
theorem stochastic_popov_expected_minty_dissipation_rate {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {T : H → H} {L : ℝ≥0} (hT : LipschitzWith L T) (hL : 0 < (L : ℝ))
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    {ξ x xbar g : ℕ → Ω → H}
    (h : IsProjectedStochasticPopov K T (min (1 / (4 * (L : ℝ))) (R / (σ * Real.sqrt N)))
      ξ x xbar g)
    {z : H} (hz : IsMintySolution (fun y ↦ innerSL ℝ (T y)) K z)
    (hxbar_m : StronglyAdapted ℱ xbar) (hg_m : StronglyAdapted ℱ g)
    (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_int : ∀ t, Integrable (ξ t) μ)
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (hξ_sq : ∀ t, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ)
    (hσ_bd : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hx0_sq : Integrable (fun ω ↦ ‖x 0 ω - z‖ ^ 2) μ)
    (hR_bd : ∫ ω, ‖x 0 ω - z‖ ^ 2 ∂μ ≤ R ^ 2)
    (hxbar_sq : ∀ t, Integrable (fun ω ↦ ‖xbar t ω - z‖ ^ 2) μ)
    (hg_sq : ∀ t, Integrable (fun ω ↦ ‖T (xbar t ω) - g t ω‖ ^ 2) μ)
    (hdiss_int : ∀ t, Integrable (fun ω ↦ ⟪T (xbar t ω), xbar t ω - z⟫_ℝ) μ) :
    (N : ℝ)⁻¹ * ∑ t ∈ range N, ∫ ω, ⟪T (xbar t ω), xbar t ω - z⟫_ℝ ∂μ ≤
      2 * (L : ℝ) * R ^ 2 / N + 7 * R * σ / (2 * Real.sqrt N) := by
  set η := min (1 / (4 * (L : ℝ))) (R / (σ * Real.sqrt N))
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηL : 4 * (L : ℝ) * η ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 / (4 * (L : ℝ))) (R / (σ * Real.sqrt N)))
      (show 0 ≤ 4 * (L : ℝ) by positivity)
    field_simp [hL.ne'] at this
    linarith
  have hpair1_int : ∀ t, Integrable (fun ω ↦ ⟪ξ t ω, z - xbar t ω⟫_ℝ) μ := fun t ↦
    integrable_inner_of_sq ((hξ_m t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      ((stronglyMeasurable_const.sub (hxbar_m t)).mono (ℱ.le t)).aestronglyMeasurable
      (hξ_sq t) (by simpa only [norm_sub_rev] using hxbar_sq t)
  have hpair2_int : ∀ t, Integrable (fun ω ↦ ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ) μ := fun t ↦
    integrable_inner_of_sq ((hξ_m t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (((hT.continuous.comp_stronglyMeasurable (hxbar_m t)).sub (hg_m t)).mono
        (ℱ.le t)).aestronglyMeasurable
      (hξ_sq t) (hg_sq t)
  have hzero1 : ∀ t, ∫ ω, ⟪ξ t ω, z - xbar t ω⟫_ℝ ∂μ = 0 := fun t ↦
    integral_inner_eq_zero_of_condExp_zero (ℱ.le t) (stronglyMeasurable_const.sub (hxbar_m t))
      (hpair1_int t) (hξ_int t) (hξ_zero t)
  have hzero2 : ∀ t, ∫ ω, ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ ∂μ = 0 := fun t ↦ by
    have h1 := integral_inner_eq_zero_of_condExp_zero (ℱ.le t)
      ((hT.continuous.comp_stronglyMeasurable (hxbar_m t)).sub (hg_m t))
      (hpair2_int t) (hξ_int t) (hξ_zero t)
    simpa only [real_inner_comm, Pi.sub_apply] using h1
  have hpath : ∀ ω, 2 * η * ∑ t ∈ range N, ⟪T (xbar t ω), xbar t ω - z⟫_ℝ ≤
      ‖x 0 ω - z‖ ^ 2 +
        ∑ t ∈ range N, 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ +
        ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
        6 * η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2 := fun ω ↦ by
    have h0 := h.sum_pathwise_le hne hclosed hconv hT hη hηL hz.1 ω N
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ t ∈ range N, ‖xbar t ω - x t ω‖ ^ 2 :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    linarith
  have hI1 : Integrable (fun ω ↦ ∑ t ∈ range N, 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ) μ :=
    integrable_finsetSum _ fun t _ ↦ (hpair1_int t).const_mul _
  have hI2 : Integrable (fun ω ↦ ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) μ :=
    integrable_finsetSum _ fun t _ ↦ by
      have hcomm : (fun ω ↦ 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) =
          fun ω ↦ 4 * η ^ 2 * ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ :=
        funext fun ω ↦ by rw [real_inner_comm]
      rw [hcomm]
      exact (hpair2_int t).const_mul (4 * η ^ 2)
  have hI3 : Integrable (fun ω ↦ 6 * η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2) μ :=
    (integrable_finsetSum _ fun t _ ↦ hξ_sq t).const_mul _
  have hA : Integrable (fun ω ↦ ‖x 0 ω - z‖ ^ 2 +
      ∑ t ∈ range N, 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ) μ := hx0_sq.add hI1
  have hB : Integrable (fun ω ↦ (‖x 0 ω - z‖ ^ 2 +
      ∑ t ∈ range N, 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ) +
      ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) μ := hA.add hI2
  have hint := integral_mono ((integrable_finsetSum _ fun t _ ↦ hdiss_int t).const_mul (2 * η))
    (hB.add hI3) hpath
  dsimp only [Pi.add_apply] at hint
  have hI1_zero : ∫ ω, ∑ t ∈ range N, 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ ∂μ = 0 := by
    rw [integral_finsetSum _ fun t _ ↦ (hpair1_int t).const_mul _]
    exact sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hzero1 t, mul_zero]
  have hI2_zero : ∫ ω, ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ ∂μ = 0 := by
    rw [integral_finsetSum _ fun t _ ↦ by
      have hc : (fun ω ↦ 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) =
          fun ω ↦ 4 * η ^ 2 * ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ :=
        funext fun ω ↦ by rw [real_inner_comm]
      rw [hc]; exact (hpair2_int t).const_mul (4 * η ^ 2)]
    exact sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hzero2 t, mul_zero]
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hdiss_int t,
    integral_add hB hI3, integral_add hA hI2, integral_add hx0_sq hI1,
    hI1_zero, hI2_zero, integral_const_mul, integral_finsetSum _ fun t _ ↦ hξ_sq t,
    add_zero, add_zero] at hint
  have hvar : ∑ t ∈ range N, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ (N : ℝ) * σ ^ 2 := by
    calc ∑ t ∈ range N, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ
        ≤ ∑ _t ∈ range N, σ ^ 2 := sum_le_sum fun t _ ↦ hσ_bd t
      _ = (N : ℝ) * σ ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
  have hdiv : (N : ℝ)⁻¹ * ∑ t ∈ range N, ∫ ω, ⟪T (xbar t ω), xbar t ω - z⟫_ℝ ∂μ ≤
      (R ^ 2 / (η * N) + 6 * η * σ ^ 2) / 2 := by
    have h1 : 2 * η * ∑ t ∈ range N, ∫ ω, ⟪T (xbar t ω), xbar t ω - z⟫_ℝ ∂μ ≤
        R ^ 2 + 6 * η ^ 2 * ((N : ℝ) * σ ^ 2) := by
      nlinarith [hR_bd, hvar, sq_nonneg η]
    have hpos : 0 < 2 * η * N := by positivity
    rw [show (N : ℝ)⁻¹ * ∑ t ∈ range N, ∫ ω, ⟪T (xbar t ω), xbar t ω - z⟫_ℝ ∂μ =
      (2 * η * ∑ t ∈ range N, ∫ ω, ⟪T (xbar t ω), xbar t ω - z⟫_ℝ ∂μ) / (2 * η * N) by
        field_simp [hη.ne', hNR.ne']]
    rw [show (R ^ 2 / (η * N) + 6 * η * σ ^ 2) / 2 =
      (R ^ 2 + 6 * η ^ 2 * ((N : ℝ) * σ ^ 2)) / (2 * η * N) by
        field_simp [hη.ne', hNR.ne']]
    exact div_le_div_of_nonneg_right h1 hpos.le
  have hrate := min_step_rate_bound (L := (L : ℝ)) (R := R) (σ := σ) hL hR hσ
    (c₁ := 4) (c₂ := 6) (by norm_num) (by norm_num) hN
  have hcoeff : (4 * (L : ℝ) * R ^ 2 / N + (1 + 6) * R * σ / Real.sqrt N) / 2 =
      2 * (L : ℝ) * R ^ 2 / N + 7 * R * σ / (2 * Real.sqrt N) := by ring
  linarith

/-- **Expected `O(1/√T)` uniform ergodic Minty gap for projected stochastic Popov.** On any
nonempty closed convex set `K ⊆ H` in a complete real Hilbert space `H` with `‖x₀ ω - u‖² ≤ R²`
for all `u ∈ K`, let `T` be monotone and `L`-Lipschitz on `H` (or on `K`), and let `ξ_t` be
`ℱ (t + 1)`-measurable, conditionally centered given `ℱ t` with `E[‖ξ_t‖²] ≤ σ²`. With the
single-call step size `η = min (1 / (4 L)) (R / (σ √N))`, there exists an integrable random
variable `G` bounding the *uniform* `MintyGapLE` of the ergodic average `z̄_N = N⁻¹ ∑_{t < N} x̄_t`
over all of `K`, with `E[G] ≤ 4 L R² / N + 9 R σ / (2 √N)`.

Adapted from [hsieh2019] and [juditsky2011], Theorem 1(i): differs from the sources by combining
single-call projected Popov with the Euclidean ghost iterate in any complete real Hilbert space to
give an explicit `O(L R² / N + R σ / √N)` uniform Minty gap rate. -/
@[main_result, cite juditsky2011 "Theorem 1(i) (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := optimisticGradient) (mode := inExpectation)
    (rate := "ergodic: E Minty gap(z̄_N) ≤ 4 L R² / N + 9 R σ / (2 √N)")]
theorem stochastic_popov_expected_ergodic_gap_rate {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {T : H → H} {L : ℝ≥0} (hT : LipschitzWith L T) (hL : 0 < (L : ℝ))
    (hmono : IsMonotoneOn (fun y ↦ innerSL ℝ (T y)) K)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    {ξ x xbar g : ℕ → Ω → H}
    (h : IsProjectedStochasticPopov K T (min (1 / (4 * (L : ℝ))) (R / (σ * Real.sqrt N)))
      ξ x xbar g)
    (hx0_m : StronglyMeasurable[ℱ 0] (x 0))
    (hR_bd : ∀ u ∈ K, ∀ ω, ‖x 0 ω - u‖ ^ 2 ≤ R ^ 2)
    (hxbar_m : StronglyAdapted ℱ xbar) (hg_m : StronglyAdapted ℱ g)
    (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_int : ∀ t, Integrable (ξ t) μ)
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (hξ_sq : ∀ t, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ)
    (hσ_bd : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hpair_int : ∀ t, Integrable (fun ω ↦
      ⟪ξ t ω, projectedGhostIterate K
        (-min (1 / (4 * (L : ℝ))) (R / (σ * Real.sqrt N))) ξ (x 0) t ω - xbar t ω⟫_ℝ) μ)
    (hg_sq : ∀ t, Integrable (fun ω ↦ ‖T (xbar t ω) - g t ω‖ ^ 2) μ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ ω, VI.MintyGapLE (fun y ↦ innerSL ℝ (T y)) K
        ((N : ℝ)⁻¹ • ∑ t ∈ range N, xbar t ω) (G ω)) ∧
      ∫ ω, G ω ∂μ ≤ 4 * (L : ℝ) * R ^ 2 / N + 9 * R * σ / (2 * Real.sqrt N) := by
  set η := min (1 / (4 * (L : ℝ))) (R / (σ * Real.sqrt N))
  set y := projectedGhostIterate K (-η) ξ (x 0)
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηL : 4 * (L : ℝ) * η ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (min_le_left (1 / (4 * (L : ℝ))) (R / (σ * Real.sqrt N)))
      (show 0 ≤ 4 * (L : ℝ) by positivity)
    field_simp [hL.ne'] at this
    linarith
  have hy_ad : StronglyAdapted ℱ y :=
    stronglyAdapted_projectedGhostIterate hne hclosed hconv hx0_m hξ_m
  have hghost_sum : ∀ u ∈ K, ∀ ω,
      ∑ t ∈ range N, -(2 * η * ⟪ξ t ω, y t ω - u⟫_ℝ) ≤
        ‖x 0 ω - u‖ ^ 2 + η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2 := fun u hu ω ↦ by
    have htele : ∀ M : ℕ, ∑ t ∈ range M, -(2 * η * ⟪ξ t ω, y t ω - u⟫_ℝ) ≤
        ‖y 0 ω - u‖ ^ 2 - ‖y M ω - u‖ ^ 2 + η ^ 2 * ∑ t ∈ range M, ‖ξ t ω‖ ^ 2 := fun M ↦ by
      induction M with
      | zero => simp
      | succ M ih =>
        have hs := projectedGhostIterate_step_le hne hclosed hconv (η := -η) (ξ := ξ)
          (y₀ := x 0) hu M ω
        have hs' : -(2 * η * ⟪ξ M ω, y M ω - u⟫_ℝ) ≤
            ‖y M ω - u‖ ^ 2 - ‖y (M + 1) ω - u‖ ^ 2 + η ^ 2 * ‖ξ M ω‖ ^ 2 := by
          change 2 * (-η) * ⟪ξ M ω, y M ω - u⟫_ℝ ≤
            ‖y M ω - u‖ ^ 2 - ‖y (M + 1) ω - u‖ ^ 2 + (-η) ^ 2 * ‖ξ M ω‖ ^ 2 at hs
          linarith [show (-η) ^ 2 = η ^ 2 by ring,
            show 2 * (-η) * ⟪ξ M ω, y M ω - u⟫_ℝ = -(2 * η * ⟪ξ M ω, y M ω - u⟫_ℝ) by ring]
        simp only [sum_range_succ]
        linarith
    have h0 := htele N
    have hy0 : y 0 ω = x 0 ω := rfl
    rw [hy0] at h0
    linarith [sq_nonneg ‖y N ω - u‖]
  set G : Ω → ℝ := fun ω ↦
    (2 * R ^ 2 +
      ∑ t ∈ range N, 2 * η * ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ +
      ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
      7 * η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2) / (2 * η * N)
  have hpair2_int : ∀ t, Integrable (fun ω ↦ ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ) μ := fun t ↦
    integrable_inner_of_sq ((hξ_m t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (((hT.continuous.comp_stronglyMeasurable (hxbar_m t)).sub (hg_m t)).mono
        (ℱ.le t)).aestronglyMeasurable
      (hξ_sq t) (hg_sq t)
  have hI1 : Integrable (fun ω ↦ ∑ t ∈ range N, 2 * η * ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ) μ :=
    integrable_finsetSum _ fun t _ ↦ (hpair_int t).const_mul _
  have hI2 : Integrable (fun ω ↦ ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) μ :=
    integrable_finsetSum _ fun t _ ↦ by
      have hcomm : (fun ω ↦ 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) =
          fun ω ↦ 4 * η ^ 2 * ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ :=
        funext fun ω ↦ by rw [real_inner_comm]
      rw [hcomm]
      exact (hpair2_int t).const_mul (4 * η ^ 2)
  have hI3 : Integrable (fun ω ↦ 7 * η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2) μ :=
    (integrable_finsetSum _ fun t _ ↦ hξ_sq t).const_mul _
  have hG_int : Integrable G μ :=
    ((((integrable_const (2 * R ^ 2)).add hI1).add hI2).add hI3).div_const (2 * η * N)
  have hzero1 : ∀ t, ∫ ω, ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ ∂μ = 0 := fun t ↦
    integral_inner_eq_zero_of_condExp_zero (ℱ.le t) ((hy_ad t).sub (hxbar_m t))
      (hpair_int t) (hξ_int t) (hξ_zero t)
  have hzero2 : ∀ t, ∫ ω, ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ ∂μ = 0 := fun t ↦ by
    have h1 := integral_inner_eq_zero_of_condExp_zero (ℱ.le t)
      ((hT.continuous.comp_stronglyMeasurable (hxbar_m t)).sub (hg_m t))
      (hpair2_int t) (hξ_int t) (hξ_zero t)
    simpa only [real_inner_comm, Pi.sub_apply] using h1
  refine ⟨G, hG_int, fun ω u hu ↦ ?_, ?_⟩
  · have hxbar_mem : ∀ t, xbar t ω ∈ K := fun t ↦ by
      rw [h.predictor_eq]
      exact (isMetricProjection_metricProjection hne hclosed.isComplete hconv).mem _
    have hp := h.sum_pathwise_le hne hclosed hconv hT hη hηL hu ω N
    have hgh := hghost_sum u hu ω
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∑ t ∈ range N, ‖xbar t ω - x t ω‖ ^ 2 :=
      mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hsplit : ∑ t ∈ range N, 2 * η * ⟪ξ t ω, u - xbar t ω⟫_ℝ =
        ∑ t ∈ range N, 2 * η * ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ +
          ∑ t ∈ range N, -(2 * η * ⟪ξ t ω, y t ω - u⟫_ℝ) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      have : ⟪ξ t ω, u - xbar t ω⟫_ℝ = ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ - ⟪ξ t ω, y t ω - u⟫_ℝ := by
        rw [← inner_sub_right]; congr 1; abel
      rw [this]; ring
    have hmon_sum : ∑ t ∈ range N, ⟪T u, xbar t ω - u⟫_ℝ ≤
        ∑ t ∈ range N, ⟪T (xbar t ω), xbar t ω - u⟫_ℝ :=
      sum_le_sum fun t _ ↦ by
        have hm := hmono (hxbar_mem t) hu
        rw [sub_apply, innerSL_apply_apply, innerSL_apply_apply] at hm
        linarith
    have hlin : (2 * η * N) * ⟪T u, (N : ℝ)⁻¹ • ∑ t ∈ range N, xbar t ω - u⟫_ℝ =
        2 * η * ∑ t ∈ range N, ⟪T u, xbar t ω - u⟫_ℝ := by
      have h1 : ∑ t ∈ range N, ⟪T u, xbar t ω - u⟫_ℝ =
          ⟪T u, ∑ t ∈ range N, xbar t ω⟫_ℝ - (N : ℝ) * ⟪T u, u⟫_ℝ := by
        simp only [inner_sub_right, inner_sum, sum_sub_distrib, sum_const, card_range,
          nsmul_eq_mul]
      rw [h1, inner_sub_right, real_inner_smul_right]
      field_simp [hNR.ne']
    rw [innerSL_apply_apply, le_div_iff₀ (show 0 < 2 * η * N by positivity)]
    have hR := hR_bd u hu ω
    rw [mul_comm, hlin]
    have hmon2 : 2 * η * ∑ t ∈ range N, ⟪T u, xbar t ω - u⟫_ℝ ≤
        2 * η * ∑ t ∈ range N, ⟪T (xbar t ω), xbar t ω - u⟫_ℝ :=
      mul_le_mul_of_nonneg_left hmon_sum (by positivity)
    rw [hsplit] at hp
    linarith
  · change ∫ ω, (2 * R ^ 2 +
      ∑ t ∈ range N, 2 * η * ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ +
      ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
      7 * η ^ 2 * ∑ t ∈ range N, ‖ξ t ω‖ ^ 2) / (2 * η * N) ∂μ ≤ _
    have hA : Integrable (fun ω ↦ 2 * R ^ 2 +
        ∑ t ∈ range N, 2 * η * ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ) μ :=
      (integrable_const (2 * R ^ 2)).add hI1
    have hB : Integrable (fun ω ↦ (2 * R ^ 2 +
        ∑ t ∈ range N, 2 * η * ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ) +
        ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) μ :=
      hA.add hI2
    have hI1_zero : ∫ ω, ∑ t ∈ range N, 2 * η * ⟪ξ t ω, y t ω - xbar t ω⟫_ℝ ∂μ = 0 := by
      rw [integral_finsetSum _ fun t _ ↦ (hpair_int t).const_mul _]
      exact sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hzero1 t, mul_zero]
    have hI2_zero : ∫ ω, ∑ t ∈ range N, 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ ∂μ = 0 := by
      rw [integral_finsetSum _ fun t _ ↦ by
        have hc : (fun ω ↦ 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) =
            fun ω ↦ 4 * η ^ 2 * ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ :=
          funext fun ω ↦ by rw [real_inner_comm]
        rw [hc]; exact (hpair2_int t).const_mul (4 * η ^ 2)]
      exact sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hzero2 t, mul_zero]
    rw [integral_div, integral_add hB hI3, integral_add hA hI2,
      integral_add (integrable_const (2 * R ^ 2)) hI1,
      integral_const, probReal_univ, one_smul,
      hI1_zero, hI2_zero, integral_const_mul, integral_finsetSum _ fun t _ ↦ hξ_sq t,
      add_zero, add_zero]
    have hvar : ∑ t ∈ range N, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ (N : ℝ) * σ ^ 2 := by
      calc ∑ t ∈ range N, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ
          ≤ ∑ _t ∈ range N, σ ^ 2 := sum_le_sum fun t _ ↦ hσ_bd t
        _ = (N : ℝ) * σ ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]
    have hdiv : (2 * R ^ 2 + 7 * η ^ 2 * ∑ t ∈ range N, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ) / (2 * η * N) ≤
        R ^ 2 / (η * N) + (7 / 2 : ℝ) * η * σ ^ 2 := by
      have h1 : 2 * R ^ 2 + 7 * η ^ 2 * ∑ t ∈ range N, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤
          2 * R ^ 2 + 7 * η ^ 2 * ((N : ℝ) * σ ^ 2) := by
        nlinarith [hvar, sq_nonneg η]
      rw [show R ^ 2 / (η * N) + (7 / 2 : ℝ) * η * σ ^ 2 =
        (2 * R ^ 2 + 7 * η ^ 2 * ((N : ℝ) * σ ^ 2)) / (2 * η * N) by
          field_simp [hη.ne', hNR.ne']]
      exact div_le_div_of_nonneg_right h1 (by positivity)
    have hrate := min_step_rate_bound (L := (L : ℝ)) (R := R) (σ := σ) hL hR hσ
      (c₁ := 4) (c₂ := 7 / 2) (by norm_num) (by norm_num) hN
    have hcoeff : (1 + (7 / 2 : ℝ)) * R * σ / Real.sqrt N =
        9 * R * σ / (2 * Real.sqrt N) := by ring
    linarith

/-- **Expected squared residual bound for unconstrained stochastic Popov on Minty operators.**
With `K = Set.univ`, `x̄_t - x_t = -η • g_t`, so for `0 < η ≤ 1 / (4 L)` and a Minty solution `z`,
`N⁻¹ ∑_{t < N} E[‖T x̄_t‖²] ≤ 2 E[‖x₀ - z‖²] / (η² N) + 24 σ²`.

Adapted from [hsieh2019]: differs from the source by stating the finite-time variance-dependent
average squared residual bound in any complete real Hilbert space. -/
@[main_result, cite hsieh2019 "Single-call stochastic extragradient" (relation := adapted),
  convergence (problem := minty) (algorithm := optimisticGradient) (mode := inExpectation)
    (rate := "O(1 / (η² N) + σ²) for average squared residual")]
theorem stochastic_popov_expected_residual_rate {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {T : H → H} {L : ℝ≥0} (hT : LipschitzWith L T) {η σ : ℝ} (hη : 0 < η)
    (hηL : 4 * (L : ℝ) * η ≤ 1) {N : ℕ} (hN : 0 < N)
    {ξ x xbar g : ℕ → Ω → H}
    (h : IsProjectedStochasticPopov Set.univ T η ξ x xbar g)
    {z : H} (hz : IsMintySolution (fun y ↦ innerSL ℝ (T y)) Set.univ z)
    (hxbar_m : StronglyAdapted ℱ xbar) (hg_m : StronglyAdapted ℱ g)
    (hξ_m : ∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t))
    (hξ_int : ∀ t, Integrable (ξ t) μ)
    (hξ_zero : ∀ t, μ[ξ t | ℱ t] =ᵐ[μ] 0)
    (hξ_sq : ∀ t, Integrable (fun ω ↦ ‖ξ t ω‖ ^ 2) μ)
    (hσ_bd : ∀ t, ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hx0_sq : Integrable (fun ω ↦ ‖x 0 ω - z‖ ^ 2) μ)
    (hxbar_sq : ∀ t, Integrable (fun ω ↦ ‖xbar t ω - z‖ ^ 2) μ)
    (hT_sq : ∀ t, Integrable (fun ω ↦ ‖T (xbar t ω)‖ ^ 2) μ)
    (hg_sq : ∀ t, Integrable (fun ω ↦ ‖T (xbar t ω) - g t ω‖ ^ 2) μ) :
    (N : ℝ)⁻¹ * ∑ t ∈ range N, ∫ ω, ‖T (xbar t ω)‖ ^ 2 ∂μ ≤
      2 * (∫ ω, ‖x 0 ω - z‖ ^ 2 ∂μ) / (η ^ 2 * N) + 24 * σ ^ 2 := by
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hproj_id : ∀ y : H, metricProjection (Set.univ : Set H) y = y := fun y ↦
    (isMetricProjection_metricProjection (Set.univ_nonempty (α := H))
      isClosed_univ.isComplete convex_univ).apply_of_mem (Set.mem_univ y)
  have hstep_norm : ∀ t ω, ‖xbar t ω - x t ω‖ ^ 2 = η ^ 2 * ‖g t ω‖ ^ 2 := fun t ω ↦ by
    rw [h.predictor_eq, hproj_id, show x t ω - η • g t ω - x t ω = -(η • g t ω) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hη.le, mul_pow]
  have hpair1_int : ∀ t, Integrable (fun ω ↦ ⟪ξ t ω, z - xbar t ω⟫_ℝ) μ := fun t ↦
    integrable_inner_of_sq ((hξ_m t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      ((stronglyMeasurable_const.sub (hxbar_m t)).mono (ℱ.le t)).aestronglyMeasurable
      (hξ_sq t) (by simpa only [norm_sub_rev] using hxbar_sq t)
  have hpair2_int : ∀ t, Integrable (fun ω ↦ ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ) μ := fun t ↦
    integrable_inner_of_sq ((hξ_m t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      (((hT.continuous.comp_stronglyMeasurable (hxbar_m t)).sub (hg_m t)).mono
        (ℱ.le t)).aestronglyMeasurable
      (hξ_sq t) (hg_sq t)
  have hpair3_int : ∀ t, Integrable (fun ω ↦ ⟪ξ t ω, T (xbar t ω)⟫_ℝ) μ := fun t ↦
    integrable_inner_of_sq ((hξ_m t).mono (ℱ.le (t + 1))).aestronglyMeasurable
      ((hT.continuous.comp_stronglyMeasurable (hxbar_m t)).mono (ℱ.le t)).aestronglyMeasurable
      (hξ_sq t) (hT_sq t)
  have hzero1 : ∀ t, ∫ ω, ⟪ξ t ω, z - xbar t ω⟫_ℝ ∂μ = 0 := fun t ↦
    integral_inner_eq_zero_of_condExp_zero (ℱ.le t) (stronglyMeasurable_const.sub (hxbar_m t))
      (hpair1_int t) (hξ_int t) (hξ_zero t)
  have hzero2 : ∀ t, ∫ ω, ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ ∂μ = 0 := fun t ↦ by
    have h1 := integral_inner_eq_zero_of_condExp_zero (ℱ.le t)
      ((hT.continuous.comp_stronglyMeasurable (hxbar_m t)).sub (hg_m t))
      (hpair2_int t) (hξ_int t) (hξ_zero t)
    simpa only [real_inner_comm, Pi.sub_apply] using h1
  have hzero3 : ∀ t, ∫ ω, ⟪T (xbar t ω), ξ t ω⟫_ℝ ∂μ = 0 := fun t ↦ by
    have := integral_inner_eq_zero_of_condExp_zero (ℱ.le t)
      (hT.continuous.comp_stronglyMeasurable (hxbar_m t))
      (hpair3_int t) (hξ_int t) (hξ_zero t)
    simpa only [real_inner_comm] using this
  have hg_succ_int : ∀ t, Integrable (fun ω ↦ ‖g (t + 1) ω‖ ^ 2) μ := fun t ↦ by
    have heq : (fun ω ↦ ‖g (t + 1) ω‖ ^ 2) = fun ω ↦
        ‖T (xbar t ω)‖ ^ 2 + 2 * ⟪T (xbar t ω), ξ t ω⟫_ℝ + ‖ξ t ω‖ ^ 2 := by
      funext ω; rw [h.grad_succ, norm_add_sq_real]
    rw [heq]
    refine ((hT_sq t).add ?_).add (hξ_sq t)
    simpa only [real_inner_comm] using (hpair3_int t).const_mul 2
  have hg_succ_exp : ∀ t, ∫ ω, ‖T (xbar t ω)‖ ^ 2 ∂μ ≤ ∫ ω, ‖g (t + 1) ω‖ ^ 2 ∂μ := fun t ↦ by
    have heq : (fun ω ↦ ‖g (t + 1) ω‖ ^ 2) = fun ω ↦
        ‖T (xbar t ω)‖ ^ 2 + 2 * ⟪T (xbar t ω), ξ t ω⟫_ℝ + ‖ξ t ω‖ ^ 2 := by
      funext ω; rw [h.grad_succ, norm_add_sq_real]
    have h2 : Integrable (fun ω ↦ 2 * ⟪T (xbar t ω), ξ t ω⟫_ℝ) μ := by
      have hc : (fun ω ↦ 2 * ⟪T (xbar t ω), ξ t ω⟫_ℝ) =
          fun ω ↦ 2 * ⟪ξ t ω, T (xbar t ω)⟫_ℝ := funext fun ω ↦ by rw [real_inner_comm]
      rw [hc]; exact (hpair3_int t).const_mul 2
    have h12 : Integrable (fun ω ↦ ‖T (xbar t ω)‖ ^ 2 + 2 * ⟪T (xbar t ω), ξ t ω⟫_ℝ) μ :=
      (hT_sq t).add h2
    rw [heq, integral_add h12 (hξ_sq t), integral_add (hT_sq t) h2,
      integral_const_mul, hzero3 t, mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  have hpath : ∀ ω, (η ^ 2 / 2) * ∑ t ∈ range N, ‖g (t + 1) ω‖ ^ 2 ≤
      ‖x 0 ω - z‖ ^ 2 +
        ∑ t ∈ range (N + 1), 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ +
        ∑ t ∈ range (N + 1), 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ +
        6 * η ^ 2 * ∑ t ∈ range (N + 1), ‖ξ t ω‖ ^ 2 := fun ω ↦ by
    have h0 := h.sum_pathwise_le Set.univ_nonempty isClosed_univ convex_univ hT hη hηL hz.1 ω
      (N + 1)
    have hdiss : 0 ≤ 2 * η * ∑ t ∈ range (N + 1), ⟪T (xbar t ω), xbar t ω - z⟫_ℝ :=
      mul_nonneg (by positivity) (sum_nonneg fun t _ ↦ hz.2 (Set.mem_univ _))
    have hgs : η ^ 2 * ∑ t ∈ range N, ‖g (t + 1) ω‖ ^ 2 ≤
        ∑ t ∈ range (N + 1), ‖xbar t ω - x t ω‖ ^ 2 := by
      simp_rw [hstep_norm, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg η)
      rw [sum_range_succ']
      linarith [sq_nonneg ‖g 0 ω‖]
    linarith
  have hI1 : Integrable (fun ω ↦ ∑ t ∈ range (N + 1), 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ) μ :=
    integrable_finsetSum _ fun t _ ↦ (hpair1_int t).const_mul _
  have hI2 : Integrable
      (fun ω ↦ ∑ t ∈ range (N + 1), 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) μ :=
    integrable_finsetSum _ fun t _ ↦ by
      simpa only [real_inner_comm] using (hpair2_int t).const_mul (4 * η ^ 2)
  have hI3 : Integrable (fun ω ↦ 6 * η ^ 2 * ∑ t ∈ range (N + 1), ‖ξ t ω‖ ^ 2) μ :=
    (integrable_finsetSum _ fun t _ ↦ hξ_sq t).const_mul _
  have hA : Integrable (fun ω ↦ ‖x 0 ω - z‖ ^ 2 +
      ∑ t ∈ range (N + 1), 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ) μ := hx0_sq.add hI1
  have hB : Integrable (fun ω ↦ (‖x 0 ω - z‖ ^ 2 +
      ∑ t ∈ range (N + 1), 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ) +
      ∑ t ∈ range (N + 1), 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) μ := hA.add hI2
  have hint := integral_mono ((integrable_finsetSum _ fun t _ ↦ hg_succ_int t).const_mul _)
    (hB.add hI3) hpath
  dsimp only [Pi.add_apply] at hint
  have hI1_zero : ∫ ω, ∑ t ∈ range (N + 1), 2 * η * ⟪ξ t ω, z - xbar t ω⟫_ℝ ∂μ = 0 := by
    rw [integral_finsetSum _ fun t _ ↦ (hpair1_int t).const_mul _]
    exact sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hzero1 t, mul_zero]
  have hI2_zero : ∫ ω, ∑ t ∈ range (N + 1), 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ ∂μ =
      0 := by
    rw [integral_finsetSum _ fun t _ ↦ by
      have hc : (fun ω ↦ 4 * η ^ 2 * ⟪T (xbar t ω) - g t ω, ξ t ω⟫_ℝ) =
          fun ω ↦ 4 * η ^ 2 * ⟪ξ t ω, T (xbar t ω) - g t ω⟫_ℝ :=
        funext fun ω ↦ by rw [real_inner_comm]
      rw [hc]; exact (hpair2_int t).const_mul (4 * η ^ 2)]
    exact sum_eq_zero fun t _ ↦ by rw [integral_const_mul, hzero2 t, mul_zero]
  rw [integral_const_mul, integral_finsetSum _ fun t _ ↦ hg_succ_int t,
    integral_add hB hI3, integral_add hA hI2, integral_add hx0_sq hI1,
    hI1_zero, hI2_zero, integral_const_mul, integral_finsetSum _ fun t _ ↦ hξ_sq t,
    add_zero, add_zero] at hint
  have hvar : ∑ t ∈ range (N + 1), ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ ((N : ℝ) + 1) * σ ^ 2 := by
    calc ∑ t ∈ range (N + 1), ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ
        ≤ ∑ _t ∈ range (N + 1), σ ^ 2 := sum_le_sum fun t _ ↦ hσ_bd t
      _ = ((N : ℝ) + 1) * σ ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring
  have hT_le_g : ∑ t ∈ range N, ∫ ω, ‖T (xbar t ω)‖ ^ 2 ∂μ ≤
      ∑ t ∈ range N, ∫ ω, ‖g (t + 1) ω‖ ^ 2 ∂μ :=
    sum_le_sum fun t _ ↦ hg_succ_exp t
  have hbound : (η ^ 2 / 2) * ∑ t ∈ range N, ∫ ω, ‖T (xbar t ω)‖ ^ 2 ∂μ ≤
      ∫ ω, ‖x 0 ω - z‖ ^ 2 ∂μ + 6 * η ^ 2 * (2 * (N : ℝ) * σ ^ 2) := by
    have hN1 : (N : ℝ) + 1 ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN
      linarith
    have hvar2 : ∑ t ∈ range (N + 1), ∫ ω, ‖ξ t ω‖ ^ 2 ∂μ ≤ 2 * (N : ℝ) * σ ^ 2 :=
      hvar.trans (mul_le_mul_of_nonneg_right hN1 (sq_nonneg σ))
    nlinarith [sq_nonneg η]
  rw [show (N : ℝ)⁻¹ * ∑ t ∈ range N, ∫ ω, ‖T (xbar t ω)‖ ^ 2 ∂μ =
    ((η ^ 2 / 2) * ∑ t ∈ range N, ∫ ω, ‖T (xbar t ω)‖ ^ 2 ∂μ) / (η ^ 2 * N / 2) by
      field_simp [hη.ne', hNR.ne']]
  rw [show 2 * (∫ ω, ‖x 0 ω - z‖ ^ 2 ∂μ) / (η ^ 2 * N) + 24 * σ ^ 2 =
    (∫ ω, ‖x 0 ω - z‖ ^ 2 ∂μ + 6 * η ^ 2 * (2 * (N : ℝ) * σ ^ 2)) / (η ^ 2 * N / 2) by
      field_simp [hη.ne', hNR.ne']; ring]
  exact div_le_div_of_nonneg_right hbound (by positivity)

end StochasticPopov

/-! ### Two-call projected stochastic extragradient `O(1/√T)` rate -/

section StochasticExtragradient

variable {H Ω : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Expected `O(1/√T)` uniform ergodic Minty gap for projected stochastic extragradient.**
Specializing `IsStochasticMirrorProxOn.expected_ergodic_gap_le` to the Euclidean prox oracle on a
nonempty closed convex set `K ⊆ H` in a complete real Hilbert space `H` with `‖x₀ ω - u‖² ≤ R²`
for all `u ∈ K`, constant step size `η = min (1 / (2 L)) (R / (σ √N))`, and centered dual oracle
noise `ξ₂` with `E[‖ξ₁ t‖²] ≤ σ²` and `E[‖ξ₂ t‖²] ≤ σ²`:
there exists an integrable majorant `G` bounding `MintyGapLE` of `z̄_N = N⁻¹ ∑_{t < N} z_t` on `K`
with `E[G] ≤ 2 L R² / N + 11 R σ / (2 √N)`.

Adapted from [juditsky2011], Theorem 1(i) (arXiv v2): differs from the source by specializing to
the Euclidean Hilbert-space oracle and evaluating the explicit `O(L R² / N + R σ / √N)` rate. -/
@[main_result, cite juditsky2011 "Theorem 1(i) (arXiv v2)" (relation := adapted),
  convergence (problem := monotone) (algorithm := extragradient) (mode := inExpectation)
    (rate := "ergodic: E Minty gap(z̄_N) ≤ 2 L R² / N + 11 R σ / (2 √N)")]
theorem stochastic_extragradient_expected_minty_gap_rate {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ}
    {K : Set H} (hne : K.Nonempty) (hclosed : IsClosed K) (hconv : Convex ℝ K)
    {T : H → H} {L : ℝ≥0} (hT : LipschitzOnWith L T K) (hL : 0 < (L : ℝ))
    (hmono : IsMonotoneOn (fun y ↦ innerSL ℝ (T y)) K)
    {R σ : ℝ} (hR : 0 < R) (hσ : 0 < σ) {N : ℕ} (hN : 0 < N)
    {ξ₁ ξ₂ : ℕ → Ω → StrongDual ℝ H} {x z y : ℕ → Ω → H}
    (h : IsStochasticMirrorProxOn (ProxOracle.euclidean K hne hclosed hconv).toOn
      (fun w ↦ innerSL ℝ (T w))
      (fun _ ↦ min (1 / (2 * (L : ℝ))) (R / (σ * Real.sqrt N))) ξ₁ ξ₂ x z)
    (hnoise : IsCenteredOracleNoise μ ℱ z ξ₂)
    (hy : IsGhostIterateOn (ProxOracle.euclidean K hne hclosed hconv).toOn
      (fun _ ↦ min (1 / (2 * (L : ℝ))) (R / (σ * Real.sqrt N))) ξ₂ y)
    (hyad : StronglyAdapted ℱ y)
    (hR_x : ∀ u ∈ K, ∀ ω, ‖x 0 ω - u‖ ^ 2 ≤ R ^ 2)
    (hR_y : ∀ u ∈ K, ∀ ω, ‖y 0 ω - u‖ ^ 2 ≤ R ^ 2)
    (hξ₁_sq : ∀ t, Integrable (fun ω ↦ ‖ξ₁ t ω‖ ^ 2) μ)
    (hξ₂_sq : ∀ t, Integrable (fun ω ↦ ‖ξ₂ t ω‖ ^ 2) μ)
    (hσ₁ : ∀ t, ∫ ω, ‖ξ₁ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hσ₂ : ∀ t, ∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hpair : ∀ t, Integrable (fun ω ↦ ξ₂ t ω (y t ω - z t ω)) μ) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ ω, VI.MintyGapLE (fun w ↦ innerSL ℝ (T w)) K
        ((N : ℝ)⁻¹ • ∑ t ∈ range N, z t ω) (G ω)) ∧
      ∫ ω, G ω ∂μ ≤ 2 * (L : ℝ) * R ^ 2 / N + 11 * R * σ / (2 * Real.sqrt N) := by
  set P := (ProxOracle.euclidean K hne hclosed hconv).toOn
  set η := min (1 / (2 * (L : ℝ))) (R / (σ * Real.sqrt N))
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsqN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNR
  have hη : 0 < η := lt_min (by positivity) (by positivity)
  have hηL : η * (L : ℝ) ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_right (min_le_left (1 / (2 * (L : ℝ))) (R / (σ * Real.sqrt N)))
      hL.le
    field_simp [hL.ne'] at this
    linarith
  have hF : P.regularizer.IsRelativelyLipschitzOn (L : ℝ) (L : ℝ)
      (fun w ↦ innerSL ℝ (T w)) P.domain :=
    (isRelativelyLipschitzOn_euclidean hT).toOn
  have hψ : P.regularizer.CoercivePowerOn (1 / 2 : ℝ) 2 := fun x hx y hy ↦
    (BregmanRegularizer.euclidean_coercivePowerOn K) hx hy
  have hdiv_eq : ∀ a b : H, P.regularizer.divergence a b = ‖a - b‖ ^ 2 / 2 := fun a b ↦ by
    dsimp only [P, ProxOracle.toOn, ProxOracle.euclidean, BregmanRegularizer.toOn]
    exact BregmanRegularizer.euclidean_divergence a b
  have habs : ∀ t ω, η * (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
      (1 / 2 : ℝ) * P.regularizer.divergence (x (t + 1) ω) (z t ω) +
        η ^ 2 * (2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2) := fun t ω ↦ by
    rw [hdiv_eq]
    have h1 : (ξ₁ t ω - ξ₂ t ω) (x (t + 1) ω - z t ω) ≤
        ‖ξ₁ t ω - ξ₂ t ω‖ * ‖x (t + 1) ω - z t ω‖ :=
      (le_abs_self _).trans ((ξ₁ t ω - ξ₂ t ω).le_opNorm (x (t + 1) ω - z t ω))
    have h2 : ‖ξ₁ t ω - ξ₂ t ω‖ ≤ ‖ξ₁ t ω‖ + ‖ξ₂ t ω‖ := norm_sub_le _ _
    have h3 : ‖ξ₁ t ω - ξ₂ t ω‖ ^ 2 ≤ 2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2 := by
      nlinarith [sq_nonneg (‖ξ₁ t ω‖ - ‖ξ₂ t ω‖), norm_nonneg (ξ₁ t ω - ξ₂ t ω),
        norm_nonneg (ξ₁ t ω), norm_nonneg (ξ₂ t ω)]
    nlinarith [sq_nonneg (2 * η * ‖ξ₁ t ω - ξ₂ t ω‖ - ‖x (t + 1) ω - z t ω‖),
      norm_nonneg (x (t + 1) ω - z t ω), hη.le]
  have hΛ : 0 < ∑ _t ∈ range N, η := by
    rw [sum_const, card_range, nsmul_eq_mul]; positivity
  have hπ_int : ∀ t, Integrable (fun ω ↦ η ^ 2 * (2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2)) μ :=
    fun t ↦ (((hξ₁_sq t).const_mul 2).add ((hξ₂_sq t).const_mul 2)).const_mul (η ^ 2)
  have hΘx : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (x 0 ω) ≤ R ^ 2 / 2 :=
    fun u hu ω ↦ by
      rw [hdiv_eq, norm_sub_rev]
      linarith [hR_x u hu ω]
  have hΘy : ∀ u ∈ P.feasible, ∀ ω, P.regularizer.divergence u (y 0 ω) ≤ R ^ 2 / 2 :=
    fun u hu ω ↦ by
      rw [hdiv_eq, norm_sub_rev]
      linarith [hR_y u hu ω]
  obtain ⟨G, hG_int, hgap, hEG⟩ := h.expected_ergodic_gap_le hnoise
    (ProxOracle.firstOrderOptimal_euclidean).toOn hF hmono
    (fun _ ↦ hη.le) (fun _ ↦ by linarith) (fun _ ↦ by linarith) habs hψ (by norm_num)
    hy hyad hΘx hΘy hπ_int hξ₂_sq hpair hΛ
  refine ⟨G, hG_int, fun ω ↦ ?_, ?_⟩
  · have havg : (∑ _t ∈ range N, η)⁻¹ • ∑ t ∈ range N, η • z t ω =
        (N : ℝ)⁻¹ • ∑ t ∈ range N, z t ω := by
      rw [sum_const, card_range, nsmul_eq_mul, ← smul_sum, smul_smul,
        show ((N : ℝ) * η)⁻¹ * η = (N : ℝ)⁻¹ by field_simp [hNR.ne', hη.ne']]
    rw [← havg]
    exact hgap ω
  · have hsum_π : ∑ t ∈ range N, ∫ ω, η ^ 2 * (2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2) ∂μ ≤
        4 * η ^ 2 * N * σ ^ 2 := by
      have hterm : ∀ t, ∫ ω, η ^ 2 * (2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2) ∂μ ≤
          4 * η ^ 2 * σ ^ 2 := fun t ↦ by
        rw [integral_const_mul, integral_add ((hξ₁_sq t).const_mul 2) ((hξ₂_sq t).const_mul 2),
          integral_const_mul, integral_const_mul]
        nlinarith [hσ₁ t, hσ₂ t, sq_nonneg η]
      calc ∑ t ∈ range N, ∫ ω, η ^ 2 * (2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2) ∂μ
          ≤ ∑ _t ∈ range N, 4 * η ^ 2 * σ ^ 2 := sum_le_sum fun t _ ↦ hterm t
        _ = 4 * η ^ 2 * N * σ ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    have hsum_ξ₂ : ∑ t ∈ range N, η ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * (1 / 2 : ℝ)) ≤
        (1 / 2 : ℝ) * η ^ 2 * N * σ ^ 2 := by
      have hterm : ∀ t, η ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * (1 / 2 : ℝ)) ≤
          (1 / 2 : ℝ) * η ^ 2 * σ ^ 2 := fun t ↦ by
        have := hσ₂ t
        nlinarith [sq_nonneg η]
      calc ∑ t ∈ range N, η ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * (1 / 2 : ℝ))
          ≤ ∑ _t ∈ range N, (1 / 2 : ℝ) * η ^ 2 * σ ^ 2 := sum_le_sum fun t _ ↦ hterm t
        _ = (1 / 2 : ℝ) * η ^ 2 * N * σ ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
    have hΛ_eq : ∑ _t ∈ range N, η = η * N := by
      rw [sum_const, card_range, nsmul_eq_mul]; ring
    have hdiv : ∫ ω, G ω ∂μ ≤ R ^ 2 / (η * N) + (9 / 2 : ℝ) * η * σ ^ 2 := by
      rw [hEG, hΛ_eq]
      have hnum : 2 * (R ^ 2 / 2) +
          ∑ t ∈ range N, ∫ ω, η ^ 2 * (2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2) ∂μ +
          ∑ t ∈ range N, η ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * (1 / 2 : ℝ)) ≤
          R ^ 2 + (9 / 2 : ℝ) * η ^ 2 * N * σ ^ 2 := by linarith
      calc (2 * (R ^ 2 / 2) +
            ∑ t ∈ range N, ∫ ω, η ^ 2 * (2 * ‖ξ₁ t ω‖ ^ 2 + 2 * ‖ξ₂ t ω‖ ^ 2) ∂μ +
            ∑ t ∈ range N, η ^ 2 * (∫ ω, ‖ξ₂ t ω‖ ^ 2 ∂μ) / (4 * (1 / 2 : ℝ))) / (η * N)
          ≤ (R ^ 2 + (9 / 2 : ℝ) * η ^ 2 * N * σ ^ 2) / (η * N) :=
            div_le_div_of_nonneg_right hnum (by positivity)
        _ = R ^ 2 / (η * N) + (9 / 2 : ℝ) * η * σ ^ 2 := by field_simp [hη.ne', hNR.ne']
    have hrate := min_step_rate_bound (L := (L : ℝ)) (R := R) (σ := σ) hL hR hσ
      (c₁ := 2) (c₂ := 9 / 2) (by norm_num) (by norm_num) hN
    have hcoeff : (1 + (9 / 2 : ℝ)) * R * σ / Real.sqrt N =
        11 * R * σ / (2 * Real.sqrt N) := by ring
    linarith

end StochasticExtragradient

end OptimizationDynamics
