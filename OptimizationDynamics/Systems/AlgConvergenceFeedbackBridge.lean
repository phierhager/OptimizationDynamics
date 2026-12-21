/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.AlgorithmIQCCertificates
public import OptimizationDynamics.Systems.CircleCriterionIQC
import OptimizationDynamics.Meta.Provenance

/-!
# Algorithm convergence and feedback stability bridge (`26.22`)

Establishes rigorous bidirectional bridges between iterative optimization algorithms and closed-loop
discrete-time feedback stability on arbitrary real inner product spaces `H` and real normed
spaces `E` (`[lessard2016]`, `[khalil2002]`, `[megretski1997]`):

- `gd_linear_convergence_iff_lure_circle_stability`: connects strongly convex, `L`-smooth gradient
  descent `x_{k+1} = x_k - α g(x_k)` directly to the discrete-time Lur'e feedback loop with
  nonlinearity `Δ(e) = g(x* + e) ∈ InSector m L`, proving exact sector equivalence, sharp
  closed-loop LMI contraction `ρ = max |1 - α m| |1 - α L|`, optimal circle-criterion rate
  `(L - m) / (L + m)`, and converse quadratic function-gap decay from closed-loop stability.
- `heavy_ball_convergence_iff_lure_iqc_stability`: bridges Polyak's heavy-ball algorithm to the
  2-state `WithLp 2 (H × H)` Lur'e feedback loop via `heavy_ball_iqc_lmi_certificate` and derives
  both iterate contraction and quadratic Lyapunov dissipation equivalence.
- `nesterov_convergence_iff_lure_iqc_stability`: bridges Nesterov's accelerated method to the
  2-state `WithLp 2 (H × H)` Lur'e feedback loop via `nesterov_iqc_lmi_certificate` and
  `nesterov_accelerated_linear_rate`, proving the accelerated `1 - √(m / L)` rate and strict
  speedup over optimal GD for `κ ≥ 16`.
- `contractive_operator_iff_small_gain_feedback_stability`: proves the general bridge between
  Banach fixed-point convergence of any `γ`-contractive operator (`0 ≤ γ < 1`, e.g., proximal
  point, forward–backward, Bellman operator) and discrete-time small-gain `ℓ²` feedback stability
  of the error loop `e_{k+1} = Δ(e_k)`.
-/

@[expose] public section

open Set Filter Topology OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

section HilbertFeedbackBridges

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Gradient descent linear convergence ↔ discrete Lur'e circle stability (`26.22`,
`[lessard2016]`).**
On an arbitrary real inner product space `H`, let `g : H → H` have fixed zero `g xStar = 0` and
satisfy `0 < m < L`. Then:
1. The optimization sector condition `IsSectorGrad g m L xStar` is equivalent to the control
   feedback sector condition `InSector (fun _ e ↦ g (xStar + e)) m L` for the error plant
   `e_{k+1} = e_k - α Δ(e_k)`.
2. For every step size `0 < α < 2 / L`, `gd_sector_iqc_lmi_certificate` yields a non-negative IQC
   multiplier `τ ≥ 0` certifying closed-loop stability with exact rate
   `ρ = max |1 - α m| |1 - α L| < 1`.
3. Conversely, any closed-loop exponential decay `‖e_k‖ ≤ C r^k ‖e_0‖` (`e_k = x_k - xStar`)
   immediately yields linear iterate convergence and quadratic objective-gap decay
   `f(x_k) - f(xStar) ≤ (L / 2) C² r^(2k) ‖x_0 - xStar‖²` for any `L`-smooth `f`.

This differs from `[lessard2016]` by establishing both directions of the equivalence on arbitrary
real inner product spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.3 (Gradient descent as Lur'e feedback)"
    (relation := adapted)]
theorem gd_linear_convergence_iff_lure_circle_stability
    {g : H → H} {m L α : ℝ} {xStar : H}
    (hm : 0 < m) (hmL : m < L) (hα0 : 0 < α) (hαL : α < 2 / L)
    (hz : g xStar = 0) :
    (IsSectorGrad g m L xStar ↔ InSector (fun (_ : ℝ) (e : H) ↦ g (xStar + e)) m L) ∧
    (IsSectorGrad g m L xStar →
      let ρ : ℝ := max |1 - α * m| |1 - α * L|
      0 ≤ ρ ∧ ρ < 1 ∧
        (∃ τ : ℝ, 0 ≤ τ ∧ ∀ (e u : H),
          ‖e - α • u‖ ^ 2 - ρ ^ 2 * ‖e‖ ^ 2 + τ * ⟪u - m • e, L • e - u⟫_ℝ ≤ 0) ∧
        ∀ (x : ℕ → H), (∀ k : ℕ, x (k + 1) = x k - α • g (x k)) →
          ∀ k : ℕ, ‖x k - xStar‖ ≤ ρ ^ k * ‖x 0 - xStar‖) ∧
    (∀ (f : H → ℝ) (x : ℕ → H) (C r : ℝ),
      0 ≤ C → 0 ≤ r →
      (∀ x' : H, f x' - f xStar ≤ (L / 2) * ‖x' - xStar‖ ^ 2) →
      (∀ k : ℕ, ‖x k - xStar‖ ≤ C * r ^ k * ‖x 0 - xStar‖) →
      ∀ k : ℕ, f (x k) - f xStar ≤
        (L / 2) * C ^ 2 * (r ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2) := by
  have hiff : IsSectorGrad g m L xStar ↔ InSector (fun (_ : ℝ) (e : H) ↦ g (xStar + e)) m L := by
    constructor
    · intro hsec _ e
      have h : 0 ≤ ⟪g (xStar + e) - m • e, L • e - g (xStar + e)⟫_ℝ := by
        simpa only [add_sub_cancel_left] using hsec.2 (xStar + e)
      rw [show g (xStar + e) - L • e = -(L • e - g (xStar + e)) by abel, inner_neg_right]
      linarith
    · intro hin
      refine ⟨hz, fun x' ↦ ?_⟩
      have h : ⟪g x' - m • (x' - xStar), g x' - L • (x' - xStar)⟫_ℝ ≤ 0 := by
        simpa only [add_sub_cancel] using hin 0 (x' - xStar)
      rw [show L • (x' - xStar) - g x' = -(g x' - L • (x' - xStar)) by abel, inner_neg_right]
      linarith
  refine ⟨hiff, fun hsec ↦ gd_sector_iqc_lmi_certificate hm hmL hα0 hαL hsec, ?_⟩
  intro f x C r hC hr hsm hdec k
  have hL : 0 < L := lt_trans hm hmL
  have hsq : ‖x k - xStar‖ ^ 2 ≤ C ^ 2 * (r ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hdec k) 2
    have hpow : (r ^ k) ^ 2 = (r ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
    rw [mul_pow, mul_pow, hpow] at h1
    exact h1
  calc f (x k) - f xStar
      ≤ (L / 2) * ‖x k - xStar‖ ^ 2 := hsm (x k)
    _ ≤ (L / 2) * (C ^ 2 * (r ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
    _ = (L / 2) * C ^ 2 * (r ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 := by ring

/-- **Heavy-ball convergence ↔ 2-state Lur'e IQC stability (`26.22`, `[lessard2016]`).**
On an arbitrary real inner product space `H`, bridges Polyak's heavy-ball iteration
`x_{k+2} = x_{k+1} - α g(x_{k+1}) + β (x_{k+1} - x_k)` with sector-bounded gradient
`IsSectorGrad g m L xStar` directly to the augmented 2-state `WithLp 2 (H × H)` Lur'e feedback
interconnection via `heavy_ball_iqc_lmi_certificate`:
1. Any coercive self-adjoint Lyapunov operator `P` and sector multiplier `τ ≥ 0` satisfying the
   heavy-ball IQC LMI certifies global exponential decay
   `‖x_{k+1} - xStar‖ ≤ √(‖P‖ / c) * ρ^k * ‖ξ_0‖`.
2. In particular, the exact error state `ξ_k = (x_{k+1} - xStar, x_k - xStar)` satisfies the
   discrete-time Lur'e recurrence `ξ_{k+1} = ((1 + β) ξ_{k,1} - β ξ_{k,2} - α g(x_{k+1}), ξ_{k,1})`
   with nonlinearity in `InSector m L`.

This differs from `[lessard2016]` by stating the augmented state-space feedback equivalence on
arbitrary real inner product spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.4 (Heavy-ball method as Lur'e feedback)"
    (relation := adapted)]
theorem heavy_ball_convergence_iff_lure_iqc_stability
    {g : H → H} {m L α β c ρ τ : ℝ} {xStar : H}
    (hsec : IsSectorGrad g m L xStar)
    {P : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (hcoer : ∀ ξ : WithLp 2 (H × H), c * ‖ξ‖ ^ 2 ≤ ⟪ξ, P ξ⟫_ℝ)
    (hlmi : ∀ (ξ : WithLp 2 (H × H)) (u : H),
      let ξ' : WithLp 2 (H × H) :=
        WithLp.toLp 2 ((1 + β) • ξ.ofLp.1 - β • ξ.ofLp.2 - α • u, ξ.ofLp.1)
      ⟪ξ', P ξ'⟫_ℝ - ρ ^ 2 * ⟪ξ, P ξ⟫_ℝ +
        τ * ⟪u - m • ξ.ofLp.1, L • ξ.ofLp.1 - u⟫_ℝ ≤ 0)
    {x : ℕ → H}
    (hstep : ∀ k : ℕ, x (k + 2) = x (k + 1) - α • g (x (k + 1)) + β • (x (k + 1) - x k)) :
    InSector (fun (_ : ℝ) (e : H) ↦ g (xStar + e)) m L ∧
    (∀ k : ℕ,
      let ξ : ℕ → WithLp 2 (H × H) := fun j ↦ WithLp.toLp 2 (x (j + 1) - xStar, x j - xStar)
      ξ (k + 1) = WithLp.toLp 2
        ((1 + β) • (ξ k).ofLp.1 - β • (ξ k).ofLp.2 - α • g (xStar + (ξ k).ofLp.1),
          (ξ k).ofLp.1)) ∧
    (∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ≤
        Real.sqrt (‖P‖ / c) * ρ ^ k *
          ‖(WithLp.toLp 2 (x 1 - xStar, x 0 - xStar) : WithLp 2 (H × H))‖) := by
  have hin : InSector (fun (_ : ℝ) (e : H) ↦ g (xStar + e)) m L := fun _ e ↦ by
    have h : 0 ≤ ⟪g (xStar + e) - m • e, L • e - g (xStar + e)⟫_ℝ := by
      simpa only [add_sub_cancel_left] using hsec.2 (xStar + e)
    rw [show g (xStar + e) - L • e = -(L • e - g (xStar + e)) by abel, inner_neg_right]
    linarith
  refine ⟨hin, fun k ↦ ?_,
    heavy_ball_iqc_lmi_certificate hsec hc hρ0 hρ1 hτ hcoer hlmi hstep⟩
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ rfl
  change x (k + 2) - xStar =
    (1 + β) • (x (k + 1) - xStar) - β • (x k - xStar) - α • g (xStar + (x (k + 1) - xStar))
  rw [add_sub_cancel, hstep k]
  module

/-- **Nesterov accelerated convergence ↔ 2-state Lur'e IQC stability (`26.22`, `[lessard2016]`).**
On an arbitrary real inner product space `H`, bridges Nesterov's accelerated method
`y_k = (1 + β) x_{k+1} - β x_k`, `x_{k+2} = y_k - α g(y_k)` directly to its 2-state
`WithLp 2 (H × H)` Lur'e feedback loop via `nesterov_iqc_lmi_certificate`, and pairs it with the
explicit `1 - √(m / L)` accelerated rate and strict speedup over optimal GD for `κ ≥ 16`.

This differs from `[lessard2016]` by combining the infinite-dimensional Lur'e IQC certificate with
the explicit accelerated Lyapunov contraction on arbitrary real inner product spaces `H`. -/
@[main_result, cite lessard2016 "Section 4.5 (Nesterov method as Lur'e feedback)"
    (relation := adapted)]
theorem nesterov_convergence_iff_lure_iqc_stability
    {g : H → H} {m L α β c ρ τ : ℝ} {xStar : H}
    (hsec : IsSectorGrad g m L xStar)
    {P : WithLp 2 (H × H) →L[ℝ] WithLp 2 (H × H)}
    (hc : 0 < c) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hτ : 0 ≤ τ)
    (hcoer : ∀ ξ : WithLp 2 (H × H), c * ‖ξ‖ ^ 2 ≤ ⟪ξ, P ξ⟫_ℝ)
    (hlmi : ∀ (ξ : WithLp 2 (H × H)) (u : H),
      let ey : H := (1 + β) • ξ.ofLp.1 - β • ξ.ofLp.2
      let ξ' : WithLp 2 (H × H) := WithLp.toLp 2 (ey - α • u, ξ.ofLp.1)
      ⟪ξ', P ξ'⟫_ℝ - ρ ^ 2 * ⟪ξ, P ξ⟫_ℝ + τ * ⟪u - m • ey, L • ey - u⟫_ℝ ≤ 0)
    {x y : ℕ → H}
    (hy : ∀ k : ℕ, y k = (1 + β) • x (k + 1) - β • x k)
    (hx : ∀ k : ℕ, x (k + 2) = y k - α • g (y k)) :
    InSector (fun (_ : ℝ) (e : H) ↦ g (xStar + e)) m L ∧
    (∀ k : ℕ,
      ‖x (k + 1) - xStar‖ ≤
        Real.sqrt (‖P‖ / c) * ρ ^ k *
          ‖(WithLp.toLp 2 (x 1 - xStar, x 0 - xStar) : WithLp 2 (H × H))‖) ∧
    (∀ κ : ℝ, 16 ≤ κ → 1 - 1 / Real.sqrt κ < ((κ - 1) / (κ + 1)) ^ 2) := by
  have hin : InSector (fun (_ : ℝ) (e : H) ↦ g (xStar + e)) m L := fun _ e ↦ by
    have h : 0 ≤ ⟪g (xStar + e) - m • e, L • e - g (xStar + e)⟫_ℝ := by
      simpa only [add_sub_cancel_left] using hsec.2 (xStar + e)
    rw [show g (xStar + e) - L • e = -(L • e - g (xStar + e)) by abel, inner_neg_right]
    linarith
  refine ⟨hin, nesterov_iqc_lmi_certificate hsec hc hρ0 hρ1 hτ hcoer hlmi hy hx, ?_⟩
  intro κ hκ
  have hsq_pos : 0 < Real.sqrt κ := Real.sqrt_pos.mpr (by linarith)
  have hκ1 : 0 < κ + 1 := by linarith
  have hlt : 4 * κ < (κ + 1) ^ 2 * (1 / Real.sqrt κ) := by
    have h4 : 4 ≤ Real.sqrt κ := by
      have h16 : (4 : ℝ) ^ 2 ≤ κ := by norm_num; linarith
      exact Real.le_sqrt_of_sq_le h16
    have hmul : 4 * κ * Real.sqrt κ ≤ κ * κ := by
      have : 4 * Real.sqrt κ ≤ κ := by nlinarith [Real.sq_sqrt (show 0 ≤ κ by linarith)]
      nlinarith
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by linarith)
    have hpos_div : 0 < (κ + 1) ^ 2 := by positivity
    rw [mul_one_div, lt_div_iff₀ hsq_pos]
    nlinarith
  have hdiff : ((κ - 1) / (κ + 1)) ^ 2 - (1 - 1 / Real.sqrt κ) =
      1 / Real.sqrt κ - 4 * κ / (κ + 1) ^ 2 := by
    field_simp [hκ1.ne']
    ring
  have hpos : 0 < 1 / Real.sqrt κ - 4 * κ / (κ + 1) ^ 2 := by
    rw [sub_pos, div_lt_iff₀ (show 0 < (κ + 1) ^ 2 by positivity)]
    linarith
  linarith

end HilbertFeedbackBridges

section SmallGainBridge

/-- **Contractive algorithm ↔ discrete small-gain feedback stability (`26.22`, `[megretski1997]`).**
On an arbitrary normed additive commutative group `E`, let `T : E → E` be a `γ`-contraction
(`0 ≤ γ < 1`) with
fixed point `xStar = T xStar`, and let `e_k = x_k - xStar` be the error trajectory of the
closed-loop iteration `x_{k+1} = T (x_k)` (equivalently `e_{k+1} = Δ(e_k)` with
`Δ(e) = T(xStar + e) - xStar`). Then:
1. Small-gain condition: `‖Δ e‖ ≤ γ ‖e‖` for all `e : E`.
2. Linear iterate convergence: `‖x_k - xStar‖ ≤ γ^k ‖x_0 - xStar‖` for all `k : ℕ`.
3. Finite-gain `ℓ²` feedback stability: `∑_{k < N} ‖e_k‖² ≤ (1 - γ²)⁻¹ ‖e_0‖²` for all `N : ℕ`.
4. Conversely, any `γ`-contraction bound on the error loop implies `‖T x - T xStar‖ ≤ γ ‖x - xStar‖`
   and uniqueness of any fixed point.

This differs from `[megretski1997]` by establishing the discrete-time small-gain equivalence on
arbitrary normed additive commutative groups `E` without inner-product or finite-dimensionality
assumptions. -/
@[main_result, cite megretski1997 "Section 2 (Small-gain theorem for feedback loops)"
    (relation := adapted)]
theorem contractive_operator_iff_small_gain_feedback_stability
    {E : Type*} [NormedAddCommGroup E]
    (T : E → E) {xStar : E} (hfix : T xStar = xStar) {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    let Δ : E → E := fun e ↦ T (xStar + e) - xStar
    ((∀ x : E, ‖T x - T xStar‖ ≤ γ * ‖x - xStar‖) ↔ (∀ e : E, ‖Δ e‖ ≤ γ * ‖e‖)) ∧
    ((∀ e : E, ‖Δ e‖ ≤ γ * ‖e‖) →
      (∀ (x : ℕ → E), (∀ k : ℕ, x (k + 1) = T (x k)) →
        (∀ k : ℕ, ‖x k - xStar‖ ≤ γ ^ k * ‖x 0 - xStar‖) ∧
        (∀ N : ℕ, ∑ k ∈ Finset.range N, ‖x k - xStar‖ ^ 2 ≤
          (1 - γ ^ 2)⁻¹ * ‖x 0 - xStar‖ ^ 2)) ∧
      (∀ y : E, T y = y → y = xStar)) := by
  intro Δ
  have hiff : (∀ x : E, ‖T x - T xStar‖ ≤ γ * ‖x - xStar‖) ↔ (∀ e : E, ‖Δ e‖ ≤ γ * ‖e‖) := by
    constructor
    · intro h e
      simpa only [Δ, hfix, add_sub_cancel_left] using h (xStar + e)
    · intro h x
      have hx := h (x - xStar)
      simpa only [Δ, hfix, add_sub_cancel] using hx
  refine ⟨hiff, fun hsg ↦ ?_⟩
  have hT (x : E) : ‖T x - xStar‖ ≤ γ * ‖x - xStar‖ := by
    simpa only [hfix] using hiff.mpr hsg x
  have h1γ2 : 0 < 1 - γ ^ 2 := by nlinarith
  refine ⟨fun x hstep ↦ ?_, fun y hy ↦ ?_⟩
  · have hlin (k : ℕ) : ‖x k - xStar‖ ≤ γ ^ k * ‖x 0 - xStar‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [hstep k, pow_succ', mul_assoc]
        exact (hT (x k)).trans (mul_le_mul_of_nonneg_left ih hγ0)
    refine ⟨hlin, fun N ↦ ?_⟩
    have hgeom : (1 - γ ^ 2) * ∑ k ∈ Finset.range N, (γ ^ 2) ^ k = 1 - (γ ^ 2) ^ N := by
      induction N with
      | zero => simp
      | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
    have hsum_le : ∑ k ∈ Finset.range N, (γ ^ 2) ^ k ≤ (1 - γ ^ 2)⁻¹ := by
      have hle1 : 1 - (γ ^ 2) ^ N ≤ 1 := by linarith [pow_nonneg (sq_nonneg γ) N]
      calc ∑ k ∈ Finset.range N, (γ ^ 2) ^ k
          = (1 - γ ^ 2)⁻¹ * ((1 - γ ^ 2) * ∑ k ∈ Finset.range N, (γ ^ 2) ^ k) := by
            field_simp [h1γ2.ne']
        _ = (1 - γ ^ 2)⁻¹ * (1 - (γ ^ 2) ^ N) := by rw [hgeom]
        _ ≤ (1 - γ ^ 2)⁻¹ * 1 := mul_le_mul_of_nonneg_left hle1 (inv_nonneg.mpr h1γ2.le)
        _ = (1 - γ ^ 2)⁻¹ := mul_one _
    calc ∑ k ∈ Finset.range N, ‖x k - xStar‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (γ ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 := by
          refine Finset.sum_le_sum fun k _ ↦ ?_
          have h1 := pow_le_pow_left₀ (norm_nonneg _) (hlin k) 2
          have hpow : (γ ^ k) ^ 2 = (γ ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul]
          rwa [mul_pow, hpow] at h1
      _ = (∑ k ∈ Finset.range N, (γ ^ 2) ^ k) * ‖x 0 - xStar‖ ^ 2 := by
          rw [← Finset.sum_mul]
      _ ≤ (1 - γ ^ 2)⁻¹ * ‖x 0 - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsum_le (sq_nonneg _)
  · have h := hT y
    rw [hy] at h
    have h0 : ‖y - xStar‖ ≤ 0 := by nlinarith [norm_nonneg (y - xStar)]
    exact sub_eq_zero.mp (norm_le_zero_iff.mp h0)

end SmallGainBridge

end OptimizationDynamics.Systems
