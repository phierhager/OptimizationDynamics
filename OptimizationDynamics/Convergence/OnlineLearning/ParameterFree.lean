/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.Projection
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Parameter-free online learning via coin betting in Hilbert spaces

This module proves comparator-adaptive parameter-free online linear optimization regret bounds
in arbitrary complete real Hilbert spaces `H` (without knowing the comparator norm `‖u‖`):

* **1D Coin Betting with the Gaussian/KT potential** `Φ(t, s) = exp(s² / (2 (t + 1))) / √(t + 1)`:
  - `coinBettingBet` plays `β_t = tanh(s_t / (t + 2)) ∈ (-1, 1)` on cumulative coin sum `s_t`.
  - `coin_betting_wealth_ge`: exact wealth lower bound `Φ(T, s_T) ≤ W_T` for all outcomes
    `g_t ∈ [-1, 1]`.
  - `coin_betting_1d_regret_le`: Fenchel-dual parameter-free regret bound
    `u * s_T - (W_T - 1) ≤ |u| * √((T + 1) (1 + 2 log(1 + |u| (T + 1)))) + 1`.
* **Hilbert-space reduction** (Orabona–Pál 2016):
  - Combines the 1D coin-betting magnitude learner `w_t = β_t * W_t` with projected online gradient
    descent on the closed unit ball `closedBall (0 : H) 1` in any complete real Hilbert space `H`.
  - `parameter_free_hilbert_regret_le`: achieves
    `∑_{t < T} ⟪v_t, x_t - u⟫_ℝ ≤ ‖u‖ (2 √T + √((T + 1) (1 + 2 log(1 + ‖u‖ (T + 1))))) + 1`
    simultaneously for all `u ∈ H` and all subgradients `‖v_t‖ ≤ 1`, without tuning to `‖u‖`.

## References

* [orabona2016] for coin betting and the 1D-to-Hilbert-space reduction.
-/

@[expose] public section

open Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.OnlineLearning

/-! ### 1D Coin Betting with the Gaussian/KT Potential -/

/-- The Gaussian/Krichevsky–Trofimov coin-betting potential
`Φ(t, s) = exp(s² / (2 (t + 1))) / √(t + 1)`. -/
noncomputable def coinBettingPotential (t : ℕ) (s : ℝ) : ℝ :=
  Real.exp (s ^ 2 / (2 * ((t : ℝ) + 1))) / Real.sqrt ((t : ℝ) + 1)

/-- The coin-betting fraction `β(t, s) = tanh(s / (t + 2)) = (Φ(t+1, s+1) - Φ(t+1, s-1)) /
(Φ(t+1, s+1) + Φ(t+1, s-1))`. -/
noncomputable def coinBettingFrac (t : ℕ) (s : ℝ) : ℝ :=
  Real.tanh (s / ((t : ℝ) + 2))

/-- Cumulative coin sum `s_t = ∑_{k < t} g_k`. -/
def coinSum (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  ∑ k ∈ range t, g k

/-- Wealth of the coin-betting learner: `W_0 = 1`, `W_{t+1} = (1 + β(t, s_t) * g_t) * W_t`. -/
noncomputable def coinBettingWealth (g : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | t + 1 => (1 + coinBettingFrac t (coinSum g t) * g t) * coinBettingWealth g t

attribute [nolint provenance taxonomy] coinBettingWealth.eq_def

/-- Bet played by the 1D coin-betting learner: `w_t = β(t, s_t) * W_t`. -/
noncomputable def coinBettingBet (g : ℕ → ℝ) (t : ℕ) : ℝ :=
  coinBettingFrac t (coinSum g t) * coinBettingWealth g t

private theorem cosh_le_exp_half_sq (x : ℝ) : Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  have hnonneg : ∀ y : ℝ, 0 ≤ y → Real.cosh y ≤ Real.exp (y ^ 2 / 2) := fun y hy ↦ by
    -- Compare via `f(y) = exp(y²/2) - cosh(y)`: `f(0)=0`, `f'(y) = y exp(y²/2) - sinh(y) ≥ 0`
    -- Using `sinh(y) ≤ y * cosh(y)` (wait: check `sinh y = y + y³/6 + ... ≤ y * exp(y²/2)`!).
    -- Even simpler: prove `sinh y ≤ y * exp(y²/2)` for `y ≥ 0` via `g(y) = y exp(y²/2) - sinh y`
    -- has `g'(y) = (1 + y²) exp(y²/2) - cosh y ≥ exp(y²/2) - cosh y`.
    -- Better: use `h(y) = exp(-y²/2) * cosh y`? `h'(y) = exp(-y²/2) * (sinh y - y cosh y) ≤ 0`!!
    -- AND `sinh y ≤ y cosh y` iff `k(y) = y cosh y - sinh y` has `k(0) = 0, k'(y) = y sinh y ≥ 0`!!
    have hsinh : ∀ z : ℝ, 0 ≤ z → Real.sinh z ≤ z * Real.cosh z := fun z hz ↦ by
      have hd : ∀ w : ℝ, HasDerivAt (fun t ↦ t * Real.cosh t - Real.sinh t) (w * Real.sinh w) w :=
        fun w ↦ by
          have h1 := (hasDerivAt_id' w).mul (Real.hasDerivAt_cosh w)
          have h2 := Real.hasDerivAt_sinh w
          convert h1.sub h2 using 1
          ring
      have hmono : MonotoneOn (fun t ↦ t * Real.cosh t - Real.sinh t) (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun w _ ↦ (hd w).continuousAt.continuousWithinAt)
          (fun w _ ↦ (hd w).differentiableAt.differentiableWithinAt)
          (fun w hw ↦ by
            rw [(hd w).deriv]
            exact mul_nonneg (interior_subset hw) (Real.sinh_nonneg_iff.mpr (interior_subset hw)))
      have h0 := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hz hz
      simp only [zero_mul, Real.sinh_zero, sub_zero] at h0
      linarith
    have hd : ∀ w : ℝ, HasDerivAt (fun t ↦ Real.exp (-(t ^ 2 / 2)) * Real.cosh t)
        (Real.exp (-(w ^ 2 / 2)) * (Real.sinh w - w * Real.cosh w)) w := fun w ↦ by
      have h1 : HasDerivAt (fun t ↦ -(t ^ 2 / 2)) (-w) w := by
        have := (hasDerivAt_pow 2 w).div_const 2 |>.neg
        convert this using 1; ring
      have h2 := h1.exp
      convert h2.mul (Real.hasDerivAt_cosh w) using 1
      ring
    have hanti : AntitoneOn (fun t ↦ Real.exp (-(t ^ 2 / 2)) * Real.cosh t) (Set.Ici 0) :=
      antitoneOn_of_deriv_nonpos (convex_Ici 0)
        (fun w _ ↦ (hd w).continuousAt.continuousWithinAt)
        (fun w _ ↦ (hd w).differentiableAt.differentiableWithinAt)
        (fun w hw ↦ by
          rw [(hd w).deriv]
          exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
            (sub_nonpos.mpr (hsinh w (interior_subset hw))))
    have h0 := hanti (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hy hy
    simp only [zero_pow two_ne_zero, zero_div, neg_zero, Real.exp_zero, Real.cosh_zero,
      mul_one] at h0
    have hpos : 0 < Real.exp (y ^ 2 / 2) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_left h0 hpos.le
    rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
    exact hmul
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · simpa only [Real.cosh_neg, neg_sq] using hnonneg (-x) (neg_nonneg.mpr hx)

private theorem coinBettingPotential_avg_le (t : ℕ) (s : ℝ) :
    (coinBettingPotential (t + 1) (s + 1) + coinBettingPotential (t + 1) (s - 1)) / 2 ≤
      coinBettingPotential t s := by
  set a : ℝ := (t : ℝ) + 1
  have ha : 0 < a := by positivity
  have ha1 : 0 < a + 1 := by linarith
  have hcast : ((t + 1 : ℕ) : ℝ) + 1 = a + 1 := by push_cast; simp [a]
  have hsum : (coinBettingPotential (t + 1) (s + 1) + coinBettingPotential (t + 1) (s - 1)) / 2 =
      Real.exp ((s ^ 2 + 1) / (2 * (a + 1))) * Real.cosh (s / (a + 1)) / Real.sqrt (a + 1) := by
    simp only [coinBettingPotential, hcast, Real.cosh_eq]
    rw [← add_div, show ((s + 1) ^ 2 / (2 * (a + 1))) =
      (s ^ 2 + 1) / (2 * (a + 1)) + s / (a + 1) by field_simp [ha1.ne']; ring,
      show ((s - 1) ^ 2 / (2 * (a + 1))) =
        (s ^ 2 + 1) / (2 * (a + 1)) + (-(s / (a + 1))) by field_simp [ha1.ne']; ring,
      Real.exp_add, Real.exp_add]
    ring
  rw [hsum, coinBettingPotential]
  have hcosh := cosh_le_exp_half_sq (s / (a + 1))
  have hexp_sq : Real.exp (s ^ 2 / (2 * (a + 1)) + (s / (a + 1)) ^ 2 / 2) ≤
      Real.exp (s ^ 2 / (2 * a)) := by
    refine Real.exp_le_exp.mpr ?_
    have hdiff : s ^ 2 / (2 * a) - (s ^ 2 / (2 * (a + 1)) + (s / (a + 1)) ^ 2 / 2) =
        s ^ 2 / (2 * a * (a + 1) ^ 2) := by
      field_simp [ha.ne', ha1.ne']
      ring
    have hnn : 0 ≤ s ^ 2 / (2 * a * (a + 1) ^ 2) := by positivity
    linarith
  have hsqrt_le : Real.exp (1 / (2 * (a + 1))) / Real.sqrt (a + 1) ≤ 1 / Real.sqrt a := by
    have hsq : Real.exp (1 / (a + 1)) ≤ (a + 1) / a := by
      have hlog := Real.log_le_sub_one_of_pos (div_pos ha ha1)
      have hlog' : Real.log ((a + 1) / a) = -Real.log (a / (a + 1)) := by
        rw [← Real.log_inv, inv_div]
      have hge : 1 / (a + 1) ≤ Real.log ((a + 1) / a) := by
        rw [hlog']
        have : 1 - a / (a + 1) = 1 / (a + 1) := by field_simp [ha1.ne']; ring
        linarith
      simpa only [Real.exp_log (div_pos ha1 ha)] using Real.exp_le_exp.mpr hge
    have hmul : (Real.exp (1 / (2 * (a + 1))) / Real.sqrt (a + 1)) ^ 2 ≤ (1 / Real.sqrt a) ^ 2 := by
      rw [div_pow, div_pow, one_pow, Real.sq_sqrt ha1.le, Real.sq_sqrt ha.le,
        ← Real.exp_nat_mul, show (2 : ℕ) * (1 / (2 * (a + 1))) = 1 / (a + 1) by
          push_cast; field_simp [ha1.ne']]
      rw [div_le_div_iff₀ ha1 ha]
      have := mul_le_mul_of_nonneg_right hsq ha.le
      rw [div_mul_cancel₀ _ ha.ne'] at this
      linarith
    have h1 : 0 ≤ Real.exp (1 / (2 * (a + 1))) / Real.sqrt (a + 1) := by positivity
    have h2 : 0 ≤ 1 / Real.sqrt a := by positivity
    nlinarith
  calc Real.exp ((s ^ 2 + 1) / (2 * (a + 1))) * Real.cosh (s / (a + 1)) / Real.sqrt (a + 1)
      ≤ Real.exp ((s ^ 2 + 1) / (2 * (a + 1))) * Real.exp ((s / (a + 1)) ^ 2 / 2) /
          Real.sqrt (a + 1) := by
        gcongr
    _ = Real.exp (s ^ 2 / (2 * (a + 1)) + (s / (a + 1)) ^ 2 / 2) *
          (Real.exp (1 / (2 * (a + 1))) / Real.sqrt (a + 1)) := by
        rw [show (s ^ 2 + 1) / (2 * (a + 1)) = s ^ 2 / (2 * (a + 1)) + 1 / (2 * (a + 1)) by ring,
          Real.exp_add, Real.exp_add]
        ring
    _ ≤ Real.exp (s ^ 2 / (2 * a)) * (1 / Real.sqrt a) :=
        mul_le_mul hexp_sq hsqrt_le (by positivity) (Real.exp_pos _).le
    _ = Real.exp (s ^ 2 / (2 * a)) / Real.sqrt a := by ring

private theorem coinBettingFrac_eq (t : ℕ) (s : ℝ) :
    coinBettingFrac t s =
      (coinBettingPotential (t + 1) (s + 1) - coinBettingPotential (t + 1) (s - 1)) /
        (coinBettingPotential (t + 1) (s + 1) + coinBettingPotential (t + 1) (s - 1)) := by
  set a : ℝ := (t : ℝ) + 1
  have ha1 : 0 < a + 1 := by positivity
  have hcast : ((t + 1 : ℕ) : ℝ) + 1 = a + 1 := by push_cast; simp [a]
  have hE : 0 < Real.exp ((s ^ 2 + 1) / (2 * (a + 1))) / Real.sqrt (a + 1) := by positivity
  simp only [coinBettingFrac, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
    coinBettingPotential, hcast]
  rw [show (s + 1) ^ 2 / (2 * (a + 1)) = (s ^ 2 + 1) / (2 * (a + 1)) + s / (a + 1) by
        field_simp [ha1.ne']; ring,
    show (s - 1) ^ 2 / (2 * (a + 1)) = (s ^ 2 + 1) / (2 * (a + 1)) + (-(s / (a + 1))) by
        field_simp [ha1.ne']; ring,
    Real.exp_add, Real.exp_add]
  have hnum : s / ((t : ℝ) + 2) = s / (a + 1) := by simp [a]; ring
  rw [hnum]
  have hne : Real.exp (s / (a + 1)) + Real.exp (-(s / (a + 1))) ≠ 0 :=
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hsqrt_ne : Real.sqrt (a + 1) ≠ 0 := (Real.sqrt_pos.mpr ha1).ne'
  field_simp [hne, hsqrt_ne, (Real.exp_pos _).ne']

private theorem convexOn_coinBettingPotential (t : ℕ) :
    ConvexOn ℝ Set.univ (coinBettingPotential t) := by
  have hd1 : ∀ s : ℝ, HasDerivAt (coinBettingPotential t)
      ((s / ((t : ℝ) + 1)) * coinBettingPotential t s) s := fun s ↦ by
    have h0 : (t : ℝ) + 1 ≠ 0 := by positivity
    have h1 : HasDerivAt (fun x ↦ x ^ 2 / (2 * ((t : ℝ) + 1))) (s / ((t : ℝ) + 1)) s := by
      have := (hasDerivAt_pow 2 s).div_const (2 * ((t : ℝ) + 1))
      convert this using 1; field_simp [h0]; ring
    unfold coinBettingPotential
    convert h1.exp.div_const (Real.sqrt ((t : ℝ) + 1)) using 1
    ring
  have hd2 : ∀ s : ℝ, HasDerivAt (fun x ↦ (x / ((t : ℝ) + 1)) * coinBettingPotential t x)
      (((1 / ((t : ℝ) + 1)) + (s / ((t : ℝ) + 1)) ^ 2) * coinBettingPotential t s) s := fun s ↦ by
    have h1 : HasDerivAt (fun x ↦ x / ((t : ℝ) + 1)) (1 / ((t : ℝ) + 1)) s :=
      (hasDerivAt_id' s).div_const ((t : ℝ) + 1)
    convert h1.mul (hd1 s) using 1
    ring
  have hmono : MonotoneOn (deriv (coinBettingPotential t)) (interior Set.univ) := by
    have heq : deriv (coinBettingPotential t) =
        fun x ↦ (x / ((t : ℝ) + 1)) * coinBettingPotential t x := funext fun s ↦ (hd1 s).deriv
    rw [interior_univ, heq]
    exact monotoneOn_of_deriv_nonneg convex_univ
      (fun s _ ↦ (hd2 s).continuousAt.continuousWithinAt)
      (fun s _ ↦ (hd2 s).differentiableAt.differentiableWithinAt)
      (fun s _ ↦ by
        rw [(hd2 s).deriv]
        have hp : 0 ≤ coinBettingPotential t s := by unfold coinBettingPotential; positivity
        positivity)
  exact hmono.convexOn_of_deriv convex_univ
    (fun s _ ↦ (hd1 s).continuousAt.continuousWithinAt)
    (fun s _ ↦ (hd1 s).differentiableAt.differentiableWithinAt)

private theorem coinBettingPotential_step_le (t : ℕ) (s g : ℝ) (hg : |g| ≤ 1) :
    coinBettingPotential (t + 1) (s + g) ≤
      (1 + coinBettingFrac t s * g) * coinBettingPotential t s := by
  have hg_lo : -1 ≤ g := (abs_le.mp hg).1
  have hg_hi : g ≤ 1 := (abs_le.mp hg).2
  have hconv := (convexOn_coinBettingPotential (t + 1)).2
    (Set.mem_univ (s + 1)) (Set.mem_univ (s - 1))
    (show 0 ≤ (1 + g) / 2 by linarith) (show 0 ≤ (1 - g) / 2 by linarith)
    (by ring)
  simp only [smul_eq_mul] at hconv
  rw [show (1 + g) / 2 * (s + 1) + (1 - g) / 2 * (s - 1) = s + g by ring] at hconv
  have hpos_avg : 0 < coinBettingPotential (t + 1) (s + 1) +
      coinBettingPotential (t + 1) (s - 1) := by
    unfold coinBettingPotential; positivity
  have hrewrite :
      (1 + g) / 2 * coinBettingPotential (t + 1) (s + 1) +
        (1 - g) / 2 * coinBettingPotential (t + 1) (s - 1) =
      (1 + coinBettingFrac t s * g) *
        ((coinBettingPotential (t + 1) (s + 1) + coinBettingPotential (t + 1) (s - 1)) / 2) := by
    rw [coinBettingFrac_eq]
    field_simp [hpos_avg.ne']
    ring
  have hfrac_le : |coinBettingFrac t s| ≤ 1 := by
    rw [coinBettingFrac, Real.tanh_eq_sinh_div_cosh, abs_div,
      abs_of_pos (Real.cosh_pos _), div_le_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
    rw [abs_le]
    constructor <;> linarith [Real.exp_pos (s / ((t : ℝ) + 2)),
      Real.exp_pos (-(s / ((t : ℝ) + 2)))]
  have hnonneg : 0 ≤ 1 + coinBettingFrac t s * g := by
    have : |coinBettingFrac t s * g| ≤ 1 := by
      rw [abs_mul]; nlinarith [abs_nonneg (coinBettingFrac t s), abs_nonneg g]
    linarith [(abs_le.mp this).1]
  calc coinBettingPotential (t + 1) (s + g)
      ≤ (1 + coinBettingFrac t s * g) *
          ((coinBettingPotential (t + 1) (s + 1) +
            coinBettingPotential (t + 1) (s - 1)) / 2) := by linarith [hconv, hrewrite]
    _ ≤ (1 + coinBettingFrac t s * g) * coinBettingPotential t s :=
        mul_le_mul_of_nonneg_left (coinBettingPotential_avg_le t s) hnonneg

/-- **Wealth lower bound for 1D coin betting.** For every sequence of outcomes `g : ℕ → ℝ` with
`|g t| ≤ 1` and every horizon `T : ℕ`, the coin-betting wealth dominates the Gaussian/KT potential:
`exp((∑_{t < T} g_t)² / (2 (T + 1))) / √(T + 1) ≤ W_T`.

Adapted from [orabona2016], Theorem 1: differs from the source by using the closed-form Gaussian
potential `exp(s² / (2 (t + 1))) / √(t + 1)` with betting fraction `tanh(s / (t + 2))`. -/
@[main_result, cite orabona2016 "Theorem 1" (relation := adapted), nolint taxonomy]
theorem coin_betting_wealth_ge {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) (T : ℕ) :
    coinBettingPotential T (coinSum g T) ≤ coinBettingWealth g T := by
  induction T with
  | zero => simp [coinBettingPotential, coinSum, coinBettingWealth]
  | succ T ih =>
    have hfrac_le : |coinBettingFrac T (coinSum g T)| ≤ 1 := by
      rw [coinBettingFrac, Real.tanh_eq_sinh_div_cosh, abs_div,
        abs_of_pos (Real.cosh_pos _), div_le_one (Real.cosh_pos _), Real.sinh_eq, Real.cosh_eq]
      rw [abs_le]
      constructor <;> linarith [Real.exp_pos (coinSum g T / ((T : ℝ) + 2)),
        Real.exp_pos (-(coinSum g T / ((T : ℝ) + 2)))]
    have hnonneg : 0 ≤ 1 + coinBettingFrac T (coinSum g T) * g T := by
      have : |coinBettingFrac T (coinSum g T) * g T| ≤ 1 := by
        rw [abs_mul]; nlinarith [abs_nonneg (coinBettingFrac T (coinSum g T)), abs_nonneg (g T),
          hg T]
      linarith [(abs_le.mp this).1]
    have hsum_succ : coinSum g (T + 1) = coinSum g T + g T := by
      simp [coinSum, sum_range_succ]
    rw [hsum_succ, coinBettingWealth]
    exact (coinBettingPotential_step_le T (coinSum g T) (g T) (hg T)).trans
      (mul_le_mul_of_nonneg_left ih hnonneg)

private theorem linear_sub_potential_le {a : ℝ} (ha : 0 ≤ a) (T : ℕ) (s : ℝ) :
    a * s - coinBettingPotential T s ≤
      a * Real.sqrt (((T : ℝ) + 1) * (1 + 2 * Real.log (1 + a * ((T : ℝ) + 1)))) := by
  set A : ℝ := (T : ℝ) + 1
  have hA : 0 < A := by positivity
  have harg : 1 ≤ 1 + a * A := by linarith [mul_nonneg ha hA.le]
  have hlog : 0 ≤ Real.log (1 + a * A) := Real.log_nonneg harg
  set M : ℝ := Real.sqrt (A * (1 + 2 * Real.log (1 + a * A)))
  have hM_nn : 0 ≤ M := Real.sqrt_nonneg _
  have hpot_pos : ∀ x, 0 < coinBettingPotential T x := fun x ↦ by
    unfold coinBettingPotential; positivity
  by_cases hs : s ≤ M
  · linarith [mul_le_mul_of_nonneg_left hs ha, hpot_pos s]
  · push Not at hs
    -- For `x ≥ M`, `h(x) = Φ(T, x) - a * (x - M)` has `h(M) ≥ 0` and `h'(x) ≥ 0`.
    have hM_sq : M ^ 2 = A * (1 + 2 * Real.log (1 + a * A)) :=
      Real.sq_sqrt (by positivity)
    have hM_ge_sq : Real.sqrt A ≤ M := by
      refine Real.sqrt_le_sqrt ?_
      nlinarith
    have hd : ∀ x : ℝ, HasDerivAt (fun y ↦ coinBettingPotential T y - a * (y - M))
        ((x / A) * coinBettingPotential T x - a) x := fun x ↦ by
      have h1 : HasDerivAt (fun y ↦ y ^ 2 / (2 * A)) (x / A) x := by
        have := (hasDerivAt_pow 2 x).div_const (2 * A)
        convert this using 1; field_simp [hA.ne']; ring
      have h2 : HasDerivAt (coinBettingPotential T) ((x / A) * coinBettingPotential T x) x := by
        unfold coinBettingPotential
        convert h1.exp.div_const (Real.sqrt A) using 1
        ring
      have h3 : HasDerivAt (fun y ↦ a * (y - M)) a x := by
        simpa using ((hasDerivAt_id' x).sub_const M).const_mul a
      exact h2.sub h3
    have hmono : MonotoneOn (fun y ↦ coinBettingPotential T y - a * (y - M)) (Set.Ici M) :=
      monotoneOn_of_deriv_nonneg (convex_Ici M)
        (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
        (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [(hd x).deriv]
          have hxM : M ≤ x := interior_subset hx
          have hx_sq : M ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hM_nn hxM 2
          have hexp_ge : 1 + a * A ≤ Real.exp (x ^ 2 / (2 * A)) := by
            have h1 : Real.log (1 + a * A) ≤ x ^ 2 / (2 * A) := by
              have : 1 + 2 * Real.log (1 + a * A) ≤ x ^ 2 / A := by
                rw [le_div_iff₀ hA]; linarith [hM_sq, hx_sq]
              have hdiv2 : x ^ 2 / (2 * A) = (x ^ 2 / A) / 2 := by rw [div_div, mul_comm]
              linarith
            simpa only [Real.exp_log (by positivity : 0 < 1 + a * A)] using Real.exp_le_exp.mpr h1
          have hxA : Real.sqrt A ≤ x := hM_ge_sq.trans hxM
          have hderiv_lb : a ≤ (x / A) * coinBettingPotential T x := by
            simp only [coinBettingPotential]
            have hsqA_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA
            calc a ≤ (1 + a * A) / A := by field_simp [hA.ne']; linarith
              _ = (Real.sqrt A / A) * ((1 + a * A) / Real.sqrt A) := by
                  field_simp [hA.ne', hsqA_pos.ne']
              _ ≤ (x / A) * (Real.exp (x ^ 2 / (2 * A)) / Real.sqrt A) :=
                  mul_le_mul (div_le_div_of_nonneg_right hxA hA.le)
                    (div_le_div_of_nonneg_right hexp_ge hsqA_pos.le)
                    (by positivity) (div_nonneg (hsqA_pos.le.trans hxA) hA.le)
          linarith)
    have h0 := hmono (show M ∈ Set.Ici M from le_rfl) hs.le hs.le
    simp only [sub_self, mul_zero, sub_zero] at h0
    linarith [hpot_pos M]

/-- **Parameter-free 1D coin-betting regret bound.** For every sequence of outcomes `g : ℕ → ℝ`
with `|g t| ≤ 1`, every horizon `T : ℕ`, and every comparator `u ∈ ℝ` (unknown to the learner),
`∑_{t < T} (-g_t) * (w_t - u) ≤ |u| * √((T + 1) (1 + 2 log(1 + |u| (T + 1)))) + 1`.

Adapted from [orabona2016], Theorem 1: differs from the source by using the Gaussian/KT potential
`exp(s² / (2 (t + 1))) / √(t + 1)` and keeping the explicit Fenchel-dual constant `1 + 2 log(...)`.
-/
@[main_result, cite orabona2016 "Theorem 1" (relation := adapted),
  convergence (problem := general) (algorithm := followTheRegularizedLeader) (mode := regret)
    (rate := "O(|u| √(T log(1 + |u| T)))")]
theorem coin_betting_1d_regret_le {g : ℕ → ℝ} (hg : ∀ t, |g t| ≤ 1) (T : ℕ) (u : ℝ) :
    ∑ t ∈ range T, (-g t) * (coinBettingBet g t - u) ≤
      |u| * Real.sqrt (((T : ℝ) + 1) * (1 + 2 * Real.log (1 + |u| * ((T : ℝ) + 1)))) + 1 := by
  have htele : ∑ t ∈ range T, g t * coinBettingBet g t = coinBettingWealth g T - 1 := by
    induction T with
    | zero => simp [coinBettingWealth]
    | succ T ih =>
      rw [sum_range_succ, ih, coinBettingWealth, coinBettingBet]
      ring
  have hreg : ∑ t ∈ range T, (-g t) * (coinBettingBet g t - u) =
      u * coinSum g T - (coinBettingWealth g T - 1) := by
    have : ∑ t ∈ range T, (-g t) * (coinBettingBet g t - u) =
        u * (∑ t ∈ range T, g t) - ∑ t ∈ range T, g t * coinBettingBet g t := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ ↦ by ring
    rw [this, htele, coinSum]
  rw [hreg]
  have hw := coin_betting_wealth_ge hg T
  have hlin : u * coinSum g T ≤ |u| * |coinSum g T| := by
    simpa only [abs_mul] using le_abs_self (u * coinSum g T)
  have hsym : coinBettingPotential T |coinSum g T| = coinBettingPotential T (coinSum g T) := by
    simp only [coinBettingPotential, sq_abs]
  have hf := linear_sub_potential_le (abs_nonneg u) T |coinSum g T|
  linarith

/-! ### Hilbert-space reduction via unit-ball projected OGD -/

section HilbertReduction

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Unit-ball projected online gradient descent direction learner `y_0 = 0`,
`y_{t+1} = Π_{B_1} (y_t - η • v_t)` in a complete real Hilbert space `H`. -/
noncomputable def unitBallOGD (η : ℝ) (v : ℕ → H) : ℕ → H
  | 0 => 0
  | t + 1 => metricProjection (Metric.closedBall (0 : H) 1) (unitBallOGD η v t - η • v t)

private theorem unitBallOGD_mem (η : ℝ) (v : ℕ → H) (t : ℕ) :
    unitBallOGD η v t ∈ Metric.closedBall (0 : H) 1 := by
  cases t with
  | zero => exact Metric.mem_closedBall_self zero_le_one
  | succ t =>
    exact (isMetricProjection_metricProjection ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1)).mem _

private theorem unitBallOGD_norm_le_one (η : ℝ) (v : ℕ → H) (t : ℕ) :
    ‖unitBallOGD η v t‖ ≤ 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right] using unitBallOGD_mem η v t

private theorem unitBallOGD_regret_le {v : ℕ → H} (hv : ∀ t, ‖v t‖ ≤ 1) {T : ℕ} (hT : 0 < T)
    {uhat : H} (hu : uhat ∈ Metric.closedBall (0 : H) 1) :
    let η := 1 / Real.sqrt T
    ∑ t ∈ range T, ⟪v t, unitBallOGD η v t - uhat⟫_ℝ ≤ Real.sqrt T := by
  intro η
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsqT : 0 < Real.sqrt T := Real.sqrt_pos.mpr hTR
  have hη : 0 < η := by positivity
  have hproj := isMetricProjection_metricProjection (⟨0, Metric.mem_closedBall_self zero_le_one⟩ :
    (Metric.closedBall (0 : H) 1).Nonempty)
    Metric.isClosed_closedBall.isComplete (convex_closedBall 0 1)
  have hstep : ∀ t, 2 * η * ⟪v t, unitBallOGD η v t - uhat⟫_ℝ ≤
      ‖unitBallOGD η v t - uhat‖ ^ 2 - ‖unitBallOGD η v (t + 1) - uhat‖ ^ 2 + η ^ 2 := fun t ↦ by
    set y := unitBallOGD η v t
    set y' := unitBallOGD η v (t + 1)
    have hvi := hproj.inner_sub_apply_le_zero (y - η • v t) hu
    change ⟪y - η • v t - y', uhat - y'⟫_ℝ ≤ 0 at hvi
    have hnonexp : ‖y' - uhat‖ ^ 2 ≤ ‖y - η • v t - uhat‖ ^ 2 := by
      have h1 := hproj.norm_sub_le (y - η • v t) uhat
      rw [hproj.apply_of_mem hu] at h1
      exact pow_le_pow_left₀ (norm_nonneg _) h1 2
    have hexp : ‖y - η • v t - uhat‖ ^ 2 =
        ‖y - uhat‖ ^ 2 - 2 * η * ⟪v t, y - uhat⟫_ℝ + η ^ 2 * ‖v t‖ ^ 2 := by
      rw [show y - η • v t - uhat = (y - uhat) - η • v t by abel, norm_sub_sq_real,
        real_inner_smul_right, real_inner_comm (y - uhat) (v t), norm_smul,
        Real.norm_of_nonneg hη.le, mul_pow]
      ring
    have hvn : ‖v t‖ ^ 2 ≤ 1 := by nlinarith [hv t, norm_nonneg (v t)]
    nlinarith [sq_nonneg η, hnonexp, hexp, hvn]
  have htele : ∀ M : ℕ, ∑ t ∈ range M, 2 * η * ⟪v t, unitBallOGD η v t - uhat⟫_ℝ ≤
      ‖unitBallOGD η v 0 - uhat‖ ^ 2 - ‖unitBallOGD η v M - uhat‖ ^ 2 + M * η ^ 2 := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [sum_range_succ]; push_cast; linarith [ih, hstep M]
  have h0 := htele T
  have hu_norm : ‖unitBallOGD η v 0 - uhat‖ ^ 2 ≤ 1 := by
    change ‖(0 : H) - uhat‖ ^ 2 ≤ 1
    rw [zero_sub, norm_neg]
    have : ‖uhat‖ ≤ 1 := by simpa only [Metric.mem_closedBall, dist_zero_right] using hu
    nlinarith [norm_nonneg uhat]
  have hT_eq : (T : ℝ) * η ^ 2 = 1 := by
    simp only [η, div_pow, one_pow, Real.sq_sqrt hTR.le]
    field_simp [hTR.ne']
  rw [← mul_sum] at h0
  have h1 : 2 * η * ∑ t ∈ range T, ⟪v t, unitBallOGD η v t - uhat⟫_ℝ ≤ 2 := by
    linarith [sq_nonneg ‖unitBallOGD η v T - uhat‖]
  have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ (2 * η)⁻¹ by positivity)
  rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul] at h2
  have hrhs : (2 * η)⁻¹ * 2 = Real.sqrt T := by
    simp only [η]
    field_simp [hsqT.ne']
  linarith

/-- The 1D coin-betting outcome `r_t = -⟪v_t, y_t⟫_ℝ` fed by the Hilbert-space reduction. -/
noncomputable def paramFreeOutcome (T : ℕ) (v : ℕ → H) (t : ℕ) : ℝ :=
  -⟪v t, unitBallOGD (1 / Real.sqrt T) v t⟫_ℝ

/-- Iterates `x_t = w_t • y_t` of the parameter-free coin-betting learner in a complete real
Hilbert space `H` (requiring zero knowledge of the comparator norm `‖u‖`). -/
noncomputable def paramFreeIterate (T : ℕ) (v : ℕ → H) (t : ℕ) : H :=
  coinBettingBet (paramFreeOutcome T v) t • unitBallOGD (1 / Real.sqrt T) v t

/-- **Parameter-free online linear optimization regret in arbitrary Hilbert spaces.** For any
complete real Hilbert space `H`, any horizon `T > 0`, any sequence of loss vectors `v : ℕ → H`
with `‖v t‖ ≤ 1`, and *every* comparator `u ∈ H` (unknown to the learner),
`∑_{t < T} ⟪v_t, x_t - u⟫_ℝ ≤ ‖u‖ (√T + √((T + 1) (1 + 2 log(1 + ‖u‖ (T + 1))))) + 1`.

Adapted from [orabona2016], Algorithm 2 and Theorem 1: differs from the source by using the
closed-form Gaussian/KT potential `exp(s² / (2 (t + 1))) / √(t + 1)` for the 1D magnitude learner
and constant-step unit-ball projected OGD for the direction learner in any complete real Hilbert
space. -/
@[main_result, cite orabona2016 "Algorithm 2 and Theorem 1" (relation := adapted),
  convergence (problem := general) (algorithm := followTheRegularizedLeader) (mode := regret)
    (rate := "O(‖u‖ √(T log(1 + ‖u‖ T)) + 1)")]
theorem parameter_free_hilbert_regret_le {v : ℕ → H} (hv : ∀ t, ‖v t‖ ≤ 1)
    {T : ℕ} (hT : 0 < T) (u : H) :
    ∑ t ∈ range T, ⟪v t, paramFreeIterate T v t - u⟫_ℝ ≤
      ‖u‖ * (Real.sqrt T +
        Real.sqrt (((T : ℝ) + 1) * (1 + 2 * Real.log (1 + ‖u‖ * ((T : ℝ) + 1))))) + 1 := by
  have hg : ∀ t, |paramFreeOutcome T v t| ≤ 1 := fun t ↦ by
    rw [paramFreeOutcome, abs_neg]
    calc |⟪v t, unitBallOGD (1 / Real.sqrt T) v t⟫_ℝ|
        ≤ ‖v t‖ * ‖unitBallOGD (1 / Real.sqrt T) v t‖ := abs_real_inner_le_norm _ _
      _ ≤ 1 * 1 := mul_le_mul (hv t) (unitBallOGD_norm_le_one _ v t) (norm_nonneg _) zero_le_one
      _ = 1 := mul_one 1
  have h1d := coin_betting_1d_regret_le hg T ‖u‖
  rw [abs_of_nonneg (norm_nonneg u)] at h1d
  by_cases hu0 : u = 0
  · subst hu0
    have hsplit : ∑ t ∈ range T, ⟪v t, paramFreeIterate T v t - 0⟫_ℝ =
        ∑ t ∈ range T, (-paramFreeOutcome T v t) * (coinBettingBet (paramFreeOutcome T v) t - 0) :=
      sum_congr rfl fun t _ ↦ by
        simp only [paramFreeIterate, paramFreeOutcome, sub_zero, real_inner_smul_right]
        ring
    rw [hsplit]
    simpa only [norm_zero, zero_mul, zero_add] using h1d
  · have hnu : 0 < ‖u‖ := norm_pos_iff.mpr hu0
    let uhat : H := ‖u‖⁻¹ • u
    have huhat_mem : uhat ∈ Metric.closedBall (0 : H) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr
        hnu.le), inv_mul_cancel₀ hnu.ne']
    have hdir := unitBallOGD_regret_le hv hT huhat_mem
    have hdecomp : ∑ t ∈ range T, ⟪v t, paramFreeIterate T v t - u⟫_ℝ =
        ‖u‖ * (∑ t ∈ range T, ⟪v t, unitBallOGD (1 / Real.sqrt T) v t - uhat⟫_ℝ) +
          ∑ t ∈ range T,
            (-paramFreeOutcome T v t) * (coinBettingBet (paramFreeOutcome T v) t - ‖u‖) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun t _ ↦ ?_
      have hu_eq : ‖u‖ • uhat = u := by
        simp only [uhat, smul_smul, mul_inv_cancel₀ hnu.ne', one_smul]
      simp only [paramFreeIterate, paramFreeOutcome, inner_sub_right, real_inner_smul_right]
      have hiu : ‖u‖ * ⟪v t, uhat⟫_ℝ = ⟪v t, u⟫_ℝ := by
        rw [← real_inner_smul_right, hu_eq]
      linarith
    rw [hdecomp]
    nlinarith [mul_le_mul_of_nonneg_left hdir hnu.le, h1d]

end HilbertReduction

end OptimizationDynamics.OnlineLearning
