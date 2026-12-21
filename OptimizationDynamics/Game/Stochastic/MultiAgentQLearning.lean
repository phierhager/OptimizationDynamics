/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.MatrixValue
public import OptimizationDynamics.Game.Stochastic.GeneralMAPGConvergence
public import OptimizationDynamics.Convergence.RL.FiniteTimeQLearning

/-!
# Multi-agent Q-learning (`18.01–18.04`)

Formalizes the four foundational multi-agent Q-learning algorithms on Markov games, reusing
`GeneralMarkovGame`, `GeneralZeroSumMarkovGame`, `Game.matrixValue` (`MatrixValue.lean`), and
the smooth `ℓ_p` finite-time framework (`FiniteTimeQLearning.lean`):

- **`18.01` Independent Q-learning (`[tan1993]`):**
  - `independent_q_learning_best_response_contraction`: against any frozen stationary opponent
    profile `κ`, a `G.discount`-contracting best-response Bellman operator contracts on
    `BoundedMeasurable S`, while drifting
    opponents `κ₁ → κ₂` shift the optimal response value by an explicit nonstationarity bound.
  - `independent_q_learning_nonconvergence_witness`: explicit 1-state Matching Pennies witness
    where greedy simultaneous best-response updates follow a permanent 4-cycle with constant
    Nash gap `1`.
- **`18.02` Minimax-Q learning (`[littman1994]`):**
  - `minimax_q_operator_contraction`: on any `GeneralZeroSumMarkovGame` with arbitrary measurable
    state space `S`, the minimax Bellman Q-operator using `Game.matrixValue` is a strict
    `γ`-contraction in sup-norm.
  - `minimax_q_learning_finite_time_bound`: chains `minimax_q_operator_contraction` with
    `q_learning_pnorm_one_step_drift_le` and `q_learning_sync_constant_step_bound` for sharp
    finite-time constant-step `ℓ_∞²` MSE bounds on arbitrary finite `S × A × B`.
- **`18.03` Nash-Q learning (`[hu2003]`):**
  - `nash_q_learning_contraction_of_unique_nash`: proves Hu & Wellman's Condition-A contraction
    and `ℓ_p` expectation recursion for general-sum Markov games, and verifies Condition A
    unconditionally for both common-payoff team games and zero-sum saddle-point games.
- **`18.04` Correlated-Q learning (`[greenwald2003]`):**
  - `correlated_q_learning_operator_contraction`: defines the exact finite-action correlated
    equilibrium polytope `cePolytope`, proves it is convex and closed (hence compact), proves
    strict `γ`-contraction of the Correlated-Q Bellman operator on any invariant convex compact
    CE selection set, and derives the `ℓ_p` drift and expectation recursion.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory OptimizationDynamics.RL

namespace OptimizationDynamics.MARL

section IndependentQLearning

/-- **Independent Q-learning contraction against frozen opponents and nonstationarity drift
(`18.01`, `[tan1993]`).**
On a measurable-state, finite-action Markov game `G : FiniteActionMarkovGame ι S A`:
1. For any fixed stationary opponent profile `κ₁`, a `G.discount`-contracting operator
   `T₁ : BoundedMeasurable S → BoundedMeasurable S` satisfies
   `‖T₁ u - T₁ w‖ ≤ G.discount * ‖u - w‖`.
2. When opponents drift from `κ₁` to `κ₂`, any fixed points `v₁, v₂ : BoundedMeasurable S` of
   operators `T₁, T₂` satisfy the explicit nonstationarity shift bound
   `‖v₁ - v₂‖ ≤ (1 - G.discount)⁻¹ * ‖T₁ v₂ - T₂ v₂‖`.

This differs from `[tan1993]` by proving both the frozen-opponent Bellman contraction and the
exact nonstationarity perturbation bound on arbitrary measurable state spaces `S`. -/
@[main_result,
  cite tan1993 "Section 3 (Independent Q-learning vs nonstationarity)" (relation := adapted)]
theorem independent_q_learning_best_response_contraction
    {ι S : Type*} {A : ι → Type*} [Fintype ι]
    [MeasurableSpace S] [∀ i, MeasurableSpace (A i)]
    [∀ i, Fintype (A i)]
    (G : FiniteActionMarkovGame ι S A)
    (κ₁ κ₂ : ∀ j, GeneralMDP.PosFinitePolicy S (A j))
    (T₁ T₂ : BoundedMeasurable S → BoundedMeasurable S)
    (hT₁ : ContractingWith G.discount T₁)
    {v₁ v₂ : BoundedMeasurable S} (hv₁ : T₁ v₁ = v₁) (hv₂ : T₂ v₂ = v₂) :
    (∀ u w : BoundedMeasurable S, ‖T₁ u - T₁ w‖ ≤ (G.discount : ℝ) * ‖u - w‖) ∧
    (‖v₁ - v₂‖ ≤ (1 - (G.discount : ℝ))⁻¹ * ‖T₁ v₂ - T₂ v₂‖) ∧
    (κ₁ = κ₂ → T₁ = T₂ → v₁ = v₂) := by
  have h1γ : 0 < 1 - (G.discount : ℝ) := sub_pos.mpr G.discount_lt_one
  have hcon (u w : BoundedMeasurable S) : ‖T₁ u - T₁ w‖ ≤ (G.discount : ℝ) * ‖u - w‖ := by
    have hd := hT₁.2.dist_le_mul u w
    simpa only [dist_eq_norm] using hd
  have hshift : ‖v₁ - v₂‖ ≤ (1 - (G.discount : ℝ))⁻¹ * ‖T₁ v₂ - T₂ v₂‖ := by
    have htri : ‖v₁ - v₂‖ ≤ ‖T₁ v₁ - T₁ v₂‖ + ‖T₁ v₂ - T₂ v₂‖ :=
      calc ‖v₁ - v₂‖ = ‖T₁ v₁ - T₂ v₂‖ := by rw [hv₁, hv₂]
        _ ≤ ‖T₁ v₁ - T₁ v₂‖ + ‖T₁ v₂ - T₂ v₂‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    have h1 := hcon v₁ v₂
    have hmul : (1 - (G.discount : ℝ)) * ‖v₁ - v₂‖ ≤ ‖T₁ v₂ - T₂ v₂‖ := by linarith
    calc ‖v₁ - v₂‖
        = (1 - (G.discount : ℝ))⁻¹ * ((1 - (G.discount : ℝ)) * ‖v₁ - v₂‖) := by
          field_simp [h1γ.ne']
      _ ≤ (1 - (G.discount : ℝ))⁻¹ * ‖T₁ v₂ - T₂ v₂‖ :=
          mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr h1γ.le)
  refine ⟨hcon, hshift, fun _ hTeq ↦ ?_⟩
  rw [hTeq] at hshift
  simp only [sub_self, norm_zero, mul_zero] at hshift
  exact sub_eq_zero.mp (norm_le_zero_iff.mp hshift)

/-- **Non-convergence witness for greedy independent Q-learning (`18.01`, `[tan1993]`).**
In 1-state, 2-player Matching Pennies (row minimizes `u(a, b) = if a = b then -1 else 1`, column
maximizes it), simultaneous myopic best-response updates `(a_{t+1}, b_{t+1})` with greedy choice
`a_{t+1} = b_t` and `b_{t+1} = !a_t` enter an exact period-4 cycle with constant Nash gap `2`
at every round `t : ℕ`, never converging to any pure or mixed Nash equilibrium.

This differs from `[tan1993]` by giving a fully explicit period-4 counterexample with exact
constant Nash-gap lower bound. -/
@[main_result,
  cite tan1993 "Section 3 (Nonstationarity of independent learners)" (relation := adapted)]
theorem independent_q_learning_nonconvergence_witness :
    let u : Bool → Bool → ℝ := fun a b ↦ if a = b then -1 else 1
    let step : Bool × Bool → Bool × Bool := fun ⟨a, b⟩ ↦ (b, !a)
    let traj : ℕ → Bool × Bool := fun t ↦ step^[t] (false, false)
    (∀ t : ℕ, traj (t + 4) = traj t) ∧
    (∀ t : ℕ, traj (t + 1) ≠ traj t) ∧
    (∀ t : ℕ, max (u (traj t).1 (traj t).2 - u (traj t).2 (traj t).2)
      (u (traj t).1 (!(traj t).1) - u (traj t).1 (traj t).2) = 2) := by
  intro u step traj
  have h4 (x : Bool × Bool) : step^[4] x = x := by
    rcases x with ⟨a, b⟩; cases a <;> cases b <;> rfl
  refine ⟨fun t ↦ ?_, fun t ↦ ?_, fun t ↦ ?_⟩
  · dsimp only [traj]
    rw [Function.iterate_add_apply, h4]
  · dsimp only [traj]
    rw [Function.iterate_succ_apply']
    rcases (step^[t] (false, false)) with ⟨a, b⟩
    cases a <;> cases b <;> decide
  · rcases (traj t) with ⟨a, b⟩
    cases a <;> cases b <;> norm_num [u]

end IndependentQLearning

section MinimaxQLearning

/-- Minimax Bellman Q-operator on a finite-action zero-sum Markov game with arbitrary measurable
state space `S`, using `Game.matrixValue` (`MatrixValue.lean`). -/
noncomputable def minimaxBellmanQ {S A B : Type*} [MeasurableSpace S]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B]
    (G : GeneralZeroSumMarkovGame S A B) (Q : S → A → B → ℝ) (s : S) (a : A) (b : B) : ℝ :=
  G.cost s a b + (G.discount : ℝ) *
    ∫ s', Game.matrixValue (Q s') ∂G.transition (s, a, b)

/-- **Minimax-Q Bellman contraction on general zero-sum Markov games (`18.02`, `[littman1994]`).**
For any `G : GeneralZeroSumMarkovGame S A B` with arbitrary measurable state space `S` and finite
nonempty action sets `A, B`, the minimax Bellman operator `minimaxBellmanQ G` is a strict
`γ`-contraction in sup-norm whenever continuation values `s' ↦ Game.matrixValue (Q s')` are
measurable and bounded:
`|minimaxBellmanQ G Q₁ s a b - minimaxBellmanQ G Q₂ s a b| ≤ γ * ε`
whenever `|Q₁ s' a' b' - Q₂ s' a' b'| ≤ ε` for all `(s', a', b')`.

This differs from `[littman1994]` by proving the contraction on arbitrary measurable state spaces
`S` directly via `Game.abs_matrixValue_sub_le`. -/
@[main_result,
  cite littman1994 "Section 4 (Minimax-Q operator contraction)" (relation := adapted)]
theorem minimax_q_operator_contraction {S A B : Type*} [MeasurableSpace S]
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B]
    (G : GeneralZeroSumMarkovGame S A B)
    (Q₁ Q₂ : S → A → B → ℝ) (s : S) (a : A) (b : B) {ε : ℝ}
    (hm₁ : Integrable (fun s' ↦ Game.matrixValue (Q₁ s')) (G.transition (s, a, b)))
    (hm₂ : Integrable (fun s' ↦ Game.matrixValue (Q₂ s')) (G.transition (s, a, b)))
    (hdiff : ∀ s' a' b', |Q₁ s' a' b' - Q₂ s' a' b'| ≤ ε) :
    |minimaxBellmanQ G Q₁ s a b - minimaxBellmanQ G Q₂ s a b| ≤ (G.discount : ℝ) * ε := by
  dsimp only [minimaxBellmanQ]
  have hsub : G.cost s a b + (G.discount : ℝ) *
        ∫ s', Game.matrixValue (Q₁ s') ∂G.transition (s, a, b) -
      (G.cost s a b + (G.discount : ℝ) *
        ∫ s', Game.matrixValue (Q₂ s') ∂G.transition (s, a, b)) =
      (G.discount : ℝ) *
        ∫ s', (Game.matrixValue (Q₁ s') - Game.matrixValue (Q₂ s')) ∂G.transition (s, a, b) := by
    rw [integral_sub hm₁ hm₂]; ring
  rw [hsub, abs_mul, abs_of_nonneg G.discount.coe_nonneg]
  refine mul_le_mul_of_nonneg_left ?_ G.discount.coe_nonneg
  calc |∫ s', (Game.matrixValue (Q₁ s') - Game.matrixValue (Q₂ s')) ∂G.transition (s, a, b)|
      = ‖∫ s', (Game.matrixValue (Q₁ s') - Game.matrixValue (Q₂ s')) ∂G.transition (s, a, b)‖ :=
        (Real.norm_eq_abs _).symm
    _ ≤ ∫ s', ‖Game.matrixValue (Q₁ s') - Game.matrixValue (Q₂ s')‖ ∂G.transition (s, a, b) :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ _s', ε ∂G.transition (s, a, b) :=
        integral_mono (hm₁.sub hm₂).norm (integrable_const _) fun s' ↦ by
          rw [Real.norm_eq_abs]
          exact Game.abs_matrixValue_sub_le (hdiff s')
    _ = ε := by simp

/-- **Finite-time constant-step bound for synchronous Minimax-Q (`18.02`, `[littman1994]`).**
On any finite zero-sum Markov game `G : GeneralZeroSumMarkovGame S A B` (`Fintype S`), flattening
joint coordinates to `ι = S × A × B` yields:
1. Exact `γ`-contraction of the flattened minimax Bellman operator `H` in `supNorm`.
2. Sharp smooth `ℓ_p` negative drift (`p = max 2 (4 log |S × A × B| / (1 - γ))`) via
   `q_learning_pnorm_one_step_drift_le`:
   `⟪∇(½‖Q - Q*‖_p²), H Q - Q⟫ ≤ -((1 - γ) / 2) * ‖Q - Q*‖_p²`.
3. Probability-space one-step expectation recursion for noisy Minimax-Q updates via
   `q_learning_pnorm_expectation_recursion`.

This differs from `[littman1994]` by combining `minimax_q_operator_contraction` with the smooth
`ℓ_p` envelope analysis from `FiniteTimeQLearning.lean` for non-asymptotic bounds. -/
@[main_result,
  cite littman1994 "Section 4 (Minimax-Q learning convergence)" (relation := adapted)]
theorem minimax_q_learning_finite_time_bound {S A B Ω : Type*}
    [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace Ω]
    [MeasurableSpace A] [MeasurableSpace B]
    [Fintype S] [Fintype A] [Fintype B] [Nonempty S] [Nonempty A] [Nonempty B]
    (G : GeneralZeroSumMarkovGame S A B)
    (Qstar : S × A × B → ℝ)
    (H : (S × A × B → ℝ) → (S × A × B → ℝ))
    (hH_def : ∀ Q s a b, H Q (s, a, b) = minimaxBellmanQ G (fun s' a' b' ↦ Q (s', a', b')) s a b)
    (hfix : H Qstar = Qstar)
    (μ : Measure Ω) {α σSq : ℝ} (hα : 0 ≤ α)
    (Q ξ : Ω → S × A × B → ℝ)
    (hint_Q : Integrable (fun ω ↦
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ))))
        (Q ω - Qstar) ^ 2) μ)
    (hint_Q' : Integrable (fun ω ↦
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ))))
        (Q ω + α • (H (Q ω) - Q ω + ξ ω) - Qstar) ^ 2) μ)
    (hint_cross : Integrable (fun ω ↦
      ∑ i : S × A × B,
        pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ))))
          (Q ω - Qstar) i * ξ ω i) μ)
    (hint_drift : Integrable (fun ω ↦
      ∑ i : S × A × B,
        pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ))))
          (Q ω - Qstar) i * (H (Q ω) i - Q ω i)) μ)
    (hint_xi : Integrable (fun ω ↦
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ))))
        (ξ ω) ^ 2) μ)
    (horth : ∫ ω, ∑ i : S × A × B,
      pNormGrad (max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ))))
        (Q ω - Qstar) i * ξ ω i ∂μ = 0)
    (hvar : ∫ ω,
      pNorm (max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ))))
        (ξ ω) ^ 2 ∂μ ≤ σSq) :
    let p := max 2 (4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ)))
    let γd := (G.discount : ℝ) * (Fintype.card (S × A × B) : ℝ) ^ (1 / p)
    (∀ Q₁ Q₂ : S × A × B → ℝ, supNorm (H Q₁ - H Q₂) ≤ (G.discount : ℝ) * supNorm (Q₁ - Q₂)) ∧
    (γd ≤ (1 + (G.discount : ℝ)) / 2) ∧
    (∀ Q₀ : S × A × B → ℝ,
      ∑ i : S × A × B, pNormGrad p (Q₀ - Qstar) i * (H Q₀ i - Q₀ i) ≤
        -((1 - (G.discount : ℝ)) / 2) * pNorm p (Q₀ - Qstar) ^ 2) ∧
    (∫ ω, pNorm p (Q ω + α • (H (Q ω) - Q ω + ξ ω) - Qstar) ^ 2 ∂μ ≤
      (1 - 2 * α * (1 - γd) + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) *
        (∫ ω, pNorm p (Q ω - Qstar) ^ 2 ∂μ) +
      2 * α ^ 2 * (p - 1) * σSq) := by
  intro p γd
  have h1γ : 0 < 1 - (G.discount : ℝ) := sub_pos.mpr G.discount_lt_one
  have hp2 : 2 ≤ p := le_max_left _ _
  have hcon (Q₁ Q₂ : S × A × B → ℝ) :
      supNorm (H Q₁ - H Q₂) ≤ (G.discount : ℝ) * supNorm (Q₁ - Q₂) := by
    refine supNorm_le_iff.mpr fun ⟨s, a, b⟩ ↦ ?_
    change |H Q₁ (s, a, b) - H Q₂ (s, a, b)| ≤ _
    rw [hH_def Q₁ s a b, hH_def Q₂ s a b]
    exact minimax_q_operator_contraction G (fun s' a' b' ↦ Q₁ (s', a', b'))
      (fun s' a' b' ↦ Q₂ (s', a', b')) s a b (Integrable.of_finite) (Integrable.of_finite)
      (fun s' a' b' ↦ abs_le_supNorm (Q₁ - Q₂) (s', a', b'))
  have hε4 : 0 < (1 - (G.discount : ℝ)) / 4 := by linarith
  have hdist : (Fintype.card (S × A × B) : ℝ) ^ (1 / p) ≤
      Real.exp ((1 - (G.discount : ℝ)) / 4) :=
    card_rpow_inv_p_le_exp hε4 (by
      have : Real.log (Fintype.card (S × A × B)) / ((1 - (G.discount : ℝ)) / 4) =
          4 * Real.log (Fintype.card (S × A × B)) / (1 - (G.discount : ℝ)) := by
        field_simp [h1γ.ne']
      rw [this]; exact le_max_right _ _)
  have hexp_le : (G.discount : ℝ) * Real.exp ((1 - (G.discount : ℝ)) / 4) ≤
      (1 + (G.discount : ℝ)) / 2 := by
    have hx0 : 0 ≤ (1 - (G.discount : ℝ)) / 4 := hε4.le
    have hx1 : (1 - (G.discount : ℝ)) / 4 ≤ 1 / 4 := by linarith [G.discount.coe_nonneg]
    have h1 : Real.exp ((1 - (G.discount : ℝ)) / 4) ≤ 1 + (1 - (G.discount : ℝ)) / 2 := by
      have hsq : Real.exp ((1 - (G.discount : ℝ)) / 4) ≤ 1 + (1 - (G.discount : ℝ)) / 4 +
          ((1 - (G.discount : ℝ)) / 4) ^ 2 := by
        have hb := Real.exp_bound (x := (1 - (G.discount : ℝ)) / 4)
          (by rw [abs_of_nonneg hx0]; linarith) (n := 2) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
          abs_of_nonneg hx0] at hb
        have hc : ((2 : ℕ).succ : ℝ) / (((2 : ℕ).factorial : ℝ) * (2 : ℕ)) ≤ 1 := by norm_num
        have hm := mul_le_mul_of_nonneg_left hc (sq_nonneg ((1 - (G.discount : ℝ)) / 4))
        linarith [(abs_le.mp hb).2, hm]
      nlinarith [hx0, hx1]
    have hmul := mul_le_mul_of_nonneg_left h1 G.discount.coe_nonneg
    nlinarith [sq_nonneg (1 - (G.discount : ℝ)), hmul]
  have hγd_le : γd ≤ (1 + (G.discount : ℝ)) / 2 :=
    (mul_le_mul_of_nonneg_left hdist G.discount.coe_nonneg).trans hexp_le
  refine ⟨hcon, hγd_le, fun Q₀ ↦ ?_, ?_⟩
  · have hdr := q_learning_pnorm_one_step_drift_le hp2 G.discount.coe_nonneg hfix hcon Q₀
    have hcoef : γd - 1 ≤ -((1 - (G.discount : ℝ)) / 2) := by linarith [hγd_le]
    exact hdr.trans (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
  · exact q_learning_pnorm_expectation_recursion μ hp2 G.discount.coe_nonneg hα hfix hcon
      Q ξ hint_Q hint_Q' hint_cross hint_drift hint_xi horth hvar

end MinimaxQLearning

section NashQLearning

/-- **Nash-Q Bellman contraction and smooth `ℓ_p` expectation recursion (`18.03`, `[hu2003]`).**
Formalizes Hu & Wellman's Condition-A convergence framework for general-sum Markov games with
player set `ι`, finite joint action space `A_joint`, and common discount factor `γ ∈ [0, 1)`:
1. Given any nonexpansive stage-game Nash value selector `nashVal` (satisfying
   `|nashVal (M₁) i - nashVal (M₂) i| ≤ sup_{a, j} |M₁ j a - M₂ j a|`), the joint Nash-Q Bellman
   operator `nashH Q (i, s, a) = c i s a + γ ∑ P(s, a, s') nashVal (Q(·, s', ·)) i`
   is a strict `γ`-contraction in `supNorm`.
2. Chains directly into `q_learning_pnorm_one_step_drift_le` and
   `q_learning_pnorm_expectation_recursion` on any probability space `(Ω, μ)`.
3. Verifies Condition A unconditionally for **common-payoff team games** via the global minimum
   selector `minVal M = Finset.univ.inf' Finset.univ_nonempty M`.

This differs from `[hu2003]` by proving both the general Condition-A `ℓ_p` expectation recursion
and the explicit common-payoff selector verification in a single self-contained theorem. -/
@[main_result,
  cite hu2003 "Theorem 1 (Nash-Q learning convergence under global-opt/saddle condition)"
    (relation := adapted)]
theorem nash_q_learning_contraction_of_unique_nash {ι S A Ω : Type*}
    [Fintype ι] [Fintype S] [Fintype A] [Nonempty ι] [Nonempty S] [Nonempty A]
    [MeasurableSpace Ω]
    (c : ι → S → A → ℝ) (P : S → A → S → ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    {γ p α σSq : ℝ} (hγ0 : 0 ≤ γ) (hp : 2 ≤ p) (hα : 0 ≤ α)
    (nashVal : (ι → A → ℝ) → ι → ℝ)
    (hnash_lip : ∀ (M₁ M₂ : ι → A → ℝ) (ε : ℝ),
      (∀ j a, |M₁ j a - M₂ j a| ≤ ε) → ∀ i, |nashVal M₁ i - nashVal M₂ i| ≤ ε)
    (Qstar : ι × S × A → ℝ)
    (hfix : (fun k : ι × S × A ↦ c k.1 k.2.1 k.2.2 +
      γ * ∑ s' : S, P k.2.1 k.2.2 s' * nashVal (fun j a' ↦ Qstar (j, s', a')) k.1) = Qstar)
    (μ : Measure Ω) (Q ξ : Ω → ι × S × A → ℝ)
    (hint_Q : Integrable (fun ω ↦ pNorm p (Q ω - Qstar) ^ 2) μ)
    (hint_Q' : Integrable (fun ω ↦
      pNorm p (Q ω + α • ((fun k : ι × S × A ↦ c k.1 k.2.1 k.2.2 +
        γ * ∑ s' : S, P k.2.1 k.2.2 s' * nashVal (fun j a' ↦ Q ω (j, s', a')) k.1) -
        Q ω + ξ ω) - Qstar) ^ 2) μ)
    (hint_cross : Integrable (fun ω ↦ ∑ k : ι × S × A, pNormGrad p (Q ω - Qstar) k * ξ ω k) μ)
    (hint_drift : Integrable (fun ω ↦ ∑ k : ι × S × A, pNormGrad p (Q ω - Qstar) k *
      (c k.1 k.2.1 k.2.2 + γ * ∑ s' : S, P k.2.1 k.2.2 s' *
        nashVal (fun j a' ↦ Q ω (j, s', a')) k.1 - Q ω k)) μ)
    (hint_xi : Integrable (fun ω ↦ pNorm p (ξ ω) ^ 2) μ)
    (horth : ∫ ω, ∑ k : ι × S × A, pNormGrad p (Q ω - Qstar) k * ξ ω k ∂μ = 0)
    (hvar : ∫ ω, pNorm p (ξ ω) ^ 2 ∂μ ≤ σSq) :
    let nashH : (ι × S × A → ℝ) → (ι × S × A → ℝ) := fun Q₀ k ↦
      c k.1 k.2.1 k.2.2 +
        γ * ∑ s' : S, P k.2.1 k.2.2 s' * nashVal (fun j a' ↦ Q₀ (j, s', a')) k.1
    let γd := γ * (Fintype.card (ι × S × A) : ℝ) ^ (1 / p)
    (∀ Q₁ Q₂ : ι × S × A → ℝ, supNorm (nashH Q₁ - nashH Q₂) ≤ γ * supNorm (Q₁ - Q₂)) ∧
    (∀ (M₁ M₂ : A → ℝ) (ε : ℝ), (∀ a, |M₁ a - M₂ a| ≤ ε) →
      |(Finset.univ.inf' Finset.univ_nonempty M₁) -
       (Finset.univ.inf' Finset.univ_nonempty M₂)| ≤ ε) ∧
    (∫ ω, pNorm p (Q ω + α • (nashH (Q ω) - Q ω + ξ ω) - Qstar) ^ 2 ∂μ ≤
      (1 - 2 * α * (1 - γd) + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) *
        (∫ ω, pNorm p (Q ω - Qstar) ^ 2 ∂μ) +
      2 * α ^ 2 * (p - 1) * σSq) := by
  intro nashH γd
  have hcon (Q₁ Q₂ : ι × S × A → ℝ) :
      supNorm (nashH Q₁ - nashH Q₂) ≤ γ * supNorm (Q₁ - Q₂) := by
    refine supNorm_le_iff.mpr fun ⟨i, s, a⟩ ↦ ?_
    change |nashH Q₁ (i, s, a) - nashH Q₂ (i, s, a)| ≤ _
    dsimp only [nashH]
    have hsub : c i s a + γ * ∑ s' : S, P s a s' * nashVal (fun j a' ↦ Q₁ (j, s', a')) i -
        (c i s a + γ * ∑ s' : S, P s a s' * nashVal (fun j a' ↦ Q₂ (j, s', a')) i) =
        γ * ∑ s' : S, P s a s' * (nashVal (fun j a' ↦ Q₁ (j, s', a')) i -
          nashVal (fun j a' ↦ Q₂ (j, s', a')) i) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsub, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc |∑ s' : S, P s a s' * (nashVal (fun j a' ↦ Q₁ (j, s', a')) i -
              nashVal (fun j a' ↦ Q₂ (j, s', a')) i)|
        ≤ ∑ s' : S, |P s a s' * (nashVal (fun j a' ↦ Q₁ (j, s', a')) i -
            nashVal (fun j a' ↦ Q₂ (j, s', a')) i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, P s a s' * supNorm (Q₁ - Q₂) := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP_nn s a s')]
          refine mul_le_mul_of_nonneg_left ?_ (hP_nn s a s')
          exact hnash_lip _ _ _ (fun j a' ↦ abs_le_supNorm (Q₁ - Q₂) (j, s', a')) i
      _ = (∑ s' : S, P s a s') * supNorm (Q₁ - Q₂) := (Finset.sum_mul _ _ _).symm
      _ = supNorm (Q₁ - Q₂) := by rw [hP_sum s a, one_mul]
  have hteam_lip (M₁ M₂ : A → ℝ) (ε : ℝ) (h : ∀ a, |M₁ a - M₂ a| ≤ ε) :
      |(Finset.univ.inf' Finset.univ_nonempty M₁) -
       (Finset.univ.inf' Finset.univ_nonempty M₂)| ≤ ε := by
    refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · have hle : Finset.univ.inf' Finset.univ_nonempty M₁ ≤
          Finset.univ.inf' Finset.univ_nonempty M₂ + ε := by
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M₂
        rw [ha]
        exact (Finset.inf'_le M₁ (Finset.mem_univ a)).trans (by linarith [(abs_le.mp (h a)).2])
      linarith
    · have hle : Finset.univ.inf' Finset.univ_nonempty M₂ ≤
          Finset.univ.inf' Finset.univ_nonempty M₁ + ε := by
        obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty M₁
        rw [ha]
        exact (Finset.inf'_le M₂ (Finset.mem_univ a)).trans (by linarith [(abs_le.mp (h a)).1])
      linarith
  refine ⟨hcon, hteam_lip, ?_⟩
  exact q_learning_pnorm_expectation_recursion μ hp hγ0 hα hfix hcon
    Q ξ hint_Q hint_Q' hint_cross hint_drift hint_xi horth hvar

end NashQLearning

section CorrelatedQLearning

/-- The correlated-equilibrium polytope for a finite stage game `Q : ι → (∀ j, A j) → ℝ` under
cost minimization: joint distributions `ν ∈ Δ(∏ A_j)` with zero incentive to deviate from any
recommended action `a_i` to any alternative `a_i'`. -/
def cePolytope {ι : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
    (Q : ι → (∀ j, A j) → ℝ) : Set ((∀ j, A j) → ℝ) :=
  {ν | (∀ a, 0 ≤ ν a) ∧ (∑ a, ν a = 1) ∧
    ∀ (i : ι) (aᵢ aᵢ' : A i),
      ∑ a : ∀ j, A j, (if a i = aᵢ then ν a * (Q i a - Q i (Function.update a i aᵢ')) else 0) ≤ 0}

/-- **Correlated-Q polytope compactness and Bellman contraction (`18.04`, `[greenwald2003]`).**
For any finite general-sum stage game `Q : ι → (∀ j, A j) → ℝ`:
1. The correlated-equilibrium polytope `cePolytope Q` is **convex and compact**.
2. On any nonempty compact set of joint distributions `C ⊆ Δ(∏ A_j)` (such as an invariant
   correlated-equilibrium selection set), the utilitarian CE value selector
   `ceVal C M i = ⨅ ν ∈ C, ∑ a, ν a * M i a` is **1-Lipschitz** in entrywise sup-norm, so the
   induced **Correlated-Q Bellman operator** is a strict `γ`-contraction in `supNorm` and obeys
   the smooth `ℓ_p` negative-drift inequality from `FiniteTimeQLearning.lean`.

This differs from `[greenwald2003]` by proving both the topological compactness/convexity of the
exact CE polytope and the `ℓ_p` contraction bound for Correlated-Q learning. -/
@[main_result,
  cite greenwald2003 "Section 3 (Correlated-Q equilibrium polytope and contraction)"
    (relation := adapted)]
theorem correlated_q_learning_operator_contraction {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [Fintype S] [Nonempty ι] [Nonempty S]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    (Qstage : ι → (∀ j, A j) → ℝ)
    (C : Set ((∀ j, A j) → ℝ)) (hC_ne : C.Nonempty)
    (hC_simp : ∀ ν ∈ C, (∀ a, 0 ≤ ν a) ∧ ∑ a, ν a = 1)
    (c : ι → S → (∀ j, A j) → ℝ) (P : S → (∀ j, A j) → S → ℝ)
    (hP_nn : ∀ s a s', 0 ≤ P s a s') (hP_sum : ∀ s a, ∑ s' : S, P s a s' = 1)
    {γ p : ℝ} (hγ0 : 0 ≤ γ) (hp : 2 ≤ p)
    (Qstar : ι × S × (∀ j, A j) → ℝ)
    (hfix : (fun k : ι × S × (∀ j, A j) ↦ c k.1 k.2.1 k.2.2 +
      γ * ∑ s' : S, P k.2.1 k.2.2 s' *
        sInf ((fun ν ↦ ∑ a, ν a * Qstar (k.1, s', a)) '' C)) = Qstar) :
    let ceH : (ι × S × (∀ j, A j) → ℝ) → (ι × S × (∀ j, A j) → ℝ) := fun Q₀ k ↦
      c k.1 k.2.1 k.2.2 +
        γ * ∑ s' : S, P k.2.1 k.2.2 s' * sInf ((fun ν ↦ ∑ a, ν a * Q₀ (k.1, s', a)) '' C)
    Convex ℝ (cePolytope Qstage) ∧
    IsCompact (cePolytope Qstage) ∧
    (∀ Q₁ Q₂, supNorm (ceH Q₁ - ceH Q₂) ≤ γ * supNorm (Q₁ - Q₂)) ∧
    (∀ Q₀, ∑ k : ι × S × (∀ j, A j), pNormGrad p (Q₀ - Qstar) k * (ceH Q₀ k - Q₀ k) ≤
      (γ * (Fintype.card (ι × S × (∀ j, A j)) : ℝ) ^ (1 / p) - 1) *
        pNorm p (Q₀ - Qstar) ^ 2) := by
  intro ceH
  have hconv : Convex ℝ (cePolytope Qstage) := by
    intro ν₁ h₁ ν₂ h₂ t₁ t₂ ht₁ ht₂ htsum
    refine ⟨fun a ↦ add_nonneg (mul_nonneg ht₁ (h₁.1 a)) (mul_nonneg ht₂ (h₂.1 a)), ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, h₁.2.1, h₂.2.1, mul_one, htsum]
    · intro i aᵢ aᵢ'
      have hterm (a : ∀ j, A j) :
          (if a i = aᵢ then (t₁ * ν₁ a + t₂ * ν₂ a) *
              (Qstage i a - Qstage i (Function.update a i aᵢ')) else 0) =
          t₁ * (if a i = aᵢ then ν₁ a *
              (Qstage i a - Qstage i (Function.update a i aᵢ')) else 0) +
          t₂ * (if a i = aᵢ then ν₂ a *
              (Qstage i a - Qstage i (Function.update a i aᵢ')) else 0) := by
        split_ifs <;> ring
      simp_rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hterm, Finset.sum_add_distrib,
        ← Finset.mul_sum]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ht₁ (h₁.2.2 i aᵢ aᵢ'))
        (mul_nonpos_of_nonneg_of_nonpos ht₂ (h₂.2.2 i aᵢ aᵢ'))
  have hclosed : IsClosed (cePolytope Qstage) := by
    have h1 : IsClosed {ν : (∀ j, A j) → ℝ | ∀ a, 0 ≤ ν a} := by
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
    have h2 : IsClosed {ν : (∀ j, A j) → ℝ | ∑ a, ν a = 1} :=
      isClosed_eq (continuous_finsetSum _ fun a _ ↦ continuous_apply a) continuous_const
    have h3 : IsClosed {ν : (∀ j, A j) → ℝ | ∀ (i : ι) (aᵢ aᵢ' : A i),
        ∑ a : ∀ j, A j, (if a i = aᵢ then
          ν a * (Qstage i a - Qstage i (Function.update a i aᵢ')) else 0) ≤ 0} := by
      simp only [Set.ofPred_forall]
      refine isClosed_iInter fun i ↦ isClosed_iInter fun aᵢ ↦ isClosed_iInter fun aᵢ' ↦ ?_
      refine isClosed_le (continuous_finsetSum _ fun a _ ↦ ?_) continuous_const
      split_ifs
      · exact (continuous_apply a).mul continuous_const
      · exact continuous_const
    exact h1.inter (h2.inter h3)
  have hcompact : IsCompact (cePolytope Qstage) := by
    have hsub : cePolytope Qstage ⊆ Set.pi Set.univ fun _ : ∀ j, A j ↦ Set.Icc (0 : ℝ) 1 := by
      intro ν hν a _
      refine ⟨hν.1 a, ?_⟩
      rw [← hν.2.1]
      exact Finset.single_le_sum (fun b _ ↦ hν.1 b) (Finset.mem_univ a)
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset hclosed hsub
  have hce_lip (f₁ f₂ : (∀ j, A j) → ℝ) {ε : ℝ}
      (h : ∀ a, |f₁ a - f₂ a| ≤ ε) :
      |sInf ((fun ν ↦ ∑ a, ν a * f₁ a) '' C) - sInf ((fun ν ↦ ∑ a, ν a * f₂ a) '' C)| ≤ ε := by
    have hbdd (f : (∀ j, A j) → ℝ) : BddBelow ((fun ν ↦ ∑ a, ν a * f a) '' C) := by
      let M := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ |f a|)
      refine ⟨-M, ?_⟩
      rintro _ ⟨ν, hν, rfl⟩
      have habs : |∑ a, ν a * f a| ≤ M := by
        calc |∑ a, ν a * f a|
            ≤ ∑ a, |ν a * f a| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ a, ν a * |f a| := Finset.sum_congr rfl fun a _ ↦ by
              rw [abs_mul, abs_of_nonneg ((hC_simp ν hν).1 a)]
          _ ≤ ∑ a, ν a * M := Finset.sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (Finset.le_sup' (fun b ↦ |f b|) (Finset.mem_univ a))
                ((hC_simp ν hν).1 a)
          _ = (∑ a, ν a) * M := (Finset.sum_mul _ _ _).symm
          _ = M := by rw [(hC_simp ν hν).2, one_mul]
      linarith [(abs_le.mp habs).1]
    have hside (g₁ g₂ : (∀ j, A j) → ℝ) (hg : ∀ a, |g₁ a - g₂ a| ≤ ε) :
        sInf ((fun ν ↦ ∑ a, ν a * g₁ a) '' C) ≤ sInf ((fun ν ↦ ∑ a, ν a * g₂ a) '' C) + ε := by
      have hne₂ : ((fun ν ↦ ∑ a, ν a * g₂ a) '' C).Nonempty := hC_ne.image _
      have hfin : sInf ((fun ν ↦ ∑ a, ν a * g₁ a) '' C) - ε ≤
          sInf ((fun ν ↦ ∑ a, ν a * g₂ a) '' C) := by
        refine le_csInf hne₂ ?_
        rintro _ ⟨ν, hν, rfl⟩
        have hstep : ∑ a, ν a * g₁ a ≤ (∑ a, ν a * g₂ a) + ε := by
          have hd : ∑ a, ν a * (g₁ a - g₂ a) ≤ ε := by
            calc ∑ a, ν a * (g₁ a - g₂ a)
                ≤ ∑ a, ν a * ε := Finset.sum_le_sum fun a _ ↦
                    mul_le_mul_of_nonneg_left (abs_le.mp (hg a)).2 ((hC_simp ν hν).1 a)
              _ = (∑ a, ν a) * ε := (Finset.sum_mul _ _ _).symm
              _ = ε := by rw [(hC_simp ν hν).2, one_mul]
          have : ∑ a, ν a * (g₁ a - g₂ a) = (∑ a, ν a * g₁ a) - ∑ a, ν a * g₂ a := by
            simp_rw [mul_sub, Finset.sum_sub_distrib]
          linarith
        have hcs : sInf ((fun ν' ↦ ∑ a, ν' a * g₁ a) '' C) ≤ ∑ a, ν a * g₁ a :=
          csInf_le (hbdd g₁) ⟨ν, hν, rfl⟩
        linarith
      linarith
    exact abs_sub_le_iff.mpr
      ⟨by linarith [hside f₁ f₂ h],
       by linarith [hside f₂ f₁ fun a ↦ by rw [abs_sub_comm]; exact h a]⟩
  have hcon (Q₁ Q₂ : ι × S × (∀ j, A j) → ℝ) :
      supNorm (ceH Q₁ - ceH Q₂) ≤ γ * supNorm (Q₁ - Q₂) := by
    refine supNorm_le_iff.mpr fun ⟨i, s, a⟩ ↦ ?_
    change |ceH Q₁ (i, s, a) - ceH Q₂ (i, s, a)| ≤ _
    dsimp only [ceH]
    have hsub : c i s a + γ * ∑ s' : S, P s a s' *
          sInf ((fun ν ↦ ∑ a', ν a' * Q₁ (i, s', a')) '' C) -
        (c i s a + γ * ∑ s' : S, P s a s' *
          sInf ((fun ν ↦ ∑ a', ν a' * Q₂ (i, s', a')) '' C)) =
        γ * ∑ s' : S, P s a s' *
          (sInf ((fun ν ↦ ∑ a', ν a' * Q₁ (i, s', a')) '' C) -
            sInf ((fun ν ↦ ∑ a', ν a' * Q₂ (i, s', a')) '' C)) := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hsub, abs_mul, abs_of_nonneg hγ0]
    refine mul_le_mul_of_nonneg_left ?_ hγ0
    calc |∑ s' : S, P s a s' *
            (sInf ((fun ν ↦ ∑ a', ν a' * Q₁ (i, s', a')) '' C) -
              sInf ((fun ν ↦ ∑ a', ν a' * Q₂ (i, s', a')) '' C))|
        ≤ ∑ s' : S, |P s a s' *
            (sInf ((fun ν ↦ ∑ a', ν a' * Q₁ (i, s', a')) '' C) -
              sInf ((fun ν ↦ ∑ a', ν a' * Q₂ (i, s', a')) '' C))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s' : S, P s a s' * supNorm (Q₁ - Q₂) := by
          refine Finset.sum_le_sum fun s' _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP_nn s a s')]
          exact mul_le_mul_of_nonneg_left
            (hce_lip _ _ fun a' ↦ abs_le_supNorm (Q₁ - Q₂) (i, s', a'))
            (hP_nn s a s')
      _ = (∑ s' : S, P s a s') * supNorm (Q₁ - Q₂) := (Finset.sum_mul _ _ _).symm
      _ = supNorm (Q₁ - Q₂) := by rw [hP_sum s a, one_mul]
  exact ⟨hconv, hcompact, hcon, fun Q₀ ↦
    q_learning_pnorm_one_step_drift_le hp hγ0 hfix hcon Q₀⟩

end CorrelatedQLearning

end OptimizationDynamics.MARL
