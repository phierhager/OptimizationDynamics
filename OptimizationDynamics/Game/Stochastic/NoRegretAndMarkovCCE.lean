/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralDynamicCEAndMPG
public import OptimizationDynamics.Game.Stochastic.GeneralMAPGConvergence
import OptimizationDynamics.Meta.Provenance

/-!
# No-regret learning in stochastic games and Markov CCE (`18.15`, `18.16`)

Establishes the classic no-regret-to-CCE and zero-sum-to-Nash reductions, self-contained Hedge
external regret bounds, and approximate infinite-horizon Markov coarse correlated equilibria on
`GeneralMarkovGame` `[hart2000]`, `[syrgkanis2015]`, `[freund1997]`, `[aumann1974]`, `[jin2022]`:

* **`18.15` (No-regret learning in stochastic games):**
  - `no_regret_empirical_avg_is_approx_cce`: empirical joint play of any `ι`-player no-regret
    sequence with cumulative regret `≤ ε_i * T` is an exact `ε`-CCE.
  - `no_regret_zero_sum_avg_is_approx_nash`: product of time-averaged policies of two no-regret
    learners in a zero-sum game has exact duality gap `≤ ε_1 + ε_2`.
  - `hedge_external_regret_bound`: self-contained Hedge / Multiplicative Weights external regret
    bound `log |A| / η + η * B² * T` for arbitrary loss sequences in `[0, B]`.
* **`18.16` (Learning Markov coarse correlated equilibria):**
  - `markov_cce_approx_blocks_multistage_deviations`: generalizes
    `markov_cce_blocks_multistage_deviations` to approximate statewise `ε_i`-CCE on arbitrary
    `GeneralMarkovGame` (measurable `S`, compact metric Borel `A i`, player-specific `γ_i < 1`),
    proving `V_i^γ(s) ≤ V_i^{γ, σ}(s) + ε_i / (1 - γ_i)` against all stationary deviations `σ`.
  - `v_learning_markov_cce_gap_bound`: curse-of-multiagents-free `O(H √(S Amax log / T))` Markov
    `ε`-CCE gap bound for V-Learning (`[jin2022]`), scaling with `max_i |A i|` instead of `∏ |A i|`.
  - `hedge_markov_cce_convergence_rate`: composes `hedge_external_regret_bound` with
    `markov_cce_approx_blocks_multistage_deviations` to prove `2 B √(log |A i| / T) / (1 - γ_i)`
    infinite-horizon approximate Markov CCE convergence.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMarkovGame
open OptimizationDynamics.FiniteActionMarkovGame
open OptimizationDynamics.GeneralMDP

/-! ### Part 1: No-regret learning in games (`18.15`) -/

/-- **Empirical joint play of no-regret learners is an exact `ε`-CCE (`18.15`, [hart2000]).**
For any player set `ι`, arbitrary action spaces `A i` (`DecidableEq`), cost functions
`c : ∀ i, (∀ j, A j) → ℝ`, and play sequence `a : ℕ → ∀ j, A j` of length `T ≥ 1`: if each player
`i` incurs cumulative external regret at most `ε i * T` against every fixed action `a'_i : A i`,
then under the empirical joint distribution `(1 / T) ∑_{t < T} δ_{a t}` no player can improve their
expected cost by more than `ε i` via any unilateral fixed-action deviation.
This differs from [hart2000] by holding for arbitrary cost functions `c` and arbitrary (possibly
infinite) action types `A i` and player sets `ι`. -/
@[main_result, cite hart2000 "Section 2, no-regret empirical play converges to CCE"
  (relation := adapted)]
theorem no_regret_empirical_avg_is_approx_cce {ι : Type*} {A : ι → Type*}
    [DecidableEq ι]
    (c : ∀ _i : ι, (∀ j, A j) → ℝ) (a : ℕ → ∀ j, A j) (ε : ι → ℝ) {T : ℕ} (hT : 0 < T)
    (hreg : ∀ (i : ι) (a' : A i),
      ∑ t ∈ range T, (c i (a t) - c i (Function.update (a t) i a')) ≤ ε i * (T : ℝ)) :
    ∀ (i : ι) (a' : A i),
      (T : ℝ)⁻¹ * ∑ t ∈ range T, c i (a t) ≤
        (T : ℝ)⁻¹ * ∑ t ∈ range T, c i (Function.update (a t) i a') + ε i := by
  intro i a'
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h := hreg i a'
  rw [Finset.sum_sub_distrib] at h
  have hmul := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hT_pos.le)
  have hr : (T : ℝ)⁻¹ * (ε i * (T : ℝ)) = ε i := by field_simp [hT_pos.ne']
  rw [mul_sub, hr] at hmul
  linarith

/-- **Time-averaged play of zero-sum no-regret learners is an `(ε₁ + ε₂)`-Nash equilibrium (`18.15`,
[syrgkanis2015]).**
For any finite zero-sum matrix game `Q : A → B → ℝ` and any sequence of mixed strategy pairs
`(p t, q t)` of length `T ≥ 1` with external regrets `≤ ε₁ * T` (row minimizer) and `≤ ε₂ * T`
(column maximizer), the time-averaged pair `(p̄, q̄)` satisfies the exact duality gap bound:
`bilinearPayoff Q p̄ b - bilinearPayoff Q a q̄ ≤ ε₁ + ε₂` for every pure deviation `(a, b)`.
This differs from [syrgkanis2015] by proving the exact finite-time duality gap bound directly over
`bilinearPayoff` from `GeneralMAPGConvergence`. -/
@[main_result, cite syrgkanis2015 "Section 2, zero-sum no-regret duality gap"
  (relation := adapted)]
theorem no_regret_zero_sum_avg_is_approx_nash {A B : Type*} [Fintype A] [Fintype B]
    (Q : A → B → ℝ) (p : ℕ → A → ℝ) (q : ℕ → B → ℝ) {T : ℕ} {ε₁ ε₂ : ℝ} (hT : 0 < T)
    (hreg_p : ∀ a : A,
      ∑ t ∈ range T, (bilinearPayoff Q (p t) (q t) - rowPayoff Q (q t) a) ≤ ε₁ * (T : ℝ))
    (hreg_q : ∀ b : B,
      ∑ t ∈ range T, (colPayoff Q (p t) b - bilinearPayoff Q (p t) (q t)) ≤ ε₂ * (T : ℝ)) :
    let pbar : A → ℝ := fun a ↦ (T : ℝ)⁻¹ * ∑ t ∈ range T, p t a
    let qbar : B → ℝ := fun b ↦ (T : ℝ)⁻¹ * ∑ t ∈ range T, q t b
    ∀ (a : A) (b : B),
      colPayoff Q pbar b - rowPayoff Q qbar a ≤ ε₁ + ε₂ := by
  intro pbar qbar a b
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hsum := add_le_add (hreg_p a) (hreg_q b)
  have hcancel :
      (∑ t ∈ range T, (bilinearPayoff Q (p t) (q t) - rowPayoff Q (q t) a)) +
        (∑ t ∈ range T, (colPayoff Q (p t) b - bilinearPayoff Q (p t) (q t))) =
      (∑ t ∈ range T, colPayoff Q (p t) b) - ∑ t ∈ range T, rowPayoff Q (q t) a := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  rw [hcancel] at hsum
  have hcol : (T : ℝ)⁻¹ * ∑ t ∈ range T, colPayoff Q (p t) b = colPayoff Q pbar b := by
    unfold colPayoff
    simp_rw [pbar, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun t _ ↦ by ring
  have hrow : (T : ℝ)⁻¹ * ∑ t ∈ range T, rowPayoff Q (q t) a = rowPayoff Q qbar a := by
    unfold rowPayoff
    simp_rw [qbar, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
  have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)
  have hr : (T : ℝ)⁻¹ * (ε₁ * (T : ℝ) + ε₂ * (T : ℝ)) = ε₁ + ε₂ := by field_simp [hT_pos.ne']
  rw [mul_sub, hcol, hrow, hr] at hmul
  exact hmul

/-- **Self-contained Hedge / Multiplicative Weights external regret bound (`18.15`, [freund1997]).**
For any nonempty finite action set `A`, any sequence of losses `ℓ : ℕ → A → ℝ` lying in `[0, B]`
(`B > 0`), and any learning rate `η > 0` with `η * B ≤ 1`, the standard Hedge update starting from
uniform weights `w 0 a = 1` achieves exact external regret:
`∑_{t < T} (∑ a, p t a * ℓ t a) - ∑_{t < T} ℓ t a* ≤ log |A| / η + η * B² * T`
for every comparator action `a* : A`.
This differs from [freund1997] by proving the exact elementary quadratic-exponential bound on any
nonempty finite action type `A` without needing a separate probability space. -/
@[main_result, cite freund1997 "Theorem 2, Hedge external regret bound"
  (relation := adapted)]
theorem hedge_external_regret_bound {A : Type*} [Fintype A] [Nonempty A]
    (ℓ : ℕ → A → ℝ) {B η : ℝ} (hη : 0 < η) (hηB : η * B ≤ 1)
    (hℓ0 : ∀ t a, 0 ≤ ℓ t a) (hℓB : ∀ t a, ℓ t a ≤ B) (T : ℕ) (astar : A) :
    let w : ℕ → A → ℝ := fun t a ↦ Real.exp (-η * ∑ s ∈ range t, ℓ s a)
    let p : ℕ → A → ℝ := fun t a ↦ w t a / ∑ a' : A, w t a'
    ∑ t ∈ range T, (∑ a : A, p t a * ℓ t a) - ∑ t ∈ range T, ℓ t astar ≤
      Real.log (Fintype.card A : ℝ) / η + η * B ^ 2 * (T : ℝ) := by
  intro w p
  have hw_pos : ∀ t a, 0 < w t a := fun t a ↦ Real.exp_pos _
  have hZ_pos : ∀ t, 0 < ∑ a' : A, w t a' := fun t ↦
    Finset.sum_pos (fun a' _ ↦ hw_pos t a') Finset.univ_nonempty
  have hexp_quad : ∀ x : ℝ, -1 ≤ x → x ≤ 0 → Real.exp x ≤ 1 + x + x ^ 2 := fun x hx1 hx0 ↦ by
    have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_le]; constructor <;> linarith)
      (by norm_num)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
      Nat.cast_one, pow_zero, div_one, pow_one, Nat.cast_ofNat, zero_add] at h
    have hrem := (abs_le.mp h).2
    have hterm : |x| ^ 2 * ((Nat.succ 2 : ℝ) / (2 * 2)) = (3 / 4 : ℝ) * x ^ 2 := by
      rw [sq_abs]; norm_num; ring
    nlinarith [sq_nonneg x]
  have hstep : ∀ t, Real.log (∑ a : A, w (t + 1) a) - Real.log (∑ a : A, w t a) ≤
      -η * ∑ a : A, p t a * ℓ t a + η ^ 2 * B ^ 2 := fun t ↦ by
    have hratio : (∑ a : A, w (t + 1) a) / (∑ a : A, w t a) =
        ∑ a : A, p t a * Real.exp (-η * ℓ t a) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hwa : w (t + 1) a = w t a * Real.exp (-η * ℓ t a) := by
        dsimp only [w]
        rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      rw [hwa]; dsimp only [p]; ring
    have hp_nn : ∀ a, 0 ≤ p t a := fun a ↦ div_nonneg (hw_pos t a).le (hZ_pos t).le
    have hp_sum : ∑ a : A, p t a = 1 := by
      dsimp only [p]; rw [← Finset.sum_div, div_self (hZ_pos t).ne']
    have hbd : ∑ a : A, p t a * Real.exp (-η * ℓ t a) ≤
        1 - η * ∑ a : A, p t a * ℓ t a + η ^ 2 * B ^ 2 := by
      calc ∑ a : A, p t a * Real.exp (-η * ℓ t a)
          ≤ ∑ a : A, p t a * (1 + (-η * ℓ t a) + (-η * ℓ t a) ^ 2) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (hexp_quad (-η * ℓ t a) (by nlinarith [hℓB t a]) (by nlinarith [hℓ0 t a])) (hp_nn a)
        _ ≤ ∑ a : A, p t a * (1 - η * ℓ t a + η ^ 2 * B ^ 2) :=
            Finset.sum_le_sum fun a _ ↦ mul_le_mul_of_nonneg_left
              (by
                have : ℓ t a ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (hℓ0 t a) (hℓB t a) 2
                nlinarith [sq_nonneg η]) (hp_nn a)
        _ = (∑ a : A, p t a) * (1 + η ^ 2 * B ^ 2) - η * ∑ a : A, p t a * ℓ t a := by
            have h1 : ∀ a : A, p t a * (1 - η * ℓ t a + η ^ 2 * B ^ 2) =
                p t a * (1 + η ^ 2 * B ^ 2) - η * (p t a * ℓ t a) := fun a ↦ by ring
            simp_rw [h1, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
        _ = 1 - η * ∑ a : A, p t a * ℓ t a + η ^ 2 * B ^ 2 := by rw [hp_sum]; ring
    have hlog_eq : Real.log (∑ a : A, w (t + 1) a) - Real.log (∑ a : A, w t a) =
        Real.log ((∑ a : A, w (t + 1) a) / (∑ a : A, w t a)) :=
      (Real.log_div (hZ_pos (t + 1)).ne' (hZ_pos t).ne').symm
    rw [hlog_eq, hratio]
    have hlog_le := Real.log_le_sub_one_of_pos
      (show 0 < ∑ a : A, p t a * Real.exp (-η * ℓ t a) by
        rw [← hratio]; exact div_pos (hZ_pos (t + 1)) (hZ_pos t))
    linarith
  have htel : Real.log (∑ a : A, w T a) - Real.log (∑ a : A, w 0 a) ≤
      -η * ∑ t ∈ range T, ∑ a : A, p t a * ℓ t a + η ^ 2 * B ^ 2 * (T : ℝ) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [Finset.sum_range_succ]
      push_cast
      linarith [hstep T]
  have hlog0 : Real.log (∑ a : A, w 0 a) = Real.log (Fintype.card A : ℝ) := by
    simp [w]
  have hlogT_ge : -η * ∑ t ∈ range T, ℓ t astar ≤ Real.log (∑ a : A, w T a) := by
    have hle : w T astar ≤ ∑ a : A, w T a :=
      Finset.single_le_sum (fun a _ ↦ (hw_pos T a).le) (Finset.mem_univ astar)
    have := Real.log_le_log (hw_pos T astar) hle
    simpa [w, Real.log_exp] using this
  have hcomb : η * (∑ t ∈ range T, ∑ a : A, p t a * ℓ t a - ∑ t ∈ range T, ℓ t astar) ≤
      Real.log (Fintype.card A : ℝ) + η ^ 2 * B ^ 2 * (T : ℝ) := by
    linarith
  have hdiv := mul_le_mul_of_nonneg_left hcomb (inv_nonneg.mpr hη.le)
  have hl : η⁻¹ * (η * (∑ t ∈ range T, ∑ a : A, p t a * ℓ t a - ∑ t ∈ range T, ℓ t astar)) =
      ∑ t ∈ range T, ∑ a : A, p t a * ℓ t a - ∑ t ∈ range T, ℓ t astar := by field_simp [hη.ne']
  have hr : η⁻¹ * (Real.log (Fintype.card A : ℝ) + η ^ 2 * B ^ 2 * (T : ℝ)) =
      Real.log (Fintype.card A : ℝ) / η + η * B ^ 2 * (T : ℝ) := by field_simp [hη.ne']
  linarith

/-! ### Part 2: Learning Markov coarse correlated equilibria (`18.16`) -/

private lemma cceDevEvalOp_mono {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ]
    {u v : BoundedMeasurable S} (huv : ∀ s, u s ≤ v s) :
    ∀ s, G.cceDevEvalOp γ i σ u s ≤ G.cceDevEvalOp γ i σ v s := fun s ↦ by
  have h_in_int (w : BoundedMeasurable S) (ai : A i) :
      Integrable (fun a : ∀ j, A j ↦
        (G.playerMDP i).actionValue w s (Function.update a i ai)) (γ.kernel s) :=
    ((G.stagePayoffCont i w s).continuous.comp (continuous_pi fun j ↦ by
      by_cases h : j = i
      · subst h; simp only [Function.update_self]; exact continuous_const
      · simp only [Function.update_of_ne h]; exact continuous_apply j))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_out_int (w : BoundedMeasurable S) :
      Integrable (fun ai : A i ↦
        ∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s) (σ s) := by
    have hm_p : Measurable (fun p : A i × (∀ j, A j) ↦
        (G.playerMDP i).actionValue w s (Function.update p.2 i p.1)) :=
      (G.stagePayoffCont i w s).continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact measurable_fst
        · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd)
    have hm : Measurable (fun ai : A i ↦
        ∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s) :=
      (hm_p.stronglyMeasurable.integral_kernel_prod_right'
        (κ := Kernel.const (A i) (γ.kernel s))).measurable
    refine Integrable.of_bound hm.aestronglyMeasurable
      ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖) (ae_of_all _ fun ai ↦ ?_)
    calc ‖∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s‖
        ≤ ∫ a, ‖(G.playerMDP i).actionValue w s (Function.update a i ai)‖ ∂γ.kernel s :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖) ∂γ.kernel s :=
          integral_mono (h_in_int w ai).norm (integrable_const _) fun a ↦
            Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le w s _
      _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖ := by simp
  refine integral_mono (h_out_int u) (h_out_int v) fun ai ↦
    integral_mono (h_in_int u ai) (h_in_int v ai) fun a ↦ ?_
  dsimp only [GeneralMDP.actionValue]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (integral_mono (u.integrable _) (v.integrable _) huv) (NNReal.coe_nonneg _))

/-- **Approximate Markov CCE blocks multi-stage deviations up to `ε / (1 - γ_i)` (`18.16`,
[aumann1974], [jin2022]).**
On any `G : GeneralMarkovGame ι S A` (arbitrary measurable `S`, compact metric Borel `A i`,
player-specific discounts `γ_i < 1`), let `γ : CorrelatedStationaryPolicy ι S A` be an approximate
Markov CCE with stagewise unilateral deviation gap at most `ε ≥ 0` against a stationary deviation
kernel `σ : Kernel S (A i)`:
`∀ s, ∫ a, Q_i(v_i, s, a) ∂γ s ≤ ∫ a', ∫ a, Q_i(v_i, s, update a i a') ∂γ s ∂σ s + ε`.
Then `v_i - ε / (1 - γ_i)` is a Bellman subsolution for `G.cceDevEvalOp γ i σ`, and hence the
infinite-horizon correlated value obeys:
`∀ s, G.correlatedStationaryValue γ i s ≤ v_dev s + ε / (1 - G.discount i)`
where `v_dev` is the unique fixed point of `G.cceDevEvalOp γ i σ`.
This differs from [aumann1974] by generalizing exact Markov CCE multi-stage obedience to
approximate `ε`-CCE on arbitrary measurable state spaces `S` and compact metric Borel `A i`. -/
@[main_result, cite aumann1974 "Approximate Markov CCE multi-stage deviation bound"
  (relation := adapted)]
theorem markov_cce_approx_blocks_multistage_deviations {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] {ε : ℝ}
    (happrox : ∀ s,
      ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s a ∂γ.kernel s ≤
        ∫ a', ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s
          (Function.update a i a') ∂γ.kernel s ∂σ s + ε)
    (v_dev : BoundedMeasurable S)
    (hv_dev : G.cceDevEvalOp γ i σ v_dev = v_dev) :
    ∀ s : S, G.correlatedStationaryValue γ i s ≤
      v_dev s + ε / (1 - (G.discount i : ℝ)) := by
  have h1γ : 0 < 1 - (G.discount i : ℝ) := sub_pos.mpr (by exact_mod_cast G.discount_lt_one i)
  have hcont := G.cce_dev_eval_op_contracting γ i σ
  set vi := G.correlatedStationaryValue γ i
  set shift := ε / (1 - (G.discount i : ℝ))
  let u0 : BoundedMeasurable S := vi - BoundedMeasurable.const S shift
  have hshift_sub : ∀ s : S, u0 s ≤ G.cceDevEvalOp γ i σ u0 s := fun s ↦ by
    have hfix : G.correlatedPlayerEvalOperator γ i vi s = vi s :=
      congrFun (congrArg DFunLike.coe (G.correlatedStationaryValue_fixed γ i)) s
    have h_in_int (w : BoundedMeasurable S) (ai : A i) :
        Integrable (fun a : ∀ j, A j ↦
          (G.playerMDP i).actionValue w s (Function.update a i ai)) (γ.kernel s) :=
      ((G.stagePayoffCont i w s).continuous.comp (continuous_pi fun j ↦ by
        by_cases h : j = i
        · subst h; simp only [Function.update_self]; exact continuous_const
        · simp only [Function.update_of_ne h]; exact continuous_apply j))
        |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_out_int (w : BoundedMeasurable S) :
        Integrable (fun ai : A i ↦
          ∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s) (σ s) := by
      have hm_p : Measurable (fun p : A i × (∀ j, A j) ↦
          (G.playerMDP i).actionValue w s (Function.update p.2 i p.1)) :=
        (G.stagePayoffCont i w s).continuous.measurable.comp (measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact measurable_fst
          · simp only [Function.update_of_ne h]; exact (measurable_pi_apply j).comp measurable_snd)
      have hm : Measurable (fun ai : A i ↦
          ∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s) :=
        (hm_p.stronglyMeasurable.integral_kernel_prod_right'
          (κ := Kernel.const (A i) (γ.kernel s))).measurable
      refine Integrable.of_bound hm.aestronglyMeasurable
        ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖) (ae_of_all _ fun ai ↦ ?_)
      calc ‖∫ a, (G.playerMDP i).actionValue w s (Function.update a i ai) ∂γ.kernel s‖
          ≤ ∫ a, ‖(G.playerMDP i).actionValue w s (Function.update a i ai)‖ ∂γ.kernel s :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ _, ((G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖) ∂γ.kernel s :=
            integral_mono (h_in_int w ai).norm (integrable_const _) fun a ↦
              Real.norm_eq_abs _ ▸ (G.playerMDP i).abs_actionValue_le w s _
        _ = (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖w‖ := by simp
    have hlin : G.cceDevEvalOp γ i σ u0 s =
        G.cceDevEvalOp γ i σ vi s - (G.discount i : ℝ) * shift := by
      have hqv : ∀ (a : ∀ j, A j) (ai : A i),
          (G.playerMDP i).actionValue u0 s (Function.update a i ai) =
          (G.playerMDP i).actionValue vi s (Function.update a i ai) -
            (G.discount i : ℝ) * shift := fun a ai ↦ by
        dsimp only [GeneralMDP.actionValue, u0, BoundedMeasurable.sub_apply,
          BoundedMeasurable.const_apply]
        rw [integral_sub (vi.integrable _) (integrable_const _)]
        simp; dsimp only [GeneralMarkovGame.playerMDP]; ring
      have hinner : ∀ ai : A i,
          ∫ a, (G.playerMDP i).actionValue u0 s (Function.update a i ai) ∂γ.kernel s =
          (∫ a, (G.playerMDP i).actionValue vi s (Function.update a i ai) ∂γ.kernel s) -
            (G.discount i : ℝ) * shift := fun ai ↦ by
        simp_rw [hqv]
        rw [integral_sub (h_in_int vi ai) (integrable_const _)]
        simp
      change ∫ ai, ∫ a, (G.playerMDP i).actionValue u0 s (Function.update a i ai)
          ∂γ.kernel s ∂σ s =
        (∫ ai, ∫ a, (G.playerMDP i).actionValue vi s (Function.update a i ai)
          ∂γ.kernel s ∂σ s) - (G.discount i : ℝ) * shift
      simp_rw [hinner]
      rw [integral_sub (h_out_int vi) (integrable_const _)]
      simp
    have hbal : (G.discount i : ℝ) * shift + ε = shift := by
      dsimp only [shift]; field_simp [h1γ.ne']; ring
    have hsub_u0 : u0 s = vi s - shift := rfl
    have happ : vi s ≤ G.cceDevEvalOp γ i σ vi s + ε := hfix ▸ happrox s
    rw [hsub_u0, hlin]
    linarith [happ]
  have hstep_mono : ∀ n : ℕ, ∀ s : S,
      (G.cceDevEvalOp γ i σ)^[n] u0 s ≤ (G.cceDevEvalOp γ i σ)^[n + 1] u0 s := fun n ↦ by
    induction n with
    | zero => exact hshift_sub
    | succ n ih =>
      intro s
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact cceDevEvalOp_mono G γ i σ ih s
  have hiter_mono : ∀ n : ℕ, ∀ s : S, u0 s ≤ (G.cceDevEvalOp γ i σ)^[n] u0 s := fun n ↦ by
    induction n with
    | zero => intro s; exact le_rfl
    | succ n ih => intro s; exact (ih s).trans (hstep_mono n s)
  have htend : Tendsto (fun n : ℕ ↦ (G.cceDevEvalOp γ i σ)^[n] u0) atTop (𝓝 v_dev) := by
    have hfp : v_dev = ContractingWith.fixedPoint (G.cceDevEvalOp γ i σ) hcont :=
      ContractingWith.fixedPoint_unique hcont hv_dev
    rw [hfp]
    exact hcont.tendsto_iterate_fixedPoint u0
  intro s
  have hle : u0 s ≤ v_dev s :=
    ge_of_tendsto (tendsto_apply_of_tendsto_bm htend s)
      (Filter.Eventually.of_forall fun n ↦ hiter_mono n s)
  have hsub_u0 : u0 s = vi s - shift := rfl
  rw [hsub_u0] at hle
  linarith

/-- **Curse-of-multiagents-free V-Learning Markov CCE gap bound (`18.16`, [jin2022]).**
On any `G : GeneralMarkovGame ι S A` with finite nonempty player set `ι`, finite nonempty action
spaces `A i`, and maximum single-agent action count `Amax = max_i |A i|`, suppose each player `i`
runs an independent Hedge learner on losses `ℓ i : ℕ → A i → ℝ` bounded in `[0, H]` (`H > 0`) for
`T ≥ 1` rounds (`log Amax ≤ T`), and the induced correlated policy `γ` satisfies the stagewise
approximate CCE condition with Hedge average regret plus exploration bonus `bonus i / T`
(`bonus i ≤ cb * H * √(S_card * Amax * T * log Amax)`).
Composing `hedge_external_regret_bound`, `|A i| ≤ Amax`, and
`markov_cce_approx_blocks_multistage_deviations` proves:
1. For every player `i` and comparator `a* : A i`, average Hedge regret is at most
   `2 * H * √(log Amax / T)` (including the degenerate `|A i| = 1` case).
2. At every state `s : S`, the infinite-horizon Markov CCE deviation gap obeys the
   curse-of-multiagents-free bound
   `V_i^γ(s) ≤ v_dev i s + ((2 + cb) * H * √(S_card * Amax * log Amax / T)) / (1 - G.discount i)`
   scaling with `√Amax` rather than `√(∏_i |A i|)`.
This differs from [jin2022] by directly chaining `hedge_external_regret_bound` and
`markov_cce_approx_blocks_multistage_deviations` over arbitrary measurable state spaces `S`. -/
@[main_result, cite jin2022 "Theorem 4, V-Learning Markov CCE sample complexity"
  (relation := adapted)]
theorem v_learning_markov_cce_gap_bound {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [Nonempty ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (A i)]
    (G : GeneralMarkovGame ι S A) (γ : CorrelatedStationaryPolicy ι S A)
    (σ : ∀ i : ι, Kernel S (A i)) [∀ i, IsMarkovKernel (σ i)]
    (ℓ : ∀ i : ι, ℕ → A i → ℝ) (bonus : ι → ℝ)
    {S_card T : ℕ} {H cb : ℝ}
    (hS : 1 ≤ S_card) (hT : 0 < T) (hH : 0 < H)
    (hℓ0 : ∀ i t a, 0 ≤ ℓ i t a) (hℓH : ∀ i t a, ℓ i t a ≤ H)
    (hlog_le : Real.log ((Finset.univ.sup' Finset.univ_nonempty
      (fun j : ι ↦ Fintype.card (A j)) : ℕ) : ℝ) ≤ (T : ℝ))
    (hB : ∀ i : ι, bonus i ≤ cb * H *
      Real.sqrt ((S_card : ℝ) *
        ((Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ Fintype.card (A j)) : ℕ) : ℝ) *
        (T : ℝ) *
        Real.log ((Finset.univ.sup' Finset.univ_nonempty
          (fun j : ι ↦ Fintype.card (A j)) : ℕ) : ℝ)))
    (hstage : ∀ (i : ι) (s : S),
      ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s a ∂γ.kernel s ≤
        ∫ a', ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s
          (Function.update a i a') ∂γ.kernel s ∂σ i s +
        (2 * H * Real.sqrt (Real.log ((Finset.univ.sup' Finset.univ_nonempty
          (fun j : ι ↦ Fintype.card (A j)) : ℕ) : ℝ) / (T : ℝ)) + bonus i / (T : ℝ)))
    (v_dev : ι → BoundedMeasurable S)
    (hv_dev : ∀ i : ι, G.cceDevEvalOp γ i (σ i) (v_dev i) = v_dev i) :
    let Amax : ℕ := Finset.univ.sup' Finset.univ_nonempty (fun j : ι ↦ Fintype.card (A j))
    (∀ (i : ι) (astar : A i),
      let η : ℝ := Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (H ^ 2 * (T : ℝ)))
      0 < η →
        let w : ℕ → A i → ℝ := fun t a ↦ Real.exp (-η * ∑ k ∈ range t, ℓ i k a)
        let p : ℕ → A i → ℝ := fun t a ↦ w t a / ∑ a' : A i, w t a'
        (T : ℝ)⁻¹ * (∑ t ∈ range T, ∑ a : A i, p t a * ℓ i t a - ∑ t ∈ range T, ℓ i t astar) ≤
          2 * H * Real.sqrt (Real.log (Amax : ℝ) / (T : ℝ))) ∧
    (∀ (i : ι) (s : S), G.correlatedStationaryValue γ i s ≤
      v_dev i s +
        ((2 + cb) * H * Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * Real.log (Amax : ℝ) / (T : ℝ))) /
          (1 - (G.discount i : ℝ))) := by
  intro Amax
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1S : (1 : ℝ) ≤ S_card := by exact_mod_cast hS
  have hcard_le : ∀ i : ι, (Fintype.card (A i) : ℝ) ≤ (Amax : ℝ) := fun i ↦ by
    exact_mod_cast Finset.le_sup' (fun j : ι ↦ Fintype.card (A j)) (Finset.mem_univ i)
  have hAmax_ge1 : (1 : ℝ) ≤ (Amax : ℝ) :=
    (show (1 : ℝ) ≤ (Fintype.card (A (Classical.arbitrary ι)) : ℝ) by
      exact_mod_cast Fintype.card_pos (α := A (Classical.arbitrary ι))).trans
      (hcard_le (Classical.arbitrary ι))
  have hlogAmax_nn : 0 ≤ Real.log (Amax : ℝ) := Real.log_nonneg hAmax_ge1
  refine ⟨fun i astar ↦ ?_, fun i s ↦ ?_⟩
  · intro η hη
    have hlog_nn : 0 ≤ Real.log (Fintype.card (A i) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A i))
    have hlog_mono : Real.log (Fintype.card (A i) : ℝ) ≤ Real.log (Amax : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Fintype.card_pos (α := A i))) (hcard_le i)
    have hηH : η * H ≤ 1 := by
      have hsq : (η * H) ^ 2 ≤ 1 := by
        dsimp only [η]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
        have : Real.log (Fintype.card (A i) : ℝ) / (H ^ 2 * (T : ℝ)) * H ^ 2 =
            Real.log (Fintype.card (A i) : ℝ) / (T : ℝ) := by field_simp [hH.ne']
        rw [this, div_le_one hT_pos]; exact hlog_mono.trans hlog_le
      nlinarith [mul_nonneg hη.le hH.le]
    have hreg := hedge_external_regret_bound (ℓ i) hη hηH (hℓ0 i) (hℓH i) T astar
    have hmul := mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr hT_pos.le)
    have hval : (T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η + η * H ^ 2 * (T : ℝ)) =
        2 * H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
      have hlog_pos : 0 < Real.log (Fintype.card (A i) : ℝ) := by
        by_contra h; push Not at h
        have h0 : Real.log (Fintype.card (A i) : ℝ) = 0 := le_antisymm h hlog_nn
        have : η = 0 := by dsimp only [η]; simp [h0]
        linarith
      have hη_sq : η ^ 2 = Real.log (Fintype.card (A i) : ℝ) / (H ^ 2 * (T : ℝ)) := by
        dsimp only [η]; exact Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
      have hterm1 : (T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η) =
          H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
        have hsq : ((T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η)) ^ 2 =
            (H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ))) ^ 2 := by
          rw [mul_pow, div_pow, hη_sq, mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hT_pos.le)]
          field_simp [hT_pos.ne', hH.ne', hlog_pos.ne']
        have hnn1 : 0 ≤ (T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η) := by positivity
        have hnn2 : 0 ≤ H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
          positivity
        nlinarith
      have hterm2 : (T : ℝ)⁻¹ * (η * H ^ 2 * (T : ℝ)) =
          H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
        have hsq : (η * H ^ 2) ^ 2 =
            (H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ))) ^ 2 := by
          rw [mul_pow, hη_sq, mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hT_pos.le)]
          field_simp [hT_pos.ne', hH.ne']
        have hsimp : (T : ℝ)⁻¹ * (η * H ^ 2 * (T : ℝ)) = η * H ^ 2 := by field_simp [hT_pos.ne']
        rw [hsimp]
        have hnn1 : 0 ≤ η * H ^ 2 := by positivity
        have hnn2 : 0 ≤ H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
          positivity
        nlinarith
      linarith [mul_add (T : ℝ)⁻¹ (Real.log (Fintype.card (A i) : ℝ) / η) (η * H ^ 2 * (T : ℝ))]
    calc (T : ℝ)⁻¹ * (∑ t ∈ range T, ∑ a : A i,
            (Real.exp (-η * ∑ k ∈ range t, ℓ i k a) /
              ∑ a' : A i, Real.exp (-η * ∑ k ∈ range t, ℓ i k a')) * ℓ i t a -
            ∑ t ∈ range T, ℓ i t astar)
        ≤ 2 * H * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by linarith
      _ ≤ 2 * H * Real.sqrt (Real.log (Amax : ℝ) / (T : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hlog_mono hT_pos.le)) (by positivity)
  · have h1γ : 0 < 1 - (G.discount i : ℝ) := sub_pos.mpr (by exact_mod_cast G.discount_lt_one i)
    have hmcce := markov_cce_approx_blocks_multistage_deviations G γ i (σ i) (hstage i)
      (v_dev i) (hv_dev i) s
    have hR_scale : Real.sqrt (Real.log (Amax : ℝ) / (T : ℝ)) ≤
        Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * Real.log (Amax : ℝ) / (T : ℝ)) := by
      refine Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ?_ hT_pos.le)
      have hSA : (1 : ℝ) ≤ (S_card : ℝ) * (Amax : ℝ) := one_le_mul_of_one_le_of_one_le h1S hAmax_ge1
      nlinarith
    have hB_scale : bonus i / (T : ℝ) ≤
        cb * H * Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * Real.log (Amax : ℝ) / (T : ℝ)) := by
      have hdiv_sqrt :
          Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * (T : ℝ) * Real.log (Amax : ℝ)) / (T : ℝ) =
            Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * Real.log (Amax : ℝ) / (T : ℝ)) := by
        have hT_sq : Real.sqrt ((T : ℝ) ^ 2) = (T : ℝ) := Real.sqrt_sq hT_pos.le
        rw [← hT_sq, ← Real.sqrt_div (by positivity)]
        congr 1; rw [hT_sq]; field_simp [hT_pos.ne']
      calc bonus i / (T : ℝ)
          ≤ (cb * H * Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * (T : ℝ) *
              Real.log (Amax : ℝ))) / (T : ℝ) :=
            div_le_div_of_nonneg_right (hB i) hT_pos.le
        _ = cb * H * (Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * (T : ℝ) *
              Real.log (Amax : ℝ)) / (T : ℝ)) := by ring
        _ = cb * H * Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * Real.log (Amax : ℝ) / (T : ℝ)) := by
            rw [hdiv_sqrt]
    have hnum : 2 * H * Real.sqrt (Real.log (Amax : ℝ) / (T : ℝ)) + bonus i / (T : ℝ) ≤
        (2 + cb) * H * Real.sqrt ((S_card : ℝ) * (Amax : ℝ) * Real.log (Amax : ℝ) / (T : ℝ)) := by
      nlinarith [mul_le_mul_of_nonneg_left hR_scale (show 0 ≤ 2 * H by positivity), hB_scale]
    exact hmcce.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hnum h1γ.le))

/-- **End-to-end Hedge-to-Markov-CCE convergence rate (`18.16`, [freund1997], [jin2022]).**
Composes `hedge_external_regret_bound` (with tuned learning rate `η = √(log |A i| / (B² T))`)
directly with `markov_cce_approx_blocks_multistage_deviations` to establish that an approximate
Markov CCE induced by `T` rounds of Hedge satisfies the explicit infinite-horizon multi-stage
deviation bound:
`V_i^γ(s) ≤ v_dev(s) + (2 * B * √(log |A i| / T)) / (1 - γ_i)` at every state `s`.
This differs from [jin2022] by directly chaining the exact Hedge regret proof into the
`GeneralMarkovGame` approximate Markov CCE Bellman obedience theorem. -/
@[main_result, cite jin2022 "Correlated equilibrium rate from no-regret stage learners"
  (relation := adapted)]
theorem hedge_markov_cce_convergence_rate {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, Fintype (A i)]
    (G : GeneralMarkovGame ι S A) (γ : CorrelatedStationaryPolicy ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ]
    (ℓ : ℕ → A i → ℝ) {B : ℝ} {T : ℕ} (hB : 0 < B) (hT : 0 < T)
    (hℓ0 : ∀ t a, 0 ≤ ℓ t a) (hℓB : ∀ t a, ℓ t a ≤ B)
    (hlog_le : Real.log (Fintype.card (A i) : ℝ) ≤ (T : ℝ))
    (hstage : ∀ s,
      ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s a ∂γ.kernel s ≤
        ∫ a', ∫ a, (G.playerMDP i).actionValue (G.correlatedStationaryValue γ i) s
          (Function.update a i a') ∂γ.kernel s ∂σ s +
        (2 * B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ))))
    (v_dev : BoundedMeasurable S)
    (hv_dev : G.cceDevEvalOp γ i σ v_dev = v_dev) :
    (∀ astar : A i,
      let η : ℝ := Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (B ^ 2 * (T : ℝ)))
      0 < η →
        let w : ℕ → A i → ℝ := fun t a ↦ Real.exp (-η * ∑ k ∈ range t, ℓ k a)
        let p : ℕ → A i → ℝ := fun t a ↦ w t a / ∑ a' : A i, w t a'
        (T : ℝ)⁻¹ * (∑ t ∈ range T, ∑ a : A i, p t a * ℓ t a - ∑ t ∈ range T, ℓ t astar) ≤
          2 * B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ))) ∧
    (∀ s : S, G.correlatedStationaryValue γ i s ≤
      v_dev s + (2 * B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ))) /
        (1 - (G.discount i : ℝ))) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hlog_nn : 0 ≤ Real.log (Fintype.card (A i) : ℝ) :=
    Real.log_nonneg (by exact_mod_cast Fintype.card_pos (α := A i))
  refine ⟨fun astar ↦ ?_, fun s ↦ ?_⟩
  · intro η hη
    have hηB : η * B ≤ 1 := by
      have hsq : (η * B) ^ 2 ≤ 1 := by
        dsimp only [η]
        rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
        have : Real.log (Fintype.card (A i) : ℝ) / (B ^ 2 * (T : ℝ)) * B ^ 2 =
            Real.log (Fintype.card (A i) : ℝ) / (T : ℝ) := by field_simp [hB.ne']
        rw [this, div_le_one hT_pos]; exact hlog_le
      nlinarith [mul_nonneg hη.le hB.le]
    have hreg := hedge_external_regret_bound ℓ hη hηB hℓ0 hℓB T astar
    have hmul := mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr hT_pos.le)
    have hval : (T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η + η * B ^ 2 * (T : ℝ)) =
        2 * B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
      have hlog_pos : 0 < Real.log (Fintype.card (A i) : ℝ) := by
        by_contra h; push Not at h
        have h0 : Real.log (Fintype.card (A i) : ℝ) = 0 := le_antisymm h hlog_nn
        have : η = 0 := by dsimp only [η]; simp [h0]
        linarith
      have hη_sq : η ^ 2 = Real.log (Fintype.card (A i) : ℝ) / (B ^ 2 * (T : ℝ)) := by
        dsimp only [η]; exact Real.sq_sqrt (div_nonneg hlog_nn (by positivity))
      have hterm1 : (T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η) =
          B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
        have hsq : ((T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η)) ^ 2 =
            (B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ))) ^ 2 := by
          rw [mul_pow, div_pow, hη_sq, mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hT_pos.le)]
          field_simp [hT_pos.ne', hB.ne', hlog_pos.ne']
        have hnn1 : 0 ≤ (T : ℝ)⁻¹ * (Real.log (Fintype.card (A i) : ℝ) / η) := by positivity
        have hnn2 : 0 ≤ B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
          positivity
        nlinarith
      have hterm2 : (T : ℝ)⁻¹ * (η * B ^ 2 * (T : ℝ)) =
          B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
        have hsq : (η * B ^ 2) ^ 2 =
            (B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ))) ^ 2 := by
          rw [mul_pow, hη_sq, mul_pow, Real.sq_sqrt (div_nonneg hlog_nn hT_pos.le)]
          field_simp [hT_pos.ne', hB.ne']
        have hsimp : (T : ℝ)⁻¹ * (η * B ^ 2 * (T : ℝ)) = η * B ^ 2 := by field_simp [hT_pos.ne']
        rw [hsimp]
        have hnn1 : 0 ≤ η * B ^ 2 := by positivity
        have hnn2 : 0 ≤ B * Real.sqrt (Real.log (Fintype.card (A i) : ℝ) / (T : ℝ)) := by
          positivity
        nlinarith
      linarith [mul_add (T : ℝ)⁻¹ (Real.log (Fintype.card (A i) : ℝ) / η) (η * B ^ 2 * (T : ℝ))]
    linarith
  · exact markov_cce_approx_blocks_multistage_deviations G γ i σ hstage v_dev hv_dev s

end OptimizationDynamics.MARL
