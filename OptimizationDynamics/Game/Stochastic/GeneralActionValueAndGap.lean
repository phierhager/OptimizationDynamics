/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Stochastic.BestResponseNash

/-! # Individual action-value functions and policy-space Nash gaps (`17.09`, `17.26`)

Builds directly on `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame` and
`BestResponseNash` (arbitrary measurable state space `S`, finite player set `ι`, state-dependent
compact metric Borel admissible action spaces `A i`, and player-specific discounts `discount i < 1`)
to formalize:

## Main results
- **`17.09` (Individual action-value functions):**
  - `player_action_value_bellman_and_marginal`: Bellman equation for `playerActionValue`, exact
    marginalization to `stationaryValue`, exact equality between `playerMarginalActionValue` and
    `(G.bestResponseMDP κ i).actionValue (G.stationaryValue κ i)`, and zero expected advantage.
  - `player_action_value_continuity_and_bound`: uniform bound `|Q_i^κ(s, a)| ≤ C_i / (1 - γ_i)`,
    joint measurability, joint-action continuity, marginal continuity, and `γ_i`-Lipschitzness in
    continuation values.
  - `player_action_value_performance_difference`: exact Bellman advantage residual identity for
    unilateral stationary deviations and Markov-perfect equilibrium characterization via
    nonnegative marginal advantages on admissible action fibers.
- **`17.26` (Nash gap in policy space):**
  - `policy_space_nash_gap_nonneg_and_zero_iff`: nonnegativity of per-player and total policy-space
    Nash gaps, and exact equivalence `G.nashGap μ₀ κ = 0 ↔ G.IsFullHistoryPolicySpaceNash μ₀ κ`
    (and `G.IsStationaryPolicySpaceNash μ₀ κ`).
  - `policy_space_nash_gap_sup_deviations`: exact supremum characterization over both stationary
    Markov and full-history behavioral unilateral deviations, plus `ε`-Nash equivalence.
  - `policy_space_nash_gap_bound_from_advantage`: uniform advantage-to-Nash-gap bound
    `playerNashGap ≤ δ / (1 - γ_i)` from `∀ s, ∀ ai ∈ admissible i s, -δ ≤ playerAdvantage κ i s ai`
    on general measurable state spaces.

Note: Reuses existing verified repository BibTeX keys `[shapley1953]` and `[maitra1996]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-! ### Internal helpers -/

omit [Fintype ι] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
/-- Embedding a stationary unilateral deviation agrees identically with `updateStationary`. -/
theorem deviateHistory_stationary_eq' (κ : StationaryProfile ι S A) (i : ι)
    (σ : Kernel S (A i)) [IsMarkovKernel σ] :
    deviateHistory (stationaryHistoryProfile κ) i σ
        (fun _ ↦ σ.comap Prod.snd measurable_snd) =
      stationaryHistoryProfile (updateStationary κ i σ) := by
  dsimp only [deviateHistory, stationaryHistoryProfile, updateStationary]
  congr 1
  funext n j; by_cases h : j = i
  · subst h; rw [dite_eq_left rfl, dite_eq_left rfl]
  · rw [dite_eq_right h, dite_eq_right h]

omit [Fintype ι] [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)] in
theorem updateStationary_self' (κ : StationaryProfile ι S A) (i : ι) :
    updateStationary κ i (κ.kernel i) = κ := by
  have hk : (updateStationary κ i (κ.kernel i)).kernel = κ.kernel := by
    funext j; dsimp only [updateStationary]
    by_cases h : j = i
    · subst h; simp
    · simp [h]
  cases κ; dsimp only [updateStationary] at hk ⊢; congr 1

/-- Pointwise convergence follows from norm convergence in `BoundedMeasurable S`. -/
theorem tendsto_apply_of_tendsto_bm {u : ℕ → BoundedMeasurable S} {v : BoundedMeasurable S}
    (h : Tendsto u atTop (𝓝 v)) (s : S) :
    Tendsto (fun n ↦ u n s) atTop (𝓝 (v s)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at h ⊢
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) h
  rw [Real.norm_eq_abs]
  exact BoundedMeasurable.abs_apply_le_norm (u n - v) s

private lemma bellmanOperatorBM_le_actionValue' {A₀ : Type*}
    [MetricSpace A₀] [CompactSpace A₀] [MeasurableSpace A₀] [BorelSpace A₀]
    {M : GeneralMDP S A₀}
    (hc : ∀ s, Continuous (M.cost s)) (ht : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) (s : S) {a : A₀} (ha : a ∈ M.admissible s) :
    M.bellmanOperatorBM hc ht v s ≤ M.actionValue v s a := by
  change sInf ((M.actionValue v s) '' M.admissible s) ≤ M.actionValue v s a
  have hcv : ContinuousOn (fun b ↦ M.actionValue v s b) (M.admissible s) :=
    (M.continuous_actionValue_right hc ht v s).continuousOn
  exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow ⟨a, ha, rfl⟩

private lemma le_bellmanOperatorBM_of_forall' {A₀ : Type*}
    [MetricSpace A₀] [CompactSpace A₀] [MeasurableSpace A₀] [BorelSpace A₀]
    {M : GeneralMDP S A₀}
    (hc : ∀ s, Continuous (M.cost s)) (ht : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) (s : S) {c : ℝ}
    (h : ∀ a ∈ M.admissible s, c ≤ M.actionValue v s a) :
    c ≤ M.bellmanOperatorBM hc ht v s := by
  change c ≤ sInf ((M.actionValue v s) '' M.admissible s)
  refine le_csInf ((M.nonempty_admissible s).image _) ?_
  rintro _ ⟨a, ha, rfl⟩; exact h a ha

private lemma bellmanOperatorBM_sub_le_of_le' {A₀ : Type*}
    [MetricSpace A₀] [CompactSpace A₀] [MeasurableSpace A₀] [BorelSpace A₀]
    {M : GeneralMDP S A₀}
    (hc : ∀ s, Continuous (M.cost s)) (ht : M.SetwiseContinuousInAction)
    (v w : BoundedMeasurable S) (c : ℝ) (hle : ∀ s', v s' - c ≤ w s') (s : S) :
    M.bellmanOperatorBM hc ht v s - M.bellmanOperatorBM hc ht w s ≤ M.discount * c := by
  have hcw : ContinuousOn (fun b ↦ M.actionValue w s b) (M.admissible s) :=
    (M.continuous_actionValue_right hc ht w s).continuousOn
  obtain ⟨aw, haw, hmin⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcw
  have hmw : M.bellmanOperatorBM hc ht w s = M.actionValue w s aw :=
    (show IsLeast ((M.actionValue w s) '' M.admissible s) (M.actionValue w s aw) from
      ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin hb⟩).csInf_eq
  have hv_le := bellmanOperatorBM_le_actionValue' hc ht v s haw
  have hdiff : M.actionValue v s aw - M.actionValue w s aw ≤ M.discount * c := by
    change (M.cost s aw + M.discount * ∫ s', v s' ∂M.transition (s, aw)) -
      (M.cost s aw + M.discount * ∫ s', w s' ∂M.transition (s, aw)) ≤ M.discount * c
    have hsub : (∫ s', v s' ∂M.transition (s, aw)) - (∫ s', w s' ∂M.transition (s, aw)) ≤ c := by
      rw [← integral_sub (v.integrable _) (w.integrable _)]
      calc ∫ s', (v s' - w s') ∂M.transition (s, aw)
          ≤ ∫ _, c ∂M.transition (s, aw) :=
            integral_mono ((v.integrable _).sub (w.integrable _)) (integrable_const _)
              fun s' ↦ by linarith [hle s']
        _ = c := by simp
    nlinarith [M.discount_nonneg]
  linarith

/-! ### Part 1: Individual action-value functions (`17.09`) -/

section ActionValue

/-- Joint action-value function `Q_i^κ(s, a)` of player `i` under stationary profile `κ`:
immediate stage cost plus discounted expected stationary continuation value. -/
noncomputable def playerActionValue (κ : StationaryProfile ι S A) (i : ι)
    (s : S) (a : ∀ j, A j) : ℝ :=
  (G.playerMDP i).actionValue (G.stationaryValue κ i) s a

/-- Marginalized individual action-value function `q_i^κ(s, a_i)`: expectation of
`playerActionValue κ i s (update a i a_i)` over opponents' stationary actions under `κ`. -/
noncomputable def playerMarginalActionValue (κ : StationaryProfile ι S A) (i : ι)
    (s : S) (ai : A i) : ℝ :=
  (G.bestResponseMDP κ i).actionValue (G.stationaryValue κ i) s ai

/-- Player `i`'s individual advantage function `A_i^κ(s, a_i) = q_i^κ(s, a_i) - V_i^κ(s)`. -/
noncomputable def playerAdvantage (κ : StationaryProfile ι S A) (i : ι)
    (s : S) (ai : A i) : ℝ :=
  G.playerMarginalActionValue κ i s ai - G.stationaryValue κ i s

/-- **Bellman identity, marginalization, and zero-advantage lemma (`17.09`, [shapley1953]).**
For any stationary profile `κ`, player `i`, and state `s`:
1. `playerActionValue` satisfies the exact Bellman identity
   `Q_i^κ(s, a) = c_i(s, a) + γ_i ∫ s', V_i^κ(s') ∂P(s, a)`.
2. Integrating `Q_i^κ(s, ·)` against `jointStationaryKernel κ s` recovers `V_i^κ(s)`.
3. `playerMarginalActionValue κ i s ai` equals the expectation of `Q_i^κ(s, update a i ai)`
   over opponents' actions under `jointStationaryKernel κ s`.
4. Integrating `playerAdvantage κ i s` against `κ.kernel i s` equals `0`.
Adapted from [shapley1953] (differs from finite two-player zero-sum games by formulating
individual action-value and advantage functions for general `N`-player stochastic games on
arbitrary measurable state spaces and compact metric Borel action spaces). -/
@[main_result, cite shapley1953 "Individual Bellman action-value and advantage identities"
  (relation := adapted)]
theorem player_action_value_bellman_and_marginal (κ : StationaryProfile ι S A) (i : ι) (s : S) :
    (∀ a : ∀ j, A j,
      G.playerActionValue κ i s a =
        G.cost i s a + (G.discount i : ℝ) * ∫ s', G.stationaryValue κ i s' ∂G.transition (s, a)) ∧
    (∫ a, G.playerActionValue κ i s a ∂jointStationaryKernel κ s = G.stationaryValue κ i s) ∧
    (∀ ai : A i,
      G.playerMarginalActionValue κ i s ai =
        ∫ a, G.playerActionValue κ i s (Function.update a i ai) ∂jointStationaryKernel κ s) ∧
    (∫ ai, G.playerAdvantage κ i s ai ∂κ.kernel i s = 0) := by
  have hbell : ∀ a : ∀ j, A j,
      G.playerActionValue κ i s a =
        G.cost i s a + (G.discount i : ℝ) *
          ∫ s', G.stationaryValue κ i s' ∂G.transition (s, a) := fun _ ↦ rfl
  have hfix : ∫ a, G.playerActionValue κ i s a ∂jointStationaryKernel κ s =
      G.stationaryValue κ i s :=
    congrFun (congrArg DFunLike.coe (G.stationaryValue_fixed κ i)) s
  have hmarg : ∀ ai : A i,
      G.playerMarginalActionValue κ i s ai =
        ∫ a, G.playerActionValue κ i s (Function.update a i ai) ∂jointStationaryKernel κ s := by
    classical
    intro ai
    let σ : Kernel S (A i) := Kernel.const S (Measure.dirac ai)
    have hdev := G.integral_player_action_value_deviate κ i σ (G.stationaryValue κ i) s
    have hlhs : ∫ a, G.playerActionValue κ i s a
          ∂Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (Measure.dirac ai)) =
        ∫ a, G.playerActionValue κ i s (Function.update a i ai) ∂jointStationaryKernel κ s := by
      have hm_upd : Measurable (fun a : ∀ j, A j ↦ Function.update a i ai) :=
        measurable_pi_iff.mpr fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; exact measurable_const
          · simp only [Function.update_of_ne h]; exact measurable_pi_apply j
      have hmap : Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (Measure.dirac ai)) =
          (jointStationaryKernel κ s).map (fun a ↦ Function.update a i ai) := by
        have : ∀ j, IsProbabilityMeasure (Function.update (fun j ↦ κ.kernel j s) i
            (Measure.dirac ai) j) := fun j ↦ by
          by_cases h : j = i
          · subst h; simp only [Function.update_self]; infer_instance
          · rw [Function.update_of_ne h]; infer_instance
        refine Measure.pi_eq (μ := Function.update (fun j ↦ κ.kernel j s) i (Measure.dirac ai))
          fun t ht ↦ ?_
        rw [Measure.map_apply hm_upd (MeasurableSet.univ_pi ht)]
        have hpre : (fun a : ∀ j, A j ↦ Function.update a i ai) ⁻¹' Set.univ.pi t =
            if ai ∈ t i then Set.univ.pi (Function.update t i Set.univ) else ∅ := by
          ext a
          by_cases hai : ai ∈ t i
          · simp only [hai, ↓reduceIte, Set.mem_preimage, Set.mem_univ_pi]
            constructor
            · intro h j
              by_cases hj : j = i
              · subst hj; simp
              · rw [Function.update_of_ne hj]; simpa [Function.update_of_ne hj] using h j
            · intro h j
              by_cases hj : j = i
              · subst hj; simpa only [Function.update_self] using hai
              · simpa [Function.update_of_ne hj] using h j
          · simp only [hai, ↓reduceIte, Set.mem_preimage, Set.mem_univ_pi,
              Set.mem_empty_iff_false, iff_false]
            intro h; exact hai (by simpa only [Function.update_self] using h i)
        rw [hpre]
        by_cases hai : ai ∈ t i
        · simp only [hai, ↓reduceIte]
          change (Measure.pi fun j ↦ κ.kernel j s) (Set.univ.pi (Function.update t i Set.univ)) = _
          rw [Measure.pi_pi]
          have hprod : ∏ j, Function.update (fun j ↦ κ.kernel j s) i (Measure.dirac ai) j (t j) =
              Measure.dirac ai (t i) *
                ∏ j ∈ Finset.univ.erase i, κ.kernel j s (t j) := by
            rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
            simp only [Function.update_self]
            congr 1; refine Finset.prod_congr rfl fun j hj ↦ ?_
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
          rw [hprod, Measure.dirac_apply' ai (ht i), Set.indicator_of_mem hai,
            Pi.one_apply, one_mul]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
          simp only [Function.update_self, measure_univ, one_mul]
          refine Finset.prod_congr rfl fun j hj ↦ ?_
          rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        · simp only [hai, ↓reduceIte, measure_empty]
          symm
          refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
          simp only [Function.update_self]
          rw [Measure.dirac_apply' ai (ht i), Set.indicator_of_notMem hai]
      rw [hmap]
      exact integral_map hm_upd.aemeasurable
        (G.stagePayoffCont i (G.stationaryValue κ i) s).continuous.aestronglyMeasurable
    have hrhs : ∫ a, G.playerActionValue κ i s a
          ∂Measure.pi (Function.update (fun j ↦ κ.kernel j s) i (Measure.dirac ai)) =
        G.playerMarginalActionValue κ i s ai := by
      have hcont_m := (G.bestResponseMDP κ i).continuous_actionValue_right
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) (G.stationaryValue κ i) s
      simpa only [σ, Kernel.const_apply,
        integral_dirac' _ ai hcont_m.measurable.stronglyMeasurable,
        playerActionValue, playerMarginalActionValue] using hdev
    exact hrhs.symm.trans hlhs
  have hadv : ∫ ai, G.playerAdvantage κ i s ai ∂κ.kernel i s = 0 := by
    have hq_int : Integrable (fun ai ↦ G.playerMarginalActionValue κ i s ai) (κ.kernel i s) :=
      ((G.bestResponseMDP κ i).continuous_actionValue_right
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)
        (G.stationaryValue κ i) s).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
    unfold playerAdvantage
    rw [integral_sub hq_int (integrable_const _)]
    have hval := (G.best_response_mdp_action_value_eq κ i (κ.kernel i)).1
      (G.stationaryValue κ i) s
    rw [updateStationary_self' κ i] at hval
    have hmarg_eq : ∫ ai, G.playerMarginalActionValue κ i s ai ∂κ.kernel i s =
        G.stationaryValue κ i s := hval.symm.trans hfix
    simp [hmarg_eq]
  exact ⟨hbell, hfix, hmarg, hadv⟩

/-- **Continuity, uniform bound, and Lipschitz stability of individual action values (`17.09`,
[shapley1953]).**
For any stationary profile `κ` and player `i`:
1. Uniform bound: `|Q_i^κ(s, a)| ≤ C_i + γ_i * ‖V_i^κ‖` for all `(s, a)`.
2. Joint measurability of `Q_i^κ` on `S × (∀ j, A j)`.
3. Continuity of `a ↦ Q_i^κ(s, a)` and of `a_i ↦ q_i^κ(s, a_i)` at every state `s`.
4. `γ_i`-Lipschitz stability of `actionValue v s a` in continuation value `v : BoundedMeasurable S`.
Adapted from [shapley1953] (differs from finite action-value bounds by establishing joint
measurability, Carathéodory continuity, and uniform bounds on arbitrary measurable state spaces and
compact metric Borel action spaces). -/
@[main_result, cite shapley1953 "Action-value regularity, boundedness, and Lipschitz stability"
  (relation := adapted)]
theorem player_action_value_continuity_and_bound (κ : StationaryProfile ι S A) (i : ι) :
    (∀ s a, |G.playerActionValue κ i s a| ≤
      (G.playerMDP i).costBound + (G.discount i : ℝ) * ‖G.stationaryValue κ i‖) ∧
    Measurable (Function.uncurry (G.playerActionValue κ i)) ∧
    (∀ s, Continuous (G.playerActionValue κ i s)) ∧
    (∀ s, Continuous (G.playerMarginalActionValue κ i s)) ∧
    (∀ (v w : BoundedMeasurable S) s a,
      |(G.playerMDP i).actionValue v s a - (G.playerMDP i).actionValue w s a| ≤
        (G.discount i : ℝ) * ‖v - w‖) := by
  refine ⟨fun s a ↦ (G.playerMDP i).abs_actionValue_le (G.stationaryValue κ i) s a, ?_,
    fun s ↦ (G.stagePayoffCont i (G.stationaryValue κ i) s).continuous,
    fun s ↦ (G.bestResponseMDP κ i).continuous_actionValue_right
      (G.continuous_bestResponseMDP_cost_right κ i)
      (G.setwiseContinuous_bestResponseMDP κ i) (G.stationaryValue κ i) s,
    fun v w s a ↦ (G.playerMDP i).abs_actionValue_sub_le v w s a⟩
  have hm_int : Measurable (fun p : S × (∀ j, A j) ↦
      ∫ s', G.stationaryValue κ i s' ∂G.transition p) :=
    (((G.stationaryValue κ i).stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (∀ j, A j)))).integral_kernel_prod_right'
        (κ := G.transition)).measurable
  exact (G.measurable_cost i).add (hm_int.const_mul _)

/-- **Advantage characterization of Markov perfect equilibrium (`17.09`, [shapley1953]).**
For any admissible stationary profile `κ` and player `i`:
1. **Unilateral advantage optimality:** `0 ≤ G.playerAdvantage κ i s ai` for all `s` and
   `ai ∈ G.admissible i s` holds **if and only if** `G.stationaryValue κ i` satisfies the exact
   Bellman optimality equation of player `i`'s induced MDP `G.bestResponseMDP κ i` at every state.
2. **Global deviation lower bound:** If `0 ≤ G.playerAdvantage κ i s ai` for all `s` and
   `ai ∈ G.admissible i s`, then no admissible full-history behavioral deviation improves player
   `i`'s discounted expected return from any initial probability measure `μ₀`.
Adapted from [shapley1953] (differs from finite-state Bellman optimality by operating on arbitrary
measurable state spaces and compact metric Borel action spaces against full-history deviations). -/
@[main_result, cite shapley1953 "Bellman advantage characterization of equilibrium"
  (relation := adapted)]
theorem player_action_value_performance_difference (κ : StationaryProfile ι S A) (i : ι)
    (hadm : ∀ s, κ.kernel i s (G.admissible i s) = 1) :
    ((∀ s, ∀ ai ∈ G.admissible i s, 0 ≤ G.playerAdvantage κ i s ai) ↔
      ∀ s, G.stationaryValue κ i s =
        (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s) ∧
    ((∀ s, ∀ ai ∈ G.admissible i s, 0 ≤ G.playerAdvantage κ i s ai) →
      ∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
        (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        G.playerReturn (stationaryHistoryProfile κ) i μ₀ ≤
          G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) := by
  let M := G.bestResponseMDP κ i
  let hc := G.continuous_bestResponseMDP_cost_right κ i
  let ht := G.setwiseContinuous_bestResponseMDP κ i
  let vstar := M.optimalValueBM hc ht
  have hiff : (∀ s, ∀ ai ∈ G.admissible i s, 0 ≤ G.playerAdvantage κ i s ai) ↔
      ∀ s, G.stationaryValue κ i s = vstar s := by
    constructor
    · intro hnn
      have hbell_eq : M.bellmanOperatorBM hc ht (G.stationaryValue κ i) =
          G.stationaryValue κ i := by
        apply BoundedMeasurable.ext; intro s
        have hle : M.bellmanOperatorBM hc ht (G.stationaryValue κ i) s ≤
            G.stationaryValue κ i s := by
          have hval := (G.best_response_mdp_action_value_eq κ i (κ.kernel i)).1
            (G.stationaryValue κ i) s
          rw [updateStationary_self' κ i] at hval
          have hfix : G.playerEvalOperator κ i (G.stationaryValue κ i) s =
              G.stationaryValue κ i s :=
            congrFun (congrArg DFunLike.coe (G.stationaryValue_fixed κ i)) s
          have hq_int : Integrable (fun ai ↦ M.actionValue (G.stationaryValue κ i) s ai)
              (κ.kernel i s) :=
            (M.continuous_actionValue_right hc ht (G.stationaryValue κ i) s)
              |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          have hmono : ∫ _, M.bellmanOperatorBM hc ht (G.stationaryValue κ i) s ∂κ.kernel i s ≤
              ∫ ai, M.actionValue (G.stationaryValue κ i) s ai ∂κ.kernel i s := by
            refine integral_mono_ae (integrable_const _) hq_int ?_
            have hae : ∀ᵐ ai ∂κ.kernel i s, ai ∈ G.admissible i s := by
              rw [ae_iff, show {ai | ai ∉ G.admissible i s} = (G.admissible i s)ᶜ from rfl,
                measure_compl (G.isCompact_admissible i s).isClosed.measurableSet
                  (measure_ne_top _ _), hadm s, measure_univ, tsub_self]
            filter_upwards [hae] with ai hai
            exact bellmanOperatorBM_le_actionValue' hc ht (G.stationaryValue κ i) s hai
          simp only [integral_const, probReal_univ, one_smul] at hmono
          linarith [hmono, hval, hfix]
        have hge : G.stationaryValue κ i s ≤
            M.bellmanOperatorBM hc ht (G.stationaryValue κ i) s :=
          le_bellmanOperatorBM_of_forall' hc ht (G.stationaryValue κ i) s fun ai hai ↦ by
            have := hnn s ai hai; unfold playerAdvantage playerMarginalActionValue at this; linarith
        exact le_antisymm hle hge
      have heq_bm : G.stationaryValue κ i = vstar :=
        (M.bellmanOperatorBM_contracting hc ht).fixedPoint_unique hbell_eq
      intro s; exact congrFun (congrArg DFunLike.coe heq_bm) s
    · intro heq s ai hai
      have heq_bm : G.stationaryValue κ i = vstar := BoundedMeasurable.ext heq
      have hfix := M.optimalValueBM_fixed hc ht
      have hle : vstar s ≤ M.actionValue vstar s ai := by
        rw [← congrFun (congrArg DFunLike.coe hfix) s]
        exact bellmanOperatorBM_le_actionValue' hc ht vstar s hai
      unfold playerAdvantage playerMarginalActionValue
      rw [heq_bm]; linarith
  refine ⟨hiff, fun hnn μ₀ _ τ_init _ τ_cont _ hinit hcont ↦ ?_⟩
  have heq := hiff.mp hnn
  have hret := G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀
  rw [hret, show (∫ s, G.stationaryValue κ i s ∂μ₀) = ∫ s, vstar s ∂μ₀ by
    congr 1; funext s; exact heq s]
  exact (G.best_response_mdp_value_eq_history_deviation_inf κ i μ₀).1
    τ_init τ_cont hinit hcont

end ActionValue

/-! ### Part 2: Nash gap in policy space (`17.26`) -/

section PolicySpaceNashGap

/-- Player `i`'s unilateral Nash gap in policy space at initial law `μ₀`: excess expected cost
of playing `κ` relative to player `i`'s optimal induced-MDP value `V_i^*(κ_{-i})`. -/
noncomputable def playerNashGap (μ₀ : Measure S) (κ : StationaryProfile ι S A) (i : ι) : ℝ :=
  G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
    ∫ s, (G.bestResponseMDP κ i).optimalValueBM
      (G.continuous_bestResponseMDP_cost_right κ i)
      (G.setwiseContinuous_bestResponseMDP κ i) s ∂μ₀

/-- Total policy-space Nash gap `∑ i, playerNashGap μ₀ κ i`. -/
noncomputable def nashGap (μ₀ : Measure S) (κ : StationaryProfile ι S A) : ℝ :=
  ∑ i : ι, G.playerNashGap μ₀ κ i

/-- **Nonnegativity and exact zero-characterization of the policy-space Nash gap (`17.26`,
[shapley1953], [maitra1996]).**
For any initial probability measure `μ₀` and admissible stationary profile `κ`:
1. `0 ≤ G.playerNashGap μ₀ κ i` for every player `i`, and hence `0 ≤ G.nashGap μ₀ κ`.
2. `G.nashGap μ₀ κ = 0 ↔ G.IsFullHistoryPolicySpaceNash μ₀ κ`.
3. `G.nashGap μ₀ κ = 0 ↔ G.IsStationaryPolicySpaceNash μ₀ κ`.
Adapted from [shapley1953] (differs from finite-game Nash residuals by characterizing exact
full-history policy-space Nash equilibria on arbitrary measurable state spaces and compact metric
Borel action spaces). -/
@[main_result, cite shapley1953 "Policy-space Nash gap nonnegativity and equilibrium equivalence"
  (relation := adapted)]
theorem policy_space_nash_gap_nonneg_and_zero_iff
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A) (hadm : ∀ i s, κ.kernel i s (G.admissible i s) = 1) :
    (∀ i : ι, 0 ≤ G.playerNashGap μ₀ κ i) ∧
    0 ≤ G.nashGap μ₀ κ ∧
    (G.nashGap μ₀ κ = 0 ↔ G.IsFullHistoryPolicySpaceNash μ₀ κ) ∧
    (G.nashGap μ₀ κ = 0 ↔ G.IsStationaryPolicySpaceNash μ₀ κ) := by
  have hnn : ∀ i : ι, 0 ≤ G.playerNashGap μ₀ κ i := fun i ↦ by
    have hinf := (G.best_response_mdp_value_eq_history_deviation_inf κ i μ₀).1
      (κ.kernel i) (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd)
      (hadm i) (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hadm i hs.2)
    rw [deviateHistory_stationary_eq', updateStationary_self'] at hinf
    unfold playerNashGap; linarith
  have htot_nn : 0 ≤ G.nashGap μ₀ κ := Finset.sum_nonneg fun i _ ↦ hnn i
  have heq_iff := G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm
  have hzero_full : G.nashGap μ₀ κ = 0 ↔ G.IsFullHistoryPolicySpaceNash μ₀ κ := by
    rw [heq_iff.2.1]
    unfold nashGap
    rw [Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i]
    constructor
    · intro h i
      have hi := h i (Finset.mem_univ i)
      unfold playerNashGap at hi
      rw [G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀] at hi
      linarith
    · intro h i _
      unfold playerNashGap
      rw [G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀, h i, sub_self]
  exact ⟨hnn, htot_nn, hzero_full, hzero_full.trans heq_iff.1⟩

/-- **Variational deviation-supremum formula and `ε`-Nash equivalence (`17.26`, [maitra1996]).**
For any initial probability measure `μ₀`, stationary profile `κ`, player `i`, and tolerance `ε : ℝ`:
1. `G.playerNashGap μ₀ κ i` equals the exact attained supremum of unilateral return improvements
   `G.playerReturn (stationaryHistoryProfile κ) i μ₀ - G.playerReturn (deviateHistory ... σ) i μ₀`
   over admissible stationary Markov deviations `σ`.
2. `G.playerNashGap μ₀ κ i ≤ ε` **if and only if** no admissible full-history behavioral deviation
   improves player `i`'s discounted expected return by more than `ε`.
Adapted from [maitra1996] (differs from finite-horizon Nash-gap bounds by establishing exact
attainment over stationary deviations and equivalence against all full-history behavioral
deviations). -/
@[main_result, cite maitra1996 "Chapter 4, variational policy-space Nash gap"
  (relation := adapted)]
theorem policy_space_nash_gap_sup_deviations
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A) (i : ι) :
    (∃ (σ : Kernel S (A i)) (_ : IsMarkovKernel σ),
      (∀ s, σ s (G.admissible i s) = 1) ∧
      G.playerNashGap μ₀ κ i =
        G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
          G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i σ
            (fun _ ↦ σ.comap Prod.snd measurable_snd)) i μ₀) ∧
    (∀ ε : ℝ, G.playerNashGap μ₀ κ i ≤ ε ↔
      ∀ (τ_init : Kernel S (A i)) [IsMarkovKernel τ_init]
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        [∀ n, IsMarkovKernel (τ_cont n)],
        (∀ s, τ_init s (G.admissible i s) = 1) →
        (∀ n hs, τ_cont n hs (G.admissible i hs.2) = 1) →
        G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
          G.playerReturn (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀ ≤
          ε) := by
  obtain ⟨hlow, σ, hσM, hσadm, hσeq, _⟩ :=
    G.best_response_mdp_value_eq_history_deviation_inf κ i μ₀
  refine ⟨⟨σ, hσM, hσadm, by unfold playerNashGap; rw [hσeq]⟩, fun ε ↦ ?_⟩
  constructor
  · intro hle τ_init _ τ_cont _ hinit hcont
    have hinf := hlow τ_init τ_cont hinit hcont
    unfold playerNashGap at hle; linarith
  · intro hall
    have hσ := hall σ (fun _ ↦ σ.comap Prod.snd measurable_snd) hσadm
      (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hσadm hs.2)
    unfold playerNashGap; linarith

/-- **Advantage-to-Nash-gap bound in policy space (`17.26`, [shapley1953]).**
For any initial probability measure `μ₀` and stationary profile `κ`:
if player `i`'s individual advantage satisfies `-δ ≤ G.playerAdvantage κ i s ai` for all `s` and
all `ai ∈ G.admissible i s` (with `0 ≤ δ`), then
`G.playerNashGap μ₀ κ i ≤ δ / (1 - G.discount i)`.
Consequently, if this holds uniformly for all players `i`, then
`G.nashGap μ₀ κ ≤ ∑ i, δ / (1 - G.discount i)`.
Adapted from [shapley1953] (differs from exact equilibrium criteria by giving a quantitative
discounted Bellman-residual bound on policy-space Nash gaps over general measurable spaces). -/
@[main_result, cite shapley1953 "Bellman residual bound on policy-space Nash gap"
  (relation := adapted)]
theorem policy_space_nash_gap_bound_from_advantage
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∀ i : ι, (∀ s, ∀ ai ∈ G.admissible i s, -δ ≤ G.playerAdvantage κ i s ai) →
      G.playerNashGap μ₀ κ i ≤ δ / (1 - (G.discount i : ℝ))) ∧
    ((∀ i s, ∀ ai ∈ G.admissible i s, -δ ≤ G.playerAdvantage κ i s ai) →
      G.nashGap μ₀ κ ≤ ∑ i : ι, δ / (1 - (G.discount i : ℝ))) := by
  have hone : ∀ i : ι, (∀ s, ∀ ai ∈ G.admissible i s, -δ ≤ G.playerAdvantage κ i s ai) →
      G.playerNashGap μ₀ κ i ≤ δ / (1 - (G.discount i : ℝ)) := by
    intro i hadv
    let M := G.bestResponseMDP κ i
    let hc := G.continuous_bestResponseMDP_cost_right κ i
    let ht := G.setwiseContinuous_bestResponseMDP κ i
    let vstar := M.optimalValueBM hc ht
    let v := G.stationaryValue κ i
    have h1mγ : 0 < 1 - (G.discount i : ℝ) := sub_pos.mpr (G.discount_lt_one i)
    have hpoint : ∀ s, v s - vstar s ≤ δ / (1 - (G.discount i : ℝ)) := fun s ↦ by
      let w : ℕ → BoundedMeasurable S := fun n ↦ (M.bellmanOperatorBM hc ht)^[n] v
      have hw_diff : ∀ n s', v s' - w n s' ≤
          (∑ k ∈ Finset.range n, (G.discount i : ℝ) ^ k) * δ := by
        intro n
        induction n with
        | zero => intro s'; simp [w]
        | succ n ih =>
          intro s'
          have h1 : v s' - δ ≤ M.bellmanOperatorBM hc ht v s' :=
            le_bellmanOperatorBM_of_forall' hc ht v s' fun ai hai ↦ by
              have := hadv s' ai hai
              unfold playerAdvantage playerMarginalActionValue at this; linarith
          set c := (∑ k ∈ Finset.range n, (G.discount i : ℝ) ^ k) * δ
          have hmono : M.bellmanOperatorBM hc ht v s' - M.bellmanOperatorBM hc ht (w n) s' ≤
              (G.discount i : ℝ) * c :=
            bellmanOperatorBM_sub_le_of_le' hc ht v (w n) c (fun t ↦ by linarith [ih t]) s'
          have hsucc : w (n + 1) s' = M.bellmanOperatorBM hc ht (w n) s' := by
            simp [w, Function.iterate_succ_apply']
          rw [hsucc, Finset.sum_range_succ']
          simp only [pow_zero, one_mul, add_mul]
          have hpow_eq : (∑ k ∈ Finset.range n, (G.discount i : ℝ) ^ (k + 1)) * δ =
              (G.discount i : ℝ) * c := by
            dsimp only [c]; rw [← mul_assoc, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun k _ ↦ pow_succ' _ _
          linarith
      have hconv : Tendsto (fun n ↦ w n s) atTop (𝓝 (vstar s)) :=
        tendsto_apply_of_tendsto_bm
          ((M.bellmanOperatorBM_contracting hc ht).tendsto_iterate_fixedPoint v) s
      have hgeom : ∀ n, (∑ k ∈ Finset.range n, (G.discount i : ℝ) ^ k) * δ ≤
          δ / (1 - (G.discount i : ℝ)) := fun n ↦ by
        have hlt1 := G.discount_lt_one i
        have hsum_le : ∑ k ∈ Finset.range n, (G.discount i : ℝ) ^ k ≤
            1 / (1 - (G.discount i : ℝ)) := by
          rw [geom_sum_eq (by exact_mod_cast hlt1.ne),
            show ((G.discount i : ℝ) ^ n - 1) / ((G.discount i : ℝ) - 1) =
              (1 - (G.discount i : ℝ) ^ n) / (1 - (G.discount i : ℝ)) by
                rw [div_eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast hlt1.ne)) h1mγ.ne']; ring]
          exact div_le_div_of_nonneg_right
            (by linarith [pow_nonneg (G.discount i).coe_nonneg n]) h1mγ.le
        calc (∑ k ∈ Finset.range n, (G.discount i : ℝ) ^ k) * δ
            ≤ (1 / (1 - (G.discount i : ℝ))) * δ := mul_le_mul_of_nonneg_right hsum_le hδ
          _ = δ / (1 - (G.discount i : ℝ)) := by ring
      exact le_of_tendsto (tendsto_const_nhds.sub hconv)
        (Eventually.of_forall fun n ↦ (hw_diff n s).trans (hgeom n))
    unfold playerNashGap
    rw [G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀,
      ← integral_sub (v.integrable μ₀) (vstar.integrable μ₀)]
    calc ∫ s, (v s - vstar s) ∂μ₀
        ≤ ∫ _, (δ / (1 - (G.discount i : ℝ))) ∂μ₀ :=
          integral_mono ((v.integrable μ₀).sub (vstar.integrable μ₀))
            (integrable_const _) hpoint
      _ = δ / (1 - (G.discount i : ℝ)) := by simp
  exact ⟨hone, fun hall ↦ Finset.sum_le_sum fun i _ ↦ hone i (hall i)⟩

end PolicySpaceNashGap

end OptimizationDynamics.GeneralMarkovGame
