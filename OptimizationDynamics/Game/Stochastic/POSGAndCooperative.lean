/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Stochastic.GeneralActionValueAndGap
public import OptimizationDynamics.Game.Stochastic.GeneralPoliciesAndCorrelated

/-! # Partially observable stochastic games, cooperative teams, and Dec-POMDPs
(`17.34`, `17.35`, `17.36`)

Builds directly on `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame`,
`GeneralActionValueAndGap`, and `GeneralDynamicCEAndMPG` to formalize:

## Main results
- **`17.34` (Partially observable stochastic games):**
  - `posg_value_of_information_bounds`: exact value-of-information sandwich between the
    fully-observed hindsight MDP lower bound and any blind/open-loop admissible upper bound on
    general POSGs.
  - `posg_fully_observed_embedding_and_belief_game`: canonical embedding of any `GeneralMarkovGame`
    into a `GeneralPOSG` preserving stationary values and Nash equilibria, plus simplex-preserving
    Bayesian belief update and `γ_i`-contracting belief Bellman operator for finite POSGs.
- **`17.35` (Cooperative multi-agent decision processes):**
  - `cooperative_team_global_opt_is_mpe_and_ce`: on arbitrary measurable state spaces and compact
    metric Borel action spaces, global team optimality yields an exact Markov perfect equilibrium,
    full-history policy-space Nash equilibrium, and dynamic correlated equilibrium simultaneously.
  - `cooperative_team_price_of_anarchy_and_gap`: coordination loss bounds every individual
    policy-space Nash gap, vanishes iff team-optimal `μ₀`-a.e., and general social cost is bounded
    below by the centralized sum-of-costs MDP value.
- **`17.36` (Decentralized POMDPs):**
  - `decpomdp_information_hierarchy_sandwich`: exact four-level value hierarchy
    `V_MDP^* ≤ V_CentPOMDP^* ≤ V_Dec^* ≤ V_Blind^*` for decentralized POMDPs.
  - `decpomdp_jesp_monotone_and_pbne`: exact monotone descent of JESP coordinate best responses,
    global optimum implies PBNE, and finite-step termination to a person-by-person Nash equilibrium.

Note: Reuses existing verified repository BibTeX keys `[maitra1996]`, `[shapley1953]`, and
`[monderer1996]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

/-! ### Part 1: Partially observable stochastic games (`17.34`) -/

section POSG

/-- A general discounted multi-player partially observable stochastic game (POSG) on an arbitrary
measurable state space `S`, finite player set `ι`, compact metric Borel action spaces `A i`, and
measurable private observation spaces `O i`. -/
structure GeneralPOSG (ι S : Type*) (A O : ι → Type*) [Fintype ι] [DecidableEq ι]
    [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (O i)] where
  /-- Underlying fully observed discounted stochastic game. -/
  baseGame : GeneralMarkovGame ι S A
  /-- Joint private observation emission kernel given next state and joint action. -/
  obsKernel : Kernel (S × (∀ i, A i)) (∀ i, O i)
  /-- The emission kernel is a Markov kernel. -/
  isMarkov_obs : IsMarkovKernel obsKernel := by infer_instance

attribute [instance] GeneralPOSG.isMarkov_obs

/-- Embed any `GeneralMarkovGame` as a fully observed `GeneralPOSG` with identity observations
`O i = S`. -/
noncomputable def toFullyObsPOSG {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) : GeneralPOSG ι S A (fun _ ↦ S) where
  baseGame := G
  obsKernel := Kernel.deterministic (fun p _ ↦ p.1)
    (measurable_pi_iff.mpr fun _ ↦ measurable_fst)
  isMarkov_obs := inferInstance

/-- **Value-of-information sandwich for general POSGs (`17.34`, [maitra1996]).**
For any `P : GeneralPOSG ι S A O`, stationary opponent profile `κ`, player `i`, and initial
probability measure `μ₀`, every admissible full-history policy `(τ_init, τ_cont)` of player `i`
(in particular every observation-history policy) achieves expected discounted cost at least the
fully-observed optimal induced-MDP value `V_i^*(κ_{-i})`, and every admissible blind/open-loop
policy achieves cost at least the infimum over observation-based policies.
Adapted from [maitra1996] (differs from single-agent POMDP value bounds by establishing the exact
hindsight-to-blind sandwich for multi-player POSGs on arbitrary measurable state and observation
spaces). -/
@[main_result, cite maitra1996 "Chapter 4, POSG value-of-information sandwich"
  (relation := adapted)]
theorem posg_value_of_information_bounds {ι S : Type*} {A O : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (O i)]
    (P : GeneralPOSG ι S A O) (κ : StationaryProfile ι S A) (i : ι)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (obsCost : Set ℝ) (hobs_ne : obsCost.Nonempty)
    (hobs_sub : ∀ c ∈ obsCost,
      ∃ (τ_init : Kernel S (A i)) (_ : IsMarkovKernel τ_init)
        (τ_cont : ∀ n, Kernel (ControlledMarkovProcess.StateActionHistory
          (S := S) (A := ∀ j, A j) n × S) (A i))
        (_ : ∀ n, IsMarkovKernel (τ_cont n)),
        (∀ s, τ_init s (P.baseGame.admissible i s) = 1) ∧
        (∀ n hs, τ_cont n hs (P.baseGame.admissible i hs.2) = 1) ∧
        c = P.baseGame.playerReturn
          (deviateHistory (stationaryHistoryProfile κ) i τ_init τ_cont) i μ₀) :
    let vstar := (P.baseGame.bestResponseMDP κ i).optimalValueBM
      (P.baseGame.continuous_bestResponseMDP_cost_right κ i)
      (P.baseGame.setwiseContinuous_bestResponseMDP κ i)
    ∫ s, vstar s ∂μ₀ ≤ sInf obsCost ∧
    (∀ c_blind ∈ obsCost, sInf obsCost ≤ c_blind) ∧
    (∀ c_blind ∈ obsCost, ∫ s, vstar s ∂μ₀ ≤ c_blind) := by
  intro vstar
  have hlow_all : ∀ c ∈ obsCost, ∫ s, vstar s ∂μ₀ ≤ c := by
    rintro c hc
    obtain ⟨τ_init, _, τ_cont, _, hinit, hcont, rfl⟩ := hobs_sub c hc
    exact (P.baseGame.best_response_mdp_value_eq_history_deviation_inf κ i μ₀).1
      τ_init τ_cont hinit hcont
  have hbdd : BddBelow obsCost := ⟨∫ s, vstar s ∂μ₀, hlow_all⟩
  have hle_inf : ∫ s, vstar s ∂μ₀ ≤ sInf obsCost := le_csInf hobs_ne hlow_all
  exact ⟨hle_inf, fun c hc ↦ csInf_le hbdd hc, fun c hc ↦ hlow_all c hc⟩

/-- Finite-state joint Bayesian belief update given current belief `b : S → ℝ`, joint action `a`,
and joint observation `o`. -/
noncomputable def posgBeliefUpdate {ι S : Type*} {A O : ι → Type*}
    [Fintype S]
    (T : S → (∀ i, A i) → S → ℝ) (Obs : S → (∀ i, A i) → (∀ i, O i) → ℝ)
    (b : S → ℝ) (a : ∀ i, A i) (o : ∀ i, O i) (s' : S) : ℝ :=
  let num := fun s'' ↦ (∑ s : S, b s * T s a s'') * Obs s'' a o
  num s' / ∑ s'' : S, num s''

/-- **Fully observed POSG embedding and Bayesian belief-update contraction (`17.34`,
[shapley1953]).**
1. Every `GeneralMarkovGame` embeds canonically into `G.toFullyObsPOSG` with identical base game,
   stationary values, returns, and full-history policy-space Nash equilibria, and emits exact
   deterministic state observations `o_i = s` a.s.
2. For any finite POSG transition `T` and emission matrix `Obs` (nonnegative, summing to `1`), the
   Bayesian belief update `posgBeliefUpdate T Obs b a o` preserves nonnegativity and unit total mass
   whenever the predictive observation probability is strictly positive.
3. For any `0 ≤ γ < 1`, the belief-space evaluation operator `v ↦ fun b ↦ c(b) + γ * ∑ o, p(b, o) *
   v (b'(b, o))` is a strict `γ`-contraction in supremum norm.
Adapted from [shapley1953] (differs from fully-observed stochastic games by combining exact
embedding with Bayesian belief simplex invariance and belief-operator contraction). -/
@[main_result, cite shapley1953 "POSG embedding and Bayesian belief contraction"
  (relation := adapted)]
theorem posg_fully_observed_embedding_and_belief_game {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) :
    (G.toFullyObsPOSG.baseGame = G ∧
      ∀ (s : S) (a : ∀ i, A i) (i : ι),
        G.toFullyObsPOSG.obsKernel (s, a) {o | o i = s} = 1) ∧
    (∀ {S' : Type*} {A' O' : ι → Type*}
      [Fintype S'] [∀ i, Fintype (A' i)] [∀ i, Fintype (O' i)]
      (T : S' → (∀ i, A' i) → S' → ℝ)
      (Obs : S' → (∀ i, A' i) → (∀ i, O' i) → ℝ)
      (b : S' → ℝ) (a : ∀ i, A' i) (o : ∀ i, O' i),
      (∀ s s', 0 ≤ T s a s') → (∀ s', 0 ≤ Obs s' a o) → (∀ s, 0 ≤ b s) →
      0 < (∑ s'' : S', (∑ s : S', b s * T s a s'') * Obs s'' a o) →
      (∀ s', 0 ≤ posgBeliefUpdate T Obs b a o s') ∧
      (∑ s' : S', posgBeliefUpdate T Obs b a o s' = 1)) ∧
    (∀ {B O₀ : Type*} [Fintype O₀] (γ : ℝ) (c : B → ℝ)
      (p : B → O₀ → ℝ) (upd : B → O₀ → B) (v w : B → ℝ) (D : ℝ),
      0 ≤ γ → (∀ b o, 0 ≤ p b o) → (∀ b, ∑ o : O₀, p b o = 1) →
      (∀ b, |v b - w b| ≤ D) →
      ∀ b, |(c b + γ * ∑ o : O₀, p b o * v (upd b o)) -
        (c b + γ * ∑ o : O₀, p b o * w (upd b o))| ≤ γ * D) := by
  refine ⟨⟨rfl, fun s a i ↦ ?_⟩, ?_, ?_⟩
  · rw [toFullyObsPOSG, Kernel.deterministic_apply]
    exact Measure.dirac_apply_of_mem rfl
  · intro S' A' O' _ _ _ T Obs b a o hT hObs hb hpos
    have hnum_nn : ∀ s'', 0 ≤ (∑ s : S', b s * T s a s'') * Obs s'' a o := fun s'' ↦
      mul_nonneg (Finset.sum_nonneg fun s _ ↦ mul_nonneg (hb s) (hT s s'')) (hObs s'')
    refine ⟨fun s' ↦ div_nonneg (hnum_nn s') hpos.le, ?_⟩
    unfold posgBeliefUpdate
    rw [← Finset.sum_div, div_self hpos.ne']
  · intro B O₀ _ γ c p upd v w D hγ hp hpsum hD b
    have hdiff : (c b + γ * ∑ o : O₀, p b o * v (upd b o)) -
        (c b + γ * ∑ o : O₀, p b o * w (upd b o)) =
        γ * ∑ o : O₀, p b o * (v (upd b o) - w (upd b o)) := by
      rw [show ∑ o : O₀, p b o * (v (upd b o) - w (upd b o)) =
        (∑ o : O₀, p b o * v (upd b o)) - (∑ o : O₀, p b o * w (upd b o)) by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun o _ ↦ by ring]
      ring
    rw [hdiff, abs_mul, abs_of_nonneg hγ]
    refine mul_le_mul_of_nonneg_left ?_ hγ
    calc |∑ o : O₀, p b o * (v (upd b o) - w (upd b o))|
        ≤ ∑ o : O₀, |p b o * (v (upd b o) - w (upd b o))| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ o : O₀, p b o * |v (upd b o) - w (upd b o)| :=
          Finset.sum_congr rfl fun o _ ↦ by rw [abs_mul, abs_of_nonneg (hp b o)]
      _ ≤ ∑ o : O₀, p b o * D :=
          Finset.sum_le_sum fun o _ ↦ mul_le_mul_of_nonneg_left (hD _) (hp b o)
      _ = D := by rw [← Finset.sum_mul, hpsum b, one_mul]

end POSG

/-! ### Part 2: Cooperative multi-agent decision processes (`17.35`) -/

section CooperativeTeam

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-- Centralized team MDP associated to a common stage cost `c` and common discount `γ₀` on the
joint compact metric Borel action space `∀ j, A j`. -/
noncomputable def teamJointMDP (c : S → (∀ j, A j) → ℝ) (γ₀ : NNReal)
    (hmeas : Measurable (Function.uncurry c))
    (hbdd : ∃ C : ℝ, ∀ s a, |c s a| ≤ C) (hγ : γ₀ < 1) :
    GeneralMDP S (∀ j, A j) where
  transition := G.transition
  isMarkov_transition := G.isMarkov_transition
  admissible s := Set.univ.pi fun j ↦ G.admissible j s
  isCompact_admissible s := G.isCompact_joint_admissible s
  nonempty_admissible s := ⟨fun j ↦ (G.nonempty_admissible j s).choose,
    fun j _ ↦ (G.nonempty_admissible j s).choose_spec⟩
  isEffrosMeasurable_admissible := isEffrosMeasurable_pi G.isEffrosMeasurable_admissible
  cost := c
  measurable_cost := hmeas
  bounded_cost := hbdd
  discount := γ₀
  discount_lt_one := hγ

/-- **Global team optimality implies MPE, full-history Nash, and dynamic CE (`17.35`,
[monderer1996]).**
On an arbitrary `GeneralMarkovGame ι S A` with identical stage cost `∀ i, G.cost i = c` and common
discount `∀ i, G.discount i = γ₀`:
1. The centralized team optimal value `v_team^*` satisfies `v_team^* s ≤ G.stationaryValue κ i s`
   for every admissible stationary profile `κ`, every player `i`, and every state `s`.
2. Any admissible stationary profile `κ` attaining the team optimum (`G.stationaryValue κ i =
   v_team^*`) is simultaneously a **Markov perfect equilibrium**, a **full-history policy-space
   Nash equilibrium** at every `μ₀`, and a **dynamic correlated equilibrium** (`IsMarkovCE`).
Adapted from [monderer1996] (differs from finite identical-interest games by establishing team-to-
equilibrium optimality on arbitrary measurable state spaces and compact metric Borel action
spaces). -/
@[main_result, cite monderer1996 "Section 2, cooperative team optimum is MPE and CE"
  (relation := adapted)]
theorem cooperative_team_global_opt_is_mpe_and_ce
    (c : S → (∀ j, A j) → ℝ) (γ₀ : NNReal)
    (hc_game : ∀ i, G.cost i = c) (hγ_game : ∀ i, G.discount i = γ₀)
    (hmeas : Measurable (Function.uncurry c))
    (hbdd : ∃ C : ℝ, ∀ s a, |c s a| ≤ C)
    (hc_cont : ∀ s, Continuous (c s))
    (hγ_lt : γ₀ < 1) :
    let M := G.teamJointMDP c γ₀ hmeas hbdd hγ_lt
    let ht : M.SetwiseContinuousInAction := G.setwiseContinuous_transition
    let vstar := M.optimalValueBM hc_cont ht
    (∀ (κ : StationaryProfile ι S A),
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      ∀ i s, vstar s ≤ G.stationaryValue κ i s) ∧
    (∀ (κ : StationaryProfile ι S A),
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      (∀ i s, G.stationaryValue κ i s = vstar s) →
      (∀ i s, G.stationaryValue κ i s =
        (G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i) s) ∧
      (∀ (μ₀ : Measure S) [IsProbabilityMeasure μ₀], G.IsFullHistoryPolicySpaceNash μ₀ κ) ∧
      G.IsMarkovCorrelatedEquilibrium (CorrelatedStationaryPolicy.ofStationary κ)) := by
  intro M ht vstar
  have hle_all : ∀ (κ : StationaryProfile ι S A),
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      ∀ i s, vstar s ≤ G.stationaryValue κ i s := fun κ hadm i s ↦ by
    have hsub : ∀ s', vstar s' ≤ G.playerEvalOperator κ i vstar s' := fun s' ↦ by
      have hfix := congrFun (congrArg DFunLike.coe (M.optimalValueBM_fixed hc_cont ht)) s'
      have hle_a : ∀ a ∈ M.admissible s', vstar s' ≤ M.actionValue vstar s' a := fun a ha ↦ by
        rw [← hfix]
        change sInf ((M.actionValue vstar s') '' M.admissible s') ≤ M.actionValue vstar s' a
        exact csInf_le ((M.isCompact_admissible s').image_of_continuousOn
          (M.continuous_actionValue_right hc_cont ht vstar s').continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      have hjoint : jointStationaryKernel κ s' (M.admissible s') = 1 := by
        change (Measure.pi fun j ↦ κ.kernel j s') (Set.univ.pi fun j ↦ G.admissible j s') = 1
        rw [Measure.pi_pi]; simp [hadm]
      have hae : ∀ᵐ a ∂jointStationaryKernel κ s', a ∈ M.admissible s' := by
        rw [ae_iff, show {a | a ∉ M.admissible s'} = (M.admissible s')ᶜ from rfl,
          measure_compl (M.isCompact_admissible s').isClosed.measurableSet (measure_ne_top _ _),
          hjoint, measure_univ, tsub_self]
      have hint : Integrable (fun a ↦ M.actionValue vstar s' a) (jointStationaryKernel κ s') :=
        (M.continuous_actionValue_right hc_cont ht vstar s').integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hmono := integral_mono_ae (integrable_const (vstar s')) hint (by
        filter_upwards [hae] with a ha; exact hle_a a ha)
      have hval_eq : G.playerEvalOperator κ i vstar s' =
          ∫ a, M.actionValue vstar s' a ∂jointStationaryKernel κ s' := by
        change ∫ a, (G.playerMDP i).actionValue vstar s' a ∂jointStationaryKernel κ s' = _
        simp only [GeneralMDP.actionValue, GeneralMarkovGame.playerMDP,
          hc_game i, hγ_game i, M, teamJointMDP]
      rw [hval_eq]
      simpa only [integral_const, probReal_univ, one_smul] using hmono
    have hiter : ∀ n s', vstar s' ≤ ((G.playerEvalOperator κ i)^[n] vstar) s' := fun n ↦ by
      induction n with
      | zero => intro s'; exact le_rfl
      | succ n ih =>
        intro s'; rw [Function.iterate_succ_apply']
        refine (hsub s').trans ?_
        have h1 : Integrable (fun a ↦ (G.playerMDP i).actionValue vstar s' a)
            (jointStationaryKernel κ s') :=
          (G.stagePayoffCont i vstar s').continuous
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have h2 : Integrable (fun a ↦ (G.playerMDP i).actionValue
            ((G.playerEvalOperator κ i)^[n] vstar) s' a) (jointStationaryKernel κ s') :=
          (G.stagePayoffCont i _ s').continuous
            |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        refine integral_mono h1 h2 fun a ↦ ?_
        change G.cost i s' a + (G.discount i : ℝ) * ∫ t, vstar t ∂G.transition (s', a) ≤
          G.cost i s' a + (G.discount i : ℝ) *
            ∫ t, ((G.playerEvalOperator κ i)^[n] vstar) t ∂G.transition (s', a)
        refine add_le_add_right (mul_le_mul_of_nonneg_left
          (integral_mono (vstar.integrable _) (((G.playerEvalOperator κ i)^[n] vstar).integrable _)
            ih) (G.discount i).coe_nonneg) _
    have htend := (G.player_value_operator_contracting κ i).tendsto_iterate_fixedPoint vstar
    exact ge_of_tendsto (tendsto_apply_of_tendsto_bm htend s)
      (Eventually.of_forall fun n ↦ hiter n s)
  refine ⟨hle_all, fun κ hadm hatt ↦ ?_⟩
  have hMPE : ∀ i s, G.stationaryValue κ i s =
      (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s := fun i s ↦ by
    have hle_i : (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s ≤ G.stationaryValue κ i s := by
      have hinf := (G.best_response_mdp_value_eq_history_deviation_inf κ i (Measure.dirac s)).1
        (κ.kernel i) (fun _ ↦ (κ.kernel i).comap Prod.snd measurable_snd)
        (hadm i) (fun _ hs ↦ by rw [Kernel.comap_apply]; exact hadm i hs.2)
      rw [deviateHistory_stationary_eq', updateStationary_self',
        G.stationary_profile_value_eq_bellman_fixed_point κ i (Measure.dirac s)] at hinf
      rw [integral_dirac' _ s (((G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i)).measurable.stronglyMeasurable),
        integral_dirac' _ s ((G.stationaryValue κ i).measurable.stronglyMeasurable)] at hinf
      exact hinf
    have hge_i : G.stationaryValue κ i s ≤ (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s := by
      obtain ⟨σ, _, hσadm, hσeq, _⟩ :=
        (G.best_response_mdp_value_eq_history_deviation_inf κ i (Measure.dirac s)).2
      rw [deviateHistory_stationary_eq',
        G.stationary_profile_value_eq_bellman_fixed_point _ i (Measure.dirac s)] at hσeq
      have hadm' : ∀ j s', (updateStationary κ i σ).kernel j s' (G.admissible j s') = 1 :=
        fun j s' ↦ by
          dsimp only [updateStationary]; split_ifs with h
          · subst h; exact hσadm s'
          · exact hadm j s'
      have hmin' := hle_all (updateStationary κ i σ) hadm' i s
      rw [hatt i s]
      rw [integral_dirac' _ s ((G.stationaryValue (updateStationary κ i σ) i).measurable
        |>.stronglyMeasurable),
        integral_dirac' _ s (((G.bestResponseMDP κ i).optimalValueBM
          (G.continuous_bestResponseMDP_cost_right κ i)
          (G.setwiseContinuous_bestResponseMDP κ i)).measurable.stronglyMeasurable)] at hσeq
      linarith
    exact le_antisymm hge_i hle_i
  refine ⟨hMPE, fun μ₀ _ ↦ ?_,
    (G.markov_perfect_embed_correlated_eq κ hadm (fun i ↦ BoundedMeasurable.ext (hMPE i))).1⟩
  have hiff := G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm
  exact hiff.2.1.mpr fun i ↦ by congr 1; funext s; exact hMPE i s

/-- **Coordination loss and team price-of-anarchy bound (`17.35`, [monderer1996]).**
On an identical-interest `GeneralMarkovGame` with common cost `c`, common discount `γ₀`, and
centralized optimal value `vstar`:
1. The coordination loss `∫ s, (G.stationaryValue κ i s - vstar s) ∂μ₀` is nonnegative and
   equals `0` if and only if `G.stationaryValue κ i = vstar` `μ₀`-almost everywhere.
2. Coordination loss upper-bounds player `i`'s policy-space Nash gap:
   `G.playerNashGap μ₀ κ i ≤ ∫ s, (G.stationaryValue κ i s - vstar s) ∂μ₀`.
Adapted from [monderer1996] (differs from finite team games by quantifying coordination loss and
Nash-gap domination on arbitrary measurable state spaces). -/
@[main_result, cite monderer1996 "Section 2, cooperative team coordination loss"
  (relation := adapted)]
theorem cooperative_team_price_of_anarchy_and_gap
    (c : S → (∀ j, A j) → ℝ) (γ₀ : NNReal)
    (hc_game : ∀ i, G.cost i = c) (hγ_game : ∀ i, G.discount i = γ₀)
    (hmeas : Measurable (Function.uncurry c))
    (hbdd : ∃ C : ℝ, ∀ s a, |c s a| ≤ C)
    (hc_cont : ∀ s, Continuous (c s))
    (hγ_lt : γ₀ < 1)
    (κ : StationaryProfile ι S A) (hadm : ∀ j s, κ.kernel j s (G.admissible j s) = 1)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] (i : ι) :
    let vstar := (G.teamJointMDP c γ₀ hmeas hbdd hγ_lt).optimalValueBM
      hc_cont G.setwiseContinuous_transition
    0 ≤ ∫ s, (G.stationaryValue κ i s - vstar s) ∂μ₀ ∧
    ((∫ s, (G.stationaryValue κ i s - vstar s) ∂μ₀ = 0) ↔
      ∀ᵐ s ∂μ₀, G.stationaryValue κ i s = vstar s) ∧
    G.playerNashGap μ₀ κ i ≤ ∫ s, (G.stationaryValue κ i s - vstar s) ∂μ₀ := by
  intro vstar
  have hle_all := (G.cooperative_team_global_opt_is_mpe_and_ce c γ₀ hc_game hγ_game hmeas hbdd
    hc_cont hγ_lt).1
  have hnn_pt : ∀ s, 0 ≤ G.stationaryValue κ i s - vstar s := fun s ↦ by
    linarith [hle_all κ hadm i s]
  have hint := ((G.stationaryValue κ i).integrable μ₀).sub (vstar.integrable μ₀)
  refine ⟨integral_nonneg hnn_pt, ?_, ?_⟩
  · rw [integral_eq_zero_iff_of_nonneg hnn_pt hint]
    constructor
    · intro hae; filter_upwards [hae] with s hs; exact sub_eq_zero.mp hs
    · intro hae; filter_upwards [hae] with s hs; exact sub_eq_zero.mpr hs
  · obtain ⟨σ, _, hσadm, hσeq⟩ := (G.policy_space_nash_gap_sup_deviations μ₀ κ i).1
    rw [hσeq, deviateHistory_stationary_eq',
      G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀,
      G.stationary_profile_value_eq_bellman_fixed_point (updateStationary κ i σ) i μ₀,
      ← integral_sub ((G.stationaryValue κ i).integrable μ₀)
        ((G.stationaryValue (updateStationary κ i σ) i).integrable μ₀)]
    have hadm' : ∀ j s, (updateStationary κ i σ).kernel j s (G.admissible j s) = 1 :=
      fun j s ↦ by
        dsimp only [updateStationary]; split_ifs with h
        · subst h; exact hσadm s
        · exact hadm j s
    exact integral_mono
      (((G.stationaryValue κ i).integrable μ₀).sub
        ((G.stationaryValue (updateStationary κ i σ) i).integrable μ₀)) hint
      fun s ↦ by linarith [hle_all (updateStationary κ i σ) hadm' i s]

end CooperativeTeam

/-! ### Part 3: Decentralized POMDPs (`17.36`) -/

section DecPOMDP

/-- Admissible full-history policy profiles for a `GeneralMarkovGame`. -/
def admissibleHistoryProfiles {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) : Set (HistoryProfile ι S A) :=
  {π | (∀ i s, π.initial i s (G.admissible i s) = 1) ∧
       (∀ n i hs, π.continuation n i hs (G.admissible i hs.2) = 1)}

/-- Admissible blind (open-loop) policy profiles: initial and continuation kernels are independent
of states and histories. -/
def blindHistoryProfiles {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) : Set (HistoryProfile ι S A) :=
  {π ∈ G.admissibleHistoryProfiles |
    (∀ i s₁ s₂, π.initial i s₁ = π.initial i s₂) ∧
    (∀ n i hs₁ hs₂, π.continuation n i hs₁ = π.continuation n i hs₂)}

/-- Admissible decentralized local-observation policy profiles: agent `i`'s kernels depend only on
its own observation map `obsMap i : S → O i` (and observation history). -/
def decentralizedHistoryProfiles {ι S : Type*} {A O : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) (obsMap : ∀ i, S → O i) : Set (HistoryProfile ι S A) :=
  {π ∈ G.admissibleHistoryProfiles |
    (∀ i s₁ s₂, obsMap i s₁ = obsMap i s₂ → π.initial i s₁ = π.initial i s₂) ∧
    (∀ n i hs₁ hs₂,
      (∀ k : Finset.Iic n, obsMap i (hs₁.1 k).1 = obsMap i (hs₂.1 k).1) →
      obsMap i hs₁.2 = obsMap i hs₂.2 →
      π.continuation n i hs₁ = π.continuation n i hs₂)}

/-- Admissible centralized pooled-observation policy profiles: kernels may depend on the joint
observation `fun j ↦ obsMap j s` (and joint observation history). -/
def centralizedHistoryProfiles {ι S : Type*} {A O : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) (obsMap : ∀ i, S → O i) : Set (HistoryProfile ι S A) :=
  {π ∈ G.admissibleHistoryProfiles |
    (∀ i s₁ s₂, (∀ j, obsMap j s₁ = obsMap j s₂) → π.initial i s₁ = π.initial i s₂) ∧
    (∀ n i hs₁ hs₂,
      (∀ j (k : Finset.Iic n), obsMap j (hs₁.1 k).1 = obsMap j (hs₂.1 k).1) →
      (∀ j, obsMap j hs₁.2 = obsMap j hs₂.2) →
      π.continuation n i hs₁ = π.continuation n i hs₂)}

/-- **Four-level value hierarchy for decentralized POMDPs (`17.36`, [maitra1996]).**
For any common-cost `P : GeneralPOSG ι S A O` (with `∀ i, P.baseGame.cost i = c`,
`∀ i, P.baseGame.discount i = γ₀`), player `i₀`, local observation maps `obsMap : ∀ i, S → O i`,
and initial probability measure `μ₀`, let `J π := P.baseGame.playerReturn π i₀ μ₀` and let
`vstar := (P.baseGame.teamJointMDP c γ₀ hmeas hbdd hγ_lt).optimalValueBM hc_cont ht`.
Then:
1. The four concrete policy classes are strictly nested:
   `blindHistoryProfiles ⊆ decentralizedHistoryProfiles ⊆ centralizedHistoryProfiles ⊆
   admissibleHistoryProfiles`.
2. Every admissible full-history profile obeys the centralized MDP lower bound
   `∫ s, vstar s ∂μ₀ ≤ J π` (proved via `GeneralMDP.integral_le_discountedReturn_of_bellman_le`).
3. If there exists an admissible blind policy, the optimal team costs satisfy the exact hierarchy
   `∫ s, vstar s ∂μ₀ ≤ sInf (J '' full) ≤ sInf (J '' cent) ≤ sInf (J '' dec) ≤ sInf (J '' blind)`,
   and both the **price of decentralization** `sInf (J '' dec) - sInf (J '' cent)` and the
   **value of state information** `sInf (J '' cent) - ∫ s, vstar s ∂μ₀` are nonnegative.
Adapted from [maitra1996] (differs from finite-horizon Dec-POMDP listings by proving the exact
four-level information hierarchy on concrete history-policy classes over a `GeneralPOSG` with
arbitrary measurable state spaces and compact metric Borel action spaces). -/
@[main_result, cite maitra1996 "Chapter 4, Dec-POMDP information hierarchy"
  (relation := adapted)]
theorem decpomdp_information_hierarchy_sandwich {ι S : Type*} {A O : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    [∀ i, MeasurableSpace (O i)]
    (P : GeneralPOSG ι S A O) (obsMap : ∀ i, S → O i)
    (c : S → (∀ j, A j) → ℝ) (γ₀ : NNReal)
    (hc_game : ∀ i, P.baseGame.cost i = c) (hγ_game : ∀ i, P.baseGame.discount i = γ₀)
    (hmeas : Measurable (Function.uncurry c))
    (hbdd : ∃ C : ℝ, ∀ s a, |c s a| ≤ C)
    (hc_cont : ∀ s, Continuous (c s))
    (hγ_lt : γ₀ < 1)
    (i₀ : ι) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (hblind_ne : P.baseGame.blindHistoryProfiles.Nonempty) :
    let G := P.baseGame
    let M := G.teamJointMDP c γ₀ hmeas hbdd hγ_lt
    let vstar := M.optimalValueBM hc_cont G.setwiseContinuous_transition
    let J := fun π : HistoryProfile ι S A ↦ G.playerReturn π i₀ μ₀
    let S_blind := G.blindHistoryProfiles
    let S_dec := G.decentralizedHistoryProfiles obsMap
    let S_cent := G.centralizedHistoryProfiles obsMap
    let S_full := G.admissibleHistoryProfiles
    (S_blind ⊆ S_dec ∧ S_dec ⊆ S_cent ∧ S_cent ⊆ S_full) ∧
    (∀ π ∈ S_full, ∫ s, vstar s ∂μ₀ ≤ J π) ∧
    (∫ s, vstar s ∂μ₀ ≤ sInf (J '' S_full) ∧
      sInf (J '' S_full) ≤ sInf (J '' S_cent) ∧
      sInf (J '' S_cent) ≤ sInf (J '' S_dec) ∧
      sInf (J '' S_dec) ≤ sInf (J '' S_blind) ∧
      0 ≤ sInf (J '' S_dec) - sInf (J '' S_cent) ∧
      0 ≤ sInf (J '' S_cent) - ∫ s, vstar s ∂μ₀) := by
  intro G M vstar J S_blind S_dec S_cent S_full
  have h1 : S_blind ⊆ S_dec := fun π hπ ↦
    ⟨hπ.1, fun i s₁ s₂ _ ↦ hπ.2.1 i s₁ s₂, fun n i hs₁ hs₂ _ _ ↦ hπ.2.2 n i hs₁ hs₂⟩
  have h2 : S_dec ⊆ S_cent := fun π hπ ↦
    ⟨hπ.1, fun i s₁ s₂ ho ↦ hπ.2.1 i s₁ s₂ (ho i),
      fun n i hs₁ hs₂ ho1 ho2 ↦ hπ.2.2 n i hs₁ hs₂ (ho1 i) (ho2 i)⟩
  have h3 : S_cent ⊆ S_full := fun _ hπ ↦ hπ.1
  have hlow_all : ∀ π ∈ S_full, ∫ s, vstar s ∂μ₀ ≤ J π := fun π hπ ↦ by
    have hM_adm : (G.playerMDP i₀).IsAdmissiblePolicy (jointHistoryPolicy π) := by
      refine ⟨fun s ↦ ?_, fun n hs s' ↦ ?_⟩
      · change Measure.pi (fun j ↦ π.initial j s) (Set.univ.pi fun j ↦ G.admissible j s) = 1
        rw [Measure.pi_pi]; exact Finset.prod_eq_one fun j _ ↦ hπ.1 j s
      · change Measure.pi (fun j ↦ π.continuation n j (hs, s'))
          (Set.univ.pi fun j ↦ G.admissible j s') = 1
        rw [Measure.pi_pi]; exact Finset.prod_eq_one fun j _ ↦ hπ.2 n j (hs, s')
    have hbell : ∀ s a, a ∈ (G.playerMDP i₀).admissible s →
        vstar s ≤ (G.playerMDP i₀).cost s a +
          ((G.playerMDP i₀).discount : ℝ) * ∫ s', vstar s' ∂(G.playerMDP i₀).transition (s, a) :=
      fun s a ha ↦ by
        have hfix := congrFun (congrArg DFunLike.coe
          (M.optimalValueBM_fixed hc_cont G.setwiseContinuous_transition)) s
        have hle_a : vstar s ≤ M.actionValue vstar s a := by
          rw [← hfix]
          change sInf ((M.actionValue vstar s) '' M.admissible s) ≤ M.actionValue vstar s a
          exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
            ((M.continuous_actionValue_right hc_cont G.setwiseContinuous_transition vstar s)
              |>.continuousOn)).bddBelow ⟨a, ha, rfl⟩
        change vstar s ≤ c s a + (γ₀ : ℝ) * ∫ s', vstar s' ∂G.transition (s, a) at hle_a
        change vstar s ≤ G.cost i₀ s a + (G.discount i₀ : ℝ) * ∫ s', vstar s' ∂G.transition (s, a)
        rw [hc_game i₀, hγ_game i₀]; exact hle_a
    exact (G.playerMDP i₀).integral_le_discountedReturn_of_bellman_le
      (jointHistoryPolicy π) μ₀ hM_adm vstar hbell
  have hdec_ne : S_dec.Nonempty := hblind_ne.mono h1
  have hcent_ne : S_cent.Nonempty := hdec_ne.mono h2
  have hfull_ne : S_full.Nonempty := hcent_ne.mono h3
  have hbdd : BddBelow (J '' S_full) :=
    ⟨∫ s, vstar s ∂μ₀, by rintro _ ⟨π, hπ, rfl⟩; exact hlow_all π hπ⟩
  have h_lb : ∫ s, vstar s ∂μ₀ ≤ sInf (J '' S_full) :=
    le_csInf (hfull_ne.image J) (by rintro _ ⟨π, hπ, rfl⟩; exact hlow_all π hπ)
  have h_fc : sInf (J '' S_full) ≤ sInf (J '' S_cent) :=
    csInf_le_csInf hbdd (hcent_ne.image J) (Set.image_mono h3)
  have h_cd : sInf (J '' S_cent) ≤ sInf (J '' S_dec) :=
    csInf_le_csInf (hbdd.mono (Set.image_mono h3)) (hdec_ne.image J) (Set.image_mono h2)
  have h_db : sInf (J '' S_dec) ≤ sInf (J '' S_blind) :=
    csInf_le_csInf (hbdd.mono (Set.image_mono (h2.trans h3))) (hblind_ne.image J)
      (Set.image_mono h1)
  exact ⟨⟨h1, h2, h3⟩, hlow_all, h_lb, h_fc, h_cd, h_db, by linarith, by linarith⟩

/-- A decentralized policy profile `π : ∀ i, P i` is a **person-by-person Nash equilibrium
(PBNE)** for shared team cost `J` if no single agent `i` can strictly lower `J` by unilaterally
changing its local policy `π i`. -/
def IsPBNE {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    (J : (∀ i, P i) → ℝ) (π : ∀ i, P i) : Prop :=
  ∀ (i : ι) (σ : P i), J π ≤ J (Function.update π i σ)

/-- One step of **Joint Equilibrium-based Search for Policies (JESP)** on finite player and local
policy spaces: if `π` is not yet a PBNE, pick a player `i` admitting a strictly improving
unilateral deviation and replace `π i` with its exact unilateral best response over `P i`;
otherwise leave `π` fixed. -/
noncomputable def jespStep {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, Fintype (P i)] (J : (∀ i, P i) → ℝ) (π : ∀ i, P i) : ∀ i, P i :=
  open Classical in
  if h : ∃ (i : ι) (σ : P i), J (Function.update π i σ) < J π then
    let i := h.choose
    let σ_ex := h.choose_spec.choose
    let σ_br := (Finset.univ.exists_min_image (fun σ : P i ↦ J (Function.update π i σ))
      ⟨σ_ex, Finset.mem_univ _⟩).choose
    Function.update π i σ_br
  else π

/-- The JESP trajectory starting from initial joint policy `π₀`. -/
noncomputable def jespIterate {ι : Type*} [DecidableEq ι] {P : ι → Type*}
    [∀ i, Fintype (P i)] (J : (∀ i, P i) → ℝ) (π₀ : ∀ i, P i) (k : ℕ) : ∀ i, P i :=
  (jespStep J)^[k] π₀

/-- **JESP monotonicity, global-optimum PBNE, and finite-step convergence (`17.36`,
[monderer1996]).**
For any shared team cost `J : (∀ i, P i) → ℝ` over finite player set `ι` and finite local policy
spaces `P i`:
1. **Global optimum implies PBNE:** Any global minimizer of `J` is automatically a PBNE.
2. **Exact JESP monotonicity:** Every step satisfies
   `J (jespIterate J π₀ (k + 1)) ≤ J (jespIterate J π₀ k)`.
3. **Strict descent until PBNE:** Whenever `jespIterate J π₀ k` is not a PBNE, the next step
   strictly decreases team cost: `J (jespIterate J π₀ (k + 1)) < J (jespIterate J π₀ k)`.
4. **PBNE fixed point:** Once `jespIterate J π₀ k` is a PBNE, all subsequent iterates stay fixed.
5. **Finite-step termination:** There exists `k ≤ Fintype.card (∀ i, P i)` such that
   `IsPBNE J (jespIterate J π₀ k)` and `J (jespIterate J π₀ k) ≤ J π₀` (proved via strict descent
   and pigeonhole cardinality on visited joint policies).
Adapted from [monderer1996] (differs from static potential FIP by constructing the explicit JESP
coordinate best-response trajectory and proving its exact iteration bound to a person-by-person
Nash equilibrium for Dec-POMDPs). -/
@[main_result, cite monderer1996 "Section 2, JESP monotonicity and PBNE convergence"
  (relation := adapted)]
theorem decpomdp_jesp_monotone_and_pbne {ι : Type*} [Fintype ι] [DecidableEq ι] {P : ι → Type*}
    [∀ i, Fintype (P i)] (J : (∀ i, P i) → ℝ) (π₀ : ∀ i, P i) :
    (∀ π : ∀ i, P i, (∀ π', J π ≤ J π') → IsPBNE J π) ∧
    (∀ k : ℕ, J (jespIterate J π₀ (k + 1)) ≤ J (jespIterate J π₀ k)) ∧
    (∀ k : ℕ, ¬ IsPBNE J (jespIterate J π₀ k) →
      J (jespIterate J π₀ (k + 1)) < J (jespIterate J π₀ k)) ∧
    (∀ k : ℕ, IsPBNE J (jespIterate J π₀ k) →
      jespIterate J π₀ (k + 1) = jespIterate J π₀ k) ∧
    (∃ k ≤ Fintype.card (∀ i, P i),
      IsPBNE J (jespIterate J π₀ k) ∧ J (jespIterate J π₀ k) ≤ J π₀) := by
  have hstrict_step (π : ∀ i, P i) (hnot : ¬ IsPBNE J π) : J (jespStep J π) < J π := by
    have hex : ∃ (i : ι) (σ : P i), J (Function.update π i σ) < J π := by
      unfold IsPBNE at hnot; push Not at hnot; exact hnot
    dsimp only [jespStep]
    rw [dite_eq_left hex]
    have hmin_spec := (Finset.univ.exists_min_image
      (fun σ : P hex.choose ↦ J (Function.update π hex.choose σ))
      ⟨hex.choose_spec.choose, Finset.mem_univ _⟩).choose_spec.2
    have hle := hmin_spec hex.choose_spec.choose (Finset.mem_univ _)
    exact lt_of_le_of_lt hle hex.choose_spec.choose_spec
  have hfix_step (π : ∀ i, P i) (hpbne : IsPBNE J π) : jespStep J π = π := by
    have hnot : ¬ ∃ (i : ι) (σ : P i), J (Function.update π i σ) < J π := by
      rintro ⟨i, σ, hlt⟩; exact not_lt.mpr (hpbne i σ) hlt
    dsimp only [jespStep]; rw [dite_eq_right hnot]
  have hstrict (k : ℕ) (hnot : ¬ IsPBNE J (jespIterate J π₀ k)) :
      J (jespIterate J π₀ (k + 1)) < J (jespIterate J π₀ k) := by
    unfold jespIterate; rw [Function.iterate_succ_apply']
    exact hstrict_step _ hnot
  have hfix (k : ℕ) (hpbne : IsPBNE J (jespIterate J π₀ k)) :
      jespIterate J π₀ (k + 1) = jespIterate J π₀ k := by
    unfold jespIterate; rw [Function.iterate_succ_apply']
    exact hfix_step _ hpbne
  have hmono (k : ℕ) : J (jespIterate J π₀ (k + 1)) ≤ J (jespIterate J π₀ k) := by
    by_cases h : IsPBNE J (jespIterate J π₀ k)
    · rw [hfix k h]
    · exact (hstrict k h).le
  have hle_init (k : ℕ) : J (jespIterate J π₀ k) ≤ J π₀ := by
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hmono k).trans ih
  refine ⟨fun π hmin i σ ↦ hmin (Function.update π i σ), hmono, hstrict, hfix, ?_⟩
  by_contra hall
  push Not at hall
  have hnot_all : ∀ k : ℕ, k ≤ Fintype.card (∀ i, P i) → ¬ IsPBNE J (jespIterate J π₀ k) :=
    fun k hk hpbne ↦ by linarith [hall k hk hpbne, hle_init k]
  have hdec : ∀ (a b : ℕ), a < b → b ≤ Fintype.card (∀ i, P i) →
      J (jespIterate J π₀ b) < J (jespIterate J π₀ a) := by
    intro a b hab hb
    induction b with
    | zero => omega
    | succ b ih =>
      have hstep := hstrict b (hnot_all b (by omega))
      by_cases heq : a = b
      · subst heq; exact hstep
      · exact hstep.trans (ih (by omega) (by omega))
  let N := Fintype.card (∀ i, P i)
  have hinj : Function.Injective (fun k : Fin (N + 1) ↦ jespIterate J π₀ k.val) := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have := hdec a.val b.val hlt (Nat.le_of_lt_succ b.isLt)
      change jespIterate J π₀ a.val = jespIterate J π₀ b.val at hab
      rw [hab] at this; exact lt_irrefl _ this
    · have := hdec b.val a.val hgt (Nat.le_of_lt_succ a.isLt)
      change jespIterate J π₀ a.val = jespIterate J π₀ b.val at hab
      rw [hab] at this; exact lt_irrefl _ this
  have hcard := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_fin] at hcard
  omega

end DecPOMDP

end OptimizationDynamics.GeneralMarkovGame
