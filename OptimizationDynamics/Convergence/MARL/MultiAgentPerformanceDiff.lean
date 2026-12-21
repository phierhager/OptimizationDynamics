/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralActionValueAndGap
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
public import OptimizationDynamics.DecisionProcess.General.Sufficiency
import OptimizationDynamics.DecisionProcess.General.PerformanceDifference
public import OptimizationDynamics.Meta.Taxonomy

/-!
# Multi-agent policy performance difference lemmas (`18.12`)

This module establishes exact **multi-agent policy performance difference lemmas** for general
`N`-player discounted stochastic games `GeneralMarkovGame ι S A` on **arbitrary measurable state
spaces `S`** and **compact metric Borel action spaces `A i`**, reusing
`GeneralMarkovGame.bestResponseMDP`, `GeneralMarkovGame.playerMDP`,
`GeneralMarkovGame.playerActionValue`, `GeneralMarkovGame.playerAdvantage`,
`GeneralMDP.performance_difference_stationary`, and `GeneralMarkovGame.nashGap`:

* **Main theorems (`18.12`):**
  1. `ma_unilateral_performance_difference`: exact unilateral performance difference identity when
     player `i` switches from `κ.kernel i` to any Markov policy `πᵢ'` against fixed opponents
     `κ_{-i}`.
  2. `ma_joint_performance_difference`: exact joint performance difference identity when all
     players simultaneously switch from `κ` to `κ'`, integrating the full joint advantage
     `Q_i^κ(s, a) - V_i^κ(s)` under `jointStationaryKernel κ'` and the state occupation measure
     `ν_S^{κ'}(μ₀)`.
  3. `ma_telescoping_player_swap_difference`: exact telescoping decomposition of a joint policy
     change `κ → κ'` into sequential single-player swaps along any ordering of players.
  4. `ma_advantage_nash_gap_upper_bound`: sharp unilateral-advantage upper bound on individual
     `playerNashGap` and total `nashGap` over arbitrary measurable state spaces `S`.

## References

* [agarwal2021] for the single-agent performance difference framework and policy optimization.
* [shapley1953] for Bellman action-value and Nash-gap characterizations of stochastic games.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMDP
open OptimizationDynamics.GeneralMarkovGame

section MultiAgentPDL

variable {ι S : Type*} {A : ι → Type*}
  [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]

/-- Replacing player `i`'s stationary kernel by `πᵢ'` yields the exact same stationary value as
evaluating `πᵢ'` inside `G.bestResponseMDP κ i`. -/
@[folklore, nolint taxonomy]
lemma bestResponseMDP_policyValue_eq (G : GeneralMarkovGame ι S A)
    (κ : StationaryProfile ι S A) (i : ι)
    (πᵢ' : Kernel S (A i)) [IsMarkovKernel πᵢ'] :
    (G.bestResponseMDP κ i).policyValueBM πᵢ' =
      G.stationaryValue (updateStationary κ i πᵢ') i := by
  have h1 := (G.best_response_mdp_action_value_eq κ i πᵢ').1
    (G.stationaryValue (updateStationary κ i πᵢ') i)
  have hfix : (G.bestResponseMDP κ i).policyOperatorBM πᵢ'
      (G.stationaryValue (updateStationary κ i πᵢ') i) =
      G.stationaryValue (updateStationary κ i πᵢ') i := by
    ext s
    rw [show ((G.bestResponseMDP κ i).policyOperatorBM πᵢ'
        (G.stationaryValue (updateStationary κ i πᵢ') i)) s =
        ∫ ai, (G.bestResponseMDP κ i).actionValue
          (G.stationaryValue (updateStationary κ i πᵢ') i) s ai ∂πᵢ' s from rfl, ← h1 s]
    exact congrArg (fun u : BoundedMeasurable S ↦ u s)
      (G.stationaryValue_fixed (updateStationary κ i πᵢ') i)
  exact ((G.bestResponseMDP κ i).policyOperatorBM_contracting πᵢ').fixedPoint_unique hfix |>.symm

/-- **Unilateral multi-agent performance difference (`18.12`).** For any general `N`-player
discounted stochastic game `G : GeneralMarkovGame ι S A` on an arbitrary measurable state space
`S`, any stationary profile `κ`, player `i`, unilateral Markov policy `πᵢ'`, and initial
probability measure `μ₀`:
`V_i(κ', μ₀) - V_i(κ, μ₀) = (1 - γ_i)⁻¹ ∫ (∫ A_i^κ(s, a_i) ∂πᵢ'(s)) ∂ν_S^{κ', i}(μ₀)`,
where `κ' = updateStationary κ i πᵢ'`.

Adapted from [agarwal2021], Lemma 3.2: differs from the source by lifting the performance
difference identity to general `N`-player stochastic games via `G.bestResponseMDP κ i`. -/
@[main_result, cite agarwal2021 "Lemma 3.2, performance difference lemma" (relation := adapted),
  nolint taxonomy]
theorem ma_unilateral_performance_difference (G : GeneralMarkovGame ι S A)
    (κ : StationaryProfile ι S A) (i : ι)
    (πᵢ' : Kernel S (A i)) [IsMarkovKernel πᵢ']
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let M := G.bestResponseMDP κ i
    G.playerReturn (stationaryHistoryProfile (updateStationary κ i πᵢ')) i μ₀ -
        G.playerReturn (stationaryHistoryProfile κ) i μ₀ =
      (1 - (G.discount i : ℝ))⁻¹ *
        ∫ s, (∫ ai, G.playerAdvantage κ i s ai ∂πᵢ' s)
          ∂M.stateOccupationMeasure (stationaryPolicy πᵢ') μ₀ := by
  intro M
  have hpd := M.performance_difference_stationary (κ.kernel i) πᵢ' μ₀
  have hv_self : M.policyValueBM (κ.kernel i) = G.stationaryValue κ i := by
    have h := bestResponseMDP_policyValue_eq G κ i (κ.kernel i)
    rwa [updateStationary_self' κ i] at h
  have hv_new : M.policyValueBM πᵢ' = G.stationaryValue (updateStationary κ i πᵢ') i :=
    bestResponseMDP_policyValue_eq G κ i πᵢ'
  have hret_self : M.discountedReturn (stationaryPolicy (κ.kernel i)) μ₀ =
      G.playerReturn (stationaryHistoryProfile κ) i μ₀ := by
    rw [M.discountedReturn_stationary_eq_integral_policyValueBM (κ.kernel i), hv_self,
      G.stationary_profile_value_eq_bellman_fixed_point κ i μ₀]
  have hret_new : M.discountedReturn (stationaryPolicy πᵢ') μ₀ =
      G.playerReturn (stationaryHistoryProfile (updateStationary κ i πᵢ')) i μ₀ := by
    rw [M.discountedReturn_stationary_eq_integral_policyValueBM πᵢ', hv_new,
      G.stationary_profile_value_eq_bellman_fixed_point (updateStationary κ i πᵢ') i μ₀]
  have hadv_eq : M.policyAdvantageBM (κ.kernel i) = G.playerAdvantage κ i := by
    funext s ai
    change M.actionValue (M.policyValueBM (κ.kernel i)) s ai - M.policyValueBM (κ.kernel i) s =
      M.actionValue (G.stationaryValue κ i) s ai - G.stationaryValue κ i s
    rw [hv_self]
  rw [hret_new, hret_self, hadv_eq] at hpd
  exact hpd

/-- **Joint multi-agent performance difference (`18.12`).** When all players simultaneously change
from stationary profile `κ` to `κ'` in any `GeneralMarkovGame ι S A`:
`V_i(κ', μ₀) - V_i(κ, μ₀) = (1 - γ_i)⁻¹ ∫ (∫ (Q_i^κ(s, a) - V_i^κ(s)) ∂κ'(s)) ∂ν_S^{κ', i}(μ₀)`,
where `κ'(s) = jointStationaryKernel κ' s` and `ν_S^{κ', i}(μ₀)` is the state occupation measure
under `G.playerMDP i` and `κ'`.

Adapted from [agarwal2021], Lemma 3.2: differs from the source by quantifying over simultaneous
joint policy shifts across all players in an `N`-player stochastic game on arbitrary measurable
state spaces `S`. -/
@[main_result, cite agarwal2021 "Lemma 3.2, joint multi-agent performance difference"
  (relation := adapted), nolint taxonomy]
theorem ma_joint_performance_difference (G : GeneralMarkovGame ι S A)
    (κ κ' : StationaryProfile ι S A) (i : ι)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    let M := G.playerMDP i
    G.playerReturn (stationaryHistoryProfile κ') i μ₀ -
        G.playerReturn (stationaryHistoryProfile κ) i μ₀ =
      (1 - (G.discount i : ℝ))⁻¹ *
        ∫ s, (∫ a, (G.playerActionValue κ i s a - G.stationaryValue κ i s)
            ∂jointStationaryKernel κ' s)
          ∂M.stateOccupationMeasure (stationaryPolicy (jointStationaryKernel κ')) μ₀ := by
  intro M
  have hpd := M.performance_difference_stationary
    (jointStationaryKernel κ) (jointStationaryKernel κ') μ₀
  have hv_eq (ρ : StationaryProfile ι S A) :
      M.policyValueBM (jointStationaryKernel ρ) = G.stationaryValue ρ i := by
    have hfix : M.policyOperatorBM (jointStationaryKernel ρ) (G.stationaryValue ρ i) =
        G.stationaryValue ρ i := by
      ext s
      exact congrArg (fun u : BoundedMeasurable S ↦ u s) (G.stationaryValue_fixed ρ i)
    exact (M.policyOperatorBM_contracting (jointStationaryKernel ρ)).fixedPoint_unique hfix |>.symm
  have hret (ρ : StationaryProfile ι S A) :
      M.discountedReturn (stationaryPolicy (jointStationaryKernel ρ)) μ₀ =
        G.playerReturn (stationaryHistoryProfile ρ) i μ₀ := by
    rw [M.discountedReturn_stationary_eq_integral_policyValueBM (jointStationaryKernel ρ),
      hv_eq ρ, G.stationary_profile_value_eq_bellman_fixed_point ρ i μ₀]
  have hadv : M.policyAdvantageBM (jointStationaryKernel κ) =
      fun s a ↦ G.playerActionValue κ i s a - G.stationaryValue κ i s := by
    funext s a
    change M.actionValue (M.policyValueBM (jointStationaryKernel κ)) s a -
        M.policyValueBM (jointStationaryKernel κ) s =
      M.actionValue (G.stationaryValue κ i) s a - G.stationaryValue κ i s
    rw [hv_eq κ]
  rw [hret κ', hret κ, hadv] at hpd
  exact hpd

/-- **Telescoping multi-agent player-swap performance difference (`18.12`).** For any sequence of
stationary profiles `seq : ℕ → StationaryProfile ι S A` interpolating between `κ` (`seq 0`) and
`κ'` (`seq m`) via single-player updates `seq (k + 1) = updateStationary (seq k) (ord k) (π_new k)`,
the total change in player `i`'s return equals the exact sum of the unilateral performance
difference terms.

Adapted from [agarwal2021] and [shapley1953]: differs from the sources by isolating the exact
multi-player telescoping swap identity on arbitrary measurable state spaces `S`. -/
@[main_result, cite shapley1953 "Sequential unilateral deviation telescoping"
  (relation := adapted), nolint taxonomy]
theorem ma_telescoping_player_swap_difference (G : GeneralMarkovGame ι S A)
    (i : ι) (μ₀ : Measure S)
    (m : ℕ) (seq : ℕ → StationaryProfile ι S A)
    (ord : ℕ → ι) (π_new : ∀ k, Kernel S (A (ord k))) [∀ k, IsMarkovKernel (π_new k)]
    (hstep : ∀ k < m, seq (k + 1) = updateStationary (seq k) (ord k) (π_new k)) :
    G.playerReturn (stationaryHistoryProfile (seq m)) i μ₀ -
        G.playerReturn (stationaryHistoryProfile (seq 0)) i μ₀ =
      ∑ k ∈ range m,
        (G.playerReturn (stationaryHistoryProfile (updateStationary (seq k) (ord k) (π_new k)))
            i μ₀ -
          G.playerReturn (stationaryHistoryProfile (seq k)) i μ₀) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ← ih (fun k hk ↦ hstep k (Nat.lt_succ_of_lt hk)),
      hstep m (Nat.lt_succ_self m)]
    ring

/-- **Multi-agent advantage-to-Nash-gap upper bound (`18.12`).** For any `GeneralMarkovGame ι S A`
on an arbitrary measurable state space `S`, any stationary profile `κ`, and any nonnegative
advantage residual bounds `δ : ι → ℝ` such that `-δ i ≤ G.playerAdvantage κ i s ai` for all
admissible `ai ∈ G.admissible i s`:
1. `G.playerNashGap μ₀ κ i ≤ δ i / (1 - γ_i)` for every player `i`;
2. `G.nashGap μ₀ κ ≤ ∑ i, δ i / (1 - γ_i)`.

Adapted from [shapley1953] and [agarwal2021]: differs from the sources by supporting heterogeneous
per-player discount factors `γ_i` and advantage tolerances `δ i` on arbitrary measurable `S`. -/
@[main_result, cite agarwal2021 "Global advantage bound on Nash gap" (relation := adapted),
  nolint taxonomy]
theorem ma_advantage_nash_gap_upper_bound (G : GeneralMarkovGame ι S A)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A) (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i)
    (hadv : ∀ i s, ∀ ai ∈ G.admissible i s, -δ i ≤ G.playerAdvantage κ i s ai) :
    (∀ i : ι, G.playerNashGap μ₀ κ i ≤ δ i / (1 - (G.discount i : ℝ))) ∧
      G.nashGap μ₀ κ ≤ ∑ i : ι, δ i / (1 - (G.discount i : ℝ)) := by
  have hone (i : ι) : G.playerNashGap μ₀ κ i ≤ δ i / (1 - (G.discount i : ℝ)) :=
    (G.policy_space_nash_gap_bound_from_advantage μ₀ κ (hδ i)).1 i (hadv i)
  exact ⟨hone, sum_le_sum fun i _ ↦ hone i⟩

end MultiAgentPDL

end OptimizationDynamics.MARL
