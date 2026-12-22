# Action-Value Functions, Dynamic CE/CCE, Policy-Space Nash Gap, and General MPG (`17.09`–`17.27`)

This note documents the upgrade of roadmap items **`17.09`**, **`17.23`**, **`17.24`**,
**`17.26`**, and **`17.27`** (`Unassessed` → `Checked`) on branch
`work/p0-sec17-q-ce-cce-gap-mpg-checked` (base `9a8460d`).

All results build directly on `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame`
(arbitrary measurable state space `S`, finite player set `ι`, state-dependent compact metric Borel
admissible action spaces `A i`, and player-specific discounts `discount i < 1`) with zero
duplication of existing definitions.

## Modules

1. **`OptimizationDynamics/Game/Stochastic/GeneralActionValueAndGap.lean`** (**`17.09`**, **`17.26`**)
   - **`player_action_value_bellman_and_marginal`** (`[shapley1953]`): exact Bellman equation,
     marginalization to `stationaryValue` and `bestResponseMDP.actionValue`, and zero expected
     advantage.
   - **`player_action_value_continuity_and_bound`** (`[shapley1953]`): uniform bound, joint
     measurability, joint and marginal action continuity, and `discount i`-Lipschitzness.
   - **`player_action_value_performance_difference`** (`[shapley1953]`): advantage characterization
     of induced-MDP optimality and full-history behavioral deviation resistance.
   - **`policy_space_nash_gap_nonneg_and_zero_iff`** (`[shapley1953]`): nonnegativity and exact
     zero-equivalence with `IsFullHistoryPolicySpaceNash` and `IsStationaryPolicySpaceNash`.
   - **`policy_space_nash_gap_sup_deviations`** (`[maitra1996]`): exact attained stationary
     deviation supremum and full-history `ε`-Nash equivalence.
   - **`policy_space_nash_gap_bound_from_advantage`** (`[shapley1953]`): `δ / (1 - discount i)`
     policy-space Nash-gap bound from uniform lower bounds on individual advantages.

2. **`OptimizationDynamics/Game/Stochastic/GeneralDynamicCEAndMPG.lean`** (**`17.23`**, **`17.24`**, **`17.27`**)
   - **`dynamic_ce_bellman_obedience_and_bound`** (`[aumann1974]`): multi-stage Bellman obedience
     against jointly measurable recommendation-contingent deviations and uniform value bound.
   - **`dynamic_ce_mixture_and_mpe_embedding`** (`[aumann1974]`): convex mixtures of `OneStageCE`
     and embedding of admissible MPEs into dynamic correlated equilibria.
   - **`markov_cce_blocks_multistage_deviations`** (`[aumann1974]`): multi-stage contraction
     resistance against arbitrary admissible unconditional Markov deviation kernels.
   - **`markov_cce_one_stage_convex_compact`** (`[aumann1974]`): convexity, weak compactness, and
     inclusion `OneStageCE v s ⊆ OneStageCCE v s`.
   - **`general_mpg_nash_gap_eq_potential_drop`** (`[monderer1996]`): exact unilateral deviation
     potential drop and full-history behavioral Nash optimality of global potential minimizers.
   - **`general_mpg_potential_nash_gap_bound`** (`[leonardos2022]`): policy-space Nash-gap bounds
     and finite improvement path length bound `T * ε ≤ Φ κ₀ - Φ_min`.
   - **`general_mpg_of_common_cost_and_team_opt`** (`[monderer1996]`): team games as uniform and
     general Markov potential games plus MPE/CE optimality of statewise potential minimizers.

## Verification

Tested in `OptimizationDynamicsTest/Game/GeneralQCECCEGapMPGChecked.lean` with a concrete two-player
team game on state space `ℝ` and `#print axioms` on all 13 `@[main_result]` declarations. Existing
verified BibTeX keys (`aumann1974`, `leonardos2022`, `maitra1996`, `monderer1996`, `shapley1953`)
are reused with zero edits to `docs/references.bib`.
