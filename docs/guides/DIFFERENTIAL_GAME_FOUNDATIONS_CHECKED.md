# Differential Game Foundations (`19.01`–`19.06`)

This note summarizes the formalization upgrading Section 19 entries **`19.01`–`19.06`** from
`Unassessed` to `Checked` on arbitrary complete real Banach spaces `E`, finite player index sets
`ι`, and arbitrary measurable player control spaces `U : ι → Type*`, reusing
`ControlledCaratheodorySystem`, `IsFeedbackAdmissible`, `IsNonanticipative`, `bolzaCost`,
`reducedBolzaCost`, and `discreteGame_lower_le_upper`:

## `19.01`–`19.02` (`OptimizationDynamics/Game/Differential/DifferentialGameBase.lean`)
- `multi_agent_ode_exists_unique` (`[bardi1997]`): unique continuous Carathéodory trajectory for
  every jointly admissible open-loop control profile via `existsUnique_controlToState`.
- `multi_agent_ode_player_deviation_stability` (`[bardi1997]`): Grönwall trajectory sensitivity
  under unilateral player deviations plus concatenation consistency.
- `agent_cost_mayer_and_lagrange_reduction` (`[yongzhou1999]`): per-player Bolza-to-Mayer
  augmentation and `C¹` Bolza-to-Lagrange reduction via `bolza_eq_mayer_reduction` and
  `bolza_eq_lagrange_reduction`.
- `agent_cost_concat_and_lipschitz_stability` (`[yongzhou1999]`): per-player switching-time
  additivity and joint Grönwall–Lipschitz stability via `bolza_cost_concat_add` and
  `bolza_cost_lipschitz_stability`.
- `zero_sum_and_potential_agent_cost_structure` (`[yongzhou1999]`): zero-sum conservation and
  exact differential potential identity.

## `19.03`–`19.04` (`OptimizationDynamics/Game/Differential/OpenLoopAndFeedbackNash.lean`)
- `open_loop_nash_iff_best_response_and_gap` (`[bardi1997]`): nonnegativity, exact zero-gap
  equivalence `IsOpenLoopNash ↔ openLoopNashGap = 0`, and potential-game global minimizers.
- `open_loop_nash_needle_variational_inequality` (`[yongzhou1999]`): unilateral needle-variation
  admissibility and cost inequality via `openLoop_needle_admissible`.
- `feedback_nash_open_loop_consistency_and_dpp` (`[bardi1997]`): exact open-loop realization of
  feedback Nash trajectories/costs and dynamic-programming semigroup consistency.
- `feedback_nash_gap_and_single_player_equiv` (`[yongzhou1999]`): feedback Nash potential
  optimality and open-loop vs feedback value equivalence via
  `inf_feedback_cost_eq_inf_open_loop_cost`.

## `19.05`–`19.06` (`OptimizationDynamics/Game/Differential/NonanticipativeAndElliottKalton.lean`)
- `nonanticipative_composition_and_feedback_embedding` (`[bardi1997]`): constant embedding,
  closure under composition, and Carathéodory feedback embedding.
- `nonanticipative_state_and_cost_causality` (`[bardi1997]`): exact state and running-cost
  causality on `[a, t]` under nonanticipative strategies.
- `elliott_kalton_discrete_saddle_and_value` (`[bardi1997]`): lower/upper value ordering and
  zero-gap saddle-point attainment via `discreteGame_lower_le_upper`.
- `elliott_kalton_continuous_value_bounds_and_lipschitz` (`[bardi1997]`): open-loop upper bound
  and Grönwall–Lipschitz state regularity of continuous-time Elliott–Kalton values.
