# Controlled dynamical systems, observation models, and admissible trajectories (`13.01`–`13.03`)

This note documents the unified, maximal-generality formalization of roadmap items **`13.01`**,
**`13.02`**, and **`13.03`** (all upgraded `Partial` → `Checked`).

## Modules

1. **[GeneralSystem.lean](../../OptimizationDynamics/OptimalControl/GeneralSystem.lean) (`13.01`)**
   - `ControlledDynamicalSystem T X U`: Sontag–Kalman controlled dynamical systems over an
     arbitrary ordered time type `T`, arbitrary state space `X`, and arbitrary control space `U`
     (no finiteness, linearity, or topology assumed at the base layer).
   - Main results: `phi_paste_eq`, `reachable_set_eq_comp`, `reachable_set_is_compact`.
   - Interconnections: parallel product `prod` (`reachableSet_prod`), series cascade `cascade`,
     and open-loop restriction `ofOpenLoop`.
   - Unified embeddings of existing repo models:
     - `ofDiscrete` / `of_discrete_step_eq_finite_horizon` (agrees with `FiniteHorizonControl`).
     - `ofCaratheodory` / `of_caratheodory_phi_eq_state` (embeds `ControlledCaratheodorySystem` on
       arbitrary complete real Banach spaces `E` over `ℝ`).
     - `ofControlledMarkov` / `of_controlled_markov_phi_stationary` (forward Chapman–Kolmogorov
       law-level deterministic realization of `ControlledMarkovProcess` on `Measure S`).

2. **[ObservationModel.lean](../../OptimizationDynamics/OptimalControl/ObservationModel.lean) (`13.02`)**
   - `ObservedControlSystem T X U Y`: deterministic input–state–output systems with strictly
     separated state, action, and observation spaces, indistinguishability equivalence,
     observability (`is_observable_on_iff_injective`), and sensor post-processing (`mapObs`).
   - Factorization and information monotonicity: `exists_output_feedback_eq_state_feedback_iff`
     (exact fiber-constancy iff for output-feedback realizability) and `inf_cost_le_of_obs_refines`
     (Blackwell value monotonicity under `ObsRefines`).
   - Discrete-time closed-loop output-feedback recursion (`discreteObservedState_eq_discreteFlow`).
   - Stochastic POMDP bridge to `ControlledObservationProcess`: `obs_policy_lift_of_garbling`
     (exact Markov-kernel Blackwell garbling lift) and `pomdp_belief_sufficient_statistic`
     (Bayesian belief sufficiency on arbitrary nonempty standard Borel spaces).

3. **[AdmissibleTrajectories.lean](../../OptimizationDynamics/OptimalControl/AdmissibleTrajectories.lean) (`13.03`)**
   - `AdmissibleTrajectoryClass T U`: restriction- and pasting-closed control trajectory families.
   - Concrete families: `openLoopTrajectoryClass`, `lpTrajectoryClass` (convexity under convex
     `U_ad`), `uniformStepControl` (`exists_uniform_step_control_dist_lt`,
     `exists_piecewise_const_trajectory_approx` on arbitrary complete real Banach spaces `E`), and
     `IsRelaxedAdmissible` (`ordinary_embeds_in_relaxed`, `is_relaxed_admissible_convex_comb`,
     `exists_unique_relaxed_state_banach` without `FiniteDimensional E`).
   - State-control admissible pairs `IsAdmissibleTrajectoryPair`: uniqueness
     (`admissible_pair_state_eq_state`) and splicing (`admissible_pair_concat`).

## Tests

- **[ControlFoundationsChecked.lean](../../OptimizationDynamicsTest/OptimalControl/ControlFoundationsChecked.lean)**:
  concrete discrete-time reachability, non-observability and output-feedback factorization checks,
  Blackwell value monotonicity, uniform step approximation of `id` on `[0, 1]`, nonconvex two-point
  relaxed mixture convexity, and `#print axioms` audits for all 18 `@[main_result]` theorems.

## References

- Bertsekas & Shreve (1978), *Stochastic Optimal Control: The Discrete Time Case* (`[bertsekas1978]`).
- Bellman (1957), *Dynamic Programming* (`[bellman1957]`).
- Sontag (1998), *Mathematical Control Theory* (`[sontag1998]`).
- Warga (1972), *Optimal Control of Differential and Functional Equations* (`[warga1972]`).
