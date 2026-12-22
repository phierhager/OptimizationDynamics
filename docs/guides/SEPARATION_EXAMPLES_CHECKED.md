# Separation principles and checked cross-field examples (`27.08`–`27.10`, `27.17`)

This note documents the formalization of roadmap entries **`27.08`**, **`27.09`**, **`27.10`**,
and **`27.17`** (`Partial` → `Checked`), built directly over the repository's existing
measurable-state MDP, Banach VI, optimal control, and stochastic game APIs (zero duplicate
definitions, zero edits to pre-existing Lean files).

## Modules

1. **[TimeSeparation.lean](../../OptimizationDynamics/DecisionProcess/General/TimeSeparation.lean) (`27.08`)**
   - Formally separates **environment visitation time** `t : ℕ` (trajectory marginals along
     `M.stateActionTrajectoryMeasure π μ`) from **algorithm iteration time** `k : ℕ` (sweeps of
     value iteration or Howard policy iteration) on arbitrary measurable `S` and Polish Borel `A`.
   - Defines `truncatedReturn` and proves `abs_truncatedReturn_sub_discountedReturn_le` and
     `stateMarginal_stationary_eq_pow`.
   - `@[main_result]`: `env_time_vs_alg_time_vi_bound`, `env_time_alg_time_truncation_bound`,
     `env_alg_time_policy_iter_independent`, `env_time_alg_time_zero_init_unrolling`.

2. **[ExistenceConvergenceSeparation.lean](../../OptimizationDynamics/Game/Stochastic/ExistenceConvergenceSeparation.lean) (`27.09`)**
   - Formalizes the separation between unconditional **existence** and conditional **algorithmic
     convergence** with explicit non-convergent witnesses:
     - `general_mdp_existence_without_alg_convergence`: unconditional `GeneralMDP` optimal value &
       measurable policy existence paired with the oscillating non-contractive map `T x = 1 - x`.
     - `banach_vi_existence_without_projected_gd_convergence`: continuous monotone `skewRotation2D`
       on the unit ball of `EuclideanSpace ℝ (Fin 2)` has exact solution `0` while explicit forward
       steps diverge as `(1 + η²)^k ‖x₀‖²`.
     - `zero_sum_stochastic_game_value_exists_vs_shapley_iter`: `GeneralZeroSumGame` value/saddle
       existence and geometric rate under `γ < 1` vs divergence of `x ↦ x + c` (`c ≠ 0`).
     - `fink_equilibrium_exists_independent_of_dynamics`: stationary Markov-perfect equilibrium on
       `FiniteStateMarkovGame` without dynamic convergence assumptions.

3. **[ApproxSolutionSeparation.lean](../../OptimizationDynamics/VI/ApproxSolutionSeparation.lean) (`27.10`)**
   - Formalizes exact vs `ε`-approximate solution predicates, residual bounds, stability as
     `ε → 0`, and strict separation witnesses:
     - `vi_approx_solution_strict_separation`, `vi_approx_to_exact_stability_strongly_monotone`.
     - `IsEpsOptimalPolicyBM`, `general_mdp_approx_optimal_iff_exact_at_zero` (with concrete
       1-state 2-action strict non-exactness witness).
     - `general_zerosum_approx_saddle_separation` (via `dynamicExploitability`).

4. **[CrossFieldExamplesChecked.lean](../../OptimizationDynamicsTest/Unification/CrossFieldExamplesChecked.lean) (`27.17`)**
   - End-to-end checked examples covering VI separation & stability, divergent forward rotation,
     a continuous-state (`ℝ`) stochastic convex-mixture `GeneralMDP`, finite-to-measurable kernel
     conversion (`FiniteProbability.integral_toPMF`), a 1D `ControlledCaratheodorySystem`, and
     `#print axioms` audits for all 12 `@[main_result]` declarations.

## References

- Facchinei & Pang (2003), *Finite-Dimensional Variational Inequalities and Complementarity
  Problems* (`[facchinei2004]`).
- Fink (1964), *Equilibrium in a stochastic n-person game* (`[fink1964]`).
- Puterman (1994), *Markov Decision Processes* (`[puterman1994]`).
- Shapley (1953), *Stochastic games* (`[shapley1953]`).
