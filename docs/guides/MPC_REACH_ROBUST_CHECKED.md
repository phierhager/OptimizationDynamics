# Model Predictive Control, Reachability/Viability, and Robust Control (`13.29`–`13.31`)

This note documents the upgrade of roadmap items **`13.29`**, **`13.30`**, and **`13.31`**
(`Unassessed` → `Checked`) on branch `work/p0-sec13-mpc-reach-robust-checked`.

## Modules

1. **`OptimizationDynamics/OptimalControl/ModelPredictiveControl.lean`** (**`13.29`**)
   - Arbitrary state-action spaces `(X, U)` for `DiscreteControlProblem`, `mpcFeasibleSet`,
     `mpcCost`, `mpcValue`, and `HasTerminalCLF`.
   - **`mpc_recursive_feasibility`** (`[sontag1998]`): shifted-and-appended recursive feasibility
     for all `N ≥ 1` and feasible-set nesting `𝓧_N ⊆ 𝓧_{N+1} ⊆ 𝓧_M`.
   - **`mpc_value_monotonicity_horizon`** (`[sontag1998]`): `V_{N+1}(x) ≤ V_N(x)` and `V_M ≤ V_N`.
   - **`mpc_value_lyapunov_descent`** (`[khalil2002]`): `ε`-suboptimal descent, exact telescoping,
     summable stage costs, and `stageCost → 0`.
   - **`mpc_asymptotic_stability_metric`** (`[khalil2002]`): Lyapunov stability and asymptotic
     attractivity on arbitrary metric spaces under comparison-function bounds.
   - **`mpc_iss_and_sampled_data_descent`** (`[sontag1995]`): discrete ISS-Lyapunov gain bound
     `(1 - ρ)⁻¹` and zero-order-hold sampling bridge to `ControlledCaratheodorySystem`.

2. **`OptimizationDynamics/OptimalControl/ReachabilityViability.lean`** (**`13.30`**)
   - Reuses `ODE.IsMarchaudMap`, `ODE.nagumo_viability_iff`, and
     `ODE.nonempty_inter_posTangentConeAt_of_viable_curve` without duplication.
   - **`forward_backward_reach_duality`** (`[clarke1998]`): exact algebraic duality, semigroup
     laws, and `ℕ∞` minimum-time capture Bellman recursion on arbitrary `(X, U)`.
   - **`discrete_viability_kernel_maximal`** (`[aubin1984]`): maximality of `discreteViabKernel`
     and `discreteMaxInvariant`, plus Saint-Pierre algorithm convergence
     `Viab(K) = ⋂ n, viabilityKernelIter n`.
   - **`continuous_viability_kernel_maximal`** (`[aubin1984]`): maximality and contingent-cone
     tangency of `viabKernel F K` on arbitrary complete real Banach spaces.
   - **`aubin_saint_pierre_viability_kernel_closed`** (`[aubin1984]`): Aubin–Saint-Pierre
     characterization for Marchaud differential inclusions on finite-dimensional spaces.
   - **`capture_basin_and_min_time_viability`** (`[clarke1998]`): capture-basin dynamic-programming
     fixed-point equation, capture-then-viability, and continuous-time reachability duality.

3. **`OptimizationDynamics/OptimalControl/RobustControl.lean`** (**`13.31`**)
   - **`willems_storage_function_characterization`** (`[sontag1998]`): existence and minimality of
     Willems' available storage function on arbitrary `(X, W)` (with `[Nonempty W]`).
   - **`l2_gain_hinf_dissipation_discrete`** (`[sontag1998]`): discrete `ℓ²`-gain, `ℓ²` output
     summability, and worst-case min-max bound on arbitrary real normed spaces.
   - **`l2_gain_hinf_dissipation_continuous`** (`[khalil2002]`): continuous `L²`-gain dissipation
     bound and closed-loop small-gain theorem (`γ₁ * γ₂ < 1`).
   - **`tube_robust_mpc_invariance_and_feasibility`** (`[sontag1998]`): decoupled error recursion,
     RPI tube containment, Pontryagin-difference constraint satisfaction, and recursive feasibility.
   - **`tube_robust_mpc_exponential_ball_rpi`** (`[sontag1995]`): explicit contractive RPI error
     ball `closedBall 0 (w_max / (1 - ρ))`, exponential convergence, and ultimate boundedness.

## Verification

Tested in `OptimizationDynamicsTest/OptimalControl/MPCReachRobustChecked.lean` with concrete scalar witnesses
and `#print axioms` on all 15 `@[main_result]` declarations. Existing verified repository BibTeX
keys (`aubin1984`, `clarke1998`, `khalil2002`, `sontag1995`, `sontag1998`) are reused with zero
edits to `docs/references.bib`.
