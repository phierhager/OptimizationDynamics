# Dynamical Systems, Maximal Local Flows, Lyapunov Stability, and ISS (`3.01`–`3.05`, `3.12`–`3.14`)

This guide summarizes the modules deepening Section 3 (`3.01`–`3.05`, `3.12`–`3.14`) from
`Partial` toward `Checked` on branch `work/p0-sec3-flows-checked`.

## Modules

1. **`OptimizationDynamics/Foundations/Analysis/ODE/MaximalLocal.lean`** (`3.02`–`3.05`, 1496 lines)
   - `ODE.maximal_local_ode_existence` (`[coddington1955]`): maximal existence interval
     `(maximalMinTime, maximalMaxTime)` and unique maximal trajectory on open Banach sets
     `Ω ⊆ ℝ × E` under `ODE.LocalODEField`.
   - `ODE.maximalSol_escapes_compact` (`[coddington1955]`): escape from every compact subset
     `K ⊆ Ω` near a finite maximal endpoint.
   - `ODE.maximalSol_norm_tendsto_atTop_of_bdd` (`[coddington1955]`): norm blow-up dichotomy on
     `ℝ × E` when `f` is bounded on bounded cylinders.
   - `ODE.localFlow_semigroup_law` (`[coddington1955]`): autonomous open-domain local semiflow
     semigroup law.
   - `ODE.caratheodory_local_existence_on_open` and `ODE.caratheodory_maximal_forward_extension`
     (`[coddington1955]`): local existence and maximal forward continuation with compact escape
     for `L¹`-Carathéodory vector fields on open Banach sets.

2. **`OptimizationDynamics/Dynamics/TopologicalDynamics.lean`** (`3.01`)
   - `OptimizationDynamics.discreteOmegaLimit_invariance` (`[birkhoff1927]`): compactness and
     invariance of discrete `ω`-limit sets on compact Hausdorff spaces.
   - `OptimizationDynamics.exists_minimalClosedInvariant` and
     `OptimizationDynamics.birkhoff_recurrence` (`[birkhoff1927]`): existence of minimal closed
     invariant subsets via Zorn's lemma and Birkhoff recurrence.
   - `OptimizationDynamics.chainRecurrentSet_invariance_hierarchy` (`[conley1978]`): closedness,
     forward invariance, and inclusions `ω(x) ⊆ Ω(F) ⊆ CR(F)`.

3. **`OptimizationDynamics/Dynamics/Lyapunov/SemiflowLaSalle.lean`** (`3.12`)
   - `OptimizationDynamics.semiflow_omegaLimit_isForwardInvariant` (`[lasalle1960]`): compactness
     and strict forward invariance of semiflow `ω`-limit sets.
   - `OptimizationDynamics.semiflow_omegaLimit_subset_largestInvariant` (`[lasalle1960]`):
     general semiflow LaSalle invariance principle under lower-Dini orbital dissipation, plus
     metric attraction (`semiflow_infDist_tendsto_zero`).

4. **`OptimizationDynamics/Dynamics/Lyapunov/StabilityHierarchy.lean`** (`3.13`)
   - `ClassK`, `ClassKInf`, canonical inverse `ClassKInf.inv`, `ClassKL`, and `expDecayKL`.
   - `OptimizationDynamics.stability_hierarchy` (`[khalil2002]`): full stability implication
     hierarchy for metric semiflows.
   - `OptimizationDynamics.lyapunov_direct_stability` (`[khalil2002]`): direct nonsmooth Dini
     Lyapunov criteria for Lyapunov stability, asymptotic stability, global asymptotic stability
     (without ambient compactness), and exponential stability.
   - `OptimizationDynamics.converse_lyapunov_exponential` (`[khalil2002]`): finite-horizon
     squared-norm converse Lyapunov functional on real Banach spaces with quadratic equivalence,
     local Lipschitzness, exact orbital derivative, and exponential Dini decay.

5. **`OptimizationDynamics/Dynamics/Lyapunov/InputToStateStability.lean`** (`3.14`)
   - `InputSupBound`, `InputToStateStable`, and explicit Sontag comparison functions
     `dissipationKL` (`(w ↦ w + t * ρ w)⁻¹`), `issDecayKL`, and `issGainK`.
   - `OptimizationDynamics.iss_of_lyapunov_dini` (`[sontag1989]`): general nonlinear nonadditive
     ISS Lyapunov bound for continuous trajectories under Dini dissipation.
   - `OptimizationDynamics.iss_asymptotic_gain_of_lyapunov_dini` (`[sontag1989]`): asymptotic gain
     and ultimate boundedness under eventually bounded inputs.
   - `OptimizationDynamics.caratheodory_nonadditive_iss` (`[sontag1995]`): end-to-end nonadditive
     ISS bound for `ODE.IsCaratheodoryLipschitzOn.forwardSol` driven by bounded measurable
     controls (allowing jump discontinuities).

## Verification

- `OptimizationDynamicsTest/Dynamics/MaximalFlowTopologicalTest.lean`: finite-time blowup
  `maximalMaxTime univ (fun _ x ↦ x ^ 2) 0 1 = 1`, piecewise-time open-domain Carathéodory
  extension on `Ioo (-1) 1`, `Bool.not` Birkhoff minimal invariance, `Icc 0 1` reflection chain
  recurrence, and `#print axioms` checks for all `3.01`–`3.05` `@[main_result]` declarations.
- `OptimizationDynamicsTest/Dynamics/SemiflowLyapunovISSTest.lean`: semiflow LaSalle convergence for
  `f x = -2 * x`, direct-to-converse Lyapunov pipeline, nonadditive Carathéodory ISS for
  `y' = -y + (1 / 2) * sin y + u(t)` with jump input `u(t) = if t < 1 then 1 else -1`, and
  `#print axioms` checks for all `3.12`–`3.14` `@[main_result]` declarations.
