# Optimal stopping, bang-bang control, and numerical optimal control (`13.32`–`13.34`)

This note documents the formalization of roadmap items **`13.32`**, **`13.33`**, and **`13.34`**
(`Unassessed` → `Checked`).

## Modules

1. **[OptimalStopping.lean](../../OptimizationDynamics/OptimalControl/OptimalStopping.lean) (`13.32`)**
   - Discrete-time finite-horizon Snell envelope (`snellEnvelope`) on arbitrary filtered probability
     spaces `(Ω, mΩ, μ, ℱ)`.
   - Main results: `snell_envelope_supermartingale`, `snell_envelope_least_supermartingale`,
     `snell_envelope_stopped_martingale`, `snell_envelope_optimal_stopping_attainment`, and
     `snell_envelope_condexp_optimality`.
   - Continuous-time verification: `continuous_time_vi_verification` (Dynkin-generator variational
     inequality), `continuous_time_vi_verification_of_supermartingale` (martingale verification on
     bounded stopping times), and `free_boundary_smooth_fit_vi` (global `C¹` smooth fit and
     variational inequality for one-dimensional free-boundary candidates).

2. **[BangBang.lean](../../OptimizationDynamics/OptimalControl/BangBang.lean) (`13.33`)**
   - Linear time-varying (LTV) controlled systems with variation-of-constants terminal state
     `ltvTerminalState` and exact bridge `ltv_terminal_state_eq_lti` to `ltiTrajectory`.
   - Extreme-point attainment and LaSalle–Hermes bang-bang principle via the library's
     Aumann–Lyapunov convexification theorem (`aumannIntegral_convexHull_eq_of_isAtomless`):
     `ltv_hamiltonian_max_extreme_point`, `ltv_bang_bang_principle_polytope`,
     `ltv_bang_bang_principle_box`, and `ltv_reachable_set_compact_convex`.
   - Maximum principle, normality, and switching-time uniqueness:
     `ltv_boundary_maximum_principle`, `ltv_optimal_control_bang_bang_and_unique`,
     `ltv_switching_times_unique_of_normal`, and `exp_sum_zeros_card_lt` (Feldbaum–Rolle bound on
     real zeros of exponential sums).

3. **[NumericalControl.lean](../../OptimizationDynamics/OptimalControl/NumericalControl.lean) (`13.34`)**
   - Direct piecewise-constant forward Euler transcription (`eulerState`, `piecewiseConstControl`,
     `eulerBolzaCost`) in arbitrary complete real Banach spaces.
   - Error bounds, value convergence, and control accumulation: `euler_state_error_le`,
     `euler_bolza_cost_error_le`, `direct_transcription_value_convergence`, and
     `direct_transcription_strong_accumulation`.
   - Indirect shooting sensitivity and Newton convergence: `indirect_shooting_sensitivity` and
     `indirect_shooting_newton_convergence`.

## Tests

- **[StoppingBangBangNumericalChecked.lean](../../OptimizationDynamicsTest/OptimalControl/StoppingBangBangNumericalChecked.lean)**:
  sanity checks for each topic and `#print axioms` verification for all headline theorems.

## References

- Peskir & Shiryaev (2006), *Optimal Stopping and Free-Boundary Problems* (`[peskir2006]`).
- Hermes & LaSalle (1969), *Functional Analysis and Time Optimal Control* (`[hermes1969]`).
- Betts (2010), *Practical Methods for Optimal Control and Estimation Using Nonlinear
  Programming* (`[betts2010]`).
