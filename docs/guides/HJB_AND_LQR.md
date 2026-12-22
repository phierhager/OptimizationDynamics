# Dynamic Programming, HJB Equations, LQR/Riccati Synthesis, and Linear System Structural Theory

This guide summarizes the formalization of causal strategies, Hamilton–Jacobi–Bellman (HJB) dynamic programming and viscosity theory, Pontryagin–Bellman duality, finite- and infinite-horizon Linear-Quadratic Regulator (LQR) synthesis, and linear system controllability/observability/stabilizability/detectability (`13.08`, `13.19–13.28`).

## Scope and Domain Boundaries

* **Arbitrary complete real Hilbert spaces (`H`, `U`, `Y`)**:
  All dynamic programming, classical HJB verification, Crandall–Lions viscosity solutions, doubling-of-variables viscosity comparison and uniqueness, Bellman–Pontryagin costate equivalence, nonanticipative strategy causality (`[NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]`), Lyapunov stability (`lyapunov_stability_iff`), detectability duality (`detectable_duality`), Hautus necessary condition (`hautus_necessary_of_stabilizable`), finite-horizon Differential Riccati and LQR synthesis (`existsUnique_differentialRiccati`, `lqr_finiteHorizon_optimal_control`), and infinite-horizon Algebraic Riccati and LQR synthesis (`existsUnique_algebraicRiccati_stabilizing`, `lqr_infiniteHorizon_optimal_control`, `existsUnique_algebraicRiccati_of_coercive`) hold over arbitrary complete real Hilbert spaces without finite-dimensional assumptions. Infinite-horizon LQR avoids finite-dimensional spectral theory by proving `isPSD_inner_sq_le`, `vigier_strong_convergence`, `datko_pazy_hurwitz`, and `l2`-convolution bounds directly for bounded operators on `H`.
* **Finite-dimensional linear systems (`[FiniteDimensional ℝ H]`)**:
  The algebraic Kalman rank characterizations (`controllabilityGramian_pos_iff_kalman`, `controllability_minimum_energy_steering`, `observability_duality`, and `kleinman_stabilizable_of_controllable`) explicitly take `[FiniteDimensional ℝ H]`, matching the finite-dimensional nilpotency (`Module.finrank ℝ H`) of the Cayley–Hamilton / Kalman Krylov subspace argument.

## Sign Conventions

* **HJB vs. Pontryagin Hamiltonians**:
  In `OptimizationDynamics/OptimalControl/HJB.lean`, the minimization-form HJB Hamiltonian is defined as
  `hjbHamiltonian f L U_set t x q := sInf ((fun v ↦ ⟪q, f t x v⟫_ℝ + L t x v) '' U_set)`,
  which satisfies the polarity identity `hjbHamiltonian_eq_neg_maximizedHamiltonian`:
  `H_hjb(t, x, q) = -maximizedHamiltonian f L U_set t x (-q)`.
* **Costate polarity**:
  Under `bellman_pontryagin_equivalence` and `viscosity_costate_hamiltonian_inclusion` (`OptimizationDynamics/OptimalControl/HJBEquivalence.lean`), the Pontryagin adjoint costate along an optimal trajectory `(x*, u*)` satisfies `p(t) = -W_x(t, x*(t))` (respectively `p(t) ∈ -D_x^- V(t, x*(t))` / `-D_x^+ V(t, x*(t))` in the nonsmooth viscosity inclusion).
* **Riccati equations**:
  With `S = B.comp (R_inv.comp B.adjoint)`, the backward Differential Riccati Equation (`IsDifferentialRiccati` in `LQR.lean`) is `P'(t) + A† P(t) + P(t) A + Q - P(t) S P(t) = 0` with `P(T) = Q_f`, and the Algebraic Riccati Equation (`IsAlgebraicRiccati` in `RiccatiOperators.lean`) is `A.adjoint.comp P + P.comp A + Q - P.comp (S.comp P) = 0`.

## Implemented Modules and Main Results

* **`OptimizationDynamics/OptimalControl/Nonanticipative.lean` (`13.08`)**:
  `nonanticipative_state_causality`, `feedback_induces_nonanticipative`, `discrete_causal_play_existsUnique`, `discreteGame_lower_le_upper`.
* **`OptimizationDynamics/OptimalControl/LinearSystems.lean` (`13.23–13.28` foundation)**:
  Operator exponential remainder, derivative, adjoint, and `ltiTrajectory` variation-of-constants calculus.
* **`OptimizationDynamics/OptimalControl/Controllability.lean` (`13.26–13.28`)**:
  `controllabilityGramian_pos_iff_kalman`, `controllability_minimum_energy_steering`, `observability_duality`, `lyapunov_stability_iff`, `kleinman_stabilizable_of_controllable`, `detectable_duality`, `hautus_necessary_of_stabilizable`.
* **`OptimizationDynamics/OptimalControl/HJB.lean` (`13.19–13.21`)**:
  `bellman_dynamic_programming_principle`, `hjb_verification_classical`, `bellman_valueFunction_isViscositySolution`.
* **`OptimizationDynamics/OptimalControl/HJBComparison.lean` (`13.21`)**:
  `hjb_viscosity_comparison_uniqueness`, `hjb_viscosity_uniqueness`.
* **`OptimizationDynamics/OptimalControl/HJBEquivalence.lean` (`13.22`)**:
  `bellman_pontryagin_equivalence`, `viscosity_costate_hamiltonian_inclusion`, `hjb_classical_comparison`.
* **`OptimizationDynamics/OptimalControl/LQR.lean` (`13.23–13.24`)**:
  `existsUnique_differentialRiccati`, `lqr_finiteHorizon_optimal_control`.
* **`OptimizationDynamics/OptimalControl/RiccatiOperators.lean` (`13.25` infrastructure)**:
  `isPSD_inner_sq_le`, `isPSD_norm_sq_le`, `vigier_strong_convergence`, `datko_pazy_hurwitz`, `linear_variation_of_constants`, `exponential_l2_convolution_le`, `IsAlgebraicRiccati`, `exists_algebraicRiccati_of_stabilizable`.
* **`OptimizationDynamics/OptimalControl/InfiniteHorizonLQR.lean` (`13.25`)**:
  `existsUnique_algebraicRiccati_stabilizing`, `lqr_infiniteHorizon_optimal_control`, and the coercive-`Q` corollary `existsUnique_algebraicRiccati_of_coercive`.

## Regression Tests

* [`OptimizationDynamicsTest.NonanticipativeControl`](../../OptimizationDynamicsTest/OptimalControl/NonanticipativeControl.lean): witnesses and `#print axioms` checks for all `13.08` main results.
* [`OptimizationDynamicsTest.HJBControl`](../../OptimizationDynamicsTest/OptimalControl/HJBControl.lean): explicit 1D bounded-control integrator and zero-drift witnesses plus `#print axioms` checks for all 8 `@[main_result]` theorems across `13.19–13.22`.
* [`OptimizationDynamicsTest.LinearQuadraticControl`](../../OptimizationDynamicsTest/OptimalControl/LinearQuadraticControl.lean): explicit 1D LTI controllability/observability/stabilizability/detectability, finite-horizon LQR (`T = 1`), and infinite-horizon LQR (`A = -id`, `P = (√2 - 1) • id`) witnesses plus `#print axioms` checks across `13.23–13.28`.
