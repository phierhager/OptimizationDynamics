# Deterministic Optimal Control, Relaxation, and Pontryagin Theory

This guide documents the deterministic open-loop optimal control suite in `OptimizationDynamics.OptimalControl`, covering roadmap items **13.05–13.06** and **13.12–13.17**.

## Modules and Main Results

| Roadmap | Module | Main Theorems | Mathematical Content |
|---|---|---|---|
| **13.05–13.06** | [`OptimizationDynamics.OptimalControl.OpenLoop`](../../OptimizationDynamics/OptimalControl/OpenLoop.lean) | `openLoop_needle_admissible`, `ControlledCaratheodorySystem.existsUnique_controlToState`, `ControlledCaratheodorySystem.controlToState_norm_sub_le`, `ControlledCaratheodorySystem.controlToState_concat` | $L^1$-Carathéodory controlled ODE systems on Banach/Hilbert spaces, unique global trajectories from open-loop measurable controls, Gronwall stability in initial state and control, needle perturbations, and concatenation causality. |
| **13.12** | [`OptimizationDynamics.OptimalControl.FilippovCesari`](../../OptimizationDynamics/OptimalControl/FilippovCesari.lean) | `filippov_measurable_selection`, `exists_filippov_cesari_optimal_control` | Filippov's epigraph measurable selection over compact Polish control spaces and global existence of Bolza minimizers under linear growth and convex velocity-cost epigraphs $Q(t, x) = \{(f(t, x, u), r) \mid u \in U,\, L(t, x, u) \le r\}$. |
| **13.13** | [`OptimizationDynamics.OptimalControl.Relaxed`](../../OptimizationDynamics/OptimalControl/Relaxed.lean) | `exists_relaxed_optimal_control`, `exists_ordinary_approximation_of_relaxed`, `inf_ordinary_eq_min_relaxed` | Carathéodory chattering controls and Young-measure relaxed controls on compact metric control spaces, existence of relaxed minimizers without epigraph convexity, piecewise chattering-to-ordinary density, and the zero relaxation gap theorem. |
| **13.14–13.15** | [`OptimizationDynamics.OptimalControl.Variations`](../../OptimizationDynamics/OptimalControl/Variations.lean) | `existsUnique_adjoint_costate`, `hasFDerivAt_controlToState`, `adjoint_gradient_representation`, `needle_variation_tendsto` | Fréchet differentiability of the $C([a, b], V) \to C([a, b], E)$ control-to-state map via the Implicit Function Theorem, existence and uniqueness of the backward AC Hilbert costate $p$, reduced Bolza gradient identity via $L^1$-AC adjoint duality, and uniform $O(\varepsilon)$ needle-variation convergence. |
| **13.16–13.17** | [`OptimizationDynamics.OptimalControl.Pontryagin`](../../OptimizationDynamics/OptimalControl/Pontryagin.lean) | `pontryagin_maximum_principle_at`, `pontryagin_maximum_principle_ae`, `mangasarian_sufficient_optimality`, `arrow_sufficient_optimality` | Pointwise and simultaneous a.e. Pontryagin Maximum Principle maximizing $H(t, x, u, p) = \langle p, f(t, x, u)\rangle - L(t, x, u)$ on separable control sets, plus Mangasarian (joint concavity in $(x, u)$) and Arrow (concavity of $H^0(t, x, p) = \sup_{v \in U} H(t, x, v, p)$ without control convexity) global sufficiency theorems. |

## Conventions and Sign Choices

* **Minimized Bolza objective**: $\mathcal{J}(x, u) = \Phi(x(b)) + \int_a^b L(t, x(t), u(t))\,dt$.
* **Pontryagin Hamiltonian**: $H(t, x, u, p) = \langle p, f(t, x, u)\rangle - L(t, x, u)$, so optimality corresponds to *maximizing* $u \mapsto H(t, x^*(t), u, p(t))$.
* **Backward adjoint costate**: `IsAdjointCostate A gradL (-gradΦ) a b p` encodes the integral equation
  $$p(t) = -\nabla\Phi(x^*(b)) + \int_t^b \bigl(A(s)^* p(s) - \nabla_x L(s, x^*(s), u^*(s))\bigr)\,ds,$$
  so $p'(t) = -A(t)^* p(t) + \nabla_x L(t) = -\nabla_x H(t, x^*(t), u^*(t), p(t))$ a.e. with terminal condition $p(b) = -\nabla\Phi(x^*(b))$.

## Regression Tests and Verification

Concrete non-vacuous witnesses and `#print axioms` checks live in:
* [`OptimizationDynamicsTest.DeterministicControl`](../../OptimizationDynamicsTest/OptimalControl/DeterministicControl.lean) (`13.05–13.06`, `13.12–13.13`, including unit integrator switching, Filippov–Cesari minimization, and double-well relaxation).
* [`OptimizationDynamicsTest.PontryaginControl`](../../OptimizationDynamicsTest/OptimalControl/PontryaginControl.lean) (`13.14–13.17`, including linear-quadratic bounded integrator optimality via Mangasarian and Arrow sufficiency and a.e. Pontryagin maximization).
