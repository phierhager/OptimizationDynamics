# Section 13 Continuous-Time Infinite-Horizon Costs, Existence, and DPP (`13.10`, `13.11`, `13.18`)

This note documents the Lean modules upgrading Section 13 roadmap entries **`13.10`**, **`13.11`**,
and **`13.18`** to full continuous-time Banach/Hilbert generality on branch
`work/p0-sec13-dpp-existence-checked`.

## Scope and Cross-References

| Entry | New Module | Existing Related Modules | Core Results |
| :--- | :--- | :--- | :--- |
| **`13.10`** | `OptimizationDynamics/OptimalControl/InfiniteHorizonCost.lean` | `InfiniteHorizonLQR.lean` | Discounted Bolza cost well-posedness under exponential growth, exponential tail truncation error, transversality at infinity, Abelian Tauberian upper bound relating vanishing-discount and ergodic time averages, overtaking optimality implies ergodic optimality, and dissipativity finite-measure turnpike inequality. |
| **`13.11`** | `OptimizationDynamics/OptimalControl/HilbertExistence.lean` | `FilippovCesari.lean`, `Relaxed.lean` | Reflexive Banach Tonelli–Weierstrass direct method, affine reflexive Banach optimal control existence with simultaneous control and terminal-state constraints, arbitrary real Hilbert `L²(μ; V)` optimal control existence with quadratic regularization, and specialization to exponentially weighted infinite-horizon `L²(Ioi 0, e^{-ρ t} dt; V)`. |
| **`13.18`** | `OptimizationDynamics/OptimalControl/InfiniteHorizonDPP.lean` | `HJB.lean`, `HJBComparison.lean`, `HJBEquivalence.lean` | Autonomous continuous-time infinite-horizon discounted Bellman DPP on arbitrary real Hilbert spaces `H`, global Lipschitz regularity (`ρ > L_f`), global midpoint semiconcavity for affine dynamics (`ρ > 2 L_f`), classical `C¹` HJB verification, and Crandall–Lions viscosity subsolution and supersolution properties. |

## Main Theorems

### `InfiniteHorizonCost.lean` (`13.10`)
- `integrableOn_discounted_of_exp_growth`: integrability of `t ↦ exp (-ρ t) L(x t, u t)` on `(0, ∞)` when `|L(x t, u t)| ≤ C exp (α t)` a.e. and `α < ρ`.
- `discountedCost_trunc_error_le`: explicit tail truncation bound `|J_T - J| ≤ (C / (ρ - α)) exp (-(ρ - α) T)`.
- `discounted_transversality_zero`: exponential transversality `exp (-ρ T) V(x T) → 0` as `T → ∞`.
- `discounted_limsup_le_of_ergodic_le`: Fubini integration-by-parts Abelian bound `limsup_{ρ → 0⁺} ρ J_ρ ≤ M` from `limsup_{T → ∞} T⁻¹ ∫_0^T L ≤ M`.
- `overtakingOptimal_implies_ergodic_optimal`: overtaking optimality yields ergodic `limsup` optimality.
- `dissipative_measure_turnpike`: integral dissipation inequality implies finite-measure bound on `{t ∈ (0, T] | δ ≤ ‖x t - x*‖}`.

### `HilbertExistence.lean` (`13.11`)
- `exists_min_of_convex_coercive_reflexive`: direct method on any real reflexive Banach space via weak compactness of closed bounded convex sets (`toWeakSpace`).
- `exists_optimal_control_reflexive_affine`: affine reflexive Banach optimal control with simultaneous closed convex control constraints `K` and terminal state constraints `C`.
- `exists_optimal_control_hilbert_l2`: arbitrary real Hilbert spaces `(H, V)` and arbitrary measure `μ` on `ℝ`, using the bounded Bochner integral control-to-state operator `hilbertControlTerminalOp` and coercive quadratic control cost.
- `exists_optimal_control_infinite_horizon_hilbert`: exponentially weighted infinite-horizon discounted `L²` specialization.

### `InfiniteHorizonDPP.lean` (`13.18`)
- `discounted_bellman_dpp`: `V(x) = inf_{u ∈ adm} (∫_0^τ e^{-ρ s} L(x_u(s), u(s)) ds + e^{-ρ τ} V(x_u(τ)))` for all `τ ≥ 0` and `x ∈ H`.
- `lipschitz_discounted_value_function`: global Lipschitz bound with constant `L_L / (ρ - L_f)`.
- `semiconcave_discounted_value_function`: global midpoint semiconcavity with constant `c_L / (ρ - 2 L_f)` for affine dynamics `f(x, u) = A x + g(u)`.
- `discounted_hjb_verification_classical`: classical `C¹` HJB verification (`W ≤ V`) using `AbsolutelyContinuousOnInterval` FTC.
- `discounted_value_is_viscosity_subsolution` and `discounted_value_is_viscosity_supersolution`: Crandall–Lions viscosity solution properties derived directly from `discounted_bellman_dpp`.

## Verification

Regression tests and `#print axioms` checks for all 16 `@[main_result]` theorems live in
`OptimizationDynamicsTest/OptimalControl/Section13DPPExistenceChecked.lean`.

Standard citations used: `[bardi1997]` (Bardi and Capuzzo-Dolcetta, 1997) and `[brezis2011]`
(Brezis, 2011).
