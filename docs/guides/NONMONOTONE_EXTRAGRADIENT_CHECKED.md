# Nonmonotone Extragradient, Sharp Weak-Minty Rates, and Stochastic Optimistic Gradient (`7.18`–`7.20`)

This document summarizes the Lean 4 formalization upgrading roadmap entries **`7.18`**, **`7.19`**, and **`7.20`** from `Unassessed` to `Checked` in arbitrary real Hilbert spaces (zero avoidable `FiniteDimensional`, `EuclideanSpace`, or `Fintype` restrictions).

## Modules

| Roadmap ID | Module | Scope |
| --- | --- | --- |
| `7.18` | `OptimizationDynamics/Convergence/Extragradient/Nonmonotone.lean` | Boundary `γ₁ * L ≤ 1` unconstrained `EG+`, constrained `CEG+` with normal-cone inclusion vector `w_t = T z̄_t + v_t ∈ (T + N_K)(z̄_t)` on arbitrary nonempty closed convex `K ⊆ H`, and nonmonotone equal-step Popov / optimistic gradient transferred via `semiconj_optimisticGradientStep_popovStep`. |
| `7.19` | `OptimizationDynamics/Convergence/Extragradient/WeakMintySharp.lean` | Sharp weak-Minty `ρ < 1 / (2 L)` (in standard `-ρ ‖T x‖² ≤ ⟪T x, x - z⟫_ℝ`, i.e. `IsWeakMintySolution (2 * ρ)`) `O(1/N)` upper bounds for both extrapolated and actual iterates, plus exact 2D complex linear divergence counterexamples at `ρ = 1 / (2 L)` and near-threshold `(1 - 2 L ρ)²` quadratic slowdown lower bound. |
| `7.20` | `OptimizationDynamics/Convergence/Extragradient/StochasticOptimistic.lean` | Finite-time `O(L R² / N + R σ / √N)` expected Minty dissipation and uniform ergodic `MintyGapLE` rates for single-call projected stochastic Popov (`IsProjectedStochasticPopov`), unconstrained `O(1 / (η² N) + σ²)` residual bound, and two-call Euclidean stochastic extragradient specialization of `IsStochasticMirrorProxOn.expected_ergodic_gap_le`. |
| Tests | `OptimizationDynamicsTest/VI/NonmonotoneExtragradientChecked.lean` | Non-vacuous concrete witnesses (nonmonotone 2D weak-Minty operator, constrained ball `CEG+`, exact critical divergence at `ρ = 1 / (2 L)`, fair-coin stochastic Popov on `ℝ`) and `#print axioms` verification for all 15 `@[main_result]` theorems. |

## Main Results (`15` `@[main_result]` Theorems)

### `7.18` — Nonmonotone Extragradient and Optimistic Methods
- `OptimizationDynamics.extragradient_plus_extrapolated_residual_sum_sq_le`
- `OptimizationDynamics.extragradient_plus_extrapolated_best_iterate_rate`
- `OptimizationDynamics.ceg_plus_weak_minty_sum_sq_le`
- `OptimizationDynamics.popov_weak_minty_sum_sq_le`
- `OptimizationDynamics.optimistic_gradient_weak_minty_sum_sq_le`

### `7.19` — Sharp Weak-Minty Convergence Rates and Tightness
- `OptimizationDynamics.extragradient_plus_sharp_weak_minty_sum_sq_le`
- `OptimizationDynamics.extragradient_plus_sharp_weak_minty_best_iterate_rate`
- `OptimizationDynamics.extragradient_plus_sharp_weak_minty_iterate_rate`
- `OptimizationDynamics.extragradient_plus_critical_diverges_of_le_inv`
- `OptimizationDynamics.extragradient_plus_half_step_critical_diverges`
- `OptimizationDynamics.extragradient_plus_weak_minty_near_threshold_lower_bound`

### `7.20` — Stochastic Optimistic Gradient and Extragradient
- `OptimizationDynamics.stochastic_popov_expected_minty_dissipation_rate`
- `OptimizationDynamics.stochastic_popov_expected_ergodic_gap_rate`
- `OptimizationDynamics.stochastic_popov_expected_residual_rate`
- `OptimizationDynamics.stochastic_extragradient_expected_minty_gap_rate`

## References

All citations reuse existing canonical entries in `docs/references.bib`:
`[diakonikolas2021]`, `[gorbunov2023]`, `[hsieh2019]`, `[juditsky2011]`, `[mertikopoulos2019]`, and `[popov1980]`.
