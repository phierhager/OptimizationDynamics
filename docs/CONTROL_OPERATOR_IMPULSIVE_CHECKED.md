# Control-to-State Operators and Impulsive Open-Loop Controls (`13.05`, `13.06`)

This note summarizes the formalizations upgrading roadmap items **`13.05`** and **`13.06`** from `Partial` to `Checked`, closing all remaining Section 13 `Partial` entries on arbitrary real Banach and Hilbert spaces:

## `13.05` — `OptimizationDynamics/OptimalControl/ControlToStateOperators.lean`

Extends `OpenLoop.lean` directly on top of `ForMathlib/Analysis/ODE/MaximalLocal.lean` and `BanachNagumo.lean`:

- `local_control_to_state_maximal_existence` (`[coddington1955]`): maximal forward existence time `caraMaxTime` and canonical trajectory `caraMaxSol` with compact-set escape on open subsets of arbitrary real Banach spaces.
- `local_control_to_state_blowup_alternative` (`[coddington1955]`): finite-time norm blow-up `‖x(t)‖ → +∞` as `t → T⁻` under uniform bounded-ball `L¹` envelopes on arbitrary real Banach spaces (no finite dimension or properness required).
- `local_control_to_state_continuous_dependence` (`[coddington1955]`): local Gronwall stability in initial state and `L¹` control residual.
- `control_to_state_has_fderiv_at_initial` (`[sontag1998]`): Fréchet differentiability of `x₀ ↦ S.state x₀ hu t` in arbitrary real Banach spaces via the linearized variational equation.
- `control_to_state_has_fderiv_at_param` (`[sontag1998]`): joint Fréchet differentiability of `(x₀, p) ↦ state(x₀, p)(t)` on arbitrary real Banach spaces `E × P` via the affine variational ODE `ξ' = A(s) ξ + B(s) δp`.
- `local_viable_control_to_state_banach` (`[martin1973]`): Martin local viable control-to-state operator on arbitrary closed subsets of real Banach spaces.
- `maximal_control_to_state_invariance_hilbert` (`[clarke1998]`): closed-set contingent-cone invariance along the full maximal trajectory `[t₀, caraMaxTime)` in arbitrary real Hilbert spaces.

## `13.06` — `OptimizationDynamics/OptimalControl/ImpulsiveOpenLoop.lean`

Extends `OpenLoop.lean` and `Relaxed.lean` to impulsive measure-valued and Young-measure open-loop controls on arbitrary real Banach spaces:

- `impulsive_control_bv_bound` (`[vinter2000]`): total-variation bound on every finite partition and exact atomic jump formula `w(τ) - w(τ⁻) = (μ {τ}).toReal • d(τ)`.
- `impulsive_control_exists_unique` (`[vinter2000]`): unique càdlàg solution to measure-differential equations `x(t) = x₀ + ∫_a^t f(s, x(s), u(s)) ds + ∫_{(a, t]} d(s) dμ(s)` in arbitrary real Banach spaces via exact impulsive shift reduction.
- `impulsive_control_gronwall_stability` (`[vinter2000]`): exponential Gronwall stability in initial state, drift residual, and cumulative impulse variation.
- `impulsive_needle_and_atom_closure` (`[vinter2000]`): closure of budget-bounded admissible impulsive controls under Lebesgue needle variations and finite atomic impulse insertions `μ + c δ_τ`, preserving causality before `τ`.
- `impulsive_weakstar_trajectory_convergence` (`[vinter2000]`): weak convergence of probability impulse measures implies trajectory convergence at continuity points of the limit measure via Portmanteau.
- `young_measure_needle_closure` (`[warga1972]`): closure of `IsRelaxedControl` under Lebesgue needle variations, measurable switching, and pointwise convex mixtures.
- `young_measure_weakstar_trajectory_conv` (`[warga1972]`): uniform Banach-space trajectory convergence on `[a, b]` under weak-* Young-measure convergence via Gronwall.

## References

All citations reuse existing entries in `docs/references.bib`: `[clarke1998]`, `[coddington1955]`, `[martin1973]`, `[sontag1998]`, `[vinter2000]`, `[warga1972]`.
