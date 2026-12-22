# Filippov–Cesari Existence, Relaxed Controls, and Solution-Operator Variations (`13.12`–`13.14`)

This note summarizes the formalizations upgrading roadmap entries `13.12`, `13.13`, and `13.14`
from `Partial` to `Checked`.

## `13.12` — Filippov–Cesari and Tonelli–Cesari Existence (`[cesari1983]`)

- **`OptimizationDynamics/OptimalControl/FilippovCesariAdvanced.lean`**
  - `exists_unbounded_filippov_measurable_selection`: measurable implicit selection on any
    `SigmaCompactSpace` Polish control space `U` without compactness of `U`.
  - `IsConstrainedBolzaAdmissible`: Carathéodory admissible pairs satisfying closed path and
    terminal constraints `K_state`, `K_end` with control values in `U_set`.
  - `exists_constrained_filippov_cesari_optimal_control`: global minimizer for constrained Bolza
    problems over compact metric controls with lower semicontinuous terminal cost `Φ` and convex
    velocity–cost epigraph `Q(t, x)`.
- **`OptimizationDynamics/OptimalControl/TonelliCesariHelpers.lean`**
  - Self-contained weak-`L¹` nonnegativity, monotone truncation indicator convergence, epigraph
    closedness/convexity under superlinear coercivity, strict Hahn–Banach half-space separation,
    and `L¹`-Cauchy almost-everywhere limit extraction.
- **`OptimizationDynamics/OptimalControl/TonelliCesariUnbounded.lean`**
  - `exists_unbounded_filippov_cesari_optimal_control`: global minimizer over closed, possibly
    unbounded control sets `U_set ⊆ V` under linear-in-control dynamics growth, superlinear
    Tonelli–Nagumo coercivity `θ ‖u‖ ≤ L t x u` (`θ(r) / r → +∞`, `θ ≥ -c₀`), closed state and
    terminal constraints, and lower semicontinuous terminal cost bounded below on `K_end`.

## `13.13` — State-Constrained and Noncompact Relaxed Controls (`[warga1972]`)

- **`OptimizationDynamics/OptimalControl/RelaxedAdvanced.lean`**
  - `exists_constrained_relaxed_optimal_control`: global existence of a relaxed Young-measure
    minimizer under closed state/terminal constraints and lower semicontinuous terminal cost
    without epigraph convexity, realized by a Carathéodory chattering control.
  - `exists_ordinary_approx_in_open_constraints`: uniform trajectory and Bolza-cost approximation
    of strictly feasible relaxed trajectories by ordinary measurable controls inside open sets.
  - `inf_ordinary_eq_min_relaxed_constrained`: zero relaxation gap (`sInf` over ordinary controls
    equals the relaxed minimum) under interior approximability / normality.
- **`OptimizationDynamics/OptimalControl/RelaxedNoncompact.lean`**
  - `IsNoncompactRelaxedAdmissible`: Young-measure relaxed pairs over unbounded closed control sets
    with integrable first moment `∫_a^b ∫ ‖u‖ dν(t) dt < ∞`.
  - `exists_noncompact_ordinary_approx_of_relaxed`: truncation to compact balls
    `U_set ∩ closedBall 0 R`, dominated-convergence and Grönwall error control, and lifting to
    compact open-constraint relaxation density.

## `13.14` — Higher-Order Needle and Switching-Time Variations (`[vinter2000]`)

- **`OptimizationDynamics/OptimalControl/VariationsAdvanced.lean`**
  - `second_order_needle_variation`: uniform `o(ε²)` second-order expansion of Carathéodory state
    trajectories under needle perturbations with Fréchet/bilinear linearization `(A, B)`.
  - `hasDerivAt_switching_time_state`: uniform Fréchet/directional differentiability of hybrid
    piecewise-ODE trajectories with respect to a switching time `τ₀`.
  - `hasDerivAt_switching_time_bolza`: adjoint switching-time gradient formula for hybrid Bolza
    functionals with mode-jump Hamiltonian term.

## Verification

Concrete non-vacuous witnesses and `#print axioms` checks for all 10 `@[main_result]`
declarations live in `OptimizationDynamicsTest/OptimalControl/OptimalControl1312to1314Checked.lean`.
