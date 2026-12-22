# Metric Regularity, Mosco/Epi-Convergence, and Parametric Sensitivity (`2.15`, `2.17`, `2.18`)

This note summarizes the formalization of roadmap entries `2.15`, `2.17`, and `2.18` in
`OptimizationDynamics/Prox/`, reusing the repository's existing metric regularity, variational
geometry, weak-topology, Ekeland, and metric-projection infrastructure.

## Modules

1. [`MetricRegularityCoderivative.lean`](../../OptimizationDynamics/Prox/MetricRegularityCoderivative.lean) (`2.15`)
   - Definitions: `setGraph`, `HasLinearOpennessAt`, `addSingleValued`, `frechetCoderivative`,
     `limitingCoderivative`.
   - Helper: `lyusternik_graves_uniform_radii` (uniform radii independent of the Lipschitz
     perturbation `g`, reused in `2.18`).
   - Main results (`@[main_result]`):
     - `has_metric_regularity_iff_linear_openness` — equivalence between metric regularity and
       linear openness around `(x₀, y₀)` on arbitrary metric spaces (`[mordukhovich2006]`).
     - `strong_subregularity_stability_calm` — stability of strong metric subregularity under
       calm single-valued perturbations with modulus `κ / (1 - κ * L)` (`[mordukhovich2006]`).
     - `lyusternik_graves_metric_regularity` — Lyusternik–Graves theorem for `F + g` on complete
       metric domain `X` and real normed codomain `Y`, without completeness on `Y`
       (`[mordukhovich2006]`).
     - `mordukhovich_coderivative_necessary` — coderivative norm bound `‖y*‖ ≤ κ * ‖x*‖` and trivial
       kernel condition for both Fréchet and norm-limiting coderivatives on arbitrary real normed
       spaces (`[mordukhovich2006]`).
     - `metric_regularity_iff_coderivative_criterion` — full Mordukhovich coderivative criterion
       characterizing `HasMetricRegularityAt` on finite-dimensional real normed spaces with locally
       closed graph (`[mordukhovich2006]`).

2. [`MoscoEpiConvergence.lean`](../../OptimizationDynamics/Prox/MoscoEpiConvergence.lean) (`2.17`)
   - Definitions: `EpiConverges`, `MoscoConverges`, `SetMoscoConverges`.
   - Main results (`@[main_result]`):
     - `mosco_implies_epi_convergence` — Mosco convergence implies epi-convergence on any real
       normed space (`[mosco1969]`).
     - `mosco_iff_epi_of_finite_dim` — equivalence of Mosco and epi-convergence in finite
       dimensions (`[mosco1969]`).
     - `epi_convergence_argmin_stability` — strong cluster-point optimality and value convergence
       for `εₙ`-minimizers (`[mosco1969]`).
     - `mosco_argmin_weak_stability_reflexive` — weak subsequential compactness and optimality of
       weak cluster points in reflexive real Banach spaces (`[mosco1969]`).
     - `mosco_set_iff_projection_strong_tendsto` — full equivalence between Mosco convergence of
       nonempty closed convex sets and pointwise strong convergence of metric projections on
       complete real Hilbert spaces (`[mosco1969]`).

3. [`ParametricSensitivity.lean`](../../OptimizationDynamics/Prox/ParametricSensitivity.lean) (`2.18`)
   - Main results (`@[main_result]`):
     - `parametric_value_and_argmin_stability` — value continuity and weak argmin stability under
       Mosco-convergent parameter sequences in reflexive Banach spaces (`[bonnans2000]`).
     - `danskin_directional_value_sensitivity` — exact right directional derivative
       `sInf ((fun x ↦ D_p f x p₀ d) '' S₀)` of `v(p) = ⨅ x : K, f x p` over arbitrary compact
       spaces `K` (`[bonnans2000]`).
     - `parametric_argmin_holder_half_stability` — `√(4 * L / μ) * √(dist p p₀)` Hölder-`1/2`
       minimizer stability under quadratic growth (`[bonnans2000]`).
     - `parametric_argmin_lipschitz_strongly_convex` — `(L_p / μ)`-Lipschitz minimizer stability
       under strong convexity (`[bonnans2000]`).
     - `parametric_ge_aubin_lipschitz_sensitivity` — Aubin/Lipschitz sensitivity bound
       `infDist x₁ (S p₂) ≤ (κ * L_p / (1 - κ * L_x)) * dist p₁ p₂` for parametric generalized
       equations `0 ∈ G x + g x p` via `lyusternik_graves_uniform_radii` (`[robinson1980]`).

## Verification

Regression tests and axiom checks live in
[`VariationalRegularitySensChecked.lean`](../../OptimizationDynamicsTest/Convex/VariationalRegularitySensChecked.lean),
providing concrete non-vacuous witnesses for all three roadmap entries and checking that every
`@[main_result]` depends only on `[propext, Classical.choice, Quot.sound]`.
