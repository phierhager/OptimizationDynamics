# Prox-Linear, Trust-Region, and Adaptive Cubic Regularization (`6.14`–`6.16`)

This note documents the `Checked` formalizations of roadmap items `6.14`, `6.15`, and `6.16`
on arbitrary real Hilbert spaces `H` (without finite-dimensionality assumptions):

- **Section `6.14` — Advanced prox-linear methods**
  ([`ProxLinearAdvanced.lean`](../../OptimizationDynamics/Convergence/Nonconvex/ProxLinearAdvanced.lean),
  `[drusvyatskiy2019]`):
  - `proxLinear_exists_unique_min`: existence and uniqueness of the exact prox-linear subproblem
    minimizer over any nonempty closed convex set `s` in an arbitrary complete real Hilbert space
    `H`, via `existsUnique_prox_proper_lsc_convex`.
  - `inexact_prox_linear_sufficient_decrease`: step-mapping perturbation bound
    `‖μ • (x - x1) - μ • (x - xStar)‖ ≤ √(2 * μ * ε)` and exact/inexact sufficient decrease
    with additive subproblem error `ε ≥ 0`.
  - `inexact_prox_linear_step_mapping_rate`: `O(1/N + (1/N) ∑_{j<N} ε_j)` squared step-mapping
    rate for `Lf * Lc < μ`.
  - `inexact_prox_linear_eps_complexity`: explicit `O(ε^{-2})` iteration complexity to
    `‖μ • (x k - x (k + 1))‖ ≤ tol` under bounded per-step error.
  - `proxLinear_near_stationary`: composite linearization near-stationarity inequality relating
    the step mapping `G_μ(x) = μ • (x - xStar)` to the exact objective `f (c y) + r y`.
  - `accel_prox_linear_safeguarded_rate`: `O(1/N)` squared step-mapping decay for general
    nonconvex composite objectives under monotone safeguarding.
  - `accel_prox_linear_convex_rate` & `accel_prox_linear_affine_rate`: FISTA-type
    `O(1 / (N + 1)²)` objective gap acceleration for convex composite objectives under exact
    convex linearization (`f (c y + Dc y (z - y)) ≤ f (c z)`), including affine inner maps
    `c z = c₀ + A z`.

- **Section `6.15` — Trust-region worst-case complexity**
  ([`TrustRegionComplexity.lean`](../../OptimizationDynamics/Convergence/Nonconvex/TrustRegionComplexity.lean),
  `[conn2000]`, `[cartis2012]`):
  - `trustRegion_first_order_complexity`: radius floor `Δ_min`, `O(ε_g^{-2})` successful-step
    count, and logarithmic unsuccessful-step bound for adaptive trust-region methods with
    `L`-smooth objective and bounded Hessians `‖B k‖ ≤ M`.
  - `trustRegion_second_order_complexity`: radius floor `Δ_min`, explicit successful-step bound
    `O(max (ε_g^{-2}) (ε_g^{-3/2}) (ε_g^{-1} ε_H^{-1}) (ε_H^{-3}))` (hence `O(ε^{-3})` at
    `ε_g = ε_H = ε`), and logarithmic unsuccessful-step bound to `(ε_g, ε_H)`-approximate
    second-order stationarity under `L₂`-Lipschitz Hessian with Cauchy and negative-curvature
    eigenstep decrease.
  - `trustRegion_exact_step_second_order_bound`: second-order stationarity bounds
    `‖g (x + s)‖ ≤ (L₂ / 2) * Δ² + lam * Δ` and
    `-(L₂ * Δ + lam) * ‖d‖² ≤ ⟪B (x + s) d, d⟫_ℝ` from the exact trust-region KKT conditions.

- **Section `6.16` — Adaptive cubic regularization (ARC) and inexact cubic Newton**
  ([`AdaptiveCubicNewton.lean`](../../OptimizationDynamics/Convergence/Nonconvex/AdaptiveCubicNewton.lean),
  `[nesterov2006]`, `[cartis2011]`):
  - `arc_sigma_upper_bound`: uniform upper bound `σ k ≤ max (σ 0) (γ_inc * σ_crit)` on the
    adaptive cubic regularization parameter without prior knowledge of `L₂`.
  - `arc_unsuccessful_steps_bound`: logarithmic bound
    `nU ≤ (log (σ_max / σ 0) + nS * log (γ_dec⁻¹)) / log γ_inc` on unsuccessful iterations.
  - `inexact_cubic_step_stationarity`: next-iterate gradient and curvature bounds under
    simultaneous Hessian approximation error `‖B̃ - B x‖ ≤ κ_H * ‖s‖` and inexact subproblem
    residuals `(κ_θ, κ_c)`.
  - `arc_first_order_complexity`: total (successful + unsuccessful) `O(ε_g^{-3/2})` complexity
    for exact ARC on arbitrary real Hilbert spaces.
  - `arc_second_order_complexity`: total `O(max (ε_g^{-3/2}) (ε_H^{-3}))` complexity for exact
    ARC to `(ε_g, ε_H)`-approximate second-order stationarity (hence `O(ε^{-3})` at
    `ε_g = ε_H = ε`).
  - `inexact_cubic_second_order_complexity`: total `O(max (ε_g^{-3/2}) (ε_H^{-3}))` complexity
    for adaptive cubic regularization with both inexact Hessians and inexact subproblem solves.

## Verification

- Concrete theorem instantiations and `#print axioms` checks for all `@[main_result]` theorems
  are collected in
  [`ProxLinearTRCubicChecked.lean`](../../OptimizationDynamicsTest/Convex/ProxLinearTRCubicChecked.lean).
- New bibliography keys added to `docs/references.bib`: `cartis2011`, `cartis2012`
  (reusing existing `conn2000`, `drusvyatskiy2019`, and `nesterov2006`).
