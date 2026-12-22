# Riemannian Optimization Algorithms (`22.06`–`22.11`)

This note summarizes the formalization of roadmap entries `22.06`–`22.11` in
`OptimizationDynamics/Geometry/Manifold/`, building directly on the `22.01`–`22.05` Riemannian
foundations (`MetricCalculus`, `ExponentialMap`, `GeodesicConvexity`, `CurvatureComparison`,
`ParallelTransport`) and `OptimizationDynamics.Convergence.RiemannianGradient.Basic`.

## Modules

1. [`VectorTransport.lean`](../../OptimizationDynamics/Convergence/RiemannianGradient/VectorTransport.lean) (`22.06`)
   - Definitions: `VectorTransportOp`, `IsIsometricVectorTransport`, `sphereVectorTransport`.
   - Main results (`@[main_result]`):
     - `vector_transport_from_retraction_diff` — differentiated retraction satisfies identity at
       `0`, linearity, and pullback chain-rule compatibility (`[absil2008]`).
     - `vector_transport_isometric_and_locking` — norm preservation, injectivity, parallel-transport
       bridge along retraction curves, and isometric locking (`[absil2008]`).
     - `vector_transport_gradient_lipschitz_smoothness` — `L`-Lipschitz gradient via isometric
       vector transport implies quadratic pullback upper bound and sufficient decrease
       (`[absil2008]`).

2. [`RiemannianHessian.lean`](../../OptimizationDynamics/Geometry/Manifold/RiemannianHessian.lean) (`22.07`)
   - Definitions: `IsRiemannianHessianAt`.
   - Main results (`@[main_result]`):
     - `riemannian_hessian_symmetric_and_unique` — symmetry and uniqueness from metric
       positive-definiteness and polarization (`[absil2008]`).
     - `riemannian_hessian_second_order_optimality` — second-order necessary PSD condition and
       sufficient strict local quadratic growth (`[absil2008]`).
     - `riemannian_hessian_geodesic_convexity_psd` — geodesic (strong) convexity implies
       `μ ‖v‖_x² ≤ g.inner x (Hess v) v` (`[zhang2016]`).
     - `sphere_rayleigh_hessian_witness` — exact closed-form Riemannian gradient and Hessian of
       `(1/2) ⟪x, A x⟫` on the unit sphere in any real inner product space (`[absil2008]`).

3. [`RiemannianGradientFlow.lean`](../../OptimizationDynamics/Geometry/Manifold/RiemannianGradientFlow.lean) (`22.08`)
   - Definitions: `IsRiemannianGradientFlow`.
   - Main results (`@[main_result]`):
     - `riemannian_gradient_flow_energy_dissipation` — exact FTC energy-dissipation identity,
       monotone decrease, and `O(1/T)` average squared gradient norm (`[zhang2016]`).
     - `riemannian_gradient_flow_pl_exponential_decay` — exact `exp(-2 μ t)` Grönwall decay under
       the Riemannian PL inequality (`[zhang2016]`).
     - `riemannian_gradient_flow_geodesic_convex_rate` — exact `E(0) / T` rate for geodesically
       convex gradient flows (`[zhang2016]`).

4. [`RiemannianNewton.lean`](../../OptimizationDynamics/Convergence/RiemannianGradient/RiemannianNewton.lean) (`22.09`)
   - Main results (`@[main_result]`):
     - `riemannian_newton_step_descent` — strict descent, step-norm bound, and gradient-norm
       descent bound under `μ`-coercive Hessian (`[absil2008]`).
     - `riemannian_newton_local_quadratic_convergence` — doubly exponential `q^(2^k)` residual
       convergence and limit `‖grad x_k‖ → 0` (`[absil2008]`).
     - `riemannian_newton_damped_global_step` — global sufficient decrease for damped Riemannian
       Newton steps (`[absil2008]`).

5. [`RiemannianSGD.lean`](../../OptimizationDynamics/Convergence/RiemannianGradient/RiemannianSGD.lean) (`22.10`)
   - Main results (`@[main_result]`):
     - `riemannian_sgd_one_step_descent` — expected one-step descent on arbitrary probability
       spaces (`[zhang2016]`).
     - `riemannian_sgd_nonconvex_stationarity_rate` — constant-step and tuned `O(1/√T)` expected
       stationarity rate (`[boumal2019]`).
     - `riemannian_sgd_geodesic_convex_rate` — expected `O(1/√T)` regret bound with the
       `zhangSraZeta` curvature distortion factor from `22.04` (`[zhang2016]`).

6. [`RiemannianTrustRegion.lean`](../../OptimizationDynamics/Geometry/Manifold/RiemannianTrustRegion.lean) (`22.11`)
   - Definitions: `rtrModel`.
   - Main results (`@[main_result]`):
     - `riemannian_tr_cauchy_decrease` — sharp Cauchy decrease inside the trust-region ball
       `‖η‖_x ≤ Δ` (`[absil2008]`).
     - `riemannian_tr_second_order_step` — negative-curvature eigenstep decrease `(λ/2) Δ²`
       (`[boumal2019]`).
     - `riemannian_tr_global_complexity` — global `O(ε⁻²)` accepted-step complexity bound directly
       consuming the Cauchy decrease formula (`[boumal2019]`).

## Verification

Regression tests and axiom checks live in
[`RiemannianAlgorithmsChecked.lean`](../../OptimizationDynamicsTest/Geometry/RiemannianAlgorithmsChecked.lean),
providing concrete non-vacuous witnesses for all six roadmap entries and checking that every
`@[main_result]` depends only on `[propext, Classical.choice, Quot.sound]`.
