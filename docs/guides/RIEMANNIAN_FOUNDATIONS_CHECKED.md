# Riemannian Geometry Foundations (`22.01`–`22.05`)

This note summarizes the formalization of roadmap entries `22.01`–`22.05` in
`OptimizationDynamics/Geometry/Manifold/`, building directly on Mathlib's
`RiemannianMetric` / `riemannianEDist` and the repository's `HasRiemannianGradientAt`,
`FirstOrderRetraction`, and `AnchoredGeodesicSpace` infrastructure.

## Modules

1. [`MetricCalculus.lean`](../../OptimizationDynamics/Geometry/Manifold/MetricCalculus.lean) (`22.01`)
   - Definitions: `riemannianNorm`, `MetricConnectionData`.
   - Main results (`@[main_result]`):
     - `riemannian_metric_cauchy_schwarz_and_triangle` — fiberwise Cauchy–Schwarz, triangle
       inequality, parallelogram law, and polarization identity on arbitrary tangent spaces
       (`[absil2008]`).
     - `riemannian_gradient_chain_rule_and_directional` — curve directional derivative, linearity
       and product rules for `HasRiemannianGradientAt`, and steepest-descent optimality of
       `-grad f / ‖grad f‖_x` (`[absil2008]`).
     - `riemannian_koszul_identity_and_uniqueness` — Koszul formula and uniqueness of
       torsion-free metric-compatible connections (`[absil2008]`).
     - `riemannian_path_energy_cauchy_schwarz` — Cauchy–Schwarz inequality relating squared path
       length to path energy on arbitrary Riemannian manifolds (`[absil2008]`).

2. [`ExponentialMap.lean`](../../OptimizationDynamics/Geometry/Manifold/ExponentialMap.lean) (`22.02`)
   - Definitions: `RiemannianExpMap`, `RiemannianExpMap.toFirstOrderRetraction`, `sphereExp`.
   - Main results (`@[main_result]`):
     - `exp_map_rescaling_and_initial_velocity` — geodesic homogeneity, initial velocity, and
       `FirstOrderRetraction` pullback differential bridge (`[absil2008]`).
     - `exp_map_constant_speed_and_energy` — constant speed, exact arc length, and exact energy
       along geodesics (`[absil2008]`).
     - `exp_map_normal_coords_local_equiv` — inverse-function-theorem normal-coordinate local
       equivalence and `d(log_x)_x = id` on complete real Banach spaces (`[absil2008]`).
     - `sphere_exp_map_unit_speed` — sphere invariance and constant speed for `sphereExp` in any
       real inner product space (`[absil2008]`).

3. [`GeodesicConvexity.lean`](../../OptimizationDynamics/Geometry/Manifold/GeodesicConvexity.lean) (`22.03`)
   - Definitions: `GeodesicallyConvexSet`, `IsGeodesicallyConvexOn`,
     `IsStronglyGeodesicallyConvexOn`, `IsGeodesicallySmoothOn`.
   - Main results (`@[main_result]`):
     - `geodesic_convex_iff_first_order` — exact first-order supporting-hyperplane equivalence for
       geodesically convex functions (`[zhang2016]`).
     - `geodesic_strong_convex_quadratic_growth_and_unique_min` — quadratic growth, unique global
       minimizer (under `log x* x = 0 → x = x*`), and Riemannian PL inequality (`[zhang2016]`).
     - `geodesic_convex_sublevel_and_composition` — closure under sublevel sets, nonnegative
       linear combinations, pointwise maxima, and nondecreasing convex compositions (`[zhang2016]`).
     - `geodesic_smooth_one_step_descent_and_anchored_bridge` — `L`-smooth one-step Riemannian
       gradient descent and bridge to `AnchoredGeodesicSpace.GeodesicConvexOn` (`[zhang2016]`).

4. [`CurvatureComparison.lean`](../../OptimizationDynamics/Geometry/Manifold/CurvatureComparison.lean) (`22.04`)
   - Definitions: `CAT0GeodesicSpace`, `CAT0GeodesicSpace.toAnchoredGeodesicSpace`, `zhangSraZeta`.
   - Main results (`@[main_result]`):
     - `cat0_cn_inequality_and_geodesic_unique` — Bruhat–Tits midpoint inequality, geodesic
       midpoint uniqueness, and `AnchoredGeodesicSpace.three_point` bridge (`[zhang2016]`).
     - `cat0_projection_exists_unique_nonexpansive` — existence, uniqueness, and Pythagorean
       contraction inequality of metric projections in complete `CAT(0)` spaces (`[zhang2016]`).
     - `zhang_sra_cosine_law_comparison` — distortion bounds `1 ≤ ζ(κ, b) ≤ 1 + b * √κ`,
       `b * √κ ≤ sinh(b * √κ)`, and the exact Zhang–Sra trigonometric cosine-law inequality
       `a² ≤ b² + ζ(κ, b) * c² - 2 b c cos θ` derived directly from the hyperbolic law of cosines
       (`[zhang2016]`).
     - `sphere_and_hyperbolic_curvature_witness` — equatorial right-triangle witness on the unit
       sphere strictly violating the `CAT(0)` CN inequality (`[zhang2016]`).

5. [`ParallelTransport.lean`](../../OptimizationDynamics/Geometry/Manifold/ParallelTransport.lean) (`22.05`)
   - Definitions: `ParallelTransportSystem`, `sphereLatCurve`, `sphereFrameTheta`,
     `sphereFramePhi`, `sphereLatTransport`, `euclid3Inner`.
   - Main results (`@[main_result]`):
     - `parallel_transport_isometry_and_norm` — exact inner-product and Riemannian norm
       preservation (`[absil2008]`).
     - `parallel_transport_unique_and_groupoid` — two-sided inverse laws, injectivity, and
       uniqueness of parallel vector fields (`[absil2008]`).
     - `parallel_transport_smoothness_and_gradient_lipschitz` — Riemannian gradient
       `L`-Lipschitzness via parallel transport implies quadratic geodesic smoothness
       (`[absil2008]`).
     - `sphere_parallel_transport_holonomy_witness` — closed-form parallel transport along a
       latitude circle on `S²` with exact holonomy rotation angle `-2 π cos θ₀` (`[absil2008]`).

## Verification

Regression tests and axiom checks live in
[`RiemannianFoundationsChecked.lean`](../../OptimizationDynamicsTest/Geometry/RiemannianFoundationsChecked.lean),
providing concrete non-vacuous witnesses for all five roadmap entries and verifying that every
`@[main_result]` depends only on `[propext, Classical.choice, Quot.sound]`.
