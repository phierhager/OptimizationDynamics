# Advanced Riemannian Optimization & Information Geometry (`22.12`–`22.18`)

This note documents the closing batch of Section 22 (`22.12`–`22.18`, 23 `@[main_result]`
declarations under namespace `OptimizationDynamics.RiemannianGeometry`).

## Modules

1. **`RiemannianAcceleration.lean` (`22.12`)** — `[zhang2016]`, `[nesterov2018]`
   - `riemannian_ragd_lyapunov_step`: one-step Lyapunov contraction for the RAGD estimate-sequence
     potential under curvature distortion `ζ = zhangSraZeta κ b ≥ 1`.
   - `riemannian_ragd_linear_rate`: closed-form `(1 - √(μ / (ζ L)))^k` linear rate and strict
     speedup over unaccelerated RGD `(1 - μ / (ζ L))^k` whenever `μ < ζ L`.
   - `riemannian_ragd_sublinear_rate`: quadratic `A_k ≥ k² / (4 ζ L)` growth and `O(ζ L / k²)`
     sublinear convergence rate for geodesically convex `L`-smooth objectives.

2. **`RiemannianVI.lean` (`22.13`)** — `[minty1962]`, `[korpelevich1976]`, `[zhang2016]`
   - `riemannian_vi_minty_equivalence`: Stampacchia–Minty equivalence for geodesically monotone,
     hemicontinuous vector fields on arbitrary Banach-modeled Riemannian manifolds.
   - `riemannian_extragradient_fejer_step`: one-step Fejér contraction for Riemannian Korpelevich
     extragradient under `η < 1 / (√ζ L)`.
   - `riemannian_extragradient_ergodic_rate`: `O(1/T)` ergodic gap bound and bounded step-length
     energy for Riemannian extragradient.

3. **`HadamardOptimization.lean` (`22.14`)** — `[zhang2016]`, `[rockafellar1976]`
   - `hadamard_ppa_firmly_nonexpansive_and_descent`: three-point descent, monotone objective
     decrease, and Fejér monotonicity of PPA on arbitrary `CAT(0)` spaces via
     `CAT0GeodesicSpace.toAnchoredGeodesicSpace.three_point`.
   - `hadamard_ppa_sublinear_rate`: `O(1 / ∑_{k<T} η_k)` rate for variable-step PPA.
   - `hadamard_cyclic_projections_convergence`: Fejér monotonicity, finite squared step energy, and
     `dist (x k) (x (k + 1)) → 0` for cyclic projections onto closed geodesically convex sets in
     complete `CAT(0)` spaces via `cat0_projection_exists_unique_nonexpansive`.
   - `hadamard_karcher_mean_unique`: strong geodesic convexity, quadratic growth, and uniqueness of
     the weighted Fréchet–Karcher mean on any `CAT(0)` space.

4. **`InformationGeometry.lean` (`22.15`)** — `[amari1998]`, `[bregman1967]`
   - `alpha_divergence_nonneg_and_zero_iff`: nonnegativity, definiteness, `α ↦ -α` duality, and
     Hellinger recovery at `α = 0` for Amari's `α`-divergence.
   - `dually_flat_pythagorean_and_bregman_duality`: Fenchel–Young divergence identity, dual
     symmetry, and Amari's generalized Pythagorean theorem on any real inner product space `H`.
   - `chentsov_fisher_metric_markov_monotonicity`: Čencov data-processing monotonicity of
     `simplexFisher` under arbitrary row-stochastic Markov kernels, with bijective isometry.

5. **`NaturalGradientInvariance.lean` (`22.16`)** — `[amari1998]`
   - `natural_gradient_reparam_invariance`: contravariant transformation `J g_Ξ = g_Θ` and exact
     Fisher-norm invariance under differentiable reparameterizations via `policyFisherForm`.
   - `natural_gradient_steepest_descent_kl`: steepest-descent optimality of `-g_nat` over the
     Fisher/KL trust ellipsoid `{v | (1/2) F[v, v] ≤ ε}`.
   - `natural_gradient_markov_isometry`: equivariance and variance-valued Fisher norm invariance
     of the replicator natural gradient under bijective relabeling.

6. **`FisherRaoGradientFlow.lean` (`22.17`)** — `[amari1998]`, `[mertikopoulos2016]`
   - `fisher_rao_flow_eq_replicator_and_energy_decay`: mass conservation and variance-valued
     Fisher–Rao energy dissipation.
   - `fisher_rao_linear_potential_kl_lyapunov`: exact KL Lyapunov dissipation identity and `O(1/t)`
     last-iterate convergence rate for linear potentials.
   - `fisher_rao_linear_gap_exponential_decay`: closed-form `O(exp(-Δ t))` convergence under a
     strict payoff gap `Δ > 0`.
   - `fisher_rao_spherical_isometry`: square-root embedding `ψ(p)_i = 2 √(p_i)` into the radius-2
     sphere recovering `simplexFisher` identically.

7. **`StiefelGrassmann.lean` (`22.18`)** — `[absil2008]`, `[boumal2019]`
   - `stiefel_tangent_projection_and_gradient`: membership, idempotence, Frobenius
     self-adjointness, and Riemannian gradient identity on `St(n, p)` for arbitrary finite `n, p`.
   - `stiefel_polar_retraction_and_first_order`: Gram identity `(X + Z)ᵀ (X + Z) = I + Zᵀ Z`,
     strict positive definiteness, and polar retraction feasibility.
   - `grassmann_horizontal_projection_and_subspace_invariant`: horizontal inclusion, right-`O(p)`
     equivariance and quotient metric invariance, projector properties, and the exact Rayleigh
     gradient `2 (I - X Xᵀ) A X` vanishing iff `X` spans an invariant subspace of `A`.

## Verification

Regression witnesses for all 7 entries (`22.12`–`22.18`) and `#print axioms` audits for all 23
`@[main_result]` declarations live in `OptimizationDynamicsTest/Geometry/RiemannianAdvancedChecked.lean`.
