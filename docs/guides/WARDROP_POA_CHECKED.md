# Extended Wardrop Equilibria, Smoothness Extensions, and PoA (`10.20`, `10.21`, `10.23`)

This document summarizes the `Checked` upgrades for roadmap entries `10.20`, `10.21`, and `10.23`.

## Modules

1. **`OptimizationDynamics/Game/WardropExtended.lean`** (`10.20`, `10.21`)
   - **Elastic-demand Wardrop equilibria** (`ElasticWardropModel`, `[beckmann1956]`,
     `[dafermos1980]`):
     - `ElasticWardropModel.elastic_wardrop_iff_vi_solution`: exact Stampacchia variational
       inequality equivalence on box-capped demand polytopes `0 ≤ d_k ≤ maxDemand k`.
     - `ElasticWardropModel.exists_elastic_wardrop_equilibrium`: existence for continuous edge
       latencies and inverse demand functions on `[0, ∞)` without strong monotonicity.
     - `ElasticWardropModel.elastic_wardrop_iff_beckmann_min`: Beckmann's convex potential
       equivalence under nondecreasing latencies and nonincreasing inverse demands.
   - **Side-constrained and tolled Wardrop equilibria** (`WardropModel.tolled`,
     `WardropModel.IsSideConstrainedWardropEquilibrium`, `[beckmann1956]`, `[dafermos1980]`):
     - `WardropModel.exists_side_constrained_tolled_wardrop`: existence for arbitrary closed convex
       side constraints (including edge capacity constraints) and additive edge tolls.
     - `WardropModel.pigouvian_fixed_toll_wardrop_equilibrium`: constant Pigouvian marginal-cost
       tolls `τ e = edgeLoad f* e * lat' e (edgeLoad f* e)` decentralize any social optimum `f*`.
     - `WardropModel.marginal_cost_wardrop_iff_social_latency_min`: dynamic marginal-cost
       equilibria coincide with social optima when marginal costs are nondecreasing.
   - **Asymmetric Hilbert-space Wardrop VI** (`[dafermos1980]`):
     - `exists_hilbert_wardrop_equilibrium_monotone`: existence for monotone hemicontinuous
       pairing-coercive operators on closed convex sets in arbitrary real Hilbert spaces `H`.
     - `unique_hilbert_wardrop_of_strict_monotone`: uniqueness under strict monotonicity.
   - **Polynomial Wardrop Price of Anarchy** (`10.21`, `[roughgarden2015]`):
     - `polyPoAMu d := d / (d + 1)^((d + 1) / d)` with monotonicity (`polyPoAMu_mono`) and
       weighted Young's inequality (`young_monomial_bound`).
     - `wardrop_polynomial_poa_bound`: for every degree `d ≥ 1` and nonnegative polynomial edge
       latencies of degree at most `d`,
       `socialLatency f ≤ ((d + 1)^((d + 1)/d) / ((d + 1)^((d + 1)/d) - d)) * socialLatency g`.

2. **`OptimizationDynamics/Game/SmoothnessExtensions.lean`** (`10.21`, `10.23`)
   - **Finite game smoothness extensions** (`[roughgarden2015]`):
     - `smooth_approx_cce_poa_le`: `(1 - μ) E_μ[SC] ≤ λ SC(xOpt) + |ι| ε` for `ε`-CCE.
     - `smooth_coarse_correlated_poa_le`, `smooth_coarseCorrelated_poa_ratio_le`,
       `smooth_correlated_poa_le`, `smooth_mixed_poa_le`.
     - `smooth_no_regret_average_poa_le`, `smooth_noRegret_empirical_poa_le`: time-averaged social
       cost bounds under player-specific external regret bounds `R i`.
   - **Measurable infinite-action smoothness extensions** (`[roughgarden2015]`):
     - `smooth_measurable_cce_poa_le`, `smooth_measurable_ce_poa_le`: Bochner-integral PoA bounds
       on arbitrary measurable action spaces without finiteness or compactness.
   - **Bayesian smoothness extensions** (`[roughgarden2015]`):
     - `smooth_finite_bayesian_poa_le`: correlated-prior finite Bayes–Nash PoA against Bayesian
       strategy profiles.
     - `smooth_bayesian_exPost_poa_le`: ex-post PoA via `IsBayesianSmooth`.
     - `smooth_distributional_bayesian_poa_le`: Milgrom–Weber `DistributionalBayesianGame` PoA on
       compact Hausdorff Borel type and action spaces with correlated continuous `infoDensity`.
   - **Concrete affine congestion game corollaries** (`10.21`, `[roughgarden2015]`):
     - `affine_congestion_isSmooth_5_3_1_3`, `affine_congestion_cce_poa_5_2`,
       `affine_congestion_bayesian_poa_5_2`.

## Tests

- `OptimizationDynamicsTest/Game/WardropPoAChecked.lean` verifies concrete single-link elastic Wardrop,
  Pigou Pigouvian toll, degree-2 polynomial Wardrop PoA, Hilbert-space VI, and two-player affine
  congestion CCE witnesses.

## References

- `[beckmann1956]` M. J. Beckmann, C. B. McGuire, C. B. Winsten, *Studies in the Economics of
  Transportation*, Yale University Press, 1956.
- `[dafermos1980]` S. Dafermos, *Traffic Equilibrium and Variational Inequalities*, Transportation
  Science 14(1):42–54, 1980.
- `[roughgarden2015]` T. Roughgarden, *Intrinsic Robustness of the Price of Anarchy*, Journal of
  the ACM 62(5):32:1–32:42, 2015.
