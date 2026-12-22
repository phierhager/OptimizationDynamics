# Heavy-Tail Clipped SGD, Robust Estimation, and `(L₀, L₁)`-Smoothness (`8.10`–`8.12`)

This note summarizes the `Checked` Lean 4 formalizations for roadmap entries `8.10`, `8.11`, and
`8.12` on arbitrary complete real Hilbert spaces `E` and filtered probability spaces `(Ω, ℱ, μ)`.

## Modules

1. **`OptimizationDynamics/Convergence/StochasticOptimization/HeavyTailClippedSGD.lean` (`8.10`)**
   - Defines exposed Banach-space norm clipping `normClip` and proves pointwise bounds
     (`norm_normClip_le`, `norm_normClip_le_norm`, `norm_normClip_sub_self_le`,
     `continuous_normClip`, `norm_normClip_sub_self_le_rpow`, `norm_normClip_sq_le_rpow`) and
     conditional `p`-th moment bias/second-moment bounds for `p ∈ (1, 2]` (`heavy_tail_clip_bias_le`, `heavy_tail_clip_second_moment_le`,
     `heavy_tail_clip_centered_second_moment_le`).
   - Five `@[main_result]` theorems (`[zhang2020adaptive]`):
     - `heavy_tailed_clipped_sgd_nonconvex_expected_le`: unbounded-gradient expected stationarity
       bound via AM–GM bias absorption.
     - `heavy_tailed_clipped_sgd_nonconvex_high_prob_le`: sharp conditional Bernstein tail bound
       decomposing both the linear martingale noise and the random quadratic term `‖e_k‖²`.
     - `heavy_tailed_clipped_sgd_nonconvex_optimal_rate`: exact `O(T ^ (-(2 p - 2) / (3 p - 2)))`
       minimax nonconvex expected rate with explicit `ηc = (4 L)⁻¹ T^(-p/(3p-2))` and
       `M = σ T^(1/(3p-2))`.
     - `heavy_tailed_clipped_sgd_convex_expected_le`: ergodic expected objective-gap bound for
       convex smooth objectives under bounded iterate radius.
     - `heavy_tailed_clipped_sgd_strongly_convex_expected_le`: global, unbounded-domain expected
       squared-distance convergence for `μs`-strongly convex smooth objectives.

2. **`OptimizationDynamics/Convergence/StochasticOptimization/RobustGradientEstimation.lean` (`8.11`)**
   - Defines `geomMedianObj` and `IsGeomMedian` on arbitrary real normed spaces.
   - Proves normed-space majority-ball robustness (`geomMedian_majority_ball_bound_normed`),
     existence on arbitrary (even infinite-dimensional) real Hilbert spaces
     (`geomMedian_exists_of_hilbert`), uniqueness for noncollinear point clouds
     (`geomMedian_unique_of_noncollinear`), and a self-contained multiplicative Chernoff tail bound
     (`indep_bad_blocks_chernoff_le`).
   - Four `@[main_result]` theorems (`[minsker2015]`, `[lugosi2019]`):
     - `geom_median_majority_ball_bound_hilbert`: sharp Minsker (2015, Lemma 2.1) majority-ball
       constant `(1 - α) / √(1 - 2 α)` via elementary right-directional derivatives.
     - `mom_geom_median_subgaussian_bound`: Hilbert-space MoM-GM concentration with failure
       probability `≤ exp(-K / 8)` under finite block variance.
     - `mom_geom_median_heavy_tailed_bound`: heavy-tailed `p ∈ (1, 2]` MoM-GM concentration
       requiring only finite `p`-th moments.
     - `mom_scalar_subgaussian_bound`: 1D scalar median-of-means sub-Gaussian tail bound.

3. **`OptimizationDynamics/Convergence/StochasticOptimization/GeneralizedSmoothClipping.lean` (`8.12`)**
   - Defines Hessian-free first-order `IsL0L1Smooth f F L₀ L₁` on arbitrary real Hilbert spaces `E`,
     proves `l0l1_of_hessian_bound` (second-order condition implies first-order `(2 L₀, 2 L₁)` via
     Grönwall bootstrap), and proves `l0l1_descent_lemma`.
   - Four `@[main_result]` theorems (`[zhang2020clip]`):
     - `clipped_gd_l0l1_smooth_descent`: exact one-step descent combining both unclipped and
       clipped regimes into `-(η / 2) * min (‖F x‖²) (M * ‖F x‖)`.
     - `clipped_gd_l0l1_smooth_iteration_complexity`: telescoping mixed `O(1/T + 1/√T)` best-iterate
       stationarity guarantee.
     - `clipped_sgd_l0l1_smooth_nonconvex_le`: two-regime clipped SGD bound with zero clipping
       bias when `‖F x_k‖ ≤ M / 2` and pointwise directional alignment when `‖F x_k‖ > M / 2`.
     - `unclipped_gd_fails_on_l0l1_smooth`: concrete separation witness on `f(x) = x⁴` (globally
       second-order `(108, 1)`-smooth on `ℝ`) where unclipped GD diverges for every fixed `η > 0`.

## Tests

`OptimizationDynamicsTest/Optimization/HeavyTailRobustClipTest.lean` verifies concrete 2D geometric-median
existence/uniqueness and outlier robustness, global `(216, 2)`-smoothness and unclipped-GD
divergence on `f(x) = x⁴`, concrete clipped-GD descent on `f(x) = x⁴`, and `#print axioms` on all
13 `@[main_result]` declarations.
