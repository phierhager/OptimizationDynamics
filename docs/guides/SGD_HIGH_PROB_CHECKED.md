# General SGD, Biased/Markovian SGD, and High-Probability Bounds (`8.01`, `8.02`, `8.09`)

This guide documents the upgrade of Section 8 entries `8.01`, `8.02`, and `8.09` from `Partial`
to `Checked` at arbitrary complete real Hilbert-space and general measurable-state generality.

## Modules

1. [`ProximalAndNonconvexAS.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/ProximalAndNonconvexAS.lean)
   (`8.01`):
   - `sgd_nonconvex_almost_sure_grad_tendsto_zero`: unbounded-domain nonconvex smooth SGD on an
     arbitrary complete real Hilbert space `E` under Robbins–Monro stepsizes `∑ η_n = ∞`,
     `∑ η_n² < ∞`, and full ABC conditional second-moment growth; proves almost-sure convergence
     of `f(x_n)`, summability of `η_n ‖∇f(x_n)‖²`, and `‖∇f(x_n)‖ → 0` via Robbins–Siegmund,
     a Hilbert-space `L²`-martingale convergence lemma (from `Submartingale.doob_l2_finite`), and
     the Bertsekas–Tsitsiklis crossing lemma (`[bertsekas2000]`).
   - `proximal_sgd_convex_ergodic_le` & `proximal_sgd_convex_inv_sqrt_le`: constrained/composite
     proximal SGD ergodic expected objective gap and explicit `O(1 / √T)` rate on arbitrary
     complete real Hilbert spaces (`[xiao2010]`).
   - `proximal_sgd_strongly_convex_mean_square_le`: one-step mean-square contraction recursion
     for strongly convex composite proximal SGD (`[xiao2010]`).
   - `proximal_sgd_nonconvex_moreau_stationarity_le`: unbatched (batch-size 1) `O(1 / √T)`
     Moreau-envelope stationarity rate via the Davis–Drusvyatskiy proximal-point potential
     (`λ = 1 / (2 L)`) (`[ghadimi2013]`).
   - `proximal_sgd_nonconvex_mapping_le`: expected deterministic proximal gradient-mapping bound
     for arbitrary conditional variance schedules `σ_k²` (subsuming mini-batch `O(1 / √T)`)
     (`[ghadimi2013]`).

2. [`BiasedMarkovAndLower.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/BiasedMarkovAndLower.lean)
   (`8.02`):
   - `biased_sgd_state_dependent_const_step_le` & `biased_sgd_state_dependent_diminishing_floor_le`:
     constant-step geometric contraction and sharp diminishing-step asymptotic bias radius
     `(ζ₀ / (μs - ζ₁))²` under unbounded linear bias growth `‖b_k‖ ≤ ζ₀ + ζ₁ ‖x_k - x*‖`
     (`ζ₁ < μs`) and unbounded quadratic noise growth `μ[‖ξ_k‖² | ℱ_k] ≤ A ‖x_k - x*‖² + C`
     (`[karimi2016]`).
   - `biased_sgd_markovian_drift_minorization_le`: applies
     `ProbabilityTheory.Kernel.exists_unique_poisson_of_drift_minorization` on arbitrary measurable
     state spaces `(S, 𝒮)` with unbounded Lyapunov drift `V : S → ℝ≥0` (`[srikant2019]`).
   - `biased_sgd_general_poisson_const_step_le`: shifted-Lyapunov finite-time mean-square
     contraction for unbounded `V`-weighted Markovian biased SGD on arbitrary complete real Hilbert
     spaces (`[srikant2019]`).
   - `biased_sgd_sharp_bias_variance_lower_bound` & `biased_sgd_nonconvex_bias_floor_lower_bound`:
     exact finite-time lower bounds on arbitrary nontrivial real inner-product spaces matching both
     the `(ζ / μs)²` bias floor and `ηc σ² / (2 μs)` variance floor with constant `1`
     (`[karimi2016]`).

3. [`SubexpAndPLHighProbSGD.lean`](../../OptimizationDynamics/Convergence/StochasticOptimization/SubexpAndPLHighProbSGD.lean)
   (`8.09`):
   - `sgd_convex_subexp_high_prob_le` & `sgd_nonconvex_subexp_high_prob_le`: unbounded
     sub-exponential / sub-Gaussian martingale-difference concentration via
     `conditional_subexp_freedman` with no a.s. boundedness assumed (`[bottou2018]`,
     `[ghadimi2013]`).
   - `sgd_pl_last_iterate_const_step_high_prob_le` & `sgd_strongly_convex_last_iterate_high_prob_le`:
     last-iterate exponential-tail high-probability bounds under unbounded conditional sub-Gaussian
     noise via an `ℱ_k`-measurable AM–GM supermartingale absorption argument (`[karimi2016]`).
   - `sgd_nonconvex_heavy_tailed_clipped_high_prob_le`: norm-clipped nonconvex smooth SGD under
     heavy-tailed finite conditional variance `μ[‖ξ_k‖² | ℱ_k] ≤ σ²` (no MGF or 3rd moment) via
     `one_sided_bernstein_sharp` (`[ghadimi2013]`).

## Verification

Concrete regression tests and `#print axioms` checks for all 17 `@[main_result]` declarations
live in [`SGDHighProbChecked.lean`](../../OptimizationDynamicsTest/Optimization/SGDHighProbChecked.lean).
