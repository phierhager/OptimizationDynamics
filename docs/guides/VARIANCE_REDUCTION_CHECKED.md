# Finite-Sum Variance Reduction: SVRG, SAGA, SARAH, SPIDER (`8.17`–`8.20`)

Formalizes all four classical stochastic variance-reduced gradient methods on an **arbitrary
complete real Hilbert space** `E` with finite sum index `Fin n` (`[NeZero n]`) and conditional
uniform sampling `HasUniformCondSample` over an arbitrary probability space `(Ω, mΩ, μ)` (zero
`FiniteDimensional`, `EuclideanSpace`, or `Fintype Ω` restrictions).

## Modules
* **`OptimizationDynamics/Convergence/StochasticOptimization/VarianceReductionBasic.lean`**:
  shared `FiniteSumProblem n E` (reusing `smoothConvex_interpolationInequality` and
  `descentLemma` from `Operator/SmoothGradient.lean`), `HasUniformCondSample`, conditional
  expectation identities (`condExp_sample_vec_eq_avg`, `condExp_sample_real_eq_avg`,
  `condExp_inner_of_stronglyMeasurable_left`), variance reduction lemmas
  (`avg_sq_norm_sub_mean_le`, `avg_sq_norm_grad_sub_le_bregman`, `avg_sq_norm_grad_sub_le_sq`),
  `minibatch_variance_le`, and `exists_min_le_avg_finset`.
* **`OptimizationDynamics/Convergence/StochasticOptimization/SVRG.lean` (`8.17`, `[johnson2013]`)**:
  `svrgGrad`, `svrgStep`, `svrg_grad_unbiased`, `svrg_avg_sq_norm_convex_le`,
  `svrg_avg_var_nonconvex_le`, `svrg_strongly_convex_epoch_linear`,
  `svrg_strongly_convex_linear_rate`, and `svrg_nonconvex_expected_gradient_sq_le` (potential
  function `Φ_t = f(x_t) + c_t ‖x_t - x̃‖²`).
* **`OptimizationDynamics/Convergence/StochasticOptimization/SAGA.lean` (`8.18`, `[defazio2014]`)**:
  `sagaTableAvg`, `sagaGrad`, `sagaStep`, `sagaTableUpdate`, `sagaBregmanPot`, `sagaDistPot`,
  `saga_table_bregman_avg`, `saga_grad_unbiased`, `saga_avg_sq_norm_convex_le`,
  `saga_avg_var_nonconvex_le`, `saga_strongly_convex_linear_rate` (Defazio–Bach–Lacoste-Julien
  Lyapunov contraction `(1 - γ)^t T_0`), and `saga_nonconvex_expected_gradient_sq_le` (exact
  coupled-update table-distance Lyapunov potential using
  `‖x_{t+1} - φ_{t, I_t}‖² ≥ (1/2) ‖x_t - φ_{t, I_t}‖² - ‖x_{t+1} - x_t‖²`).
* **`OptimizationDynamics/Convergence/StochasticOptimization/SARAHAndSPIDER.lean` (`8.19`–`8.20`)**:
  - **SARAH (`8.19`, `[nguyen2017]`)**: `sarahUpdate`, `sarah_cond_exp_error_sq` (exact conditional
    orthogonality identity), `sarah_nonconvex_expected_gradient_sq_le` (recursive telescoping
    variance bound), and `sarah_strongly_convex_linear_rate`.
  - **SPIDER (`8.20`, `[fang2018]`)**: `spiderStepSize`, `spiderNormalizedStep`,
    `norm_spiderNormalizedStep_sub_le`, `spider_minibatch_variance_recursion` (Lemma 1), and
    `spider_nonconvex_expected_gradient_sq_le` (Theorem 1 normalized-step stationarity bound).

## Verification
`OptimizationDynamicsTest/Optimization/VarianceReductionChecked.lean` provides concrete 2-component quadratic
witnesses on `ℝ` (`L = 1`, `μ_sc = 1`) for all four algorithms and `#print axioms` checks for all
10 `@[main_result]` declarations.
