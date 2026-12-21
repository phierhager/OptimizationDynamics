# Zeroth-Order (`8.21`) and Stochastic Compositional (`8.22`) Optimization

This guide documents the `Checked` formalizations of roadmap entries **`8.21` (Zeroth-order
optimization)** and **`8.22` (Stochastic compositional optimization)**.

## 1. Zeroth-Order Optimization (`8.21`)

Modules:
- `OptimizationDynamics/Convergence/StochasticOptimization/ZerothOrderGaussian.lean`
- `OptimizationDynamics/Convergence/StochasticOptimization/ZerothOrder.lean`

### Isotropic Random Smoothing and Dimension Dependence

For `Euc d := EuclideanSpace ℝ (Fin d)`, `IsotropicSmoothing ν M₃ M₄ M₆ C₂` captures any
centrally symmetric probability distribution `ν` on `ℝ^d` with covariance `E[u uᵀ] = I_d`,
`E[‖u‖²] = d`, finite moments up to order `6`, and weighted covariance
`E[⟪g, u⟫² ‖u‖²] ≤ C₂ ‖g‖²`:

- **Standard product Gaussian (`isotropicSmoothing_stdGaussianVec`)**: constructed directly via
  `Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)` mapped to `Euc d`, proved via 1D Gaussian
  integration by parts (`gaussianReal_ibp_of_hasDerivAt`) to satisfy exact moments
  `M₃ = d √(d + 2)`, `M₄ = d (d + 2)`, `M₆ = d (d + 2) (d + 4)`, and `C₂ = d + 2`.
- **Scaled unit sphere (`isotropicSmoothing_of_scaled_sphere`)**: any symmetric isotropic measure
  supported on `√d · S^{d-1}` attains the sharper constants `M₃ = d √d`, `M₄ = d²`, `M₆ = d³`,
  and `C₂ = d`.
- **Dimension dependence vs. directional smoothing**: `zo_directional_bias_le` proves that 1D
  central finite differences along a fixed unit direction `v` incur the dimension-free bias
  `|μ| L / 2`, whereas `zo_two_point_bias_le` shows that isotropic randomization in `ℝ^d` scales
  by `M₃ = Θ(d^{3/2})` and `zo_two_point_second_moment_le` scales the gradient term by
  `2 C₂ = Θ(d)`.

### Main Theorems (`8.21`)

- `zo_gaussian_stein_unbiased`: Gaussian Stein's lemma proving exact unbiasedness
  `E[zoForwardEst f μ x u] = E[zoTwoPointEst f μ x u] = ∇f_μ(x)` (`[nesterov2017]`, Lemma 2).
- `zo_smoothed_approx_le`: `|f_μ(x) - f(x)| ≤ (μ² L / 2) d` (`[nesterov2017]`, Theorem 1).
- `zo_directional_bias_le` and `zo_two_point_bias_le`: dimension-free `|μ| L / 2` directional bias
  vs. `|μ| L M₃ / 2` isotropic randomization bias (`[nesterov2017]`, Lemma 3).
- `zo_two_point_second_moment_le`: `E[‖zoTwoPointEst f μ x u‖²] ≤ 2 C₂ ‖∇f(x)‖² + L² μ² M₆ / 2`
  (`[nesterov2017]`, Theorem 4).
- `zo_nonconvex_expected_gradient_sq_le`: `O(d L (f(x₀) - fmin) / T + d² L² μ²)` expected
  squared gradient norm via `biasedSgd_nonconvex_expected_gradient_sq_le` (`[nesterov2017]`,
  Section 7).
- `zo_nonconvex_noisy_expected_gradient_sq_le`: noisy two-point stationarity bound capturing the
  `d σ_f² / (2 μ²)` evaluation-noise variance scaling (`[ghadimi2013]`, Theorem 3.2).
- `zo_convex_ergodic_expected_objective_gap_le`: `O(L R² √(C₂ / T))` (`O(√(d / T))`) ergodic
  expected objective gap via `biasedSgd_convex_ergodic_expected_objective_gap_le`
  (`[nesterov2017]`, Theorem 5).

## 2. Stochastic Compositional Optimization (`8.22`)

Modules:
- `OptimizationDynamics/Convergence/StochasticOptimization/CompositionalSGD.lean`
- `OptimizationDynamics/Convergence/StochasticOptimization/CompositionalSGDStrong.lean`

All results in `8.22` hold on **arbitrary real Hilbert spaces** `E₁` and `E₂` with zero
finite-dimensional restrictions (`[wang2017]`).

### Main Theorems (`8.22`)

- `scgd_smooth_composition_lipschitz`: Hilbert-space chain rule `∇(f ∘ g)(x) = (Dg x)† ∇f(g x)`,
  `(Cg² Lf + Lg Cf)`-smoothness, and `Cg Lf ‖y - g x‖` compositional bias bound.
- `scgd_tracking_error_one_step_le`: one-step mean-square tracking error recursion
  `E[‖y_{n+1} - g(x_{n+1})‖²] ≤ (1 - β_n) E[‖y_n - g(x_n)‖²] + (2 Cg² α_n² / β_n)(E[‖G_n‖²] + Vf) + 2 β_n² Vg`
  without assuming independence between inner and outer noises (`[wang2017]`, Lemma 2).
- `scgd_nonconvex_expected_gradient_sq_le` and `scgd_nonconvex_inv_fourth_root_expected_gradient_sq_le`:
  coupled Lyapunov potential `W_n = E[Φ(x_n) - Φmin] + (Kb² α / β) E[‖y_n - g(x_n)‖²]` proving
  `O(T^{-1/4})` average expected squared gradient norm without
  bounded-gradient assumptions (`[wang2017]`, Theorem 4).
- `scgd_convex_ergodic_expected_objective_gap_le` and
  `scgd_convex_inv_fourth_root_expected_objective_gap_le`: coupled tracking-error and ergodic-gap
  recursion proving `O(T^{-1/4})` expected ergodic objective gap for smooth convex compositions
  (`[wang2017]`, Theorem 2).
- `scgd_strongly_convex_const_step_mean_square_le` and
  `scgd_strongly_convex_diminishing_mean_square_le`: coupled Lyapunov geometric contraction to an
  explicit `O(β0 (Vf + Vg) + r² Vf)` floor (`r = α0 / β0`) and simultaneous `O((n + k₀)^{-2/3})`
  two-timescale (`α_n = cα / (n + k₀)`, `β_n = cβ / (n + k₀)^{2/3}`) mean-square convergence for
  smooth strongly convex compositions (`[wang2017]`, Theorem 7).
