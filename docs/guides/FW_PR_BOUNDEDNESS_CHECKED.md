# Pairwise/Fully Corrective Frank–Wolfe, Stochastic Boundedness, and Nonlinear Polyak–Ruppert

This document summarizes the `Partial` → `Checked` upgrades for roadmap entries `5.09`, `8.06`,
and `8.07`.

## `5.09` — Pairwise and Fully Corrective Frank–Wolfe

Module: `OptimizationDynamics/Convergence/FrankWolfe/PairwiseAndFullyCorrective.lean`
Reference: `[lacostejulien2015]`.

- `pairwiseFW_linear_convergence`: arbitrary real normed space `E`, finite atom family `v : ι → E`,
  exact pairwise step (`pairwiseFWStep`), active-set weight updates (`pairwiseFWWeights`),
  permutation-orbit pigeonhole bounding consecutive swap runs by `< (Fintype.card ι)!`, and
  global linear convergence with good-step rate `δ² μ / (2 L Dp²)`.
- `exists_fcfw_seq` and `fcfw_linear_convergence`: fully corrective Frank–Wolfe over active-set
  convex hulls (`simplexSlice`), achieving drop-free `(1 - ρ)^N` linear convergence at every
  iteration.

## `8.06` — Stochastic Approximation Iterate Boundedness Extensions

Module: `OptimizationDynamics/Convergence/StochasticOptimization/BoundednessExtensions.lean`
References: `[robbins1971]`, `[kushner2003]`.

In an arbitrary real Hilbert space `E` (complete where required):

- `sgd_almost_sure_bounded_of_weighted_noise`: almost-sure boundedness under
  `∑ (η n * σ n)² < ∞`, allowing `∑ η n² = ∞`.
- `sgd_l2_bounded_of_bounded_steps`: uniform `L²` bound `max(E‖x₀ - x*‖², 2 A c / μ)` for any
  bounded stepsizes `0 ≤ η n ≤ c`.
- `sgd_almost_sure_bounded_of_bounded_noise_non_l2`: uniform almost-sure absorbing ball under
  bounded noise for any `0 ≤ η n ≤ c`.
- `projectedSGD_almost_sure_bounded_of_monotone_drift`: almost-sure boundedness and
  squared-distance convergence for `metricProjection C` on any (possibly unbounded) nonempty closed
  convex set `C ⊆ E` under a one-point variational inequality condition.
- `hilbert_norm_add_rpow_le` and `sgd_almost_sure_bounded_of_lp_noise`: Hilbert-space `p`-power
  smoothness inequality (`p ∈ (1, 2]`) and almost-sure boundedness under heavy-tailed `L^p` noise
  with `∑ η n^p < ∞` and no finite-variance assumption.

## `8.07` — Nonlinear Polyak–Ruppert Averaging

Modules:
- `OptimizationDynamics/Convergence/StochasticOptimization/NonlinearPolyakRuppertMoments.lean`
- `OptimizationDynamics/Convergence/StochasticOptimization/NonlinearPolyakRuppert.lean`
Reference: `[polyak1992]`.

In an arbitrary complete real Hilbert space `E`, with invertible Hessian linearization
`A : E ≃L[ℝ] E`, locally quadratic remainder `‖F v - A (v - x*)‖ ≤ M ‖v - x*‖²`, and stepsize
`η k = c_η / (k + γ)^α` (`1/2 < α < 1`):

- `hilbert_nonlinear_remainder_L2`: `L²` and `L⁴` iterate moment rates together with Abel-summation
  and Hessian-remainder `L² → 0` control.
- `polyak_ruppert_nonlinear_hilbert_mse_le`: finite-sample `O(1/n)` mean-square error bound.
- `polyak_ruppert_nonlinear_covariance_optimality`: exact asymptotic sandwich variance limit
  `n E[⟪u, x̄ n - x*⟫²] → σ_w²` for `w = (A⁻¹)† u`.
- `polyak_ruppert_nonlinear_hilbert_directional_clt`: arbitrary Hilbert-space directional weak
  convergence `√n ⟪u, x̄ n - x*⟫ →_d N(0, v)`.
- `polyak_ruppert_covariance_loewner_minimal`: exact operator Lyapunov residual identity
  `B (V - V*) + (V - V*) B† = (G - A⁻¹) S_cov (G - A⁻¹)† ⪰ 0` establishing Loewner minimality of
  `V* = A⁻¹ S_cov (A⁻¹)†`.

## Regression Tests

Test module: `OptimizationDynamicsTest/Core/PairwiseBoundednessNonlinearPR.lean`.
Covers concrete instantiations for `5.09`, `8.06`, and `8.07` along with `#print axioms` checks on
all eleven `@[main_result]` theorems.
