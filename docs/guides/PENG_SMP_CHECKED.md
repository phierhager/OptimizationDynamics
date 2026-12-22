# Peng's Multidimensional Second-Order Stochastic Maximum Principle (`16.14`)

This note summarizes the formalization of roadmap entry **`16.14`**
(`OptimizationDynamics/OptimalControl/Stochastic/Multidim/MultiPengSMP.lean`),
completing the multidimensional Peng (1990) / Yong–Zhou (1999) stochastic maximum
principle for nonconvex control sets on top of the checked `16.15`–`16.17` BSDE,
FBSDE, and adjoint infrastructure.

## Modules and Main Results

| Module | Contents |
|---|---|
| `MultiPengSMP.lean` | Exact algebraic cancellation (`matrix_outer_second_order_cancellation`), quadratic form identity (`matrix_outer_quad_form`), right-Lebesgue differentiation (`ae_tendsto_right_average_Ioc`), Grönwall `L²` stability for variational SDEs (`multi_spike_variation_linear_l2_le`), matrix-valued second-order duality (`multi_peng_second_order_duality`), outer-product duality (`multi_peng_outer_product_duality`), exact second-order spike-variational cost expansion (`multi_peng_spike_variational_formula`), pointwise Peng SMP (`multi_peng_necessary_smp_pointwise`), and a.e./`ℱ t`-localized Peng SMP (`multi_peng_necessary_smp_ae`). |
| `MultiPengSMPChecked.lean` | Concrete `2×2` symmetric matrix cancellation witness, nonconvex `U = {-1, 1}` Peng Hamiltonian witness (where `p = q = 0` and the second-order `P` term certifies optimality), pointwise SMP witness, and `#print axioms` checks on all 6 `@[main_result]` theorems. |

## Generality

All results hold for:
- arbitrary state dimension `d : ℕ` and Brownian dimension `m : ℕ`;
- arbitrary finite horizon `T : ℝ≥0`;
- arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` carrying an orthogonal
  filtered Brownian system `W` (`IsOrthogonalFilteredBrownian W ℱ μ`);
- arbitrary (possibly nonconvex) measurable control domains `U`.

## References

- `[peng1990]`: S. Peng, *A general stochastic maximum principle for optimal control problems*,
  SIAM J. Control Optim. 28 (1990), 966–979.
- `[yongzhou1999]`: J. Yong and X. Y. Zhou, *Stochastic Controls: Hamiltonian Systems and HJB
  Equations*, Springer, 1999.
