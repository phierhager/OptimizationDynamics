# Multidimensional BSDEs, Coupled FBSDEs, and Stochastic Adjoint Equations (`16.15`, `16.16`, `16.17`)

This note documents the multidimensional formalization upgrading taxonomy items **`16.15`**,
**`16.16`**, and **`16.17`** from `Partial` to **`Checked`** on arbitrary filtered probability
spaces `(Ω, mΩ, ℱ, μ)` carrying an `m`-dimensional orthogonal filtered Brownian system
`W : Fin m → ℝ≥0 → Ω → ℝ` (`IsOrthogonalFilteredBrownian W ℱ μ`) and arbitrary finite state
dimension `d : ℕ`, Brownian dimension `m : ℕ`, and finite horizon `T : ℝ≥0`.

## Modules

All new library modules live under `OptimizationDynamics/OptimalControl/Stochastic/Multidim/`:

| Module | Role |
| --- | --- |
| `MultiItoProduct.lean` | Multidimensional Itô product expectation identity on subintervals (`multiItoProduct_expected_subinterval`), `HasMultiMRT`, Frobenius inner product/norm, and predictable slice measurability. |
| `MultiBSDEEnergy.lean` | Product-space square-integrability (`multiItoProcess_memLp_prod`) and unweighted/exponentially weighted `L²` backward energy identities via Fubini integration by parts (`multi_bsde_energy_subinterval`, `multi_bsde_exp_energy_subinterval`). |
| `MultiBSDE.lean` | Predictable Carathéodory `L²` composition, `IsMultiBSDESolution`, weighted `L²` stability estimate (`multi_bsde_stability_le`), and uniqueness for `(Ly, Lz)`-Lipschitz BSDEs (`multi_bsde_uniqueness_of_lipschitz`). |
| `MultiBSDEExistence.lean` | Pardoux–Peng global existence and uniqueness (`existsUnique_multi_bsde_pardoux_peng`) via Banach contraction on the exponentially weighted `WithLp 2` product of `PredictableL2` Hilbert spaces under `HasMultiMRT hW T`. |
| `MultiFBSDE.lean` | Fully coupled multidimensional FBSDE interface (`IsMultiCoupledFBSDESolution`, `MultiFBSDEData`, `IsPengWuMonotone`), Carathéodory strong measurability, and uniform-in-continuation-parameter `L²` a priori estimate (`multi_fbsde_monotone_apriori_le`). |
| `MultiFBSDEContinuation.lean` | Global uniqueness (`multi_fbsde_monotone_uniqueness`), Peng–Wu (1999) method of continuation `α = 0 → α = 1` on arbitrary finite horizons (`existsUnique_multi_coupled_fbsde_monotone`), and decoupled specialization (`existsUnique_multi_decoupled_fbsde`). |
| `MultiAdjointSMP.lean` | Multidimensional first-order adjoint BSDE (`existsUnique_multi_stochastic_adjoint`), exact Itô–BSDE duality (`multi_stochastic_duality_identity`), sufficient SMP (`multi_sufficient_smp`), Peng's (1990) second-order matrix-valued `(P, Q)` adjoint BSDE (`existsUnique_multi_second_order_adjoint`), generalized Hamiltonian (`pengGeneralizedHamiltonian`), and transpose symmetry invariance (`multi_second_order_adjoint_symmetric`). |

## Taxonomy Coverage

### `16.15` — Backward Stochastic Differential Equations (`[pardouxpeng1990]`)
- **Prior state**: scalar 1D Lipschitz BSDEs only (`BSDE`, `BSDEStability`, `BSDEExistence`).
- **New results**: arbitrary `(d, m)`-dimensional Lipschitz BSDE stability
  (`multi_bsde_stability_le`) and global existence/uniqueness on any finite horizon `T : ℝ≥0`
  (`existsUnique_multi_bsde_pardoux_peng`) under `HasMultiMRT hW T`.

### `16.16` — Forward–Backward Stochastic Differential Equations (`[pengwu1999]`, `[pardouxpeng1990]`)
- **Prior state**: scalar 1D decoupled / small-horizon contraction FBSDEs.
- **New results**: fully coupled `(d, m)`-dimensional FBSDEs under the Peng–Wu monotonicity
  condition (`μ₁ > 0, β₁ > 0`) on **arbitrary** finite horizons `T : ℝ≥0`: uniform-in-`α`
  explicit `L²` a priori stability (`multi_fbsde_monotone_apriori_le`), global uniqueness
  (`multi_fbsde_monotone_uniqueness`), global existence & uniqueness via Banach continuation
  with explicit uniform step `δ = 1 / (⌈8 L' √K + 1⌉₊ + 1)`
  (`existsUnique_multi_coupled_fbsde_monotone`), and decoupled specialization
  (`existsUnique_multi_decoupled_fbsde`).

### `16.17` — Stochastic Adjoint Equations (`[peng1990]`, `[yongzhou1999]`)
- **Prior state**: scalar 1D first-order adjoint BSDE only.
- **New results**: multidimensional first-order linear adjoint BSDE
  (`existsUnique_multi_stochastic_adjoint`), exact multidimensional Itô–BSDE duality
  (`multi_stochastic_duality_identity`), sufficient stochastic maximum principle
  (`multi_sufficient_smp`), Peng's (1990) second-order matrix-valued `(P, Q)` adjoint BSDE on
  `Matrix (Fin d) (Fin d) ℝ ≃ MultiState (d * d)` (`existsUnique_multi_second_order_adjoint`),
  and transpose symmetry invariance (`multi_second_order_adjoint_symmetric`).

## References

- `[pardouxpeng1990]` É. Pardoux and S. Peng, *Adapted solution of a backward stochastic
  differential equation*, Systems Control Lett. 14(1):55–61, 1990.
- `[peng1990]` S. Peng, *A general stochastic maximum principle for optimal control problems*,
  SIAM J. Control Optim. 28(4):966–979, 1990.
- `[pengwu1999]` S. Peng and Z. Wu, *Fully coupled forward–backward stochastic differential
  equations and applications to optimal control*, SIAM J. Control Optim. 37(3):825–843, 1999.
- `[yongzhou1999]` J. Yong and X. Y. Zhou, *Stochastic Controls: Hamiltonian Systems and HJB
  Equations*, Springer, 1999.
