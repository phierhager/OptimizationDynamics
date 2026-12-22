# Unbounded/Dynamic FTRL, Multiplayer Smooth-Game RVU, and Stochastic/Distributed Dual Averaging (`11.10`–`11.12`)

This note documents the `Checked` formalizations completing Section 11 entries `11.10`, `11.11`,
and `11.12` (extending `GeneralFTRL.lean` without modifying existing files):

- **Section `11.10` — General, unbounded, adaptive, and dynamic-regret FTRL**
  ([`FTRLExtensions.lean`](../../OptimizationDynamics/Convergence/Game/FTRLExtensions.lean),
  `[mcmahan2017]`, `[duchi2011]`, `[zinkevich2003]`):
  - `euclidMirrorMap` and `isQuadraticFenchelCoupling_euclidMirrorMap`: Euclidean `(1/2)`-quadratic
    Fenchel coupling mirror map on any `K ⊆ H` equipped with `IsMetricProjection K proj`.
  - `unbounded_ftrl_strong_convex_regret_le`: unconstrained Hilbert-space linearized FTRL regret
    `≤ (μ/2) ‖u‖² + (1/(2μ)) ∑ ‖g_t‖²` for arbitrary `u ∈ H` (no boundedness or compactness).
  - `adaGradNorm_proximal_ftrl_regret_le`: data-dependent `O((D²/η + η) √(δ² + ∑ ‖g_t‖²))` regret
    derived from the actual projected AdaGrad-Norm iterates on arbitrary real Hilbert spaces `H`.
  - `adagrad_coord_regret_le`: coordinate-wise diagonal AdaGrad regret on `Fin d → ℝ`.
  - `dynamic_regret_proximal_ftrl_le` and `dynamic_regret_tuned_sqrt_le`: dynamic regret
    `O((D² + D P_T)/η + η ∑ ‖g_t‖²)` and tuned `O(√(T (1 + P_T)))` against arbitrary comparator
    trajectories `u : ℕ → H` with path length `P_T = ∑_{t < T} ‖u (t + 1) - u t‖`.

- **Section `11.11` — Multiplayer optimistic FTRL in smooth games**
  ([`SmoothGameRVU.lean`](../../OptimizationDynamics/Convergence/Game/SmoothGameRVU.lean),
  `[syrgkanis2015]`):
  - `IsLambdaMuSmoothGame`: `(λ, μ)`-smoothness for multiplayer cost games on arbitrary product
    real normed spaces `∀ i : ι, E i`.
  - `optimisticFTRL_multiplayer_rvu_welfare_le`: constant `O(1)` sum-of-regrets bound when every
    player runs `optimisticFTRL` with previous-gradient optimism and `η ≤ c / (L √(2 |ι|))`.
  - `optimisticFTRL_smooth_game_welfare_rate`: `O(1/T)` average social-cost convergence to the
    `(λ / (1 - μ))` price-of-anarchy bound.
  - `optimisticFTRL_multiplayer_individual_regret_fourth_root`: `O(T^{1/4})` individual regret for
    every player simultaneously under step size `η = T^{-1/4}`.

- **Section `11.12` — Stochastic, composite, and distributed network dual averaging**
  ([`StochasticDistributedDA.lean`](../../OptimizationDynamics/Convergence/Game/StochasticDistributedDA.lean),
  `[xiao2010]`, `[duchi2012]`):
  - `stochasticDualAveraging_expected_regret_le` and
    `stochasticDualAveraging_anytime_sqrt_regret_le`: Bochner-integral expected regret bounds for
    the actual `anytimeDualAveraging` iterates on arbitrary real normed and probability spaces.
  - `compositeRDA_regret_le`: composite Regularized Dual Averaging (RDA) regret bound with convex
    penalty `Ψ : H → ℝ` derived from the strong-convexity optimality condition on arbitrary real
    Hilbert spaces `H`.
  - `distributedDualAveragingZ` / `distributedDualAveragingX`,
    `distributedDualAveraging_regret_le`, and `distributedDualAveraging_sqrt_regret_le`:
    distributed network dual averaging over column-stochastic matrices `W` with spectral gap
    `ρ ∈ [0, 1)` on arbitrary real Hilbert spaces `H`, proving uniform-in-time consensus error
    `O(√|V| L / (1 - ρ))` and node-averaged `O(√T)` regret with exact `(1 - ρ)⁻¹` scaling.

## Verification

- Concrete instantiations and `#print axioms` checks for all 13 `@[main_result]` theorems are in
  [`FTRLDualAvgChecked.lean`](../../OptimizationDynamicsTest/OnlineLearning/FTRLDualAvgChecked.lean).
- New bibliography entries added to `docs/references.bib`: `duchi2012`, `syrgkanis2015`,
  `zinkevich2003` (reusing existing `duchi2011`, `mcmahan2017`, `xiao2010`).
