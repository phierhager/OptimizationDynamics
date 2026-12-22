# Mirror method literature coverage

[`IsMintySolution`](../../OptimizationDynamics/VI/Basic.lean) uses `0 ≤ F y (y - z)` for every
feasible `y`. In game terminology this is the non-strict variational stability inequality with
losses. [`IsStrictMintySolution`](../../OptimizationDynamics/Game/VariationalStability.lean) requires
strict inequality for every other feasible point. The weak Minty condition uses the lower bound
`-(ρ / 2) * ‖F y‖²`, which reduces to the Minty inequality at `ρ = 0`.

[`mirrorProx_euclidean`](../../OptimizationDynamics/Dynamics/MirrorProx/Extragradient.lean) identifies
projected extragradient with Mirror-Prox for the quadratic regularizer. The results matrix groups
it with Mirror-Prox and labels EG+, which permits different predictor and update step sizes, on
its own result entries.

## Formalized results

| Guarantee | Lean module and source |
| --- | --- |
| Weighted regret and `O(1/√T)` best objective value for bounded subgradients | [MirrorDescent.Subgradient](../../OptimizationDynamics/Convergence/MirrorDescent/Subgradient.lean) adapts [Beck and Teboulle (2003)](https://doi.org/10.1016/S0167-6377(02)00231-6). |
| `O(1/T)` last objective value for relatively smooth minimization and a geometric rate with relative strong convexity | [MirrorDescent.RelativeSmooth](../../OptimizationDynamics/Convergence/MirrorDescent/RelativeSmooth.lean) adapts Theorem 3.1 of [Lu, Freund, and Nesterov (2018)](https://doi.org/10.1137/16M1099546). |
| Almost-sure energy and iterate convergence from a pathwise recursion | [MirrorDescent.Stochastic](../../OptimizationDynamics/Convergence/MirrorDescent/Stochastic.lean) adapts Proposition 3.4 and Theorem 4.1 of [Zhou et al. (2020)](https://arxiv.org/abs/1706.05681v2). The iterate theorem assumes a strict Minty solution on a compact set and convergence of the noise martingale. |
| Deterministic Mirror-Prox regret and `O(1/T)` ergodic Minty gap | [MirrorProx.Ergodic](../../OptimizationDynamics/Convergence/MirrorProx/Ergodic.lean) uses [Cohen, Sidford, and Tian (2021), Proposition 1](https://arxiv.org/abs/2011.06572v2) and [Juditsky, Nemirovski, and Tauvel (2011), Theorem 2](https://arxiv.org/abs/0809.0815v2). |
| Best-iterate residual and norm convergence on compact monotone problems | [MirrorProx.BestIterate](../../OptimizationDynamics/Convergence/MirrorProx/BestIterate.lean) gives best-iterate bounds. [MirrorProx.LastIterate](../../OptimizationDynamics/Convergence/MirrorProx/LastIterate.lean) adapts Theorem 4.1 of [Mertikopoulos et al. (2019)](https://arxiv.org/abs/1807.02629). |
| Geometric Bregman bound under a strong Minty inequality and predictor stability | [MirrorProx.Linear](../../OptimizationDynamics/Convergence/MirrorProx/Linear.lean) adapts Proposition 3 of [Cohen, Sidford, and Tian (2021)](https://arxiv.org/abs/2011.06572v2). |
| Expected ergodic Minty gap with two stochastic oracle calls | [MirrorProx.Stochastic.Ergodic](../../OptimizationDynamics/Convergence/MirrorProx/Stochastic/Ergodic.lean) adapts Theorem 1(i) of [Juditsky, Nemirovski, and Tauvel (2011)](https://arxiv.org/abs/0809.0815v2), including the constant-step second-moment bound. |
| Best squared residual and vanishing last residual under weak Minty | [ExtragradientPlus.Lipschitz](../../OptimizationDynamics/Convergence/ExtragradientPlus/Lipschitz.lean) adapts Theorem 4.2 of [Gorbunov et al. (2023)](https://arxiv.org/abs/2210.13831v3). |

## Remaining literature coverage

- Stochastic mirror descent expected and high-probability objective bounds with an unbiased
  subgradient oracle. [Nemirovski, Juditsky, Lan, and Shapiro (2009)](https://doi.org/10.1137/070704277)
- Derive the almost-sure mirror descent noise and Lyapunov hypotheses directly from the oracle
  and step assumptions, and cover the general solution-set convergence statements.
  [Zhou et al. (2020)](https://arxiv.org/abs/1706.05681v2)
- High-probability stochastic Mirror-Prox ergodic gap. [Juditsky, Nemirovski, and Tauvel (2011), Theorem 1(ii)](https://arxiv.org/abs/0809.0815v2)
- Quantitative last-iterate residual rates for the Euclidean extragradient specialization.
  [Gorbunov, Loizou, and Gidel (2022)](https://arxiv.org/abs/2110.04261)
