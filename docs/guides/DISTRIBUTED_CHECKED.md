# Section 21 Checked Formalizations: DGD, Gradient Tracking, and EXTRA (`21.08`–`21.10`)

This guide summarizes the new modules upgrading Section 21 roadmap entries **`21.08`**,
**`21.09`**, and **`21.10`** from `Partial` to `Checked` on branch
`work/p0-sec21-dgd-gt-extra-checked` over arbitrary real Hilbert spaces `H`.

## New Modules

1. **`OptimizationDynamics/Convergence/Distributed/DGDExtensions.lean`** (`21.08`,
   5 `@[main_result]` theorems)
   - `dgd_nonconvex_smooth_rate` (`[lian2017]`, Theorem 1): `O(1/(α T) + α² L² σ_b² / (1 - ρ²)²)`
     average squared global gradient norm rate for `L`-smooth nonconvex objectives.
   - `dgd_nonconvex_sqrt_rate` (`[lian2017]`, Corollary 1): `O(1 / √T)` nonconvex smooth DGD rate
     with `α = (1 - ρ²) / (8 L √T)`.
   - `dgd_pl_linear_neighborhood_rate` (`[yuan2016]`, Theorem 3): linear contraction
     `(1 - α μ / 2)^k` to an explicit `O(α² L² σ_b² / (μ (1 - ρ²)²))` neighborhood under the
     global Polyak–Łojasiewicz condition without convexity.
   - `dgd_time_varying_strongly_convex_rate` (`[nedic2009]`, Proposition 1): time-varying doubly
     stochastic mixing with uniform spectral gap `ρ < 1`.
   - `subgradientPush_consensus_bound` (`[nedic2015]`, Lemma 1): directed time-varying
     column-stochastic push-sum weight lower bound `y_t i ≥ η ^ M`, geometric + stepsize-weighted
     pairwise consensus contraction `‖z_t i - z_t j‖ ≤ q^(t/M) D₀ + (2|V|G/η^M)(∑ q^(t/M-1-r) S_r + R_t)`,
     and network-average deviation bound over `B`-jointly strongly connected graphs.

2. **`OptimizationDynamics/Convergence/Distributed/GradientTrackingExtensions.lean`** (`21.09`,
   2 `@[main_result]` theorems)
   - `diging_time_varying_linear_convergence` (`[nedic2017]`, Theorem 3.2): exact zero-bias linear
     convergence `(1 - α μ / 4)^k` for time-varying doubly stochastic DIGing.
   - `push_diging_small_gain_linear_convergence` (`[nedic2017]`, Theorem 4.1): exact zero-bias
     linear convergence `(1 - α μ / 4)^k` of an actual Push-DIGing trajectory (`IsPushDIGing`) over
     non-symmetric column-stochastic directed matrices `A : ℕ → Matrix V V ℝ` with zero-sum
     contraction `ρ ∈ [0, 1)` and push-sum weight floor `w_min ≤ w k i`.

3. **`OptimizationDynamics/Convergence/Distributed/StochasticGradientTracking.lean`** (`21.09`,
   1 `@[main_result]` theorem)
   - `stochastic_gradient_tracking_expected_convergence` (`[pu2021]`, Theorem 1): Bochner-integral
     expected linear-to-neighborhood convergence of an actual `DSGT` trajectory (`IsDSGT`) on a
     filtered probability space `(Ω, ℙ, ℱ)` with conditionally unbiased (`IsCenteredOracleNoise`)
     and pairwise uncorrelated oracle noise, yielding exact zero heterogeneity bias and neighborhood
     `4 α σ² / (μ |V|) + 128 γ σ² / (α μ δ)` with `|V|` linear worker speedup.

4. **`OptimizationDynamics/Convergence/Distributed/ExtraExtensions.lean`** (`21.10`,
   2 `@[main_result]` theorems)
   - `extra_ergodic_convex_convergence` (`[shi2015]`, Theorem 3.1): non-strongly-convex smooth
     convex EXTRA `O(1 / K²)` consensus energy decay and `O(1 / K)` ergodic objective error (via
     reduction to `IsPGExtra` with `g = 0`).
   - `extra_avg_objective_gap_rate` (`[shi2015]`, Corollary 3.2): one-sided `O(1 / K)` global
     average objective suboptimality `fAvg f (avgVec x̄_K) - fAvg f xStar`.

5. **`OptimizationDynamicsTest/Distributed/DistributedChecked.lean`**
   - Concrete heterogeneous 2-agent `K_2` quadratic, non-zero-gradient subgradient-push,
     non-symmetric column-stochastic Push-DIGing (`!![3/4, 1/2; 1/4, 1/2]`), and filtered
     probability-space `IsDSGT` instantiations, plus `#print axioms` checks on all 10
     `@[main_result]` declarations.

## Citations Added to `docs/references.bib`

- `nedic2017` (`doi: 10.1137/16M1084316`)
- `pu2021` (`doi: 10.1007/s10107-020-01487-0`)

All other cited entries (`lian2017`, `nedic2009`, `nedic2015`, `qu2018`, `shi2015`, `shi2015b`,
`yuan2016`) reuse existing entries in `docs/references.bib`.

---

## Batch 2: Push-Sum, Gossip, and Exact Diffusion (`21.05`, `21.06`, `21.11`)

These modules upgrade Section 21 roadmap entries **`21.05`**, **`21.06`**, and **`21.11`** from
`Partial` to `Checked` on branch `work/p0-sec21-push-gossip-ediff-checked` (base `243e053`) over
arbitrary real Hilbert spaces `H`.

1. **`OptimizationDynamics/Convergence/Distributed/PushSumExtensions.lean`** (`21.05`,
   2 `@[main_result]` theorems; builds on `subgradientPush_consensus_bound` above, and complements
   the linear directed-graph gradient-tracking result `push_diging_small_gain_linear_convergence`)
   - `subgradientPush_ergodic_objective_bound` (`[nedic2015]`, Theorem 2): finite-horizon
     `O((1 + ∑ α_t²) / ∑ α_t)` ergodic global-average objective suboptimality bound for convex
     (possibly nonsmooth) local objectives over `B`-jointly strongly connected directed
     column-stochastic graphs.
   - `subgradientPush_diminishing_convergence` (`[nedic2015]`, Corollary 2): exact asymptotic
     convergence `fAvg f (x̄_erg T) → fAvg f xStar` under `α_t ≥ 0`, `∑ α_t = ∞`, and `∑ α_t² < ∞`.

2. **`OptimizationDynamics/Convergence/Distributed/GossipExtensions.lean`** (`21.06`,
   2 `@[main_result]` theorems)
   - `randomized_gossip_almost_sure_convergence` (`[boyd2006]`, Theorem 3): almost-sure exponential
     decay `consensusEnergy ≤ r ^ n` eventually for every `r ∈ (ρ, 1)` and almost-sure node-wise
     convergence to `avgVec x₀` on `Measure.infinitePi` via Markov + first Borel–Cantelli.
   - `async_clock_gossip_expected_contraction` (`[boyd2006]`, Sections II–III): asynchronous
     Poisson-clock pairwise gossip (`clockEdgePMF pNode hP`) with expected squared consensus
     contraction `(1 - η λ₂(G)) ^ n` when every edge satisfies `(pNode i).toReal * P i j ≥ η > 0`.

3. **`OptimizationDynamics/Convergence/Distributed/ExactDiffusionExtensions.lean`** (`21.11`,
   2 `@[main_result]` theorems)
   - `exact_diffusion_ergodic_convex_convergence` (`[yuan2019]`): non-strongly-convex smooth convex
     Exact Diffusion on actual `exactDiffusionTrajectory` achieving `O(1 / K²)` consensus energy
     decay and `O(1 / K)` global-average ergodic objective error under `0 < α ≤ 1 / L`.
   - `stochastic_exact_diffusion_expected_convergence` (`[yuan2019]`): Bochner-integral
     linear-to-neighborhood convergence of an actual `IsStochasticExactDiffusion` trajectory on a
     filtered probability space `(Ω, ℙ, ℱ)` with `IsCenteredOracleNoise`, zero heterogeneity bias,
     and neighborhood `(1 + cQ) α² |V| σ² / r`.

4. **`OptimizationDynamicsTest/Distributed/DistributedChecked2.lean`**
   - Concrete 2-agent `K_2` instantiations (nonsmooth `|x ± 1|` diminishing subgradient-push,
     asynchronous clock gossip, quadratic Exact Diffusion, and filtered probability-space
     `IsStochasticExactDiffusion`) plus `#print axioms` checks on all 6 `@[main_result]`
     declarations.

All citations for Batch 2 (`boyd2006`, `nedic2015`, `nedic2017`, `pu2021`, `shi2015`, `shi2015b`,
`yuan2019`) reuse existing entries in `docs/references.bib`.
