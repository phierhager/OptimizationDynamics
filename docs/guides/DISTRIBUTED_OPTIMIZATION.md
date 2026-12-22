# Distributed and Decentralized Optimization (`21.01`–`21.11`)

This guide documents Batch 1 of Section 21 of `docs/RESEARCH_PROGRAM.md`: graph-based
communication models, Laplacian spectral theory, time-varying and asynchronous consensus protocols,
and distributed first-order optimization algorithms over real Hilbert spaces and finite networks.

## Module Architecture

| Roadmap IDs | Module | Summary |
|---|---|---|
| `21.01`, `21.02` | `OptimizationDynamics/Distributed/CommunicationGraph.lean` | Metropolis–Hastings weights, symmetric Laplacian mixing `I - α L`, Hilbert-space `mixVec` contraction, Fiedler algebraic connectivity `λ₂(G)`, Rayleigh quotient bound, and explicit spectral mixing gap `ρ`. |
| `21.03`, `21.04` | `OptimizationDynamics/Distributed/TimeVaryingGraph.lean` | Column-stochastic matrices, transition products `Φ(s, n) = W_{s+n-1} ⋯ W_s`, uniform `B`-joint strong connectivity (`IsJointlyStronglyConnected`), and uniform entrywise positivity of `(|V| - 1) B`-step products. |
| `21.03`, `21.04` | `OptimizationDynamics/Convergence/Distributed/TimeVaryingConsensus.lean` | Geometric oscillation contraction and convergence to the initial arithmetic average under `B`-joint strong connectivity and uniform positive edge weights. |
| `21.05` | `OptimizationDynamics/Convergence/Distributed/PushSum.lean` | Time-varying column-stochastic Push-Sum consensus (`pushSumX`, `pushSumY`, `pushSumRatio`) and geometric ratio convergence over `B`-jointly strongly connected directed graphs. |
| `21.06` | `OptimizationDynamics/Convergence/Distributed/Gossip.lean` | Randomized pairwise gossip (`gossipMatrix`, `expectedGossipMatrix`, `gossipTrajectory` on `Measure.infinitePi`), expected consensus energy contraction, and uniform graph gossip rate `(1 - λ₂(G) / |E_ord|)ⁿ`. |
| `21.07` | `OptimizationDynamics/Convergence/Distributed/AsyncConsensus.lean` | Asynchronous consensus with bounded communication delays `τ t i j ≤ D` (`IsAsyncConsensusTrajectory`) and geometric decay of the delayed oscillation range over blocks of length `(|V| - 1)(B + D) + D`. |
| Shared (`21.08`–`21.11`) | `OptimizationDynamics/Distributed/GradientHelpers.lean` | Average objective `fAvg` / `FAvg`, strong-convexity + `L`-smoothness sector bound, diminishing-step recurrence, spectral functional calculus `spectralMatrix`, and unified primal-dual linear convergence (`primalDual_network_contraction`). |
| `21.08` | `OptimizationDynamics/Convergence/Distributed/GradientDescent.lean` | Distributed Gradient Descent (`dgdStep`, `dgdTrajectory`): constant-stepsize linear convergence to an `O(α² σ_*² / (μ²(1 - ρ²)²))` neighborhood and diminishing non-summable exact convergence. |
| `21.09` | `OptimizationDynamics/Convergence/Distributed/GradientTracking.lean` | Gradient Tracking / DIGing (`gradientTrackingStep`, `gradientTrackingTrajectory`) with exact linear rate `(1 - α μ / 4)ⁿ` under constant stepsize `α ≤ μ(1 - ρ²)² / (64 L²)`. |
| `21.10` | `OptimizationDynamics/Convergence/Distributed/Extra.lean` | EXTRA (`wTilde`, `extraTrajectory`) exact linear convergence to the global optimum with constant stepsize `α ≤ (1 - ρ) / (4(L + μ))`. |
| `21.11` | `OptimizationDynamics/Convergence/Distributed/ExactDiffusion.lean` | Exact Diffusion (`exactDiffusionTrajectory`) exact linear convergence to the global optimum with constant stepsize `α ≤ 1 / (2(L + μ))`. |

## Main Theorems

### Communication Graphs & Spectral Theory (`21.01`, `21.02`)

- `OptimizationDynamics.Distributed.metropolisWeights_isDoublyStochastic` (`[xiao2004]`):
  Metropolis–Hastings edge weights form a symmetric doubly stochastic matrix on any finite simple graph.
- `OptimizationDynamics.Distributed.laplacian_eigenvalues_nonneg` (`[fiedler1973]`):
  All Laplacian eigenvalues are nonnegative, and the multiplicity of `0` equals the number of connected components.
- `OptimizationDynamics.Distributed.algebraic_connectivity_pos_iff_connected` (`[fiedler1973]`):
  For `|V| ≥ 2`, `0 < algebraicConnectivity G ↔ G.Connected`.
- `OptimizationDynamics.Distributed.laplacian_rayleigh_quotient_lower_bound` (`[fiedler1973]`):
  For any zero-sum vector `x`, `λ₂(G) ∑ i, x i ^ 2 ≤ x ⬝ᵥ (L *ᵥ x)`.
- `OptimizationDynamics.Distributed.laplacian_mixing_spectral_gap` (`[xiao2004]`):
  For `G.Connected`, `0 < α`, and `α λ_max(G) < 2`, `I - α L` satisfies `HasSpectralMixingGap` with `ρ = max (1 - α λ₂) (α λ_max - 1) < 1`.

### Time-Varying, Push-Sum, Gossip, and Asynchronous Consensus (`21.03`–`21.07`)

- `OptimizationDynamics.Distributed.transitionMatrix_pos_of_joint_connectivity` (`[nedic2015]`):
  Under `IsJointlyStronglyConnected B Adj` and uniform positive self-loops and active edge weights `η > 0`, every entry of `transitionMatrix W s ((|V| - 1) * B)` is at least `η ^ ((|V| - 1) * B)`.
- `OptimizationDynamics.time_varying_consensus_range_geometric_decay` (`[nedic2009]`):
  `coordinateRange` contracts by `(1 - |V| η ^ ((|V| - 1) B)) ^ ⌊t / M⌋`.
- `OptimizationDynamics.time_varying_consensus_distance_to_average_geometric` (`[nedic2009]`):
  Under time-varying doubly stochastic matrices, iterates converge geometrically in `‖·‖_∞` to the initial arithmetic average.
- `OptimizationDynamics.push_sum_ratio_geometric_convergence` (`[nedic2015]`):
  Over time-varying column-stochastic matrices with `B`-joint strong connectivity, `pushSumRatio A x₀ t` converges geometrically to `(∑ i, x₀ i) / |V|` with factor `(1 - η ^ (2(|V| - 1)B)) ^ ⌊t / M⌋`.
- `OptimizationDynamics.randomized_gossip_expected_contraction` (`[boyd2006]`):
  On `Measure.infinitePi`, if `expectedGossipMatrix p e` satisfies `HasSpectralMixingGap · ρ`, then `E[consensusEnergy (gossipTrajectory e x₀ ω n)] ≤ ρ ^ n * consensusEnergy x₀`.
- `OptimizationDynamics.randomized_gossip_graph_rate` (`[boyd2006]`):
  Uniform randomized gossip over ordered edges of a connected graph yields `ρ = 1 - λ₂(G) / |E_ord|`.
- `OptimizationDynamics.async_bounded_delay_consensus_contraction` (`[tsitsiklis1986]`):
  Under delays `τ t i j ≤ D` with `τ t i i = 0`, `delayRange D x t` contracts geometrically at rate `(1 - η ^ H / 2) ^ ⌊t / H⌋` with `H = (|V| - 1)(B + D) + D`.

### Distributed First-Order Optimization (`21.08`–`21.11`)

All optimization theorems assume a connected undirected network mixing matrix `W` with `HasSpectralMixingGap W ρ` (`ρ ∈ [0, 1)`), `μ`-strongly convex and `L`-smooth local functions `f i : H → ℝ` on a real Hilbert space `H` with Fréchet gradients `F i`, and a global minimizer `xStar` satisfying `FAvg F xStar = 0`.

- `OptimizationDynamics.Convergence.Distributed.dgd_constant_step_neighborhood_rate` (`[yuan2016]`):
  For `0 < α ≤ μ (1 - ρ²) / (16 L²)`, the consensus-optimality Lyapunov potential contracts linearly at rate `(1 - α μ / 4)^k` to an explicit `O(α² σ_*² / (μ²(1 - ρ²)²))` neighborhood proportional to gradient heterogeneity `σ_*² = |V|⁻¹ ∑ i, ‖F i xStar‖²`.
- `OptimizationDynamics.Convergence.Distributed.dgd_diminishing_step_convergence` (`[nedic2009]`):
  For `α_k > 0`, `α_k ≤ μ (1 - ρ²) / (16 L²)`, `α_k → 0`, and `∑ α_k = ∞`, `∑ i, ‖x_k i - xStar‖² → 0`.
- `OptimizationDynamics.Convergence.Distributed.gradient_tracking_linear_convergence` (`[qu2018]`):
  With `y_0 i = F i (x₀ i)` and `0 < α ≤ μ (1 - ρ²)² / (64 L²)`, both the three-term Lyapunov potential and `∑ i, ‖x_k i - xStar‖²` converge linearly at exact rate `(1 - α μ / 4)^k`.
- `OptimizationDynamics.Convergence.Distributed.extra_linear_convergence` (`[shi2015]`):
  With `wTilde W = (I + W) / 2` and `0 < α ≤ (1 - ρ) / (4(L + μ))`, EXTRA converges linearly at exact rate `(1 - r)^k` where `r = min (2 α μ L / (L + μ)) (cQ / (1 + cQ))` and `cQ = (1 - ρ)² / 16`.
- `OptimizationDynamics.Convergence.Distributed.exact_diffusion_linear_convergence` (`[yuan2019]`):
  With `0 < α ≤ 1 / (2(L + μ))`, Exact Diffusion converges linearly at exact rate `(1 - r)^k` where `cQ = (1 - ρ) / (4(1 + ρ))` (independent of `(1 - ρ)²` in the primal stepsize bound).

### Distributed Splitting, Stochastic, Federated, Compressed, Robust, Game & Control Dynamics (`21.12`–`21.22`)

All Batch 2 theorems hold over an arbitrary real Hilbert space `H` (without `FiniteDimensional ℝ H` or coordinate basis assumptions), except for the two inherently coordinate-wise algorithms (`trimmedMean` and `stochasticQuantize`), which explicitly live on `EuclideanSpace ℝ (Fin d)` while their general convergence/aggregator frameworks (`byzantine_robust_aggregator_gd_convergence`, `qsgd_quantized_convergence`) remain Hilbert-space general.

- **Distributed ADMM (`21.12`, `OptimizationDynamics/Convergence/Distributed/ADMM.lean`)**:
  - `OptimizationDynamics.Convergence.Distributed.admm_ergodic_convergence` (`[he2012]`): `O(1/K²)` consensus energy decay and `O(1/K)` ergodic suboptimality gap for general convex local objectives.
  - `OptimizationDynamics.Convergence.Distributed.admm_linear_convergence` (`[shi2014]`): global linear convergence `(1 - r)^k` under `μ`-strong convexity and `L`-smoothness.
- **Decentralized Proximal Methods (`21.13`, `OptimizationDynamics/Convergence/Distributed/DecentralizedProximal.lean`)**:
  - `OptimizationDynamics.Convergence.Distributed.pg_extra_ergodic_convergence` (`[shi2015b]`): `PG-EXTRA` achieves `O(1/K²)` consensus energy decay and `O(1/K)` ergodic composite objective gap `∑_i (f_i + g_i)` for convex smooth-plus-nonsmooth objectives.
- **Decentralized Stochastic GD (`21.14`, `OptimizationDynamics/Convergence/Distributed/StochasticGD.lean`)**:
  - `OptimizationDynamics.Convergence.Distributed.dsgd_expected_convergence` (`[lian2017]`): under conditional centering, per-worker variance `σ²`, and pairwise inter-agent uncorrelated noise, `D-PSGD` contracts at `(1 - α μ / 4)^k` to a neighborhood with `O(α σ² / (μ |V|))` linear worker speedup.
- **Federated Learning & Heterogeneity Correction (`21.15`–`21.16`, `OptimizationDynamics/Convergence/Distributed/Federated.lean`)**:
  - `OptimizationDynamics.Convergence.Distributed.fedavg_expected_convergence` (`[stich2019]`, `[mcmahan2017]`): `FedAvg` / Local SGD with `E` local steps contracts at `(1 - η E μ / 8)^R` with linear speedup `O(η σ² / (μ |V|))` and explicit heterogeneity penalty `O(η² E² L² ζ_*² / μ²)`.
  - `OptimizationDynamics.Convergence.Distributed.scaffold_expected_convergence` (`[karimireddy2020]`): `SCAFFOLD` control variates completely eliminate the `ζ_*²` client-drift neighborhood penalty.
- **Communication Compression & Quantization (`21.17`–`21.18`, `OptimizationDynamics/Convergence/Distributed/Compression.lean`)**:
  - `OptimizationDynamics.Convergence.Distributed.ef21_linear_convergence` (`[richtarik2021]`): `EF21` achieves exact linear convergence `(1 - γ μ)^K` for any `δ`-contractive compressor over `H`.
  - `OptimizationDynamics.Distributed.stochasticQuantize_isUnbiasedCompressor` & `OptimizationDynamics.Convergence.Distributed.qsgd_quantized_convergence` (`[alistarh2017]`): `stochasticQuantize` on `EuclideanSpace ℝ (Fin d)` (`OptimizationDynamics/Distributed/Quantization.lean`) is an unbiased compressor with variance `ω_q = d / (4 s²)`, and `QSGD` over arbitrary `H` contracts at `(1 - η μ / 2)^K` to `O(η ω_q ζ_*² / (μ |V|))`.
- **Byzantine-Robust Optimization (`21.19`, `OptimizationDynamics/Convergence/Distributed/ByzantineRobust.lean`)**:
  - `OptimizationDynamics.Convergence.Distributed.byzantine_robust_aggregator_gd_convergence`: any `(δ, R)`-robust aggregator over arbitrary `H` with `8 δ L ≤ μ` contracts linearly at `(1 - α μ / 4)^K` to `4 δ M_H / μ`.
  - `OptimizationDynamics.Distributed.trimmedMean_byzantine_deviation_le` (`OptimizationDynamics/Distributed/ByzantineAggregators.lean`) & `OptimizationDynamics.Convergence.Distributed.byzantine_robust_gd_convergence` (`[yin2018]`): coordinate-wise `trimmedMean` on `EuclideanSpace ℝ (Fin d)` achieves `δ = √d (3 f / (|V| - 2 f))`.
- **Network Games & Distributed Nash Seeking (`21.20`–`21.21`, `OptimizationDynamics/Distributed/NetworkGameFoundations.lean`, `OptimizationDynamics/Convergence/Distributed/NetworkGames.lean`)**:
  - `OptimizationDynamics.Distributed.networkGame_nash_unique` (`[pavel2020]`): uniqueness of Nash equilibria for `μ`-strongly monotone network games over general convex strategy sets in `H`.
  - `OptimizationDynamics.Convergence.Distributed.distributed_nash_seeking_linear_convergence` (`[tatarenko2021]`): linear convergence `(1 - α μ / (2 |V|))^K` under partial-decision information over `H`.
- **Multi-Agent Consensus Control (`21.22`, `OptimizationDynamics/Convergence/Distributed/ConsensusControl.lean`)**:
  - `OptimizationDynamics.Convergence.Distributed.continuous_consensus_exponential_convergence` (`[olfatisaber2004]`): continuous-time consensus conserves `avgVec` and decays at exponential rate `2 λ₂(G)` over arbitrary `H`.
  - `OptimizationDynamics.Convergence.Distributed.leader_follower_pinning_exponential_convergence` (`[olfatisaber2004]`): leader-follower pinning consensus tracks `x_ref : H` exponentially at closed-form spectral rate `λ_pin = c_{i₀} λ₂(G) / (|V| (2 c_{i₀} + λ₂(G)))`.

## Verification and Tests

Concrete instantiations of all spectral, consensus, and optimization theorems are tested in:
- `OptimizationDynamicsTest/Distributed/DistributedGraphSpectral.lean`
- `OptimizationDynamicsTest/Distributed/DistributedConsensus.lean`
- `OptimizationDynamicsTest/Distributed/DistributedOptimization.lean`
- `OptimizationDynamicsTest/Distributed/DistributedProximalADMM.lean`
- `OptimizationDynamicsTest/Distributed/DistributedStochasticFederated.lean`
- `OptimizationDynamicsTest/Game/DistributedCompressedRobustGames.lean`

Each optimization algorithm is instantiated on a concrete heterogeneous 2-agent `K_2` quadratic
problem (`f_0(x) = (x - 1)² / 2`, `f_1(x) = (x + 1)² / 2`, `xStar = 0`, `F 0 0 = -1 ≠ 0`),
demonstrating constant-stepsize steady-state bias for DGD versus exact zero-bias linear convergence
for Gradient Tracking, EXTRA, and Exact Diffusion.
