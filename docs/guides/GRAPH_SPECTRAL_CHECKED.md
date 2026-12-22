# Graph Models, Laplacian Spectral Theory, and Markovian Switching (`21.01`–`21.03`)

This guide documents the upgrades of roadmap entries `21.01`, `21.02`, and `21.03` from
`Partial` to `Checked`, extending `docs/guides/DISTRIBUTED_OPTIMIZATION.md` to directed weight-balanced
graphs, dynamic topology reconfiguration, Cheeger/conductance inequalities, signed and hypergraph
Laplacians, and random i.i.d. and Markovian switching communication graphs over arbitrary real
inner product spaces.

## New Modules

| Roadmap IDs | Module | Summary |
|---|---|---|
| `21.01` | `OptimizationDynamics/Distributed/DirectedWeightBalanced.lean` | Weight-balanced digraphs (`IsWeightBalanced`), directed Laplacian `L = D_out - w`, mirror quadratic form, weak↔strong connectivity equivalence, non-symmetric Hilbert-space contraction (`HasDirectedSpectralMixingGap.hilbert_contraction`), `directed_laplacian_mixing_spectral_gap`, and epoch-wise dynamic topology reconfiguration (`dynamic_reconfig_epoch_contraction`). |
| `21.02` | `OptimizationDynamics/Distributed/LaplacianCheeger.lean` | Normalized graph Laplacian `normLapMatrix`, conductance and Cheeger constant `cheegerConstant`, Rayleigh characterization of `normAlgebraicConnectivity`, upper Cheeger inequality `λ₂(L_norm) ≤ 2 h(G)` (`cheeger_upper_bound`), lower Cheeger inequality `h(G)² / 2 ≤ λ₂(L_norm)` (`cheeger_lower_bound`), and degree-bounded unnormalized consequence (`unnormalized_cheeger_lower_bound`). |
| `21.02` | `OptimizationDynamics/Distributed/SignedHypergraphLaplacian.lean` | Signed graph Laplacian `signedLapMatrix` with PSD and Harary/Altafini structural balance characterization (`signed_lap_matrix_pos_def_iff_not_balanced`), and clique-expansion hypergraph Laplacian `hypergraphLapMatrix` with Fiedler connectivity equivalence (`hypergraph_algebraic_connectivity_pos_iff_connected`). |
| `21.03` | `OptimizationDynamics/Convergence/Distributed/RandomMarkovConsensus.lean` | Genuine Ionescu–Tulcea finite-state Markov chain law (`markovChainMeasure` via `Kernel.trajMeasure`), one-step and `B`-step tower expectation identities, expected geometric contraction and almost-sure consensus convergence under one-step and block Markov spectral gaps (`markov_switching_expected_contraction`, `markov_switching_almost_sure_consensus`, `markov_switching_block_expected_contraction`), positive-probability mixing path criterion (`markov_switching_of_positive_mixing_path`), and i.i.d. almost-sure consensus on `Measure.infinitePi` (`iid_switching_almost_sure_consensus`). |

## Main Results (`@[main_result]`)

- `OptimizationDynamics.Distributed.IsWeightBalanced.directed_laplacian_quad_form` (`[olfatisaber2004]`): mirror quadratic form identity `xᵀ L x = (1 / 2) ∑_{i,j} w_{ij} (x_i - x_j)²`.
- `OptimizationDynamics.Distributed.directed_laplacian_mixing_spectral_gap` (`[olfatisaber2004]`): explicit discrete-time Hilbert-space contraction factor for `I - α L` on possibly non-symmetric weakly/strongly connected weight-balanced digraphs.
- `OptimizationDynamics.Distributed.dynamic_reconfig_epoch_contraction` (`[olfatisaber2004]`): geometric consensus energy decay `ρ^(2 ⌊t / L⌋) E(x₀)` under epoch-wise directed spectral mixing gaps across dynamic doubly stochastic reconfiguration.
- `OptimizationDynamics.Distributed.cheeger_upper_bound` (`[chung1997]`): `λ₂(L_norm) ≤ 2 h(G)` on any connected finite simple graph with `|V| ≥ 2`.
- `OptimizationDynamics.Distributed.cheeger_lower_bound` (`[chung1997]`): `h(G)² / 2 ≤ λ₂(L_norm)` via weighted-median shift, positive/negative split, sweep-cut coarea/Abel summation, and Cauchy–Schwarz.
- `OptimizationDynamics.Distributed.signed_lap_matrix_pos_def_iff_not_balanced` (`[chung1997]`): on a connected symmetric signed graph, `signedLapMatrix w` is strictly positive definite iff the signed graph is structurally unbalanced.
- `OptimizationDynamics.Distributed.hypergraph_algebraic_connectivity_pos_iff_connected` (`[chung1997]`): for a weighted hypergraph with `w e ≥ 0` and `|V| ≥ 2`, `0 < λ₂(L_H)` iff its positive-weight clique-expansion graph is connected.
- `OptimizationDynamics.Convergence.Distributed.markov_switching_expected_contraction` (`[touri2014]`): expected squared consensus energy contracts at rate `ρⁿ` on `Kernel.trajMeasure` over arbitrary real inner product spaces.
- `OptimizationDynamics.Convergence.Distributed.markov_switching_almost_sure_consensus` (`[touri2014]`): almost-sure convergence `x_n → avgVec x₀` via Markov's inequality and Borel–Cantelli.
- `OptimizationDynamics.Convergence.Distributed.markov_switching_block_expected_contraction` (`[touri2014]`): block-rate contraction `ρ^⌊n / B⌋` for ergodic Markov switching through disconnected topologies.
- `OptimizationDynamics.Convergence.Distributed.iid_switching_almost_sure_consensus` (`[boyd2006]`): expected geometric contraction and almost-sure consensus convergence on `Measure.infinitePi` over arbitrary real inner product spaces.

## Tests

`OptimizationDynamicsTest/Distributed/GraphSpectralCheckedTest.lean` instantiates the directed 3-cycle
weight-balanced graph (non-symmetric), the unbalanced negative triangle signed Laplacian, a
3-vertex connected hypergraph, `K_3` Cheeger bounds, and a 2-state Markov switching consensus
trajectory on `ℝ × ℝ`, and verifies `#print axioms` on all 11 `@[main_result]` theorems.
