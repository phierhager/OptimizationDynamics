# Communication, Decentralized, and Equilibrium Complexity Lower Bounds (`9.16`–`9.18`)

This note summarizes the formalization upgrading Section 9 entries **`9.16`**, **`9.17`**, and
**`9.18`** from `Unassessed` to `Checked`:

## `9.16` — Communication complexity (`OptimizationDynamics/LowerBound/CommunicationComplexity.lean`)
- `comm_protocol_fooling_set_lower_bound` (`[tsitsiklis1986]`): monochromatic rectangle cut-and-paste
  lemma forcing `k ≤ 2 ^ b` for any `k`-element fooling set on a depth-`b` deterministic protocol.
- `comm_protocol_disjointness_lower_bound` (`[tsitsiklis1986]`): explicit `2 ^ d` fooling set for
  two-party set disjointness on `Fin d → Bool`, yielding `d ≤ b`.
- `comm_distributed_optimization_round_lower_bound` (`[tsitsiklis1986]`): `d ≤ T * b` bit/round
  lower bound for `d`-coordinate binary sign-consensus recovery within `ℓ∞` error `< 1 / 2`.
- `kl_div_bernoulli_sym_bound` (`[bubeck2012]`): exact KL identity and `≤ 16 δ²` upper bound for
  symmetric biased Bernoulli laws `Ber(1/2 ± δ)` (`|δ| ≤ 1/4`).
- `comm_mean_estimation_le_cam_lower_bound` (`[bubeck2012]`): explicit Le Cam two-point `Ω(1 / n)`
  MSE lower bound (`≥ 1 / (512 * n)`) via KL tensorization (`klDiv_prodLaw`) and Pinsker's
  inequality (`tvDist_sq_le_half_klDiv`, reusing `sq_l1_le_two_mul_klDiv`).

## `9.17` — Decentralized optimization lower bounds (`OptimizationDynamics/LowerBound/DecentralizedLowerBound.lean`)
- `decentralized_zero_chain_propagation_delay` (`[nesterov2018]`): parity-split zero-chain across
  endpoints `0` and `n - 1` of `pathGraph n` keeps every agent in `coordPrefix d (t / (n - 1) + 1)`.
- `decentralized_smooth_convex_lower_bound` (`[nesterov2018]`): rescaled Dirichlet chain
  suboptimality lower bound `L R² / (8 d (m + 1))` (with `m = T / (n - 1) + 1`, giving `Ω(L R² / m²)`
  at `d = m + 1`).
- `decentralized_strongly_convex_lower_bound` (`[nesterov2018]`): exact finite-dimensional geometric
  tail lower bound `q^(2 m) * ∑_{i < d - m} q^(2(i+1))` (`q = (√κ - 1) / (√κ + 1)`).
- `path_graph_laplacian_spectral_gap_upper_bound` (`[tsitsiklis1986]`): two-sided sandwich
  `2 / n² ≤ algebraicConnectivity (pathGraph n) ≤ 2 * (1 - cos(π / n)) ≤ π² / n²`.
- `decentralized_spectral_gap_round_lower_bound` (`[tsitsiklis1986]`): explicit Scaman-type lower
  bound `(√κ - 1) * log(1 / ε) * √2 / (4 * √γ) ≤ (T / (n - 1) + 1) * n`.

## `9.18` — Sample complexity of equilibrium computation (`OptimizationDynamics/LowerBound/EquilibriumSampleComplexity.lean`)
- `equilibrium_empirical_cce_upper_bound` (`[cesabianchi2006]`): `O(max_i log |A_i| / ε²)` empirical
  `ε`-CCE horizon from external-regret bounds.
- `equilibrium_empirical_ce_upper_bound` (`[cesabianchi2006]`): `O(max_i |A_i| log |A_i| / ε²)`
  empirical `ε`-CE horizon from swap-regret bounds.
- `equilibrium_zerosum_nash_from_cce` (`[cesabianchi2006]`): marginal product of an `ε`-CCE in a
  two-player zero-sum game is a `(2 * ε)`-Nash equilibrium.
- `equilibrium_nash_le_cam_lower_bound` (`[bubeck2012]`): Le Cam two-point `Ω(1 / ε²)` lower bound
  (`T < 1 / (512 * ε²)` forces failure probability `> 1 / 4`) for learning `ε`-Nash equilibria.
- `equilibrium_cce_le_cam_lower_bound` (`[bubeck2012]`): matching `Ω(1 / ε²)` lower bound for
  learning `ε`-CCE (and hence `ε`-CE) via row marginalization.

## Concrete tests
- `OptimizationDynamicsTest/LowerBound/CommDecentralizedEqLowerChecked.lean`
