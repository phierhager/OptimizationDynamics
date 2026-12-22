# Section 12 Formalization: Combinatorial Bandits, BCO, and Bandit Lower Bounds (`12.16–12.18`)

Covers three `Unassessed` → `Checked` entries in Section 12 of
[RESEARCH_PROGRAM.md](../RESEARCH_PROGRAM.md), using only the standard Lean axioms
`[propext, Classical.choice, Quot.sound]`:

## `12.16` — Combinatorial semi-bandits (`[kveton2015]`)

- [CombUCB1Peeling.lean](../../OptimizationDynamics/Convergence/OnlineLearning/CombUCB1Peeling.lean):
  base pull counts, empirical sums/means, confidence radius
  `c_{t, s} = √(3 log t / (2 s))`, super-arm/arm gaps, and the deterministic geometric peeling
  lemma `combUCB1_peeling_regret_le` using exact rational sequences `β_k = 3^{-k}`,
  `α_k = 25 · 4^{-k}` and discrete Abel summation with zero rounding overhead.
- [CombinatorialBandits.lean](../../OptimizationDynamics/Convergence/OnlineLearning/CombinatorialBandits.lean):
  adaptive exponential supermartingale Hoeffding concentration (`combUCB1_bad_event_prob_le`,
  failure probability `≤ 2 / t²`) on arbitrary filtered probability spaces `(Ω, mΩ, P, ℱ)`
  with conditionally unbiased `[0, 1]`-valued rewards, plus:
  - `comb_ucb1_gap_dependent_regret_le`:
    `E[R_T] ≤ 900 · (∑_{Δ_i > 0} m / Δ_i) · log T + 5 m K` for all `T : ℕ`.
  - `comb_ucb1_gap_independent_regret_le`:
    `E[R_T] ≤ 60 · √(m K T log T) + 5 m K` for all `T : ℕ`.

## `12.17` — Bandit convex optimization (`[flaxman2005]`, `[agarwal2010]`)

- [SphericalSmoothing.lean](../../OptimizationDynamics/Convergence/OnlineLearning/SphericalSmoothing.lean):
  constructs the uniform ball probability measure `unifBall d` and its radial pushforward
  `unifSphere d` on `S^{d-1}`, proves antipodal invariance and
  `two_point_mean_eq_one_point_mean`, and establishes the exact spherical smoothing subgradient
  inequality `fkm_smoothed_subgradient_le` for every continuous convex loss on `K` (no `C¹`
  assumption or extension outside `K`) via piecewise-linear radial cutoffs, Lebesgue translation
  invariance, dominated convergence, and cone-scaling annulus limits.
- [BanditConvexOpt.lean](../../OptimizationDynamics/Convergence/OnlineLearning/BanditConvexOpt.lean):
  - `flaxman_bco_one_point_general_regret_le` and `flaxman_bco_one_point_regret_le`:
    `E[R_T] ≤ 2 √(2 R C (3 L + L R / r)) · d^{1/2} · T^{3/4}` (`[flaxman2005]`).
  - `agarwal_bco_two_point_regret_le`:
    `E[R_T] ≤ 2 R d L √T + (3 L + L R / r) δ T` (`[agarwal2010]`, `O(d √T)` for `δ ≤ 1 / √T`).

## `12.18` — Bandit lower bounds (`[auer2002]`, `[lai1985]`)

- [BanditLowerBounds.lean](../../OptimizationDynamics/LowerBound/BanditLowerBounds.lean):
  binary and finite KL divergences, Pinsker's inequality (`sq_l1_le_two_mul_discreteKL`,
  `two_mul_sq_le_bernoulliKL`, and general-measure `pinsker_measure_sq_le` via
  `InformationTheory.klDiv_map_le`), Bretagnolle–Huber (`bretagnolle_huber_le`), exact Gaussian
  KL (`klDiv_gaussianReal_eq`), exact sequential divergence decomposition
  (`trajKL_eq_sum_expectedPulls_mul_kl`), and:
  - `auer_minimax_bernoulli_lower_bound`: for any `K ≥ 2`, `T ≥ K`, and adaptive policy `pol`,
    some Bernoulli instance in `[1/2, 3/4]^K` forces `E[R_T] ≥ (1 / (16 √2)) √(K T)`.
  - `lai_robbins_pull_count_lower_bound` and `lai_robbins_regret_lower_bound`:
    for every uniformly good policy `pol` and interior Bernoulli instance `ν ∈ (0, 1)^K`,
    `∑_{Δ_i > 0} Δ_i / d(ν_i, μ^*) ≤ liminf_{T → ∞} E_ν[R_T] / log T` in `EReal`.

## Tests

- [CombBCOLowerBoundChecked.lean](../../OptimizationDynamicsTest/Complexity/CombBCOLowerBoundChecked.lean):
  concrete non-vacuous witnesses and `#print axioms` checks for all 8 `@[main_result]`
  declarations.
