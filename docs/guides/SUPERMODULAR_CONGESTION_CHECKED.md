# Supermodular Games, Strategic Substitutes, and Weighted Congestion (`10.17`–`10.19`)

Formalization upgrades for roadmap entries **`10.17`**, **`10.18`**, and **`10.19`**, adding
17 `@[main_result]` theorems across three new modules under `OptimizationDynamics/Game/` without
modifying `Supermodular.lean`, `CongestionAndEfficiency.lean`, or any shared index file.

## `10.17` — Supermodular Games on Incomplete Lattices and Best-Response Dynamics

Module: [`SupermodularInfinite.lean`](../../OptimizationDynamics/Game/SupermodularInfinite.lean)
(references: `[milgrom1990]`, `[topkis1998]`).

- `br_iter_brackets_nash`: every pure Nash equilibrium is bracketed by
  `lowerBRIter G n ≤ x ≤ upperBRIter G n` for all `n : ℕ` on arbitrary complete lattices.
- `br_iter_tendsto_extremal_nash`: convergence of ascending and descending extremal best-response
  chains to least and greatest pure Nash equilibria in order-topological complete lattices with
  continuous losses.
- `supermodular_rationalizable_bracketed`: Milgrom–Roberts rationalizability bracketing by
  iterated extremal best responses.
- `exists_least_greatest_nash_order_interval`: Knaster–Tarski least and greatest pure Nash
  equilibria on nonempty closed order intervals `Icc (a i) (b i)` in arbitrary
  `ConditionallyCompleteLattice` spaces (no global `⊥`/`⊤`).
- `interval_comparative_statics_least_greatest`: monotone comparative statics for least and
  greatest pure Nash equilibria over arbitrary parameter preorders `Θ` on closed order intervals.

## `10.18` — Multi-Player Strategic Substitutes, Distributional FOSD, and Ordered Banach Games

Module:
[`StrategicSubstitutesAndStatics.lean`](../../OptimizationDynamics/Game/StrategicSubstitutesAndStatics.lean)
(references: `[topkis1998]`, `[milgrom1990]`).

- `multiplayer_aggregative_substitutes_exists_unique`: IVT existence and uniqueness of aggregate
  equilibrium `A* = ∑ i, r i A*` for arbitrary finite player sets `ι` (no two-player restriction).
- `multiplayer_aggregative_substitutes_comparative_statics`: monotone upward shift of the unique
  aggregate equilibrium under parameter shocks raising each inclusive best response.
- `increasing_differences_finset_fosd`: discrete Abel-summation preservation of increasing
  differences under first-order stochastic dominance on `Fin (n + 1)`.
- `increasing_differences_integral_fosd`: layer-cake preservation of increasing differences under
  first-order stochastic dominance for real Borel measures (`[IsFiniteMeasure μ₂]`).
- `ordered_normed_increasing_differences_of_fderiv`: Fréchet-derivative characterization of
  `HasIncreasingDifferences` on arbitrary ordered real normed spaces via the Mean Value Theorem.

## `10.19` — Weighted Atomic, Exponential, Player-Specific, and Multi-Class Congestion Games

Module: [`WeightedCongestion.lean`](../../OptimizationDynamics/Game/WeightedCongestion.lean)
(references: `[fotakis2005]`, `[milchtaich1996]`, `[beckmann1956]`).

- `WeightedCongestionGame.is_weighted_potential_affine`: exact `W.weight i`-weighted potential
  identity for finite affine weighted congestion games.
- `WeightedCongestionGame.affine_weighted_exists_pure_nash`: pure Nash equilibrium existence and
  finite improvement property for finite affine weighted congestion games.
- `WeightedCongestionGame.exp_weighted_exists_pure_nash`: exact
  `(1 - exp (-c * W.weight i))`-weighted potential, pure Nash existence, and finite improvement
  property for exponential weighted congestion games.
- `exists_weighted_congestion_no_ordinal_potential`: explicit 2-player 3-resource weighted
  congestion game with nonnegative nondecreasing latencies admitting a strict 4-step improvement
  cycle and no ordinal potential.
- `TwoResourcePlayerSpecificGame.two_resource_player_specific_fip`: Milchtaich (1996) Theorem 1,
  finite improvement property for `n`-player two-resource player-specific congestion games.
- `TwoResourcePlayerSpecificGame.two_resource_player_specific_exists_pure_nash`: pure Nash
  equilibrium existence corollary for two-resource player-specific games.
- `MultiClassWardrop.multi_class_beckmann_eq_wardrop`: minimizers of the multi-class weighted
  Beckmann potential are exact multi-class Wardrop equilibria.

## Verification

Tested in
[`SupermodularCongestionChecked.lean`](../../OptimizationDynamicsTest/Game/SupermodularCongestionChecked.lean)
with concrete instantiations and `#print axioms` checks confirming all 17 declarations depend
only on standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
