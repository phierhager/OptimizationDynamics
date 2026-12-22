# General Extensive-Form Games and Aumann–Kuhn Equivalence (`10.11`, `10.12`, `10.13`)

This document summarizes the `Checked` upgrades for roadmap entries `10.11`, `10.12`, and `10.13`.

## Module: `OptimizationDynamics/Game/ExtensiveFormGeneral.lean`

Extends `OptimizationDynamics.Game.ExtensiveForm` without duplicating existing definitions:

1. **Exact leaf-distribution realization equivalence on `GameTree` (`10.12`, `10.13`, `[kuhn1953]`):**
   - `GameTree.leafProbBehavioral`, `GameTree.leafProbMixed`: exact probability assigned to each
     terminal leaf `ℓ : Leaf ι I A`.
   - `GameTree.behavioral_leaf_realization_equivalence`: under absentmindedness-freedom (`no_repeat`),
     `behavioralToMixed b` assigns the exact same probability to every leaf `ℓ ∈ leaves t` as `b`.
   - `GameTree.kuhn_leaf_realization_equivalence`: under `IsPerfectRecall`, `kuhnBehavioral prior μ`
     assigns the exact same probability to every leaf `ℓ ∈ leaves t` as `μ`.
   - `GameTree.kuhn_arbitrary_leaf_payoff_equivalence`: matches the expected value of every leaf
     payoff function `f : Leaf ι I A → ℝ`.

2. **Imperfect-recall necessity (`10.13`, `[kuhn1953]`):**
   - `forgetfulGame`: minimal 1-player, 4-leaf game tree satisfying `no_repeat` while failing
     `IsPerfectRecall`.
   - `imperfect_recall_no_equivalent_behavioral`: explicit mixed strategy `(1/2) δ_{ff} + (1/2) δ_{tt}`
     with no realization-equivalent behavioral strategy.

3. **Countable-horizon continuous-action extensive-form games and Aumann–Kuhn (`10.11`–`10.13`,
   `[aumann1964]`):**
   - `piMarkovKernel`: finite product of Markov kernels sharing a common source space.
   - `aumannBehavioralKernel`: regular conditional distribution kernels
     `condDistrib (fun x ↦ x (n + 1)) (frestrictLe n) μ.toMeasure` on arbitrary nonempty standard
     Borel spaces `X : ℕ → Type*` (supporting continuous and uncountable actions).
   - `aumann_kuhn_countable_realization_equivalence`: the Ionescu–Tulcea trajectory measure
     `Kernel.trajMeasure μ₀ (aumannBehavioralKernel μ)` equals `μ` on the entire infinite-horizon
     product σ-algebra `∀ n : ℕ, X n`.
   - `behavioral_to_mixed_countable_realization`: conversely, every Markov-kernel behavioral
     strategy `(μ₀, β)` induces a mixed strategy whose Aumann–Kuhn conditional kernel recovers
     `β n` almost everywhere.
   - `CountableExtensiveGame` and `countable_extensive_kuhn_realization`: multi-player
     countable-horizon games with arbitrary standard Borel chance spaces `C n`, action spaces
     `A i n`, and history-dependent chance Markov kernels `chanceKernel n`. Every independent
     profile of player mixed strategies `μ i` has perfect-recall behavioral kernels `β i` whose
     coupled trajectory measure reproduces every player's marginal law, the joint player product law,
     and Nature's conditional transition kernel almost everywhere.

## Tests

- `OptimizationDynamicsTest/Game/ExtensiveKuhnChecked.lean` verifies a perfect-recall matching game,
  the `forgetfulGame` imperfect-recall counterexample, and continuous-action (`ℝ`)
  countable-horizon single-player and multi-player Aumann–Kuhn realization.

## References

- `[aumann1964]` R. J. Aumann, *Mixed and Behavior Strategies in Infinite Extensive Games*,
  Advances in Game Theory, Annals of Mathematics Studies 52, pp. 627–650, Princeton University
  Press, 1964.
- `[kuhn1953]` H. W. Kuhn, *Extensive Games and the Problem of Information*, Contributions to the
  Theory of Games II, Annals of Mathematics Studies 28, pp. 193–216, Princeton University Press,
  1953.
