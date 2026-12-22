# Actual countable gluing of adjacent probability couplings

[The countable gluing module](../../OptimizationDynamics/Foundations/Probability/Wasserstein/CountableGluing.lean)
constructs one probability law on `ℕ → X` from original time-dependent laws
`μ n` and adjacent couplings `π n` on a fixed standard Borel state space `X`.
Each `π n` couples the prescribed `μ n` and `μ (n+1)`.

`exists_measure_chain_coupling` retains the original unbundled measure API.
Its inputs are the original marginal measures, their probability instances,
the original pair measures, and their `IsCoupling` proofs. It constructs `Γ`
and proves all of the following simultaneously:

- `Γ` is a probability on the full native countable product measurable space.
- For every `n`, its time-`n` pushforward is exactly `μ n`.
- For every `n`, its adjacent-pair pushforward is exactly `π n`.

`exists_probability_chain_coupling` gives the native `ProbabilityMeasure`
interface. Nonemptiness of `X` follows from the original probability `μ 0`;
it is not a separate public hypothesis. Neither interface takes a path law,
transition kernel, topology, moment bound, or prescribed finite-dimensional
extension family as an input.

Native disintegration supplies each original pair's conditional kernel. The
history transition evaluates that kernel at the last sampled state. The
existing native Ionescu–Tulcea construction supplies the actual countable path
probability. Its exact prefix/next-state composition identity gives each pair
law as the current marginal composed with the original conditional kernel.
Induction from the already proved time-zero marginal and the original
disintegration identities recovers every original marginal and adjacent pair.
There is no new probability-extension or conditional-distribution axiom.

[The regression](../../OptimizationDynamicsTest/Transport/CountableGluing.lean) uses real
Gaussian marginals `N(n,1)`, with unbounded support and means varying at every
time. Each original pair law pushes `N(n,1)` through `x ↦ (x,x+1)`; the native
Gaussian translation theorem verifies its exact next marginal `N(n+1,1)`.
The actual gluing theorem constructs a joint probability with every prescribed
time law. Its retained pair marginals imply, simultaneously for every `n`,
`ω(n+1) = ω(n)+1` almost surely. The path law is a conclusion of the theorem.

The original-measure existence headline is folklore, and both public contracts
are statement-pinned. The construction reuses native disintegration,
Ionescu–Tulcea trajectories, the existing initial-marginal theorem, and the
original `IsCoupling` predicate. Existing finite-mass gluing contracts remain
unchanged.

Roadmap entry 23.02 remains Checked at its recorded scope. This milestone adds
countable adjacent probability gluing on a fixed standard Borel state space.
[Constructed summable-jump limits and W1 completeness](WASSERSTEIN_ONE_COMPLETENESS.md)
and [quadratic limits and W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md)
now use these retained original pair laws. Infinite-mass extensions, countable
varying state spaces and broader limit-law estimates remain
in the [P2 plan](P2_FORMALIZATION.md).
