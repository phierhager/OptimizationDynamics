# Actual compact-state JKO minimizers for general energies

[CompactJKO](../../OptimizationDynamics/Dynamics/OptimalTransport/CompactJKO.lean)
constructs actual minimizers of the original extended JKO objective on compact,
second-countable Borel metric state spaces. The energy is any nonnegative
extended functional on measures that is lower semicontinuous for the native weak
topology on probabilities. It need not be a potential integral or be convex.
The timestep is positive.

## A varying output law

The proof minimizes over native joint probabilities whose **second marginal** is
the given input law. The first marginal varies freely. Continuity of the second
push-forward makes this set closed, and native weak compactness on the compact
product state space makes it compact. The independent coupling proves it nonempty.

`jkoCouplingObjective` is the actual energy of the first marginal plus the
quadratic displacement integral multiplied by `ofReal(1/(2*τ))`. Weak lower
semicontinuity follows from continuity of the first push-forward and the existing
proved lower semicontinuity of extended cost integrals. Compact minimization
therefore supplies an actual minimizing joint law, rather than a supplied
measure optimizer or an assumption of compactness of the penalized objective.

Its first marginal is feasible: the actual point distance is bounded on compact
states, so every native probability has a finite second moment. For each original
competing measure, the existing Polish transport theorem supplies an actual
quadratic optimal plan with that first marginal and the prescribed input as its
second. Comparing these plans proves optimality over exactly the original
`secondMomentProbabilities o` set with the original `wassersteinTwoCost` penalty.
The construction uses no W2 completeness or point proximal map.

## Finite attained values

`exists_isExtendedJKOStep_of_compact` allows infinite energies and even the
identically infinite energy; in that case its minimum is correctly infinite.
`exists_finite_isExtendedJKOStep_of_compact` assumes one native probability with
finite original energy. This is a feasible competitor, not a minimizer. Compact
states derive finite transport costs, and comparison with that competitor proves
finite energy and finite objective at the actual output. The original input may
have infinite energy. The new results preserve every earlier potential JKO API.

## Independent nonconvex regression

[The unit-interval test](../../OptimizationDynamicsTest/Dynamics/CompactJKO.lean) uses the
native compact metric interval `[0,1]`, with energy zero at the two endpoint Dirac
probabilities and infinity at every other measure. Its weak lower semicontinuity
is proved from the actual finite closed sublevels. The half-endpoint mixture has
infinite energy, so this is not a finite-input-energy invocation of the theorem.

The general existence result supplies a finite minimizer on the entire original
measure domain. Separate exact quadratic transport calculations show that both
endpoint laws have cost `1/2` from the input and objective `1/4` at timestep one.
Both are proved actual minimizers, and all minimizers are classified as those two
laws. This checks hard functional constraints, nonconvexity, infinite input energy
and the failure of uniqueness without extra hypotheses.

The two standard headlines use `@[folklore]` with reviewed titles. Their exact
contracts, the actual lifted objective, its weak lower semicontinuity and the
compact-state moment bound are pinned. The proofs reuse native probability
compactness, the existing weak integral theorem, and the proved Polish optimal
plans. No new axiom or `sorry` is introduced.

## Remaining scope

Entry 23.13 stays Partial. Compact states and weak lower semicontinuity are
explicit hypotheses; lower semicontinuity of a particular entropy or interaction
functional must be proved before using this theorem. [Coercive JKO](COERCIVE_JKO.md) separately constructs minimizers on noncompact
states with weakly compact finite original energy sublevels and a finite-energy
P2 competitor. [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) is proved separately.
Signed energies, broader penalty-based coercivity, continuum limits and diffusion/PDE identification remain in the
[P2 plan](P2_FORMALIZATION.md).
