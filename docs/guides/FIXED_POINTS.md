# Fixed-point and equilibrium-existence interfaces

The fixed-point foundation is available through targeted imports; it does not enlarge the
default import. All domains must be nonempty. Every existence result constructs a witness
from the stated topological assumptions, without assuming its conclusion.

| Result | Targeted module under `OptimizationDynamics` | Scope |
| --- | --- | --- |
| `brouwer_fixedPoint` | `ForMathlib.Topology.FixedPoint.FiniteDimensional` | Real finite-dimensional normed space; compact convex domain; ambient map continuous on the domain and preserving it. |
| `kakutani_fixedPoint` | `ForMathlib.Topology.FixedPoint.FiniteDimensional` | Same domain; nonempty convex values contained in it; closed graph over the domain. Compact values follow from these assumptions. |
| `brouwer_fixedPoint_convexHull` | `ForMathlib.Topology.FixedPoint.FiniteHull` | Finite nonempty convex hull in an arbitrary real normed space, by restriction to its finite-dimensional span. |
| `schauder_fixedPoint` | `ForMathlib.Topology.FixedPoint.Schauder` | Compact convex domain in an arbitrary real normed space; no completeness or finite-dimensionality assumption. |
| `schauder_fixedPoint_of_isCompact_closure_image` | `ForMathlib.Topology.FixedPoint.CompactImage` | Nonempty closed convex domain in a real Banach space; continuous self-map with relatively compact image. |
| `VI.exists_isVISolution_of_continuousOn` | `VI.Existence` | Continuous dual-valued field on a compact convex domain in any real normed space. Monotonicity is not required. |
| `VI.exists_linearPairing_vi` | `VI.TopologicalExistence` | Arbitrary real topological vector space; compact convex domain; lower-semicontinuous linear displacement pairings. |
| `Game.exists_isNashEquilibrium_mixedExtension` | `Game.NashExistence` | Arbitrary finite normal-form game with a nonempty action set for each player. Losses need not satisfy any monotonicity or potential condition. |

The finite-game `Game.EquilibriumExistence` module also constructs correlated and coarse
correlated laws, and logit quantal-response equilibria at every positive temperature.
`Game.Stochastic.StateDependentExistence` proves Fink's stationary equilibrium theorem with
state-dependent finite actions and player-specific discounts. Its correspondence consists of
actual one-step action-value minimizers; continuity follows from the constructed Bellman
resolvent. [The decision-process guide](DECISION_PROCESSES.md) gives the exact policy scope.

Brouwer and Kakutani use a pinned MIT-licensed dependency. Schauder's finite-net projection,
finite-span reduction, compactness limit, and relatively compact image reduction are adapted
from Apache-2.0 sources. Exact revisions, licenses, and the distinction between ported modules
and whole-project compatibility are recorded in [the upstream audit](../UPSTREAM_COMPATIBILITY.md).
The axiom gate checks every imported declaration of the fixed-point dependency and every
ported declaration, including auxiliary results.

The variational-inequality proof applies [Ky Fan's inequality](MINIMAX.md) to linear displacement
pairings, removing the earlier finite-dimensionality assumption. The finite Nash proof uses continuity of
expected-loss vectors and the existing Nash–VI equivalence on the product of simplices.
