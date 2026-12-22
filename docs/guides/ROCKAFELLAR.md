# Cyclic monotonicity and convex potential construction

These modules use the existing `SetValuedOperator` and `subdifferentialOn` interfaces.
A proper extended-real function is represented by real values `f` on a nonempty effective
domain `s`, with value `+∞` elsewhere. Its closedness means that
`{(x,r) | x ∈ s ∧ f x ≤ r}` is closed in `H × ℝ`; `s` itself need not be closed.

| Targeted module under `OptimizationDynamics` | Result and scope |
| --- | --- |
| `Operator.CyclicMonotone` | Cyclic graph predicates; two-cycle monotonicity is exactly graph monotonicity; every effective-domain subdifferential is cyclically monotone. No convexity assumption is needed for this last fact. |
| `Operator.Rockafellar` | Actual normalized chain-supremum antiderivatives, proper closed convex potential construction, and the equivalence between cyclic monotonicity and containment in a constructed subdifferential. These directions require only a real inner product space. |
| `Operator.Rockafellar` | On a real Hilbert space, a graph is maximally cyclically monotone exactly when it is a proper closed convex subdifferential. The converse reuses the existing proximal attainment and maximal-monotonicity theorems. |
| `Prox.EnvelopeRecovery` | The full epigraph is the intersection of the epigraphs of all positive-parameter Moreau envelopes. This recovers membership at effective-domain boundaries as well as function values. |
| `Prox.PotentialUniqueness` | Subdifferential inclusion forces equality of effective domains and a single additive constant between the two proper closed convex functions on a real Hilbert space. |
| `Operator.Rockafellar` | Applying the explicit chain construction to a proper closed convex subdifferential recovers its effective domain and its objective normalized at the base point. |

For `u₀ ∈ A x₀`, `A.rockafellarFunction x₀ u₀ y` is the extended-real supremum over all finite
graph chains starting at `(x₀,u₀)` of

`Σᵢ ⟪xᵢ₊₁ - xᵢ, uᵢ⟫ + ⟪y - xₙ, uₙ⟫`.

The length-zero chain gives a continuous affine minorant, so the supremum is never `-∞`.
Cyclic monotonicity makes its value at `x₀` zero. Appending any graph point supplies its
subgradient inequality and shows finiteness at every point of the operator's domain.
The real epigraph is the intersection of all the affine chain epigraphs, so it is closed
and convex. The public theorem `IsCyclicallyMonotone.rockafellar_spec` states all these
properties for the actual constructed function. Empty graphs are handled separately by a
constant proper potential; no graph nonemptiness is imposed on the characterization.

For uniqueness, proximal attainment constructs a shared resolvent from subdifferential
inclusion. The Moreau envelopes then have identical gradients. Their difference is constant
in the center and is evaluated at a common graph point to obtain a constant independent of
the positive proximal parameter. Epigraph recovery converts those identities into domain
equality and objective equality up to that constant. The proof does not assume a shared
resolvent, equal effective domains, differentiability of the original objectives, or
finite-dimensionality.

Epigraph recovery uses proximal points with parameters `1/(n+1)`. A continuous affine
minorant and a uniform upper bound on the envelope values force those points to approach
the center. Their objective values stay below the same bound, and epigraph closedness
gives membership of the limiting point. This avoids assigning a real value to an infinite
extended-real objective at a boundary point.

[Checked examples](../../OptimizationDynamicsTest/Convex/Rockafellar.lean) cover an empty graph,
constructed potentials for the identity on an arbitrary real Hilbert space, and a vertical
graph whose fibers are empty away from zero. The actual chain supremum recovers `|x|`.
A quarter-turn on the complex plane is maximal monotone but violates a three-point cyclic
test. For `1/x` on the open domain `(0,∞)`, the positive-parameter envelope values at zero
have no finite upper bound.

Selected cycle, chain, and envelope-gradient arguments are adapted from
[math-convex-analysis](https://github.com/haraldschilly/math-convex-analysis/blob/2b5509fe205cf49a95efe7923a92336dd9cae091/ConvexAnalysis/CyclicMonotone.lean).
The port preserves its Apache-2.0 notices, authors, exact source revision, and modification
notes. It replaces that project's extended-real subdifferential calculus with the existing
local effective-domain API and a direct real-epigraph proof. The full newer project is not
a dependency or a claimed compatible build. Bibliographic citations identify Rockafellar's
*Convex Analysis*, Section 24, as adapted Hilbert-space statements; no numeric theorem
locator is claimed from an unverified primary transcription.
