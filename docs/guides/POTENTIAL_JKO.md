# Constructed and unique potential-energy JKO minimizers

[Potential](../../OptimizationDynamics/Dynamics/OptimalTransport/Potential.lean)
constructs an actual unique JKO minimizer from each finite-second-moment
probability on a complete second-countable real inner product space with its
Borel measurable structure. Infinite-dimensional separable Hilbert states are
included. The original real potential `V` is continuous, nonnegative and convex,
and satisfies an original pointwise upper bound

`V x ≤ C * (1 + dist x o ^ 2)`

for some real `C` and the moment basepoint `o`. The timestep `τ` is positive.
No differentiability, input measure optimizer, selected optimality certificate,
energy convexity witness, interpolated moment or W2 completeness is assumed.

## Existing point prox and actual transport

The existing `Prox.proximalPoints_nonempty` theorem constructs the point
minimizer of `V y + dist y x ^ 2 / (2*τ)`. The new selector only chooses that
existing proved point. The existing prox/subdifferential equivalence, monotone
graph and firm resolvent nonexpansiveness prove that its map `Pτ` is 1-Lipschitz.
Continuity and Borel measurability follow. No point-space existence,
subdifferential or nonexpansiveness proof is duplicated.

The probability constructor `potentialJKOStep` is the actual native push-forward
`μ.map Pτ`. The proved Lipschitz bound and the original input moment derive its
finite second moment. A pinned equality identifies its exact underlying native
probability. The constructor itself needs no potential growth bound; the
original-energy minimization theorem adds the nonnegativity and quadratic bound.

That bound derives integrability of the actual potential at every original
feasible second-moment probability. Every actual coupling between two such
probabilities also has a derived finite quadratic integral. These proofs precede
all real integral addition, division or conversion of the original transport
infimum.

## Optimality against the entire original domain

Mapping the input by `x ↦ (Pτ x,x)` constructs an actual plan from the proposed
new probability to the original input. Its cost bounds the existing W2 infimum.
For every competitor, the proved Polish optimal-plan theorem supplies an actual
quadratic-optimal coupling with the original input. Integrating pointwise prox
minimality against that plan gives the reverse objective comparison. Marginal
integration and the exact original cost contract conclude

`IsJKOStep o τ (fun ρ ↦ ∫ V dρ) μ (potentialJKOStep … μ)`.

This is the original measure-space predicate and its entire original
second-moment feasible set. It covers non-Dirac competitors; no replacement
coupling infimum, restricted finite support or assumed measure minimizer is used.
The quadratic bound makes the real integral finite at every such competitor, so
no nonintegrable Bochner default value enters the optimization problem.

The previously constructed [anchored W2 geometry](ANCHORED_WASSERSTEIN.md) and its
original-potential discrete EVI give uniqueness: a second minimizer's objective
comparison forces zero W2 separation. The existential theorem returns the actual
push-forward as its unique witness. A further pinned theorem gives the discrete
EVI for this constructed step against every original W2 competitor, with all
integrability and convexity conditions discharged from the original potential.

## Independent nonsmooth check and provenance

[WassersteinPotential](../../OptimizationDynamicsTest/Game/WassersteinPotential.lean)
uses `V(x)=|x|` with `τ=1`. Independent completed-square comparisons identify
`Pτ(1)=0`, `Pτ(3)=2` and `Pτ(-3)=-2`. Thus the actual probability step from the
equal mixture of `δ₁,δ₃` is the equal mixture of `δ₀,δ₂`, with potential energy
one. The regression checks its original unrestricted measure-space optimality,
uniqueness and actual discrete EVI. The potential is nonsmooth and the input and
output are non-Dirac.

The two standard headlines are tagged `@[folklore]` with reviewed titles. They
and eleven supporting contracts, including the actual push-forward constructor and native point-prox origin, are
pinned. The construction reuses the repository's existing Hilbert prox existence,
monotone resolvents, original quadratic coupling cost, Polish optimal-plan
existence, W2 metric and anchored discrete EVI at the pinned dependency revision.
No new mathematical axiom or `sorry` is introduced.

## Remaining scope

Roadmap entry 23.13 remains Partial. This constructs unique minimizers for the
stated original potential class; it does not establish general entropy,
interaction, extended-energy or nonconvex JKO existence. The later [extended JKO construction](EXTENDED_JKO.md) handles arbitrary growth
of continuous nonnegative convex real potentials and infinite input energies
using the actual extended integral. The original all-real objective retains its
quadratic bound and agrees exactly with that construction under this hypothesis. [W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) is proved separately.
Wasserstein continuum limits, diffusion, entropy flow and Fokker–Planck
identification need further work.
Those dependencies remain in the [P2 plan](P2_FORMALIZATION.md).
