# Constructed anchored Wasserstein geometry and discrete JKO inequalities

[The geometry module](../../OptimizationDynamics/Geometry/Geodesic/Wasserstein.lean)
constructs the anchored structure on the actual finite-second-moment W2 metric
over a complete second-countable real inner product space with its Borel
measurable structure. Infinite-dimensional separable Hilbert states are included.
The constructor takes no joint law, interpolation, metric compatibility or
squared-distance witness.

## Glued original optimal plans

For an anchor `b` and endpoints `μ,ν`, the existing Polish attainment theorem
selects quadratic-optimal plans for `(μ,b)` and `(b,ν)`. The existing measure
gluing construction forms an actual probability `Γ` on triples `(x,z,y)` with
exactly those adjacent pair marginals. Its endpoint marginal couples the original
`μ,ν`. Pushing that endpoint probability through `(x,y) ↦ (1-t) • x + t • y`
gives the constructed generalized interpolation `γ_t`. The existing affine
coupling constructor derives its finite second moment. Both endpoints are proved.

The existing Hilbert anchored inequality is integrated on `Γ`. Integrability of
both original leg costs follows from actual optimality and the endpoint moments.
Those bounds also prove integrability of the endpoint cost and interpolated cost
before real subtraction or linearity is used. Mapping `(x,z,y)` to
`((1-t) • x + t • y,z)` gives an actual competitor for W2 to the anchor. The
endpoint joint cost bounds the original W2 infimum. Consequently,

`dist (γ_t) b ^ 2 ≤ (1-t) * dist μ b ^ 2 + t * dist ν b ^ 2 - t * (1-t) * dist μ ν ^ 2`.

This produces `wassersteinTwoAnchoredGeodesicSpace`, whose `dsq` is exactly the
already constructed W2 squared metric. The real parameter is projected to `[0,1]`
solely to fill the existing structure's all-real interpolation field. Its values
on the unit interval are exactly the constructed affine push-forwards, and it
also retains the final endpoint, which the abstract structure does not require.

The glued endpoint plan need not minimize transport between `μ` and `ν`.
Generalized interpolations through an anchor and the separately constructed
[constant-speed displacement geodesics](DISPLACEMENT_GEODESICS.md) are distinct
families. The anchored theorem proves the inequality needed by minimizing
movements without identifying these families.

## Original potential integrals and the JKO bridge

For a nonnegative measurable convex original real potential `V`, the earlier
extended integral bound is strengthened: finite endpoint integrals imply actual
integrability along any affine coupling curve and the real integral inequality.
No measure normalization is required by that reusable coupling theorem.

The actual domain `{μ | Integrable V μ}` in W2 is therefore closed under the
constructed generalized interpolations, and `μ ↦ ∫ V dμ` is convex on that domain.
Only pointwise potential conditions are assumed. In particular, the theorem does
not treat a nonintegrable Bochner integral's default real value as a finite
potential energy or assert that all P2 probabilities integrate every convex `V`.

[The variational bridge](../../OptimizationDynamics/Dynamics/OptimalTransport/Variational.lean)
reuses the exact original JKO/metric equivalence, scales the objective by the
positive timestep, and invokes the existing generic discrete EVI on this
constructed compatible geometry. For general finite real energies, generalized
strong convexity is an explicit energy hypothesis. For the original potential
integral it is derived on the finite-integral domain. An actual original JKO
minimizer with finite potential integral satisfies, against each finite-integral
competitor `σ`,

`(dist ν σ ^ 2 - dist μ σ ^ 2) / (2*τ) + ∫ V dν ≤ ∫ V dσ - dist ν μ ^ 2 / (2*τ)`.

The original JKO predicate minimizes over the entire second-moment measure set
and still takes a real energy. The potential specialization restricts its
comparison to the actual finite-integral domain and explicitly requires the
update to belong to that domain. No generic minimizer is manufactured by this
bridge. Extended-energy proximal existence remains a separate objective.

## Independent checks and provenance

[WassersteinAnchored](../../OptimizationDynamicsTest/Transport/WassersteinAnchored.lean)
calculates an explicit optimal curve from the equal mixture of `δ₁,δ₃` to `δ₀`.
Its midpoint has independently located atoms `1/2,3/2` and both squared leg
distances are `5/4`, with squared endpoint distance `5`. The actual glued anchored
construction is then forced to pass through that same non-Dirac probability.

For `V(x)=x²`, a completed-square inequality proves that `δ₁` minimizes the actual
step from `δ₃` with `τ=1` against every original feasible second-moment measure,
including non-Dirac competitors. Only after proving that original optimality does
the test apply the derived discrete EVI against arbitrary W2 competitors. It also
checks the non-Dirac finite-integral domain. A checked failure of the underlying
anchored inequality for the native maximum norm on `ℝ × ℝ` guards the Hilbert
hypothesis; a general Banach norm does not suffice for this construction.

The three standard headlines are tagged `@[folklore]` with reviewed titles;
they and fourteen supporting contracts are pinned. The implementation reuses
native conditional-kernel gluing, the proved Polish optimal couplings, the existing
Hilbert anchored geometry, the original quadratic transport infimum, the existing
W2 metric and the generic minimizing-movement discrete EVI at the pinned dependency
revision. No P0/P1 point-space or metric-flow proof is duplicated.

## Remaining dependencies

Entries 23.08, 23.09 and 23.12–23.16 remain Partial at their stated scopes.
Compatible Hilbert W2 anchored geometry is constructed, and
[W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) is proved separately. The later
[potential JKO construction](POTENTIAL_JKO.md) supplies
actual unique minimizers for continuous nonnegative convex quadratic-growth
potentials. [Extended potential JKO](EXTENDED_JKO.md) additionally handles
arbitrary growth and infinite input energy for continuous nonnegative convex
real point potentials. More general JKO minimizer existence, entropy and interaction
energies, varying-measure objective compactness, continuum limits in W2 and
Fokker–Planck identification remain in the [P2 plan](P2_FORMALIZATION.md).
