# Constructed W2 displacement geodesics and convex potential energies

[Geodesic](../../OptimizationDynamics/Foundations/Probability/Wasserstein/Geodesic.lean)
constructs an actual curve between any two finite-second-moment probabilities on
a complete, second-countable real normed space with its Borel measurable structure.
The state space may be infinite dimensional. The moment basepoint is arbitrary.

## The actual probability curve

The existing optimal-plan theorem selects a native quadratic-optimal coupling.
At time `t` in the native unit interval, the curve is its actual push-forward by
`(x,y) ↦ (1-t) • x + t • y`. Native convexity of squared point distance proves the
finite second moment of every interpolated probability from the two input
moments. The constructor receives no path, interpolated moment or geodesic witness.

The general `couplingInterpolation` construction accepts any native probability
coupling with the two specified marginals. Its endpoint identities and precise
native push-forward contract are proved. Mapping that same coupling at two times
gives an actual competing plan between the interpolated probabilities, with
quadratic cost equal to the squared time distance times its original plan cost.

For an optimal plan, this bounds W2 by time distance times endpoint W2. The
endpoint triangle proves the reverse bound. Consequently the selected curve has
both prescribed endpoints and, for every `s,t` in `[0,1]`,

`dist (γ s) (γ t) = |s-t| * dist μ ν`.

The metric here is the already constructed W2 metric and its original quadratic
transport infimum. The curve is Lipschitz with its actual endpoint distance as
speed and is weakly continuous as native probabilities. Changing the moment
basepoint preserves the actual curve, including its underlying measures.
Coincident endpoints give a constant curve. Optimal plans and geodesics need
not be unique.

## Actual extended potential energies

For an original nonnegative Borel measurable convex potential `V : E → ℝ`,
line-map convexity and marginal integration prove

`∫⁻ ofReal (V x) d(γ_t) ≤ ofReal(1-t) * ∫⁻ ofReal (V x) dμ + ofReal(t) * ∫⁻ ofReal (V x) dν`.

These are actual energy integrals, including infinite energies. The proof first
establishes the inequality for every measure coupling, including nonnormalized
and infinite measures, and then applies it to the constructed displacement curve.
Only pointwise convexity, nonnegativity and measurability of `V` are inputs.
Displacement convexity of the integral is derived. The earlier
[weak potential-energy result](POLISH_TRANSPORT.md) supplies weak lower
semicontinuity when the original potential is lower semicontinuous.

## Independent checks and provenance

[WassersteinGeodesic](../../OptimizationDynamicsTest/Transport/WassersteinGeodesic.lean)
checks the probability with equal mass at `1` and `3` transported to `δ₀`.
Its explicit optimal-plan curve has a midpoint with mass one half at each of
`1/2` and `3/2`; its squared W2 distance to `δ₀` is `5/4`, using the separately
calculated endpoint value `5`. The actual selected curve is preserved by rebasing.

A genuine reflected self-coupling instead collapses that law to `δ₂` at the
midpoint and has positive distance from its identical endpoints. It fails the
constant-speed contract, showing why arbitrary couplings are insufficient. The
actual selected self-geodesic is proved constant. An explicit optimal Dirac curve
has speed `2`; its squared-distance potential has strictly smaller midpoint
energy. A nonnegative continuous nonconvex quartic potential instead increases
from zero endpoint energies to midpoint energy one along this actual geodesic.

The two standard headline results are tagged `@[folklore]` with reviewed titles.
They and fifteen supporting contracts are pinned. The implementation reuses
native affine line-map distances, convexity of distance and its nonnegative
square, existing optimal couplings, the existing W2 triangle and the exact
squared-metric/original-cost contract at the pinned dependency revision.

## Remaining scope

Entries 23.08 and 23.09 are Partial at the real Banach displacement-curve and
convex-potential scope. General Polish geodesic-state constructions, entropy and
interaction displacement convexity, transport differentiation and curvature
results remain. The state-space completeness used for optimal-plan existence
is distinct from the separate proved [W2 completeness theorem](WASSERSTEIN_TWO_COMPLETENESS.md).

The minimizing-movement framework uses separate anchored generalized
interpolations with a specific squared-distance defect. The later
[anchored Wasserstein construction](ANCHORED_WASSERSTEIN.md) realizes that structure
on separable real Hilbert states using glued optimal plans. Broader JKO
existence, continuum limits and diffusion identification remain in
the [P2 plan](P2_FORMALIZATION.md).
