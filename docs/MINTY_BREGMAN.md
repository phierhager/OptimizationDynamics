# Weighted Minty and Bregman calculus

These opt-in modules extract reusable results from the Möbius pricing companion.
The mathematical source for the local weighted obstruction is the manuscript by
Martin Bichler, Philip Hierhager, and Jan-Sebastian Höhener, *Global Last-Iterate
Convergence of Symmetric Gradient Play in Möbius Pricing Games*.

| Import | Contents |
| --- | --- |
| `OptimizationDynamics.VI.LpMinty` | Canonical integral map, weighted Minty conditions, compatibility with the existing Minty VI, and differentiation of density paths |
| `OptimizationDynamics.Geometry.BregmanCalculus` | Strict positivity and differentiation of the Bregman divergence; connection to `BregmanRegularizerOn` |
| `OptimizationDynamics.Dynamics.MirrorFlow.MintyBregman` | Bregman descent under a compatible dual evolution, on real normed spaces and Lp spaces |
| `OptimizationDynamics.VI.LpMintyEndpoint` | A continuous functional on L∞ with no L¹ density, including a Gaussian example |
| `OptimizationDynamics.Game.MobiusPricing.LocalWeightedMinty` | A narrow perturbation yielding local weighted Minty failure from coefficient and stationary-profile assumptions |
| `OptimizationDynamics.Game.MobiusPricing.LocalWeightedMintyLp` | Positive pairing of that witness for all conjugate exponents |

`WeightedMinty` uses the payoff-ascent sign. The theorem
`weightedMinty_iff_isMintySolution` identifies it with the existing Minty VI for
the negative force. The force already includes any state-dependent weight.

At p = ∞ the canonical L¹-to-dual map is not surjective. The descent theorem
therefore requires the stated dual evolution identity; it does not infer a
representing density from an arbitrary continuous dual trajectory.

The local obstruction requires continuity and strict positivity on its stated
interior domain, a differentiable stationary profile, and the fractional-linear
stationarity identity. Auction hypotheses and finite-population results remain
in the [companion](https://github.com/phierhager/moebius-pricing-games).

`OptimizationDynamicsTest.MintyBregman` checks the asymmetric base-point
convention on a quartic potential and the endpoint interface. The full library
axiom audit covers these modules as part of `OptimizationDynamics.All`.
