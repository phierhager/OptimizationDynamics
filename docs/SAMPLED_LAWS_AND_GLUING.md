# Sampled coordinate laws and transport gluing

[MarkovMarginal](../OptimizationDynamics/Probability/MarkovMarginal.lean) identifies
the coordinate probabilities of the already constructed infinite Markov path.
The actual law of `X_n` is exactly the `n`th native `Kernel.probabilityPush`
iterate of the original initial probability. Native Ionescu–Tulcea finite-prefix
consistency derives the marginal recurrence. The state space needs only a
measurable structure; no standard-Borel hypothesis is required for this identity.

`markovMarginal` bundles the actual coordinate law as a native probability.
An invariant initial law is therefore the law of every sampled coordinate.
The existing stationary controlled trajectory construction is connected through
its original policy-induced kernel: each actual controlled coordinate law equals
that induced kernel's corresponding probability iterate.

[TrajectoryMixing](../OptimizationDynamics/Convergence/MarkovChain/TrajectoryMixing.lean)
transfers the proved geometric Wasserstein bounds and weak convergence to these
actual sampled coordinate probabilities. A stationary controlled corollary
states native weak convergence for the coordinate probabilities of the original
controlled path measure. The assumptions concern the original induced kernel's
one-step coupling contraction, its invariant law and finite initial transport
cost. The preceding random-map existence theorem constructs such an invariant
law from original contractive update and noise data.

The [coordinate regressions](../OptimizationDynamicsTest/TrajectoryMarginal.lean)
use `F(x,ξ) = x/2 + ξ` with standard Gaussian noise. The actual sampled coordinate
at time one has Gaussian mean `x/2` and variance one. At every time, two actual
sampled coordinate laws satisfy the geometric Wasserstein estimate. A controlled
model samples its Gaussian action and applies the original affine transition;
its actual path coordinates equal those of the random-map chain. Finite-dimensional
stationarity and pathwise ergodic limits remain further scope.

[Transport gluing](../OptimizationDynamics/ForMathlib/Probability/Wasserstein/Gluing.lean)
fills the existing Wasserstein foundation's missing gluing step. Original joint
probabilities `π₁₂` and `π₂₃` with the same middle marginal construct an actual
native probability on triples. Its first-two-coordinate law is exactly `π₁₂`
and its last-two-coordinate law is exactly `π₂₃`. The outside spaces are
standard Borel; the middle space may be an arbitrary measurable space. The
construction uses the native conditional kernels of the original pair laws and
samples the outside coordinates conditionally independently given the middle.

Projecting the triple onto its outside coordinates gives an existing
`IsCoupling` of the outside marginals. Its transport cost is bounded by the sum
of the original pair costs. Taking both existing infima over original couplings
proves `wassersteinOneEDist_triangle` for native probabilities on a standard-Borel,
second-countable pseudo-extended metric space with measurable opens. Finite
moments and optimal-plan attainment are unnecessary: the costs remain extended
nonnegative reals throughout.

The [gluing regressions](../OptimizationDynamicsTest/TransportGluing.lean) preserve
the original correlated pair laws `(Y,Y)` and `(Y,-Y)` for an arbitrary real
probability. They also check the triangle inequality and exact equality for
three successive point masses. Measurable selection of coupling families,
optimal-plan existence and transport completeness remain further scope.
