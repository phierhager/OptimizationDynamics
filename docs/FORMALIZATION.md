# Optimization dynamics formalization coverage

The [results matrix](RESULTS_MATRIX.md) records proved convergence statements. The
[citation index](CITATIONS.md) records the source and the relationship between the Lean
statement and the source. The [literature names index](LITERATURE_NAMES.md) gives the canonical
Lean names, aliases, and former names. The [mirror method survey](guides/MIRROR_METHODS.md) covers the
deterministic and stochastic mirror literature in more detail.

Each link below opens the defining module. On the documentation site, the API search
accepts Lean declaration names, and the Results page filters the cited convergence
statements by problem, algorithm, and convergence mode.

## Topic imports and examples

| Import | Start here |
|---|---|
| [`OptimizationDynamics.Monotone`](../OptimizationDynamics/Monotone.lean) | [Forward–backward with the identity resolvent](../OptimizationDynamicsExamples/Monotone.lean) |
| [`OptimizationDynamics.ConvexOptimization`](../OptimizationDynamics/ConvexOptimization.lean) | [Subgradient descent on absolute value](../OptimizationDynamicsExamples/AbsoluteValue.lean) |
| [`OptimizationDynamics.OnlineLearning`](../OptimizationDynamics/OnlineLearning.lean) | [Hedge with two equally performing experts](../OptimizationDynamicsExamples/OnlineLearning.lean) |
| [`OptimizationDynamics.GameDynamics`](../OptimizationDynamics/GameDynamics.lean) | [A fictitious-play path in a two-action zero-sum game](../OptimizationDynamicsExamples/GameDynamics.lean) |
| [`OptimizationDynamics.StochasticApproximation`](../OptimizationDynamics/StochasticApproximation.lean) | [A Robbins–Monro trajectory with zero noise](../OptimizationDynamicsExamples/StochasticApproximation.lean) |
| [`OptimizationDynamics.Complexity`](../OptimizationDynamics/Complexity.lean) | [Gram certificates for smooth convex interpolation](../OptimizationDynamics/Complexity/Interpolation/Gram.lean) and [exact gradient-descent performance](../OptimizationDynamics/Convergence/GradientDescent/Performance.lean) |
| [`OptimizationDynamics.Control`](../OptimizationDynamics/Control.lean) | [Pointwise IQCs and quadratic Lyapunov certificates](../OptimizationDynamics/Convergence/Feedback/Quadratic.lean) |
| [`OptimizationDynamics.DistributedOptimization`](../OptimizationDynamics/DistributedOptimization.lean) | [DeGroot consensus under a uniform mixing bound](../OptimizationDynamics/Convergence/Consensus/Geometric.lean) |

`OptimizationDynamics.GameDynamics` includes the Möbius pricing model and metric solution
interface. The full [Möbius pricing import](../OptimizationDynamics/Game/MobiusPricing.lean)
adds comparison, rates, equilibrium applications, and counterexamples. The Lean convergence
theorems assume a metric solution exists. They prove uniqueness and bounds for any such
solution. The existence theorem appears in the [pricing preprint](https://arxiv.org/abs/2611.28897v1).
See the [allocation examples](../OptimizationDynamicsExamples/MobiusPricing.lean) for concrete
instances of the model.

Run the examples together with `lake build OptimizationDynamicsExamples`.

## Start with a theorem chain

| If you work on | Follow this chain |
|---|---|
| Monotone inclusions and fixed points | [Minty surjectivity](../OptimizationDynamics/Operator/Minty.lean) → [resolvents](../OptimizationDynamics/Operator/Resolvent.lean) → [proximal point](../OptimizationDynamics/Convergence/ProximalPoint/Basic.lean) → [implicit Euler and integral solutions](../OptimizationDynamics/Dynamics/MonotoneFlow/Integral.lean). For sums of operators, start with the [splitting maps](../OptimizationDynamics/Dynamics/Splitting/Basic.lean) and follow their [inexact shadow convergence](../OptimizationDynamics/Convergence/Splitting/Shadows.lean). |
| Variational inequalities and constrained optimization | [Stampacchia and Minty VIs](../OptimizationDynamics/VI/Basic.lean) → [pseudomonotonicity](../OptimizationDynamics/VI/Pseudomonotone.lean) → [cone and orthant complementarity](../OptimizationDynamics/VI/Complementarity.lean) → [KKT, Slater, and the Lagrangian saddle problem](../OptimizationDynamics/VI/KKT.lean). The [saddle-point formulation of PDHG](../OptimizationDynamics/Dynamics/PDHG.lean) connects a bilinearly coupled problem to proximal iterations. |
| Convex optimization and complexity | [Smooth convex gradients](../OptimizationDynamics/Operator/SmoothGradient.lean) → [proximal gradient](../OptimizationDynamics/Convergence/ProximalGradient/Basic.lean) → [FISTA](../OptimizationDynamics/Convergence/ProximalGradient/FISTA.lean) and [direct strong acceleration](../OptimizationDynamics/Convergence/ProximalGradient/AcceleratedStrong.lean). For nonsmooth objectives, see the [classical subgradient method](../OptimizationDynamics/Convergence/Subgradient/Basic.lean). Follow [finite interpolation](../OptimizationDynamics/Complexity/Interpolation/Smooth.lean) to [exact gradient-descent performance](../OptimizationDynamics/Convergence/GradientDescent/Performance.lean) and compare with the [first-order oracle bounds](../OptimizationDynamics/LowerBound). |
| Mirror methods and online learning | [Bregman geometry](../OptimizationDynamics/Geometry/Bregman.lean) → [mirror descent and Mirror-Prox](guides/MIRROR_METHODS.md) → [optimistic regret](../OptimizationDynamics/Convergence/OnlineLearning/Optimistic.lean) → [regret and equilibrium](../OptimizationDynamics/Game/CorrelatedEquilibrium.lean). |
| Stochastic approximation | [Robbins–Monro](../OptimizationDynamics/Dynamics/StochasticApproximation.lean) → [martingale noise convergence](../OptimizationDynamics/Foundations/Probability/Martingale/Convergence.lean) → [selected-drift interpolation](../OptimizationDynamics/Dynamics/StochasticApproximation/AffinePath.lean) → [asymptotic pseudotrajectories](../OptimizationDynamics/Dynamics/StochasticApproximation/Limit.lean) → [internal chain transitivity](../OptimizationDynamics/Dynamics/StochasticApproximation/ChainTransitive.lean). For single-valued Lipschitz drifts, see [mean-flow tracking](../OptimizationDynamics/Convergence/StochasticApproximation/ODETracking.lean). |
| Games and learning dynamics | [Mixed best responses](../OptimizationDynamics/Game/BestResponse.lean) → [continuous zero-sum best response](../OptimizationDynamics/Convergence/Game/ZeroSumBestResponse.lean) → [discrete zero-sum fictitious play](../OptimizationDynamics/Convergence/Game/MatrixFictitiousPlay.lean). [Exact potential](../OptimizationDynamics/Game/Potential.lean) and [finite-game Hodge decomposition](../OptimizationDynamics/Game/Hodge/Finite.lean) identify the structure used by [potential fictitious play](../OptimizationDynamics/Convergence/Game/PotentialFictitiousPlay.lean) and [harmonic entropy dynamics](../OptimizationDynamics/Convergence/Game/Harmonic.lean). |
| Dynamical systems and acceleration | [Actual global ODE evolution and standard flows](guides/ODE_FLOWS.md) → [trajectory limit sets](../OptimizationDynamics/Dynamics/LimitSet.lean) → [LaSalle invariance and Lyapunov stability](../OptimizationDynamics/Dynamics/Lyapunov/Invariant.lean). [Inertial systems](../OptimizationDynamics/Dynamics/Inertial.lean) → [Nesterov's mesh limit](../OptimizationDynamics/Convergence/Inertial/NesterovLimit.lean) → [accelerated ODE objective rate](../OptimizationDynamics/Convergence/Inertial/Accelerated.lean). The [Bregman Lagrangian](../OptimizationDynamics/Dynamics/Inertial/Bregman.lean) gives a non-Euclidean [energy rate](../OptimizationDynamics/Convergence/Inertial/Bregman.lean). |
| Gradient flows in metric spaces | [Discrete EVI and proximal attainment](../OptimizationDynamics/Dynamics/MinimizingMovement/Basic.lean) → [minimizing-movement limit and EVI identification](../OptimizationDynamics/Dynamics/MinimizingMovement/Limit.lean) → [EVI contraction](../OptimizationDynamics/Dynamics/MinimizingMovement/EVI.lean). |

## Set-valued operators and fixed points

- [Set-valued operators](../OptimizationDynamics/Operator/SetValued.lean) define
  monotonicity and maximality by graph inclusion. [Minty's theorem](../OptimizationDynamics/Operator/Minty.lean)
  proves that for a monotone graph on a real Hilbert space, maximality is equivalent to
  surjectivity of `Id + γ A` at a positive parameter. The
  [resolvent](../OptimizationDynamics/Operator/Resolvent.lean) is the inverse relation.
  Its fibers are singletons where defined. The module proves firm nonexpansiveness,
  the zero–fixed-point identity, reconstruction of a maximal graph from a firmly
  nonexpansive map, the Yosida Lipschitz bound, and the strong-monotonicity contraction.
- The [normal cone](../OptimizationDynamics/Operator/NormalCone.lean) has the metric
  projection as its resolvent. A Stampacchia VI is a zero of the sum of its field and
  this normal cone. [Convex subdifferentials](../OptimizationDynamics/Prox/Convex.lean)
  use the effective domain of an extended-real function, with proximal minimizers
  given by its resolvent. [Existence](../OptimizationDynamics/Prox/Existence.lean) proves
  attainment for a proper closed convex function in Hilbert space and maximality of its
  subdifferential. The [Moreau envelope](../OptimizationDynamics/Prox/MoreauEnvelope.lean)
  has gradient equal to the Yosida approximation.
- [Fejér monotonicity](../OptimizationDynamics/Dynamics/FixedPoint/Fejer.lean) and
  [demiclosedness](../OptimizationDynamics/Dynamics/FixedPoint/Demiclosed.lean) give the
  weak convergence criterion used by the
  [Krasnosel'skiĭ–Mann theorem](../OptimizationDynamics/Convergence/FixedPoint/KrasnoselskiiMann.lean)
  and the Picard iteration of averaged maps. The
  [Halpern theorem](../OptimizationDynamics/Convergence/FixedPoint/Halpern.lean) gives
  norm convergence to the fixed point nearest the anchor when the weights vanish, their
  sum diverges, and their successive differences are absolutely summable.
- [Proximal point](../OptimizationDynamics/Convergence/ProximalPoint/Basic.lean) converges
  weakly for exact variable steps bounded below by a positive constant. The
  [implicit Euler bridge](../OptimizationDynamics/Dynamics/ProximalPoint.lean) gives the
  resolvent equation for each step. For constant steps and strong monotonicity, the
  distance bound uses the factor `1 / (1 + γ μ)` per iteration.

## Optimization, splitting, and flows

- [Projected dynamics](guides/PROJECTED_FLOWS.md) construct actual constrained paths from
  continuous monotone fields and closed convex constraints. Native normal and
  tangent geometry derive the projected velocity a.e. on arbitrary real Hilbert spaces;
  the actual Hilbert-space evolution preserves feasibility, restarts, contracts,
  and fixes variational-inequality equilibria.
- [Hilbert-valued curve velocities](guides/HILBERT_DERIVATIVES.md) construct an integral
  representation and native a.e. derivatives for Lipschitz curves without finite
  dimension or target separability. Actual maximal-monotone trajectories from
  graph-domain points satisfy their strong inclusion a.e. on arbitrary real Hilbert spaces.
- [Nagumo tangency](guides/NAGUMO.md) characterizes forward invariance of arbitrary closed
  sets for actual constructed globally Lipschitz flows on proper real normed spaces.
  Native contingent cones give exact feasible-point and boundary-only criteria;
  necessity also holds on arbitrary real Banach spaces.
- [Filippov solutions](guides/FILIPPOV.md) construct actual global forward paths from
  original a.e. linear-growth bounds on discontinuous fields. Essential
  convexification regularity is derived, null modifications preserve solutions,
  and paths may slide along a null discontinuity surface for a whole time interval.
- [Differential inclusions](guides/DIFFERENTIAL_INCLUSIONS.md) construct actual bounded
  and linearly growing autonomous inclusion trajectories from original native
  upper-hemicontinuous, nonempty closed convex data on finite-dimensional real
  normed spaces. Classical Marchaud data and a closed-graph factory give global
  forward paths with native absolute continuity and derived exponential bounds.
  Nonautonomous fields with a closed space-time graph, nonempty convex values and
  linear state growth uniform on each compact time interval also construct actual
  global forward paths; a whole-time uniform growth coefficient is unnecessary.
- [Forward invariance and inputs](guides/INVARIANCE_AND_INPUTS.md) derive closed-ball
  invariance, quantitative dissipativity and additive input-to-state bounds for
  actual constructed measurable-time ODE trajectories in Hilbert spaces.
- [Poincaré recurrence](guides/RECURRENCE.md) reuses the pinned measurable and topological
  theorems and lifts finite invariant-measure data to standard real-time flows
  and nonnegative-time semiflows. Nonzero measures construct recurrent points.
- [Carathéodory ODEs](guides/CARATHEODORY.md) construct forward and backward absolutely
  continuous solutions, arbitrary initial times, and unique whole-line evolution
  from locally integrable data, with jointly continuous evolution homeomorphisms.
  The state space is any real Banach space. They provide interval
  uniqueness, initial-state and field-perturbation bounds, mutual endpoint
  inverses, and Hilbert-space linear adjoint existence and duality.
  Bounded measurable-time fields on proper normed spaces construct Peano paths
  from any initial time. L² feedback factories and signed integral comparison
  supply additional continuous-control foundations.
- [Smooth convex gradients](../OptimizationDynamics/Operator/SmoothGradient.lean) satisfy
  the descent lemma on a convex set and the global Baillon–Haddad cocoercivity
  inequality. [Proximal gradient](../OptimizationDynamics/Convergence/ProximalGradient/Basic.lean)
  has the usual `O(1/n)` objective bound against a feasible comparator. The identity
  backward map recovers gradient descent. The
  [FISTA theorem](../OptimizationDynamics/Convergence/ProximalGradient/FISTA.lean) uses
  the square-root acceleration weights of Beck–Teboulle and gives the `O(1/n²)`
  objective gap at the accepted proximal iterates. For strong convexity of the
  composite objective, [geometric rates](../OptimizationDynamics/Convergence/ProximalGradient/Strong.lean)
  cover proximal gradient and periodically restarted FISTA. When the smooth term is strongly
  convex, [direct acceleration](../OptimizationDynamics/Convergence/ProximalGradient/AcceleratedStrong.lean)
  gives the factor `1 − √(γ μ)` per proximal evaluation. For nonsmooth minimization,
  the [subgradient theorem](../OptimizationDynamics/Convergence/Subgradient/Basic.lean) gives
  the best-iterate bound `R G / √T` at the horizon-tuned constant step. The
  [absolute-value example](../OptimizationDynamicsExamples/AbsoluteValue.lean) computes an
  exact rational trajectory and applies the real-valued theorem to it.
- [Projected gradient](../OptimizationDynamics/Convergence/ProjectedGradient.lean)
  gives existence, uniqueness, a geometric distance bound, and a natural-residual
  error bound for strongly monotone Lipschitz VIs on nonempty closed convex
  Hilbert-space sets. The [VI foundations](../OptimizationDynamics/VI) also include
  Minty equivalence and zero characterizations of gaps and residuals under their
  respective hypotheses. Hemicontinuity and pairwise pseudomonotonicity give a
  closed convex solution set on a closed convex feasible set. Through orthant
  complementarity, the primal–dual Lagrangian VI is exactly the KKT system.
  [Pseudomonotone VI](../OptimizationDynamics/VI/Pseudomonotone.lean) ·
  [KKT multiplier existence](../OptimizationDynamics/VI/KKT/Existence.lean) ·
  [Worked constrained quadratic](../OptimizationDynamicsTest/VI/KKT.lean)
- [Forward–backward](../OptimizationDynamics/Convergence/Splitting/ForwardBackward.lean)
  converges weakly for a cocoercive field and `0 < γ < 2β`.
  [Douglas–Rachford](../OptimizationDynamics/Convergence/Splitting/DouglasRachford.lean)
  gives weak convergence of the auxiliary iterates, and the first resolvent of their
  limit solves the inclusion. [Tseng's method](../OptimizationDynamics/Convergence/Splitting/ForwardBackwardForward.lean)
  converges weakly for a monotone Lipschitz field with `γ L < 1` and has a vanishing
  forward–backward residual. [Davis–Yin splitting](../OptimizationDynamics/Convergence/Splitting/DavisYin.lean)
  has weak convergence of the auxiliary iterates by averagedness. Its second
  resolvent maps the limit to a solution of the sum inclusion. The
  [splitting maps](../OptimizationDynamics/Dynamics/Splitting/Basic.lean) include its
  reductions to forward–backward and Douglas–Rachford.
- [Chambolle–Pock](../OptimizationDynamics/Dynamics/PDHG.lean) connects a bilinearly coupled
  saddle point to its two subdifferential conditions. Its
  [ergodic theorem](../OptimizationDynamics/Convergence/PDHG/Ergodic.lean) bounds the
  saddle gap against each feasible comparator by the initial weighted squared distance
  divided by the number of proximal iterates, with `τ σ ‖K‖² < 1`.
- [Gradient flow](../OptimizationDynamics/Convergence/GradientFlow/Basic.lean) has exact
  objective dissipation, a convex objective bound `‖x(0) − u‖² / (2t)`, and exponential
  decay of squared distance under strong monotonicity. These are estimates for
  solutions of the flow equation on the nonnegative time axis.
  [Constructed global paths](guides/GRADIENT_FLOWS.md) derive the trajectory from Lipschitz
  field data, construct stationary points for exponential state convergence, and
  construct PL minima and exponential objective limits from a global floor. Existing
  [mirror flow](../OptimizationDynamics/Dynamics/MirrorFlow/Basic.lean) and
  [discrete Lyapunov](../OptimizationDynamics/Dynamics/Lyapunov) modules give
  corresponding energy identities and descent criteria.

## Stochastic approximation, online learning, and games

- [Gaussian Gibbs sampling with identified target-law error](guides/GAUSSIAN_GIBBS_SAMPLING.md)
  computes the original normalizer, actual sampled Gaussian laws, exact quadratic
  Wasserstein error and native weak convergence from original calibrated noise.

- [Constructed Brownian motion and Wiener probability](guides/BROWNIAN_MOTION.md)
  integrates attributed upstream extension and continuity proofs with the pinned
  native Gaussian family, then proves uniqueness and the actual coordinate
  martingale in the native natural filtration.

- [Martingale and sampled Markov Gaussian limits](guides/MARTINGALE_CENTRAL_LIMIT.md)
  derives a bounded martingale CLT from the actual predictable-variance average,
  then constructs Gaussian sampled limits for every finite irreducible observable
  from every initial law, including unequal row variances and periodic chains.

- [Original irreducible-chain confidence](guides/IRREDUCIBLE_MARKOV_CONFIDENCE.md)
  constructs the bias and native original row-variance budgets from graph data,
  then gives empirical exponential and Bernstein tails, all-time Freedman bounds,
  and self-normalized confidence, including periodic chains.

- [Irreducible finite Poisson solutions and sampled averages](guides/FINITE_IRREDUCIBLE_POISSON.md)
  constructs unique original invariant laws and centered Poisson solutions from
  native finite irreducibility, including periodic chains, then proves actual
  sampled empirical limits from every initial probability.

- [Native finite irreducibility and powered mixing](guides/FINITE_PRIMITIVE_MIXING.md)
  identifies original matrix powers with actual kernel powers and connects native
  graph and counting-measure irreducibility. Original primitive or graph-and-holding
  data construct unique invariant laws and every-horizon geometric bounds.

- [Self-normalized martingale and sampled-chain confidence](guides/MARTINGALE_SELF_NORMALIZED.md)
  selects the radius from the actual predictable variance through a proved dyadic
  cover and summable failure allocation. The bounds hold at all horizons without
  a supplied variance budget, including original Markov row-variance sums.

- [Time-uniform Freedman and sampled-chain bounds](guides/MARTINGALE_FREEDMAN.md)
  construct native exponential supermartingales from original bounded centered
  increments and their actual predictable variance. Native optional stopping and
  Ville control all-time crossings, including original Markov row-variance budgets.

- [Variance-sensitive martingale and sampled-chain bounds](guides/MARTINGALE_BERNSTEIN.md)
  derive finite-horizon Bernstein tails from original conditional second moments.
  Native conditional variance identifies actual Poisson innovation variances from
  the original kernel rows; finite Doeblin rows construct all needed bounds.

- [Actual-path Markov concentration](guides/MARKOV_CONCENTRATION.md) derives explicit
  two-sided empirical-average tails from original finite common-minorization
  rows and every initial probability. The constructed Green-series bias has a
  proved norm bound; shared original Poisson innovations and existing conditional
  MGF machinery give Azuma–Hoeffding bounds with an endpoint correction.

- [Actual-path Markov strong laws](guides/MARKOV_STRONG_LAW.md) construct the invariant
  law and Poisson bias from original finite common-minorization rows, then prove
  almost-sure sampled empirical-average limits for every real observable and
  every initial probability. Native martingale differences and ordered weighted
  series convergence supply the shared strong-law engine; a bounded Poisson bias
  also covers general standard-Borel kernels and periodic chain examples.

- [Actual sampled laws and transport gluing](guides/SAMPLED_LAWS_AND_GLUING.md) identify
  every coordinate probability of the constructed Markov and stationary controlled
  paths with the original kernel-law iterate, and transfer Wasserstein and weak
  mixing estimates. Native disintegration constructs conditional-product triples
  with prescribed original pair marginals; the native triangle interface reuses
  the broader existing finite-measure Wasserstein-1 theorem.

- [Couplings and Wasserstein mixing](guides/COUPLING_MIXING.md) propagate existing
  couplings through original joint kernels and derive geometric contraction of
  actual marginal-law iterates. Original measurable random updates construct
  synchronous couplings. Strict contraction and one finite noise-displacement
  moment on a proper metric space construct a finite-moment invariant law,
  prove its finite-moment uniqueness, and give geometric Wasserstein bounds and
  weak convergence from every finite-first-moment initial law.

- [Feller and Foster–Lyapunov invariant probabilities](guides/FOSTER_LYAPUNOV.md) are
  constructed from original weakly continuous kernel rows. Compact state spaces
  need only an initial state; continuous inf-compact additive geometric drift
  derives tightness and a finite moment for the selected invariant probability
  on separable metric Borel spaces. Native Prokhorov and Portmanteau are reused.

- [Strong Markov identities](guides/STRONG_MARKOV.md) hold for actual constructed discrete
  chain laws and stationary randomized controlled trajectories on standard Borel
  spaces. Native stopping times may be unbounded and finite almost surely; every
  bounded measurable future test has the prescribed conditional expectation.
- The [Robbins–Monro recursion](../OptimizationDynamics/Dynamics/StochasticApproximation.lean)
  and its [almost-sure convergence theorem](../OptimizationDynamics/Convergence/StochasticApproximation/RobbinsMonro.lean)
  use one-point coercivity, conditionally centered oracle noise with a conditional
  second-moment bound, and the classical stepsize conditions. The proof uses
  [Robbins–Siegmund](../OptimizationDynamics/Foundations/Probability/Martingale/RobbinsSiegmund.lean).
- [Finite potential games](../OptimizationDynamics/Game/Potential.lean) have the
  unilateral improvement characterization. Every
  [strict better-response path](../OptimizationDynamics/Convergence/Game/BetterResponse.lean)
  on a finite profile set that can stop only at Nash is eventually stationary at a
  Nash profile. The [correlation and regret bridges](../OptimizationDynamics/Game/CorrelatedEquilibrium.lean)
  treat external regret for coarse correlation and swap regret for correlation.
- [Hedge](../OptimizationDynamics/Convergence/OnlineLearning/Hedge.lean) uses exponential
  weights on the finite simplex. For losses in `[0,1]`, its external regret is bounded by
  `log(number of experts) / η + η N / 2` against each fixed expert.
- [Popov and optimistic gradient](../OptimizationDynamics/Dynamics/Popov.lean) are related
  by an exact change of state for equal steps. The
  [bilinear example](../OptimizationDynamics/Convergence/Game/BilinearRotation.lean)
  gives exact squared-distance growth for simultaneous gradient descent–ascent and
  geometric decay for extragradient at admissible steps. The
  [Euclidean Mirror-Prox identity](../OptimizationDynamics/Dynamics/MirrorProx/Extragradient.lean)
  places projected extragradient in the Mirror-Prox family.

## Interfaces between theories

- For linear losses, mirror descent and FTRL produce the same trajectory when the prox
  gradient and the accumulated score agree on feasible directions. The optimistic
  two-sequence updates satisfy the corresponding identity with predictable losses.
  On the finite simplex, entropy gives the log-partition conjugate, relative entropy
  as Fenchel coupling, and the same trajectory as Hedge.
  [FTRL and dual averaging](../OptimizationDynamics/Dynamics/OnlineLearning/FTRL.lean) ·
  [Entropy and Hedge](../OptimizationDynamics/Dynamics/OnlineLearning/Entropy.lean)
- Rosen's diagonal strict concavity is strict monotonicity of the positively weighted loss
  operator and implies Nash uniqueness. A stable population game's loss field is monotone.
  Its Nash equilibria satisfy the Minty VI, and the entropy mirror flow produces the
  replicator equation with nonincreasing relative entropy from a Minty solution.
  In weighted finite harmonic games the corresponding aggregate relative entropy is
  conserved along continuous-time entropic reinforcement.
  [Rosen](../OptimizationDynamics/Game/Rosen.lean) ·
  [Stable population games](../OptimizationDynamics/Game/PopulationDynamics.lean) ·
  [Harmonic conservation](../OptimizationDynamics/Game/Hodge/HarmonicFlow.lean)
- From a dual-consistent initialization, the ADMM shadow iterates equal
  Douglas–Rachford iterates on the two conjugate dual subdifferentials when their
  resolvents are supplied. The staggered Chambolle–Pock state satisfies the
  preconditioned proximal-point inclusions. With strong convexity on both blocks
  and a strict product stepsize restriction, its metric energy decreases geometrically.
  [ADMM](../OptimizationDynamics/Dynamics/Splitting/ADMM.lean) ·
  [Preconditioned PDHG](../OptimizationDynamics/Dynamics/PDHGPreconditioned.lean) ·
  [Geometric PDHG bound](../OptimizationDynamics/Convergence/PDHG/Linear.lean)
- Stochastic mirror descent with the unconstrained quadratic regularizer is the
  Robbins–Monro recursion for the Riesz representative of the mean field. Its
  averaged convex objective bound follows from conditional centering. Inverse-linear
  steps give a reciprocal expected squared-distance bound under strong coercivity
  and bounded oracle second moments. The
  high-probability mirror-descent and Mirror-Prox bounds use a deterministic budget
  for the quadratic errors and a conditional sub-Gaussian bound on the actual
  scalar noise pairing. The ODE tracking theorem uses the oscillation of the
  accumulated noise and the mesh lag on each finite time window.
  [Euclidean specialization](../OptimizationDynamics/Dynamics/MirrorDescent/Stochastic.lean) ·
  [SGD distance rate](../OptimizationDynamics/Convergence/StochasticApproximation/Gradient.lean) ·
  [Expected mirror descent](../OptimizationDynamics/Convergence/MirrorDescent/Expected.lean) ·
  [Mirror-descent tail](../OptimizationDynamics/Convergence/MirrorDescent/HighProbability.lean) ·
  [Mirror-Prox tail](../OptimizationDynamics/Convergence/MirrorProx/Stochastic/HighProbability.lean) ·
  [ODE tracking](../OptimizationDynamics/Convergence/StochasticApproximation/ODETracking.lean)
- Classical monotone inclusion trajectories satisfy contraction and uniqueness.
  A supplied family of global trajectories has the semigroup law. For differentiable
  convex objectives these inclusions are gradient flows. The semi-implicit Euler
  discretization of the inertial equation recovers the heavy-ball update, and the
  accelerated ODE has a cubic momentum equation and an inverse-square objective bound.
  [Monotone inclusions](../OptimizationDynamics/Dynamics/MonotoneFlow.lean) ·
  [Inertial systems](../OptimizationDynamics/Dynamics/Inertial.lean) ·
  [Accelerated ODE](../OptimizationDynamics/Convergence/Inertial/Accelerated.lean)
- Projected Popov agrees with optimistic mirror descent using the previous oracle
  evaluation as the prediction and Euclidean prox steps. The bilinear OGDA
  theorem uses paired orthonormal singular bases and matching initial iterates.
  Zero modes retain their initial coordinates. Each excited positive singular
  mode converges precisely when `3(ησᵢ)² < 1`.
  [Past mirror-prox](../OptimizationDynamics/Dynamics/OnlineLearning/PastMirrorProx.lean) ·
  [Bilinear modes](../OptimizationDynamics/Convergence/Game/BilinearModes.lean)

## Stability and convergence of iterates

- [Nonlinear linearization](guides/LINEARIZATION.md) derives a local basin, geometric
  bounds on all actual iterates and Lyapunov neighborhood stability from the
  derivative at a fixed point. A contracting positive derivative power suffices;
  complex Banach spectral-radius data derive that power.
- [Spectral-radius stability](guides/LINEAR_STABILITY.md) characterizes norm decay of powers
  and uniform geometric bounds for actual linear iterations on arbitrary complex
  Banach spaces. Native Gelfand convergence supplies every positive rate strictly
  above the spectral radius, including operators with large initial transients.
- Summable additive errors preserve weak convergence for averaged fixed-point iteration.
  The Douglas–Rachford and Davis–Yin auxiliary iterates and both resolvent shadows converge
  weakly under this error model. In Davis–Yin the forward evaluation converges in norm.
  [Inexact averaged iteration](../OptimizationDynamics/Convergence/FixedPoint/InexactPicard.lean) ·
  [Splitting shadows](../OptimizationDynamics/Convergence/Splitting/Shadows.lean)
- Variable-step PDHG implements Chambolle–Pock's accelerated schedule for one strongly convex
  primal block. The last primal iterate has an explicit inverse-square squared-distance bound.
  [Variable-step PDHG](../OptimizationDynamics/Dynamics/PDHGAccelerated.lean) ·
  [Accelerated PDHG](../OptimizationDynamics/Convergence/PDHG/Accelerated.lean)
- For any maximal-monotone graph on a Hilbert space, implicit Euler converges in norm
  for initial states in the closure of the graph domain. The limit is a strongly continuous
  contraction semigroup, is independent of the vanishing mesh at a fixed elapsed time, and
  agrees with classical trajectories with continuous velocity. Its graph-tested
  integral inequality characterizes the trajectory for each initial point in the
  closure of the domain. From a domain point, trajectories are locally absolutely
  continuous and satisfy the inclusion almost everywhere on arbitrary real Hilbert spaces.
  [Time-uniform convergence and native semiflow](guides/CRANDALL_LIGGETT.md) give a derived
  Euler error on each bounded time interval and joint time-state continuity.
  The actual native semiflow can merge distinct states at a positive time.
  [Exponential formula](../OptimizationDynamics/Dynamics/MonotoneFlow/ImplicitEuler.lean) ·
  [Integral and strong solutions](../OptimizationDynamics/Dynamics/MonotoneFlow/Integral.lean)
- In compatible anchored metric spaces, the discrete EVI gives unique proximal steps for
  bounded-below energies with closed epigraph and a strongly convex proximal objective.
  For nonnegatively curved energies with finite initial descending slope, the
  minimizing-movement limit satisfies the integrated EVI. Two continuous EVI
  trajectories with continuous energy contract by `exp(-κ(t-s))` in distance.
  [Discrete EVI and attainment](../OptimizationDynamics/Dynamics/MinimizingMovement/Basic.lean) ·
  [Mesh convergence](../OptimizationDynamics/Dynamics/MinimizingMovement/Limit.lean) ·
  [Continuous EVI contraction](../OptimizationDynamics/Dynamics/MinimizingMovement/EVI.lean)
- Optimistic mirror descent uses the same two-call Bregman inequality as Mirror-Prox. With
  the preceding loss as the prediction, regret depends on the squared dual-norm variation.
  Stochastic mirror descent with an affine second-moment bound in the expected objective gap
  has an inverse-horizon term and an explicit noise term for its averaged iterate.
  [Optimistic regret](../OptimizationDynamics/Convergence/OnlineLearning/Optimistic.lean) ·
  [Weak-growth stochastic mirror descent](../OptimizationDynamics/Convergence/MirrorDescent/Expected.lean)
- Finite-population entropy mirror flow, hence the induced replicator trajectory, converges
  to a global strict Minty solution for continuous payoffs, including a solution on the
  simplex boundary.
  [Strict Minty replicator convergence](../OptimizationDynamics/Convergence/Game/Replicator.lean)
- [LaSalle's principle](../OptimizationDynamics/Dynamics/Lyapunov/Invariant.lean) places the
  omega-limit set of a trajectory in a compact forward-invariant set inside its largest
  invariant zero-dissipation subset. The same module gives relative Lyapunov stability.
  [Perturbed iterations](../OptimizationDynamics/Dynamics/LimitSet.lean) have an invariant
  omega-limit set under compact containment and a vanishing one-step defect.
- Bounded perturbed solutions of finite-dimensional Marchaud inclusions converge along late
  translates to entire solutions in the omega-limit set. The resulting limit set is internally
  chain transitive. In a finite zero-sum matrix game this closes the passage from continuous
  exponential gap decay to convergence of the discrete empirical saddle gap.
  [Perturbed solutions and entire limits](../OptimizationDynamics/Dynamics/StochasticApproximation/Limit.lean) ·
  [Internal chain transitivity](../OptimizationDynamics/Dynamics/StochasticApproximation/ChainTransitive.lean) ·
  [Robinson's fictitious-play theorem](../OptimizationDynamics/Convergence/Game/MatrixFictitiousPlay.lean)

## Remaining literature coverage

| Area | Statements still to formalize |
|---|---|
| Monotone operators and fixed points | Variable-step inexact proximal point and perturbed Krasnosel'skiĭ–Mann convergence. |
| Convex optimization | Direct acceleration under curvature of the composite when the smooth term may have zero curvature. |
| Operator splitting | Relative-error resolvent evaluations and inexact forward–backward and forward–backward–forward variants. |
| Variational inequalities | Brézis-type weak-sequential pseudomonotone existence and further constraint qualifications for KKT beyond convex Slater. Topological, weakly compact, and pairwise pseudomonotone coercive existence are covered in the [minimax guide](guides/MINIMAX.md). |
| Primal–dual methods | Acceleration on the dual side, adaptive steps, and broader linear-rate regimes. |
| Flows | Nonautonomous perturbations of maximal-monotone evolution, and EVI construction from infinite initial slope or for negative curvature. |
| Acceleration | Existence at the singular initial time and mesh convergence under the full original regularity hypotheses. |
| Dynamical systems | Spectral stability and quantitative robustness of invariant sets. |
| Stochastic approximation | High-probability bounds under weaker oracle assumptions and boundedness criteria for specific set-valued stochastic recursions. |
| Online learning | Optimistic FTRL with variation-dependent regret and further nonlinear regularizer examples. |
| Game dynamics | Poincaré recurrence for harmonic game dynamics and arbitrary-game best-response solution existence. |
| Cycling and optimism | Sharper constrained Popov estimates, rectangular singular decompositions and spectral rates, and further cycling examples. |

## Optimistic methods, games, and related dynamics

| Area | Machine-checked coverage | Remaining literature coverage |
|---|---|---|
| Optimistic methods | [Projected Popov](../OptimizationDynamics/Convergence/Popov/Projected.lean) gives norm convergence of both anchors and queries for a closed feasible set in a proper Hilbert space, a monotone Lipschitz field, a VI solution, and a constant step with `η L ≤ 1/8`. Strong monotonicity gives an explicit geometric energy bound. [Bilinear OGDA](../OptimizationDynamics/Convergence/Game/OptimisticRotation.lean) converges from matched nonzero initial conditions on the unit rotation mode exactly when `0 < η < 1/√3`, including the failure at equality. | Sharp constants and rates for the broader constrained literature, rectangular matrix cases, and stochastic variants. |
| Best response and fictitious play | [Best response](../OptimizationDynamics/Game/BestResponse.lean) characterizes mixed responses by their pure support. [Fictitious play](../OptimizationDynamics/Dynamics/FictitiousPlay.lean) includes the empirical recursion and the classical pointwise best-response inclusion. [Convergent empirical marginals](../OptimizationDynamics/Convergence/Game/FictitiousPlay.lean) have a Nash limit. For [finite exact-potential games](../OptimizationDynamics/Convergence/Game/PotentialFictitiousPlay.lean), every empirical cluster point is a Nash equilibrium. Along [absolutely continuous zero-sum best-response solutions](../OptimizationDynamics/Convergence/Game/ZeroSumBestResponse.lean), the saddle gap equals its initial value times `exp(-t)`. [Discrete matrix fictitious play](../OptimizationDynamics/Convergence/Game/MatrixFictitiousPlay.lean) drives the saddle gap to zero for simultaneous pure best responses with arbitrary ties. | Quantitative discrete rates and general continuous best-response solution existence. |
| Regularized games | [Logit](../OptimizationDynamics/Game/Logit.lean) proves Gibbs optimality, QRE–Nash equivalence, the regularized VI on positive profiles, and uniqueness under monotonicity. [Simultaneous logit iteration](../OptimizationDynamics/Convergence/Game/Logit.lean) gives existence and convergence when each temperature-scaled loss vector has a common Lipschitz constant below `1/2` on the feasible profiles. | Unconditional finite-game QRE existence and general smooth best-response flow convergence. |
| Control and certificates | [Feedback plants](../OptimizationDynamics/Dynamics/Feedback.lean) give the gradient, heavy-ball, and Nesterov update formulas. [Quadratic certificates](../OptimizationDynamics/Convergence/Feedback/Quadratic.lean) give geometric energy estimates and a weighted additive disturbance bound from a pointwise supply condition and a supplied quadratic inequality. | Dynamic IQC filters, spectral-radius stability, and explicit algorithm-specific certificates. |
| Interpolation and PEP | [Smooth convex interpolation](../OptimizationDynamics/Complexity/Interpolation/Smooth.lean) and [smooth strongly convex interpolation](../OptimizationDynamics/Complexity/Interpolation/StronglyConvex.lean) prove necessity and sufficiency for finite value-and-gradient data in a Hilbert space. The [smooth objective certificate](../OptimizationDynamics/Convergence/GradientDescent/Performance.lean) gives the exact `L R²/(4n+2)` bound at step `1/L`. At step `2/(L+μ)`, the [strongly convex distance certificate](../OptimizationDynamics/Convergence/GradientDescent/OptimalStep.lean) gives the sharp factor `((L−μ)/(L+μ))ⁿ`, attained by a one-dimensional quadratic. | Realization and rank constraints for arbitrary Gram variables, and sharp estimates for additional step sizes and methods. |
| First-order lower bounds | [Linear-span trajectories](../OptimizationDynamics/Oracle/LinearSpan.lean) have an information-propagation lemma. The [quadratic chain](../OptimizationDynamics/LowerBound/QuadraticChain.lean) is convex, has a checked coordinate derivative, and has a checked normalized bound `L R²/(8(n+1)²)` for every origin-started linear-span trajectory on a common smooth convex quadratic in dimension `n+1`. Its gradient is `L`-Lipschitz in the Euclidean norm and its minimizer has norm `R`. The [one-query lower bound](../OptimizationDynamics/LowerBound/OneQuery.lean) applies to any deterministic output rule on the smooth strongly convex class. | Multi-query unrestricted resisting oracles and lower bounds for nonsmooth and VI oracle classes. |
| Frank–Wolfe | [Constructed paths](guides/FRANK_WOLFE.md): Compact linear minima, canonical steps, exact segment line search and closed-form short steps. Shared calculus and scalar telescopes give inverse-linear objective and VI gap bounds, constructed minima and actual objective limits under convexity. Real normed spaces suffice without completeness or finite dimension. Canonical and line-search rates allow L=0; short-step rates require L>0. The minimizing variants also have monotone convergent nonconvex objective levels under the stated regularity. Decaying inexact linear oracles use the shared approximate-minimum interface and actual scheduled paths; objective and true VI gap bounds gain factor 1+δ, and compactness constructs an oracle family and minimizing limits. | Affine-invariant curvature refinements and away-step variants. |
| Nonconvex gradient methods | [Gradient descent](../OptimizationDynamics/Convergence/GradientDescent/Nonconvex.lean) gives square summability, a best-iterate `O(1/T)` squared-gradient bound, critical cluster points, and the PL objective factor `(1 − η μ)ⁿ`. [Constructed PL minima](guides/PL_QUADRATIC_GROWTH.md) adds finite-length convergence of the actual path to a global minimum and sharp metric quadratic growth on real Hilbert spaces without convexity. Closest minima are constructed for convex or finite-dimensional objectives; the convex converse needs no completeness. The [actual global flows](guides/GRADIENT_FLOWS.md) construct paths from Lipschitz data, stationary targets for exponential state convergence, and PL minima with exponential objective convergence from a global floor, including zero smoothness. | General local/maximal flow generation, global convergence beyond the stated PL/KL hypotheses, and stationarity lower bounds. |
| Nonconvex proximal backtracking | [Constructed proximal points and Armijo paths](guides/NONCONVEX_PROX.md): Positive parameters and proper lower-semicontinuous real-bounded-below objectives construct nonconvex proximal minima in proper normed groups. On proper real inner product spaces, actual globally Lipschitz gradients give finite backtracking, a uniform positive stepsize bound, and constructed infinite trajectories with uniform descent and actual new-iterate limiting subgradients. A finite start, compact composite sublevel, and local KL at critical points construct finite length and a critical limit; proximal minimality and lower semicontinuity prove subsequence energy continuity. | Broader local-gradient hypotheses and variable-parameter backtracking refinements. |
| Proximal alternating minimization | [Two-block proximal guide](guides/PROXIMAL_ALTERNATING.md): Both actual full-slice minimizers, infinite paths, max-norm sufficient decrease, and new-pair composite regular/limiting residuals are constructed. For lower-semicontinuous nonsmooth terms, a differentiable coupling with a uniformly bounded first-partial cross change, positive constant parameters, a compact initial sublevel, and local KL at critical points, the theorem derives cluster energy continuity and constructs a finite-length path and critical limit. | More than two blocks, variable parameters, and inertial extensions. |
| Exact coordinate minimization | [Coordinate guide](guides/BLOCK_COORDINATE.md): One compact initial feasible sublevel constructs finite-block exact cyclic paths, nonsmooth regular/limiting stationary clusters, and convex global-minimum clusters without slice uniqueness. Positive slice curvature and derivative regularity only on the initial sublevel derive sufficient decrease and actual gradient relative error. Intrinsic local KL constructs finite length and ordinary critical limits, with finite termination or geometric/polynomial objective and distance envelopes. Nonterminating coupled quadratic and quartic regressions exercise both rate regimes. No finite dimension or ambient completeness is required. | Coordinate-gradient variants, convex iteration complexity, constrained nonsmooth KL rates, and nonseparable nonsmooth extensions. |
| Kurdyka–Łojasiewicz | [Intrinsic KL](guides/SUBDIFF_KL.md) constructs a uniform norm-limiting inequality around nonempty compact constant finite level sets from pointwise local properties. Actual subgradients, sufficient decrease, standard new-iterate relative error, compact attraction, and energy convergence give finite length and a constructed critical limit on any real normed space, without completeness. Local power KL at a common exponent additionally gives the full finite/geometric/polynomial objective and distance-rate trichotomies. Compact-descent and proximal backtracking construct their cluster levels and critical limits. | Automatic KL for tame function classes and further inertial or multiblock paths. |
| Strict saddles | The [gradient map](../OptimizationDynamics/Dynamics/GradientDescent.lean) has critical fixed points for nonzero steps, derivative `I − η D`, and expansion of negative-Hessian eigendirections at positive steps. | Stable-manifold theory, nonlinear instability, and almost-sure avoidance. |
| Riemannian optimization | [Tangent-bundle gradients and retractions](../OptimizationDynamics/Geometry/Manifold/Gradient.lean) give uniqueness, the critical-point test, and the first-order pullback identity. The [retraction gradient bound](../OptimizationDynamics/Convergence/RiemannianGradient/Basic.lean) gives an `O(1/T)` best-iterate squared gradient bound. [Convex comparison segments](../OptimizationDynamics/Convergence/RiemannianGradient/Convex.lean) give an `O(1/n)` last-iterate objective bound when these segments reach a minimizer with uniformly bounded tangent length. The geodesic case takes exponential segments. | Construction of the exponential map, curvature comparison, gradient flow, and vector transport. |
| Randomized block gradients | [Randomized coordinate guide](guides/RANDOMIZED_COORDINATE.md): Actual sampled finite-block paths on existing PiLp products and product laws. Derived descent yields expected gradient-square summability, best expected O(1/T) residuals, PL geometric gaps, and convex O(1/n) gaps on bounded initial sublevels. Actual accelerated states with rational extrapolation and a derived Lyapunov estimate have O(1/n²) expected gaps without a radius bound. Actual monotone accelerated restarts use fresh disjoint epochs; convexity, block regularity and PL on complete blocks construct the needed minima. Every deterministic schedule has a derived product envelope, and a constructed fixed period halves expected gaps. A universal ruler schedule uses no PL input and has proved bucket counts, exact work and an eventual expected rate. Exact path and expectation regressions test sampling, momentum, acceptance, empty epochs and mixed schedules. | Adaptive sampling and history-dependent restart rules, composite coordinate steps, and sharper weighted-radius bounds. |
| Information geometry and evolutionary dynamics | [Categorical Fisher geometry](../OptimizationDynamics/Geometry/Simplex/Fisher.lean) identifies replicator as the unique Fisher gradient on the zero-mass tangent space, gives the score variance identity, and differentiates the softmax of a score path to recover the replicator ODE. | General coordinate invariance and Fisher metrics, simplex invariance from ODE hypotheses, potential-game Lyapunov convergence and other evolutionary families. |
| Finite optimal transport | [Finite transport](guides/FINITE_TRANSPORT.md) gives exact coupling feasibility, compact convex polytopes, arbitrary finite real-cost optima, zero-mass gluing, primal triangles and mass-scaled value perturbation. [Finite Kantorovich duality](guides/FINITE_KANTOROVICH.md) constructs attained original dual values for signed costs and all zero/empty cases, with exact gaps and complementary slackness. [Entropic transport](guides/ENTROPIC_TRANSPORT.md) constructs unique regularized optima, probability-mass bias bounds, a zero-regularization cost limit, and exact KL gaps with sufficient log-potential optimality. | Reverse Wasserstein convergence criteria, general measure-space strong duality, general measure entropy, further support-dependent potential necessity and general measure Sinkhorn convergence. |
| Wasserstein robust optimization | [Native finite robust duality](guides/WASSERSTEIN_ROBUST.md) constructs an actual worst-case probability, exact row-max potential and minimizing multiplier over the original W1 ball, with equality of attained values and native complementary slackness. Radius zero and zero source atoms are included; original two-point regressions compute exact costs, a worst-case value and selected multiplier. | Continuous-state/noncompact ambiguity sets, unbounded payoffs, other Wasserstein orders, statistical calibration and numerical guarantees. |
| Schrödinger path bridges | [Native finite path bridges](guides/SCHRODINGER_BRIDGES.md) construct a unique actual full-path native KL minimizer with prescribed native endpoint laws, actual endpoint density and native Pythagorean identity. Original positive Markov rows give derived stochastic Doob transitions and an identified native composition-product bridge, compared against all feasible path laws. | Infinite/general path spaces, zero-support reference and endpoints, continuous-time diffusion bridges, general multi-step Markov presentations and bridge algorithms. |
| Native measure variational inequalities | [General probability VIs](guides/GENERAL_MEASURE_VARIATIONAL_INEQUALITIES.md) construct solutions for arbitrary weak-to-uniform continuous fields over every native probability on compact metric Borel states, derive continuous interaction-kernel fields, pointwise/ae/attained-state optimality and strict measure-monotonicity full-law uniqueness. [Moment-energy VIs](guides/MEASURE_VARIATIONAL_INEQUALITIES.md) retain exact native energy gaps and feature-moment uniqueness. Infinite-state nonsymmetric interactions, a discontinuous-field failure and an identified native uniform solution test the hypotheses. | Noncompact states with coercivity or moment constraints, further feasible measure constraints, weaker field regularity and quantitative algorithms. |
| Measure coupling gluing and W1/W2 geometry | [Measure gluing](guides/WASSERSTEIN_GLUING.md) constructs finite standard-Borel joint laws and W1 triangles, including zero/empty cases. [The W1 metric](guides/WASSERSTEIN_ONE.md) proves separation, constructs a genuine finite-first-moment metric with original transport distances, basepoint isometries and Dirac embeddings, and proves its native probability projection weakly continuous. [W2 geometry](guides/WASSERSTEIN_TWO.md) has the actual square-root triangle, probability separation and second-moment metric with original squared cost, basepoint and Dirac isometries, a 1-Lipschitz derived W1 inclusion and a weakly continuous native probability projection. Real unbundled W1 triangle and separation require explicit extended-cost finiteness, with checked counterexamples. [W1](guides/WASSERSTEIN_ONE_COMPLETENESS.md) and [W2 completeness](guides/WASSERSTEIN_TWO_COMPLETENESS.md) construct actual limits and finite output moments on complete second-countable Borel metric states. | Reverse weak-plus-moment convergence criteria, general Wp geometry and strong duality; no general JKO existence or PDE limit is inferred. |
| Native real Gaussian Brenier transport | [Given native Gaussian endpoints](guides/GAUSSIAN_BRENIER.md) derive source absolute continuity, an actual continuous convex-gradient map to the original target, native Monge/Kantorovich attainment, exact original quadratic transport cost, full optimal-coupling uniqueness and almost-everywhere optimal-map uniqueness. Every original coupling's moments and integrability are derived; Dirac targets are allowed. Native reflected and independent competitors have computed strictly higher costs. | General absolutely continuous sources, arbitrary target laws, higher-dimensional Gaussian matrix transport and the general multidimensional Brenier theorem. |
| Actual finite Sinkhorn scaling | [Positive original scalings and actual alternating plans](guides/SINKHORN.md) derive factor existence, respective exact marginals, optimizer positivity and log potentials, entrywise geometric bounds and convergence of both actual intermediate plan sequences to the existing entropic optimizer. Positive equal finite masses and signed finite costs are allowed. | Zero supports, general measure kernels, extended costs, stabilized or inexact numerical updates and sharper constants. |
| General measure transport and potential energies | [Polish transport](guides/POLISH_TRANSPORT.md) proves weak compactness of fixed-marginal probability couplings, weak lower semicontinuity of actual extended nonnegative cost integrals, and constructed optimal couplings for every lower-semicontinuous cost on complete second-countable Borel metric states, including infinite values. Both original W1/W2 infima are attained. The same integral theorem proves weak lower semicontinuity and closed sublevels of actual extended potential energies. | Signed-cost and non-Polish extensions, strong duality, optimal maps, entropy, interaction energies, coercivity and general JKO existence. |
| Constructed W2 displacement curves | [Displacement geodesics](guides/DISPLACEMENT_GEODESICS.md) constructs actual affine push-forwards of proved optimal couplings on separable real Banach states, derives finite moments, endpoints, exact constant speed, native weak continuity and intrinsic rebasing. Actual extended nonnegative measurable convex potential integrals obey a derived displacement inequality; tests guard optimality and convexity with genuine counterexamples. | General geodesic-state constructions, entropy/interaction displacement convexity and JKO/PDE limits. The separate anchored Hilbert geometry is recorded below. |
| Wasserstein minimizing movements | [Quadratic transport cost](../OptimizationDynamics/Foundations/Probability/Wasserstein/Two.lean) reuses the coupling API and is finite for probabilities with finite second moments. [JKO](../OptimizationDynamics/Dynamics/OptimalTransport/JKO.lean) gives a variational step for a supplied finite energy, exact energy decrease, and a constant-step summed-cost bound. [The metric bridge](../OptimizationDynamics/Dynamics/OptimalTransport/Metric.lean) identifies its exact penalty and entire feasible set with the constructed W2 metric domain. [Actual anchored Hilbert W2 geometry](guides/ANCHORED_WASSERSTEIN.md) supplies the squared-distance defect, finite-potential domain convexity and the original-step discrete EVI. [Constructed potential JKO steps](guides/POTENTIAL_JKO.md) are actual unique minimizers for continuous nonnegative convex potentials with a quadratic upper bound, with derived integrability and actual prox push-forward laws. [Extended potential JKO](guides/EXTENDED_JKO.md) constructs unique actual extended-energy minimizers for continuous nonnegative convex real potentials with arbitrary growth, including infinite-energy inputs. | Hard point-potential domains, signed and entropy/interaction free energies, broader nonconvex minimizer existence, continuum limits and Fokker–Planck identification. |
| First-order real mean-field PDEs and master values | [Original L² controls and native P2 populations](guides/FIRST_ORDER_MEAN_FIELD_GAMES.md) construct unique original control states and optima, actual controlled population laws, W2 continuity, coupled HJB–weak-Fokker–Planck verification and an attained first-order master value with its coherent native Lions derivative. Native changing-law, kinetic-cost and Schwartz-test calculations check the scope. | Nonzero diffusion, nonlinear or multidimensional games, running population coupling, general common-noise PDE/master systems, higher Lions derivatives, master uniqueness and stochastic learning. |
| Original common-noise mean-field games | [Actual conditional populations and progressive best responses](guides/COMMON_NOISE_MEAN_FIELD_GAMES.md) construct native P2 population kernels from original canonical Wiener and initial-state probability, identify conditional state laws given the full common history, construct original progressive controls and physical integral states, and prove an attained expected minimum against every original finite-cost feasible deviation. The resulting coupled equilibrium has almost-sure optimal-control and full-horizon state uniqueness for its fixed population. Native random-law, Gaussian-mean and original-cost calculations check the scope. | General stochastic HJB/forward SPDEs, common-noise master equations, idiosyncratic diffusion, nonlinear or multidimensional games, running couplings, general equilibrium uniqueness, additional private randomization and finite-player limits. |
| Discounted mean-field quartic mirror descent | [Original occupancy mirror updates](guides/MEAN_FIELD_MIRROR_DESCENT.md) construct actual constrained quartic prox steps from the original discounted flow polytope, preserve feasibility and population mass, and reconstruct exact realizing policies. Convex original potential and Lipschitz original frozen costs give actual `O(1/n)` potential error and `O(1/√n)` last-iterate bounds against every original full-history representative-agent deviation, with objective convergence to a constructed equilibrium value. Native controlled-game calculations identify the first update, policy, positive deviation and value limit. | Nonpotential, nonsmooth or stochastic learning, population-dependent transitions, intrinsic measure geometry, continuous-state/PDE learning, physical-time population evolution and policy convergence. |
| Interacting Gaussian particles and chaos | [Original mean-feedback particles](guides/GAUSSIAN_PARTICLE_CHAOS.md) use the actual native empirical probability, product Gaussian initial population and fresh Gaussian noises. Exact kernel intertwining derives every original native particle marginal, its common-shift mixture and distinct-particle covariance. The original nonlinear population law stays Gaussian. Strict feedback gives uniform-time `O(N⁻¹ᐟ²)` W1 error in the product maximum metric and native weak fixed-coordinate chaos along every time schedule. | General state feedback, nonlinear or controlled interactions, nonstationary or non-Gaussian initial populations, continuous time, path-space chaos, empirical-law concentration and finite-player deviation guarantees. |
| Discrete McKean–Vlasov dynamics | [Actual law-dependent updates](guides/MCKEAN_VLASOV.md) derive finite next moments and nonlinear W1 sensitivity from original point updates and one anchor noise moment. Native Ionescu–Tulcea constructs self-consistent infinite paths with the original full-history next-state kernels. Strict combined sensitivity and proved W1 completeness construct a unique nonlinear stationary P1 law, original geometric W1 bounds and native weak convergence of actual sampled laws. Gaussian mean feedback and a unit-sensitivity failure test the exact scope. | Continuous-time SDE/PDE dynamics, weaker regularity, controlled equilibria, general interacting approximations beyond the separate Gaussian mean-feedback case, derivatives of these nonlinear law dynamics and general nonlinear common-noise population laws. |
| Real law lifts and Lions derivatives | [Actual native L² laws](guides/LIONS_DERIVATIVES.md) construct every real P2 law, prove a one-Lipschitz law map into W2 and derive coherent original mean, second-moment and variance derivatives with almost-everywhere uniqueness, sum and chain rules. Actual push-forward paths have a W2 displacement bound and scalar directional derivative. | Vector/Hilbert states, higher and intrinsic calculus, a fixed atomless-reference equivalence, nonlinear law-evolution derivatives and master/common-noise systems. |
| Law-dependent finite mean-field games | [Original continuous costs and stochastic transition rows](guides/LAW_DEPENDENT_MFG.md) construct a self-consistent normalized discounted population, optimal occupancy and actual policy beating every frozen-population full-history deviation. Native Bellman continuity and the closed response graph are proved from original data. | General measurable and continuous-time/PDE games, dynamic population paths, finite-player approximation, potential/planner and learning extensions. |
| Native finite-population approximation | [Original empirical pairwise games](guides/FINITE_POPULATION_APPROXIMATION.md) construct a native kernel-VI law giving actual mixed approximate Nash profiles for all positive finite sizes, with exact self-interaction correction and error `4‖k‖/N`. Actual empirical continuous observables have mean squared error `Varμ(f)/N`, native Chebyshev bounds and deviation probabilities tending to zero. A weighted diagonal game has a strictly profitable `1/(3N)` deviation. | General controlled and nonlinear population games, common noise, interacting approximation beyond the separate Gaussian mean-feedback case, uniform empirical metric concentration and stronger empirical convergence. |
| Finite potential games and planning | [Actual scalar potentials and social objectives](guides/FINITE_POTENTIAL_GAMES.md) have computed derivatives, constructed minimizing occupancies and stationary policies, full-history representative-agent guarantees, convex optimization–equilibrium equivalences, non-strict monotonicity, and the derived planner externality correction. | Potential and planner optimization with population-dependent dynamics, time-dependent/PDE and continuous-state potential/control formulations, and finite-player approximation. |
| Wasserstein barycenters | [Actual compact-state barycenters](guides/WASSERSTEIN_BARYCENTERS.md) constructs a finite-objective minimum over the entire original second-moment measure domain and an actual weighted squared-W2-distance minimum, from original finite weights and probability targets. Zero weights and empty target families are included. | Noncompact-state existence, uniqueness, structural characterization, stability and approximation algorithms. |
| Coercive weak PDE control | [Constructed variational control](guides/P2_FORMALIZATION.md) gives weak state and transposed adjoint solvers, actual control-to-state and reduced derivatives, necessary and sufficient control optimality, unique regularized optima on closed convex Hilbert control sets, Galerkin orthogonality and Céa best approximation, and optimal-control perturbation bounds. [Galerkin optimization](guides/GALERKIN_OPTIMIZATION.md) constructs actual projected-gradient paths and their optima with rate and prefactor independent of the trial space, from original weak problem data. | Further Sobolev and boundary realizations, evolution equations, state constraints, finite-element rates, coordinate norms and inexact optimization solves, and shape/topology optimization. |
| Concrete whole-space Sobolev control | [Actual H² elliptic states and controls](guides/SOBOLEV_ELLIPTIC_CONTROL.md) identify `I-(2π)⁻²Δ` with the native Bessel potential, construct H² states from complex L² loads and prove uniqueness among all tempered distributions. The original feasible-pair H² tracking cost has a derived reduced derivative, control VI and constructed unique optimum on nonempty closed convex real Hilbert control sets. An interval load gives distinct actual states and active constrained optima. | Bounded-domain H¹ formulations, traces, boundary controls, physical L² tracking and concrete PDE adjoints, evolution equations, pointwise state constraints and concrete finite elements. |
| Physical Sobolev state constraints | [Actual H² state moments and complementary multipliers](guides/SOBOLEV_STATE_CONSTRAINTS.md) compute the physical observations from original Schwartz tests and PDE data, construct a unique original feasible-pair optimum with positive regularization, and construct finite nonnegative complementary multipliers under strict physical feasibility. Native active, inactive, infeasible, empty and redundant constraints test the scope. | Pointwise and bounded-domain state constraints, physical L² tracking, PDE adjoint multipliers and infinite-dimensional constraint multipliers. |
| Physical interval shape optimization | [Original moving Poisson domains](guides/INTERVAL_SHAPE_OPTIMIZATION.md) have constructed classical states, uniqueness throughout the physical interval, original domain-integral tracking costs, actual domain deformations, native material/Eulerian state derivatives and differentiated moving-boundary PDE data. The derived exact cost gap constructs an actual optimal shape and compares against every original classical feasible pair, with unique optimal length. | General or multidimensional shapes, weak Sobolev states and traces, general shape compactness/existence, adjoint/Hadamard sensitivity, nonlinear PDEs, algorithms and topology/material design. |
| Langevin | [Synchronous ULA](../OptimizationDynamics/Convergence/Langevin/Synchronous.lean) couples two Euler recursions with the same increments and bounds their squared separation by `(1 − 2hμ + h²L²)ⁿ` times the initial separation. The [Euler scheme](../OptimizationDynamics/Dynamics/Langevin.lean) recovers gradient descent when the increments vanish. | Gaussian sampling models, invariant measures, the SDE, and discretization bias. |
| Bandits | [EXP3](../OptimizationDynamics/Convergence/OnlineLearning/Exp3.lean) proves the expected regret bound `log(K)/η + η T K/2` through the actual history-indexed finite sampling tree for nonanticipating losses in `[0,1]`. | High-probability adversarial regret, stochastic-bandit UCB, and Thompson sampling. |
| Distributed consensus | [Consensus](../OptimizationDynamics/Convergence/Consensus/Geometric.lean) gives arithmetic-average conservation for doubly stochastic matrices and a supremum-norm factor `(1 − Kδ)ⁿ` when every entry is at least `δ`. | Time-varying mixing conditions, gradient tracking, and decentralized optimization. |
| Newton | [Newton iteration](../OptimizationDynamics/Convergence/Newton/Local.lean) for an equation with an invertible Lipschitz derivative and a uniform inverse bound has an invariant closed ball and a scaled error bound with exponent `2ⁿ`. | Damped globalization, Newton flow, and self-concordant, primal–dual, and cubic-regularization methods. |
