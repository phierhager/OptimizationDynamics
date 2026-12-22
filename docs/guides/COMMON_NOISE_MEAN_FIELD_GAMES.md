# A constructed original common-noise mean-field equilibrium

[The common-noise development](../../OptimizationDynamics/Game/MeanField/CommonNoiseLinearQuadratic.lean)
uses the [constructed native Wiener probability](../../OptimizationDynamics/Probability/BrownianMotion.lean)
and the [original finite-horizon control problem](FIRST_ORDER_MEAN_FIELD_GAMES.md).
The original sample space is the product of canonical continuous Wiener paths
and an independent private initial state with arbitrary native real P2 law `μ₀`.
Write `m₀=mean μ₀`, `c≥0`, `T≥0`, `σ∈ℝ` and `p₀=c/(1+cT)`.

The original dynamics and cost are

`Y_t = v + ∫₀ᵗ a_s ds + σW_t`,

`J(a,Y;m)=½∫₀ᵀ a_s² ds + c/2 (Y_T-mean m_T)²`.

The terminal conditional population is held fixed in each representative-agent
deviation. There is no idiosyncratic diffusion or additional private random signal.
The individual information contains the private initial state and the full
common Wiener history. The common information contains only that Wiener history.

## Actual conditional populations

The constructed control and physical state are

`a*(v)=-p₀(v-m₀)`,

`X_t(v,ω)=v-tp₀(v-m₀)+σW_t(ω)`.

Actual native L² variables on the original initial probability construct
`m_t(ω)=(X_t(·,ω))#μ₀` in the native P2 law domain. Original push-forward identities
and finite second moments are derived. No conditional law, population curve,
Brownian process or Wiener probability is supplied as a hypothesis.

[The product conditional-expectation theorem](../../OptimizationDynamics/Probability/ConditionalProduct.lean)
uses native Fubini and uniqueness of conditional expectation. For every integrable
function jointly measurable for a first-factor sub-sigma-algebra and the second
factor, it derives the original conditional expectation as the second-factor
integral. Applying this to the physical state gives, for every bounded Borel
real test `φ`,

`∫φ dm_t = E[φ(X_t) | full common information at t]`.

Conditioning uses the **full original natural filtration**, rather than just the
single coordinate `W_t`. Borel-set measurability also constructs `m_t` as a native
Markov kernel from that common-history measurable space. Each output already
has its derived native finite second moment.

The actual conditional mean is `m₀+σW_t`. Its unbounded conditional-expectation
identity uses derived initial P2 integrability and native Wiener integrability.
For `σ=1`, the centered conditional mean has the actual native Gaussian law
`N(0,t)` under the original Wiener probability.

The original Wiener coordinate satisfies `W₀=0` almost surely. Thus the initial
population is `μ₀` almost surely. The ambient space includes continuous paths
with nonzero value at zero, so an initial-law identity at every ambient path
would be false for this version of the conditional population.

## Original stochastic admissibility and physical states

Random controls take values in the existing native L² space for Lebesgue measure
restricted to `[0,T]`. `HasProgressiveRealization` requires an actual strongly
progressive real time process representing those classes, almost surely in the
original joint probability and almost everywhere in physical time. This does
not assert pointwise equality of arbitrary native L² representatives.

`FeasiblePair` requires that original control realization, a strongly progressive
physical state, and the original additive controlled Wiener integral equation at
every horizon time on one event of probability one. The private initial condition
is derived almost surely from the actual Wiener initial condition.

The explicit original control and physical state are strongly adapted and have
continuous time paths, giving native strong progressivity. Their native classes
and original integral dynamics are identified throughout `[0,T]`. Removing the
common Wiener displacement leaves a native absolutely continuous drift primitive
with derivative equal to the original time control almost everywhere in the
physical interior. No derivative of a Wiener path is asserted.

## Attained original expected optimum and equilibrium

The terminal conditional mean is derived as `m₀+σW_T`. Consequently common noise
cancels from the original terminal tracking error for **every** native time-control
class, including every original progressive feasible deviation. The original
noisy cost equals the existing original finite-horizon L² control cost.

The existing tracking expansion gives the actual pathwise gap

`J(a)-V(v)=c/2 [∫(a-a*)]² + ½‖a-a*‖²_L²`,

`V(v)=c/[2(1+cT)] (v-m₀)²`.

The constructed original progressive pair attains this value. Native P2 moments
derive its finite expected original cost. Native integration proves expected
minimality against **every original progressive feasible control–state pair with
finite expected original cost**, with the constructed conditional population held
fixed. Finite expected cost is an admissibility condition; an optimizer, value,
normal equation or optimality certificate is not an input.

For that fixed population, a finite-cost feasible pair attains the expected
minimum exactly when its native L² control classes equal the constructed optimum
almost surely. Its original state then equals the constructed optimal state at
every physical time on one event of probability one. This is not uniqueness of
all common-noise mean-field equilibria.

`exists_common_noise_equilibrium` constructs the actual conditional population,
original progressive controls and physical state together, with initial-law
consistency, native full-common-history conditional-law identities, original
feasibility, finite attained expected cost and all-feasible-deviation verification.

## Independent native checks and limitations

[Regressions](../../OptimizationDynamicsTest/Transport/CommonNoiseMeanField.lean) use
`μ₀=½δ₁+½δ₃`, `c=T=σ=1`. The actual conditional atoms at time `1/2` are
`5/4+W_{1/2}` and `11/4+W_{1/2}`, with variance `9/16`; at time one they are
`3/2+W₁` and `5/2+W₁`, with variance `1/4`. Native Gaussian singleton masses show
that replacing the conditional mean by the constant two is wrong with probability
one, while the original unconditional state mean is two.

The actual original expected optimum is `1/4`. A constructed feasible zero-control
competitor has original expected cost `1/2`. Native Borel-indicator conditional
expectations agree with the actual population kernel, whose version has distinct
computed values on continuous zero and linear paths. Zero common-noise amplitude
recovers the full original deterministic native P2 population. Zero terminal
weight and duration are checked. A continuous path with nonzero initial value
rejects a false pointwise initial-population identity outside the Wiener null set.

All 36 public proofs carry folklore provenance, and all 49 declarations have
pinned contracts, including twelve indexed headlines. The potential contribution
is reusable machine-checked integration of original canonical Wiener probability,
native conditional P2 populations, progressive stochastic admissibility and
all-original-control verification. No mathematical novelty, priority, human
review or first-formalization claim is made.

Entry 20.23 is **Partial** at this real additive common-noise, terminal-mean
quadratic scope. General stochastic HJB or forward SPDEs, common-noise master
equations, higher measure derivatives, idiosyncratic diffusion, nonlinear or
multidimensional games, running population couplings, general equilibrium
uniqueness, additional private randomization and finite-player limits remain.
Some supporting identities allow weaker hypotheses or algebraic extensions;
the exact Lean types and original physical horizon govern each result's scope.
