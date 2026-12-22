# Constructed first-order mean-field games and master values

[The original control problem](../../OptimizationDynamics/OptimalControl/MeanFieldLinearQuadratic.lean)
and [the mean-field construction](../../OptimizationDynamics/Game/MeanField/FirstOrderLinearQuadratic.lean)
use real states and actions, a finite horizon `T ≥ 0`, a terminal weight `c ≥ 0`,
and an arbitrary native real P2 initial probability `μ₀`. No compact state space,
initial density or Gaussian law is required.

An agent with initial state `x` chooses any native real L² time control on `[0,T]`.
Its original physical dynamics and cost are

`y′(s) = a(s)`, `y(0)=x`,

`J(a,y; μ_T) = ½ ∫₀ᵀ a(s)² ds + c/2 (y(T) - mean μ_T)²`.

The terminal population law is held fixed in each representative-agent deviation.
The constructed population is then proved to be the actual law of its own
optimal controlled states. Controls here are deterministic time controls
conditional on the initial state. The [common-noise extension](COMMON_NOISE_MEAN_FIELD_GAMES.md)
constructs actual conditional populations and a progressive equilibrium for
additive Wiener noise and the same terminal-mean coupling.

## Original states and attained control values

For each remaining duration `h ≥ 0`, `Control h` is the native L² space for
Lebesgue measure restricted to `[0,h]`. Its actual temporal integral is a bounded
linear functional, constructed as native pairing with the constant-one control.
This is an integral: the restricted time measure has mass `h`.

Every original control constructs the physical state

`trajectory(h,x,a,s) = x + ∫₀ˢ a(r) dr`.

Native interval integrability gives absolute continuity and the original ODE
almost everywhere. Every absolutely continuous competitor with that ODE and
initial state equals the constructed state throughout the physical interval.
Consequently the cost comparisons include every such original physical state.

For a prescribed terminal mean `m`, define

`p(c,h) = c/(1+ch)`,

`V(c,h,x,m) = p(c,h)/2 (x-m)²`,

`a*(s) = -p(c,h)(x-m)`.

The original integrated cost is identified with the existing quadratic-tracking
functional, using the computed observation `sqrt(c) ∫a` and unit kinetic
regularization. Its native adjoint gradient is computed at the actual constant
control. The existing exact tracking expansion proves, for **every** native
L² time control,

`J(a)-V = c/2 [∫(a-a*)]² + ½ ‖a-a*‖²_L²`.

Thus `V` is the actual attained least cost, and the native optimal control is
unique. No optimizer, state solver, normal equation or value certificate is an
input. Zero terminal weight and zero duration are included; uniqueness concerns
the native L² control class.

The original pointwise Hamiltonian `a²/2 + q a` has computed gap `(a+q)²/2`
above its attained minimum `-q²/2`. Native derivatives of the actual value prove
HJB both in this original action-infimum form and its evaluated quadratic form.

## Actual population and coupled PDE verification

Write `m₀=mean μ₀` and `p₀=c/(1+cT)`. The original optimal states are

`Φ_t(x) = x - t p₀(x-m₀)`.

A native L² initial-state variable and its centered velocity construct
`μ_t = (Φ_t)#μ₀` in the existing P2 law domain. The actual push-forward identity,
initial law and finite second moments are derived. Native integration proves
`mean μ_t=m₀`; native law-map geometry gives W2 Lipschitz continuity with the
constructed L² velocity norm. A supplied population curve or marginal-law
certificate is unnecessary.

The current-law feedback is

`b(t,x,μ) = -p(c,T-t)(x-mean μ)`.

Along every actual original state it equals the constructed optimal velocity.
Actual native continuation controls remain optimal at each remaining horizon.
The actual value `u(t,x)=V(c,T-t,x,m₀)` satisfies

`∂_t u - ½ (∂_x u)² = 0`,

`u(T,x)=c/2 (x-mean μ_T)²`.

For **every real Schwartz test** `ψ`, the constructed original population has

`d/dt ∫ψ dμ_t = ∫ψ′(x) b(t,x,μ_t) dμ_t`.

This is weak Fokker–Planck identification with zero diffusion. Differentiation
under the original initial-law integral uses a bound derived from the native
Schwartz derivative seminorm and the integrable centered initial state. The
native P2 moment hypothesis supplies integrability. The push-forward and actual
feedback identities convert that derivative to the original current-population
weak equation.

`exists_coupled_equilibrium` constructs the value, native population curve and
original L² controls together. Its conclusions include the initial law, actual
controlled-state marginals, HJB, terminal population coupling, the weak forward
equation with feedback `-∂_x u`, actual own-population cost attainment, and
comparison against **every original L² deviation and admissible absolutely
continuous physical state**. No coupled solution or verification inequality is
assumed. The physical time interval is `[0,T]`; the definitions also provide the
extensions used by the native derivative statements.

## Actual first-order master value

For every current native real P2 law `μ`, the constructed value is

`U(t,x,μ) = p(c,T-t)/2 (x-mean μ)²`.

It is the attained least cost of the original remaining-horizon L² control
problem. Starting the population construction from this current law preserves
its mean, so the original terminal mean is consistent.

The existing coherent native Lions calculus computes

`D_μ U(t,x,μ)(v) = -p(c,T-t)(x-mean μ)`.

This spatial law derivative is constant in `v`. Its proof uses actual Fréchet
law-lift derivatives in every native L² realization covered by the existing
contract, including atomic sample spaces in `Type`. The actual centered feedback
has zero population integral, so the original master transport integral is zero.
The actual value and coherent derivative solve

`∂_t U - ½ (∂_x U)² + ∫D_μU(v) b(t,v,μ) dμ(v) = 0`,

with the original population-mean terminal coupling. Evaluating the master value
along the actual population agrees with the constructed equilibrium value.

## Independent original-data calculations

[The native regression](../../OptimizationDynamicsTest/Transport/FirstOrderMeanField.lean)
starts with `μ₀=½δ₁+½δ₃`, `c=T=1`. Its mean is two and variance is one.
The original actual laws have atoms `1+t/2` and `3-t/2`. At time `1/2` the atoms
are `5/4` and `11/4`, and the actual second moment is `73/16`. The terminal
variance is `1/4`, and the original native terminal population differs from the
initial law.

The actual optimal controls at the two initial atoms are `1/2` and `-1/2`.
Their original attained costs are `1/4`. The control from state one has actual
state `5/4` at time `1/2`. A native ramp control `a(s)=s` has temporal integral
`1/2`, squared L² norm `1/3` and the same terminal state `3/2`, but costs `7/24`.
Its actual original kinetic cost gap is `1/24`; its intermediate state is `9/8`.
These quantities are computed from original Lebesgue integrals.

A native smooth bump with inner radius four and outer radius five constructs
the actual Schwartz test `ψ(v)=v² bump(v)`. Its computed value integral is
`73/16` and its native weak forward derivative is `-3/4` at time `1/2`.
At that time and state four, the actual value is `4/3`, its spatial derivative
is `4/3`, and its time derivative is `8/9`. The actual Lions derivative is the
constant `-4/3`. An extra spatial factor produces a master transport term `1/2`,
and native almost-everywhere derivative uniqueness rules it out. Zero terminal
weight and zero remaining duration have separate native checks.

## Provenance and remaining scope

The arguments are classical linear-quadratic control, characteristics and
first-order mean-field/master verification. They reuse the existing quadratic
tracking expansion, native temporal integration and absolute-continuity FTC,
constructed native P2 law geometry, coherent scalar Lions chain rule and native
differentiation under the integral. Mathlib remains pinned at
`d13f23b723b8a846827a245b89c10fc7d3f11612`. The potential contribution is reusable
formal integration of original controls, physical states, actual population
laws and measure-differentiated PDE values. Mathematical novelty, priority and
first formalization are not claimed. No external novelty survey or human
novelty review is asserted.

Entries 20.11, 20.22 and 23.17 are **Partial** at this real, finite-horizon,
terminal-mean, zero-diffusion scope. Nonzero diffusion and identification from
stochastic dynamics or variational Wasserstein gradient flows, nonlinear or
multidimensional games, running population couplings, general common-noise PDE
systems, general PDE regularity, higher Lions calculus, master uniqueness,
finite-player approximation and stochastic learning remain separate developments.
