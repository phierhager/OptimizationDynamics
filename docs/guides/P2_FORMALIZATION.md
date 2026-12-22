# P2 formalization: scope, dependencies, and results

This work covers the 64 objectives in sections 20, 23, and 24 of
[the research program](../RESEARCH_PROGRAM.md). Section 23 has combined P1/P2 priority;
its entire transport and measure-optimization scope is included here. An assessed
missing theorem is **Open**. **Partial** records an actual restricted theorem or
an explicitly conditional interface; neither means that the full objective is done.
The audited P2 snapshot has 64 Checked, 0 Partial and 0 Open entries. The Checked
gluing, optimal-plan and native measure-VI entries have their finite standard-Borel,
probability/Polish cost and compact metric continuous-field scopes recorded in their evidence.

## Foundations and provenance

- The initial coercive-control development extends mathematical snapshot
  `6bf23f2eec93709c2a2819d1e09fcb9e0f842933`.
- Lean: `v4.34.1`; mathlib: `d13f23b723b8a846827a245b89c10fc7d3f11612`.
- Proofs reuse the existing continuous dual, coercivity, variational inequality,
  simplex, occupancy, transport, and metric-flow definitions. Integrated upstream
  results and their exact revisions are recorded below.
- Permanent theorem identities and immutable proof revisions are maintained in
  the [result registry](../RESULT_REGISTRY.md). Provenance tags record sources;
  they do not establish mathematical originality or authorize archival publication.

## Milestone 1: coercive weak control and Galerkin approximation

The new modules construct mathematical objects from their original data:

| Module | Proved scope |
| --- | --- |
| [Variational](../../OptimizationDynamics/PDE/Elliptic/Variational.lean) | A continuous linear state solver for every continuous-dual load, uniqueness, inverse-coercivity stability, a constructed transposed solver, and state–adjoint duality for nonsymmetric coercive bounded forms. |
| [Galerkin](../../OptimizationDynamics/PDE/Elliptic/Galerkin.lean) | An actual discrete solver on every complete linear trial space, Galerkin orthogonality, and Céa's estimate `‖y-yh‖ ≤ (‖a‖/c) ‖y-w‖`, with the same coercivity constant and no symmetry assumption. |
| [LinearQuadratic](../../OptimizationDynamics/OptimalControl/LinearQuadratic.lean) | An actual tracking derivative, exact quadratic remainder, minimum–VI equivalence, constructed unique minima on nonempty closed convex control sets for positive regularization, and optimal-control perturbation bounds. |
| [Elliptic control](../../OptimizationDynamics/OptimalControl/Elliptic.lean) | An affine state map with nonzero forcing, its Fréchet derivative and stability, the actual weak adjoint, the reduced derivative, the necessary and sufficient state–adjoint variational inequality, and an attained unique admissible optimum. |

The state space is a real Hilbert space, the form is bounded and coercive, the
control load is a bounded map into the continuous dual, and observations are
bounded linear maps into a real Hilbert space. These assumptions construct the
solutions; no inverse, trajectory, optimizer, or derivative witness is supplied.
The admissible control set may be unbounded and infinite dimensional.

This is abstract coercive variational control. No Sobolev space, Poincaré
inequality, domain trace, elliptic differential identification, concrete boundary
control, finite-element approximation rate, state constraint, or parabolic or
hyperbolic state equation is claimed. Trial-space-independent Céa constants alone
do not establish mesh-independent convergence of an optimization algorithm.

[Regressions](../../OptimizationDynamicsTest/OptimalControl/EllipticControl.lean) check nonzero forcing,
an active scalar upper control constraint, the reduced derivative there, distinct
state and adjoint solutions for a nonsymmetric coercive form, the zero trial
space, and failure of general uniqueness without positive regularization.

All headline theorems use `@[folklore]`: these are standard variational and
quadratic-control facts, not original research claims. The reused existence
proof is mathlib's `Analysis/InnerProductSpace/LaxMilgram.lean` at the revision
above. Optimization existence reuses this repository's
`VI.existsUnique_isVISolution_of_isStronglyMonotoneOn`. Public contracts are pinned
and names are indexed in the existing provenance system.

## Milestone 2: finite potential games and social planning

[The finite potential guide](FINITE_POTENTIAL_GAMES.md) records two new modules
and nine pinned headlines. The actual scalar potential has a computed derivative
in the existing occupancy API. Global potential minima give equilibria without
convexity; convexity gives the reverse implication and non-strict Lasry–Lions
monotonicity. Compactness constructs a minimizing occupancy, an actual policy,
and its frozen full-history deviation guarantee without requiring a continuous
coupling. Social planning differentiates the actual aggregate cost, derives its
externality correction, and constructs social optima and corrected-game equilibria.
Tests separate equilibrium, potential minimum and planner optimum, including a
nonconvex equilibrium which is not a potential minimum.

The original transition, occupancy, MDP, policy, equilibrium and VI definitions
are unchanged. Population-dependent dynamics and general measure/PDE potential
and planning results remain open; the ledger retains Partial status.

## Milestone 3: finite transport attainment and gluing

[The finite transport guide](FINITE_TRANSPORT.md) records nine pinned headlines
using the original coupling and cost definitions. Feasibility is characterized by
nonnegative equal total masses, including zero mass. A compact convex coupling
polytope constructs an optimal plan for any real cost matrix. The explicit joint
gluing array retains both prescribed pair marginals even at zero intermediate
mass. Its endpoint coupling and constructed optimal leg plans give a finite
primal-cost triangle; cost perturbations give mass-scaled value stability.
Tests include rectangular nonuniform marginals, negative costs, zero mass,
zero columns, empty types and a concrete failure without feasibility.

The measure-space gluing extension is recorded in milestone 5. Probability/Polish
optimal-plan existence for extended nonnegative lower-semicontinuous costs is
recorded in milestone 9.
The real-array triangle does not complete the general Wasserstein metric theory,
and none of these theorems supplies strong duality or Sinkhorn convergence.

## Milestone 4: actual finite entropic minimizers

[The entropic transport guide](ENTROPIC_TRANSPORT.md) records seven folklore
headlines and the pinned optimizer contracts. The existing negative entropy of
the uncurried plan is continuous and strictly convex on the coupling polytope,
so compactness constructs a unique minimizer for positive regularization and
arbitrary equal finite masses. Zero marginal entries and empty types are allowed.
For probability mass, the actual plan's linear-cost bias is at most
`ε * log(card (α × β))`; any positive sequence tending to zero gives convergence
of its linear costs to the attained unregularized value. Additive log potentials
give an exact relative-entropy gap and sufficient optimality for positive plans.

Tests identify a nonuniform actual optimizer with negative costs and a strictly
positive unregularized gap, exhibit two distinct feasible minima at `ε = 0`, and
check zero columns, rectangular marginals, zero mass and an explicit parameter
sequence. Milestone 25 separately supplies positive finite scaling, optimizer
positivity/log potentials and actual Sinkhorn convergence. Further support-dependent
potential theory and general measure entropy remain. The ledger records finite
entropic transport as Partial; the parameter limit alone is not scaling convergence.

## Milestone 5: measure gluing and extended W1 triangles

[The measure gluing guide](WASSERSTEIN_GLUING.md) records four folklore headlines
and five supporting contracts. Native standard-Borel disintegration constructs
a joint measure with both prescribed pair marginals for finite compatible
couplings. Only the final space needs a standard Borel structure. The existence
theorem includes zero mass and empty spaces, without a supplied joint law or
conditional kernel. Endpoint marginalization transfers measurable extended
nonnegative triangular costs.

The existing extended W1 infimum now has a triangle inequality on second-countable
pseudo-extended metric spaces with measurable opens and standard Borel structure;
the first two marginals are finite. No optimal-plan or finite-cost hypothesis is
needed. The real form requires finite extended leg costs, with a checked
counterexample if they are omitted. Tests calculate actual Dirac joints and
prove mass one and both deterministic pair relations over a continuous uniform law.
The canonical finite standard-Borel gluing objective 23.02 is Checked. W1
separation and its metric domain are recorded in milestone 6, the extended W2
triangle in milestone 7 and its second-moment metric domain in milestone 8.
W1 and W2 completeness are proved in milestones 21–22.
Probability/Polish optimal-plan attainment is recorded in milestone 9.

## Milestone 6: separation and the finite-first-moment W1 metric

[The W1 metric guide](WASSERSTEIN_ONE.md) records six folklore headlines and
nine supporting contracts. The existing extended cost separates Borel
probabilities on pseudo-extended metric spaces without moment or countability
hypotheses. Native Portmanteau and uniqueness of weak probability limits reuse
the existing easy KR bound. The real form explicitly requires finite extended
cost; distinct infinite-distance Dirac probabilities refute the unconditional form.
An actual constant-map coupling to a Dirac attains the exact first-moment cost.

`WassersteinOneProbability o` stores a native probability and a finite first
moment. Proved gluing and separation construct its actual W1 metric on
second-countable standard-Borel metric settings. Public contracts identify both
distances with the original transport costs. Basepoint changes construct
isometric equivalences, actual Diracs embed isometrically, and the native
probability projection is weakly continuous. Tests calculate a two-atom distance,
retain it after rebasing, prove an unbounded Dirac image, and instantiate the
metric over incomplete `ℚ`. The second-moment W2 metric is recorded in milestone
8 and probability/Polish optimal plans in milestone 9. W1 completeness is proved
in milestone 21 and W2 completeness in milestone 22; convergence
criteria remain open, so 23.01 remains Partial.

## Milestone 7: extended W2 geometry and comparison

[The W2 guide](WASSERSTEIN_TWO.md) records four folklore headlines and eleven
supporting contracts. The canonical extended W2 distance is exactly the square
root of the existing squared transport cost. Constructed finite measure gluing,
native L2 Minkowski and preservation of infima give its actual triangle on
second-countable standard-Borel pseudo-metric settings, without optimal plans,
finite costs or equal-mass assumptions. Probability Lp comparison gives W1 ≤ W2
and separation of Borel probabilities. The actual constant-map coupling to a
Dirac attains the exact second-moment cost, including infinite moments.

A shared generic Dirac-slice integration helper also supplies the existing W1
proofs without changing their public statements. Tests distinguish squared cost
from W2, calculate a strict W1/W2 comparison for a two-atom probability, verify
the actual optimizer, cover zero/empty/infeasible cases, and refute unnormalized
L1/L2 comparison. The second-moment metric domain is recorded in milestone 8.
W2 completeness is proved in milestone 22; probability/Polish attainment is
recorded in milestone 9. The metric entry remains Partial.

## Milestone 8: the actual W2 metric domain and original JKO objective

[The W2 guide](WASSERSTEIN_TWO.md) records six further folklore headlines and
twelve supporting contracts. `WassersteinTwoProbability o` stores a native
probability and its finite second moment. Lp comparison derives its first moment;
the proved triangle, separation and independent-coupling bound construct its
actual W2 metric. Its squared real distance is exactly the original quadratic
transport cost. Basepoint changes construct isometries, actual Diracs embed
isometrically, and the derived map to W1 is 1-Lipschitz. The native probability
projection is weakly continuous by reusing the W1 projection.

An explicit equivalence covers every measure in the original second-moment set.
The JKO bridge proves that the original measure-space variational step is exactly
the metric proximal objective on that entire domain. Tests calculate non-Dirac
W2 and derived W1 values, change the moment without changing the measure or
metric, instantiate incomplete rational states, cover the old domain, and prove
actual zero-energy JKO existence and uniqueness. W2 completeness is proved in
milestone 22. General geodesic-state geometry, reverse convergence criteria and
broader JKO minimizer existence remain; Banach displacement geodesics are recorded
in milestone 10. No
complete-space or optimal-plan instance is supplied or assumed.

## Milestone 9: weak cost functionals and general optimal couplings

[The general transport guide](POLISH_TRANSPORT.md) records five folklore headlines
and eight supporting contracts. Native Portmanteau and layer cake extend weak
lower semicontinuity from nonnegative real costs to actual integrals of arbitrary
lower-semicontinuous ENNReal costs by monotone truncation. This also establishes
weak lower semicontinuity and closed sublevels of actual extended potential
energies; entropy, interaction and coercivity remain open, so 23.12 is Partial.

The original fixed-marginal coupling predicate defines a nonempty weakly closed
set of native probabilities. Native marginal/product tightness and Prokhorov
prove its compactness on complete second-countable Borel metric states. The
proved integral semicontinuity constructs actual minimizers and an exposed
probability-valued optimizer with both marginals and comparison/infimum contracts.
The original W1 and quadratic W2 infima are attained without moment or finite-cost
hypotheses. Entry 23.03 is Checked at this standard probability/Polish,
nonnegative lower-semicontinuous-cost scope.

Tests enforce a hard diagonal constraint over a nonzero continuous uniform law,
include infinite cost and distinct state types, calculate actual non-Dirac W1/W2
optimal values, and refute integral lower semicontinuity for a merely measurable
jump cost. No strong duality, optimal map, uniqueness, Wasserstein completeness,
general-geodesic-state or JKO-minimizer claim follows from this milestone.
Constructed Banach displacement geodesics are recorded in milestone 10.

## Milestone 10: actual displacement geodesics and convex potential energies

[The displacement guide](DISPLACEMENT_GEODESICS.md) records two folklore headlines
and fifteen supporting contracts. An actual selected quadratic-optimal coupling
is pushed along native affine line maps on complete second-countable real normed
Borel states. Convexity of squared point distance derives every interpolated
second moment. The actual two-time joint plan gives the original quadratic cost
bound; the W2 endpoint triangle proves exact constant speed. Both endpoints,
Lipschitz and native weak continuity, and actual-curve rebasing are proved.

The original nonnegative measurable convex potential gives a derived inequality
for its actual extended integral along this constructed geodesic, including
infinite energies. Tests calculate a non-Dirac midpoint and squared distance,
refute constant speed for a genuine nonoptimal reflected self-coupling, prove the
selected self-geodesic constant, and separate convex potential behavior from a
nonnegative continuous nonconvex counterexample along an actual optimal Dirac
geodesic. Entries 23.08 and 23.09 are Partial at this real Banach/potential scope.
W2 completeness is proved in milestone 22. General geodesic states,
entropy/interaction displacement convexity and JKO/PDE limits remain. Compatible Hilbert anchored generalized
interpolation is constructed separately in milestone 11.

## Milestone 11: constructed anchored W2 geometry and original JKO EVI

[The anchored Wasserstein guide](ANCHORED_WASSERSTEIN.md) records three folklore
headlines and fourteen supporting contracts. Two actual optimal plans through
the anchor are glued into a probability with the original adjacent pair
marginals. Its endpoint marginal and affine push-forwards give actual
generalized interpolations, with derived finite moments and both endpoints.
Integrating the existing Hilbert inequality gives the anchored W2 squared-distance
defect after proving every required cost integral finite. This constructs the
compatible anchored structure on the actual W2 metric over separable real
Hilbert states; the endpoint plan need not be optimal between its endpoints.

An original nonnegative measurable convex potential has a derived
interpolation-closed finite-integral domain and convex real integral on that
domain. The original JKO step is scaled into the existing metric minimizing
movement, and its discrete EVI is proved on the constructed geometry. Potential
convexity is derived from the pointwise conditions rather than supplied as an
energy witness. The minimizer remains an input and its finite-integral condition
is explicit. No Bochner default value for a nonintegrable energy is treated as
an extended-energy minimizer.

Tests independently calculate a non-Dirac midpoint with squared leg costs `5/4`
and endpoint cost `5`, then locate the actual glued interpolation there. A
completed-square argument proves an original quadratic JKO minimizer against
every original feasible measure before testing its discrete EVI. A checked
maximum-norm counterexample guards the Hilbert condition. Existing point-space
geometry and metric-flow proofs are reused. W2 completeness is proved in
milestone 22; general JKO
existence, extended free energies and W2 continuum/PDE limits remain.

## Milestone 12: constructed and unique original-potential JKO minimizers

[The potential JKO guide](POTENTIAL_JKO.md) records two folklore headlines and
eleven supporting contracts. Existing Hilbert point-prox existence and monotone
resolvent theory construct a 1-Lipschitz measurable point map. Its native
push-forward is an actual probability with a derived finite second moment.
For original continuous nonnegative convex real potentials with a quadratic
upper bound, every original feasible measure integrates the potential and every
coupling has finite quadratic cost. Integrating pointwise prox minimality against
constructed optimal competitor plans proves actual original JKO optimality on
the entire original second-moment measure set. No measure optimizer is supplied.

The constructed anchored W2 discrete EVI gives uniqueness and the actual-step
variational estimate without W2 completeness. A nonsmooth absolute-value test
independently identifies positive, negative and threshold point-prox values,
calculates the actual non-Dirac output law and its energy, and checks original
measure-space optimality, uniqueness and the discrete EVI. Entry 23.13 remains
Partial: general entropy/interaction, extended-energy and nonconvex minimizers,
W2 completeness is proved in milestone 22; continuum limits and diffusion
identification remain.

## Milestone 13: actual extended-potential JKO minimizers

[The extended JKO guide](EXTENDED_JKO.md) records two folklore headlines and
twelve supporting contracts. The objective uses the actual extended potential
integral and the original quadratic transport penalty on the entire original P2
measure domain. Original continuous nonnegative convex real point potentials
need no growth bound or finite input energy. Point-prox comparison to the moment
basepoint derives finite potential energy at the actual proximal push-forward.
The existing real-objective proof is factored into a finite-competitor comparison;
infinite-energy competitors retain their actual infinite objective. This proves
attainment and uniqueness over all original measures. The actual anchored W2
discrete EVI is derived on the finite-potential domain without input-energy
finiteness, and an exact bridge preserves the old quadratic-growth JKO API.

The heavy-tail regression maps a native geometric probability by `n ↦ 2^n`.
Its second moment is finite and its quartic integral infinite. The actual
constructed quartic step has finite energy and differs from the original input.
The original real Bochner-default optimizer is separately proved to fail the
extended problem. Original statement pins are retained. Entries 23.12 and 23.13
remain Partial: hard point-potential domains, signed energies, entropy,
interactions, nonconvex minimizers and W2 continuum/PDE limits remain.

## Milestone 14: compact-state JKO for general extended energies

[The compact JKO guide](COMPACT_JKO.md) records two folklore headlines and three
supporting pinned contracts. The original energy is any nonnegative extended
functional weakly lower semicontinuous on native probabilities over a compact
second-countable metric state space. Joint probabilities with the original input
as second marginal form a compact nonempty set; their first marginal varies in
the actual minimization. The existing integral lower-semicontinuity theorem and
native compact minimization construct an actual plan. Actual quadratic optimal
competitor plans transfer its minimality to the entire original second-moment
measure domain. Compact point-distance bounds derive all needed moments. One
finite-energy competitor gives finite output energy and objective even from an
infinite-energy input. Convexity, a supplied optimizer and W2 completeness are
not hypotheses.

An independent hard-constraint functional on the native compact unit interval
is infinite except at two endpoint Dirac laws. Its weak lower semicontinuity is
proved. The half-endpoint input has infinite energy, and generic existence gives
a finite update. Exact original transport calculations separately prove both
endpoints minimize with objective 1/4 and classify every minimizer, checking the
absence of an unsupported uniqueness conclusion. Entry 23.13 remains Partial:
general noncompact coercivity, signed energies, actual entropy/interaction
semicontinuity and continuum/PDE limits remain.

## Milestone 15: noncompact-state JKO from energy coercivity

[The coercive JKO guide](COERCIVE_JKO.md) records two folklore headlines and a
supporting moment-transfer pin. The state space is complete, second countable,
Borel and metric. Original nonnegative extended energies are weakly lower
semicontinuous, with weakly compact finite energy sublevels. Energy sublevel
tightness controls the varying first marginal, while the second marginal is the
fixed input. Native product tightness and Prokhorov, together with the existing
lifted lower semicontinuity, derive compact penalized sublevels. One finite-energy
P2 competitor gives a finite nonempty comparison sublevel. Its attained plan
minimum compares globally, has finite quadratic cost, and derives an actual
finite second moment for its first marginal from that cost and the original input
moment. Actual optimal competitor plans transfer its minimality to every original
P2 measure, including infinite-energy competitors. Neither state compactness,
convexity, finite input energy, a supplied minimizer nor W2 completeness is assumed.

The real-line regression derives the original energy's weak lower semicontinuity
and every finite sublevel's compactness for a hard nonconvex functional finite
only at two endpoint Dirac laws. The input Dirac at one half has infinite energy
and finite second moment; actual general existence gives a finite update. All
minimizers are classified, and exact original transport calculations give their
attained objective 1/8. No compact real-line instance is installed. Entry 23.13
remains Partial: signed energies, actual entropy/interaction hypotheses, broader
penalty-based coercivity and continuum/PDE limits remain.

## Milestone 16: actual weighted mean-field fictitious play

[The fictitious-play guide](MEAN_FIELD_FICTITIOUS_PLAY.md) records three classified
folklore headlines and sixteen supporting pins. The existing original finite
discounted MFG supplies a compact convex occupancy polytope. Native compact
linear minima construct actual frozen-population best responses; policy
reconstruction and Bellman comparison derive full-history optimality. The actual
weighted path uses 2/(n+2), preserves original occupancies and discounted mass,
and reconstructs a realizing stationary policy at every iterate. For an original
scalar potential whose derivative equals the game's coupling, convex occupancy
potential and Lipschitz frozen derivative give O(1/n) actual potential error,
O(1/K) full-history representative-agent deviation bounds at an actual iterate
in [K,2K], and actual objective convergence to a constructed equilibrium value.
The already proved P0/P1 Frank–Wolfe engine is reused, without a supplied oracle,
path or optimizer. Dynamics and convergence results follow the existing layers.
Earlier equilibrium-history statement pins remain unchanged.

The nonstationary congestion-game regression derives all potential and
smoothness hypotheses, calculates actual response and averaged populations,
checks second-step potential gap 1/72 and a real policy deviation improvement
of 1/9, and proves actual potential convergence to the independently known value
15/8. Population has discounted mass two in this example. Entry 20.16 advances
from Open to Partial; the P2 snapshot is 2 Checked, 32 Partial, 30 Open. Classical
equal-weight, nonpotential, stochastic and continuous-state/PDE learning and
finite-agent approximation remain separate.

## Milestone 17: actual optimization uniformly over Galerkin trial spaces

[The Galerkin optimization guide](GALERKIN_OPTIMIZATION.md) records two classified
folklore headlines and 21 supporting pins. The original bounded coercive weak form,
control load, observation, forcing, target and positive regularization construct
actual affine Galerkin states and reduced tracking costs. Native adjoints compute
the actual gradient. The existing projected-gradient engine constructs a discrete
optimum and proves norm convergence of the actual metric-projected path. Both
its geometric rate and initial-error prefactor depend only on the original data
and a feasible anchor, with no trial-space or optimizer parameter. The theorem
allows arbitrary complete trial subspaces and a nonsymmetric weak form; no
finite dimension, nesting or ambient-state completeness is required.

The regression works in native infinite-dimensional ℓ² with trial spaces spanning
the first n+1 coordinate vectors. Nonzero forcing and a two-coordinate observation
change the constrained coarse optimizer 1/2 to an interior refined optimizer 2/5.
Actual second iterates differ, while all original norm bounds, the step 1/32,
geometric factor and error prefactor 10 remain common. Independently constructed
weak states and minima identify the actual limit. Entry 24.18 advances Open to
Partial; the P2 snapshot is 2 Checked, 33 Partial, 29 Open. Concrete Sobolev and
finite-element realizations, mesh-dependent coordinate norms, inexact solves,
nonlinear and evolution problems remain. No finite-element interpolation or PDE
continuum limit is claimed by this optimization-rate theorem.

## Milestone 18: full finite Kantorovich dual attainment

[The finite Kantorovich guide](FINITE_KANTOROVICH.md) records two folklore
headlines and seven supporting pins. Original nonnegative marginals of equal
finite mass construct feasible row/column potentials attaining the original
real primal transport value. Signed costs, zero rows/columns, zero total mass
and empty index types are included. Weak duality and the greatest feasible dual
value are explicit. The exact original gap is the total coupling-weighted slack;
an actual feasible plan is a global minimum exactly when feasible complementary
potentials exist. No primal optimizer, dual potential or strict original support
hypothesis is supplied.

The existing convex-duality engine supplies a normal functional after the
normalized product discharges its qualification on positive supports. Zero-marginal
four-cell cycles derive the additive potentials. Checked support extensions and
original finite absolute-value bounds enforce every original cost inequality,
including inactive rows and columns. Regressions independently specify rectangular
nonuniform signed-cost arrays with a much cheaper zero row, actual value -1,
a nonoptimal feasible plan with gap 2/3, a zero column, zero/empty cases, and
nonprobability mass two. The existing primal cost, feasibility and compactness
APIs are unchanged. Entry 23.04 remains Partial and P2 counts stay 2 Checked,
33 Partial, 29 Open: general measure-space duality and dual attainment remain,
as do general-support entropic potential necessity, general measure Sinkhorn
convergence and optimal maps. The positive finite scaling extension is recorded
in milestone 25.

## Milestone 19: actual compact-state Wasserstein barycenters

[The barycenter guide](WASSERSTEIN_BARYCENTERS.md) records two folklore existence
headlines and four supporting pins. Original finite nonnegative weights and
native probability targets on compact second-countable Borel metric states
construct an actual measure minimizing the original weighted quadratic
transport objective against the entire original second-moment measure domain.
Input/output moments and finite objective are derived. Compatible native pair
probabilities with a common variable first marginal form a compact feasible
family; actual weak plan-cost semicontinuity is proved. Constructed optimal
competitor couplings transfer its selected minimum to the original objective.
No measure optimizer, compactness of the coupling family, cost semicontinuity
or W2 completeness is an input. An exact finite-cost bridge and native metric wrapper
also give an actual barycenter in the existing W2 metric.

The continuous-interval regression uses targets δ0 and δ2 on [0,2], with weights
3/4 and 1/4. An independent δ(1/2) has value 3/4; native W2 triangle inequalities
give that global lower bound against every law. Both actual existence interfaces
attain it, and the metric optimizer is neither input law. Positive weights of
total mass four, all-zero weights and an empty target family are checked.
Entry 23.10 advances Open to Partial; the P2 snapshot is 2 Checked, 34 Partial,
28 Open. General noncompact existence, uniqueness, structural characterizations,
stability and approximation algorithms remain separate. Existing measure,
topology, moment and metric instances are unchanged.

## Milestone 20: actual countable coupling gluing

[The countable gluing guide](COUNTABLE_COUPLING_GLUING.md) records one folklore
existence headline and a native-probability supporting interface. Original
probability measures and adjacent couplings on a fixed standard Borel state
space construct one probability on the full native countable path space,
retaining every original time marginal and every adjacent pair. Nonemptiness
follows from the initial probability. Native conditional kernels and the
existing Ionescu–Tulcea construction supply the path law; actual prefix/next-state
composition and disintegration prove the full family of marginal equalities.
No path law, transition kernel, topology or moment bound is supplied.

The regression starts with nonstationary real marginals N(n,1). Native Gaussian
translation verifies the original pair laws x↦(x,x+1). The selected joint law
has every original time marginal, and retained graph-supported pair laws imply
unit increments simultaneously at all times almost surely. Both public
contracts are pinned. The earlier finite-mass gluing API is unchanged. Entry
23.02 remains Checked at its recorded scope; P2 counts stay 2 Checked,
34 Partial, 28 Open. Summable-jump limits and W1 completeness are proved in
milestone 21; quadratic limits and W2 completeness are proved in milestone 22.
Countable varying state spaces, infinite-mass extensions and broader limit-law
estimates remain separate. This supplies a
dependency without duplicating a P0 probability-extension engine.

## Milestone 21: actual transport limits and W1 completeness

[The completeness guide](WASSERSTEIN_ONE_COMPLETENESS.md) records two folklore
headlines and one supporting moment-transfer contract. Original adjacent
probability couplings with a finite sum of their actual jump costs construct
a native limit law with the original transport tail bounds and native weak
convergence. No first moment, optimal coupling, joint law or limit witness is
supplied. Countable gluing, native state completeness and measurable almost-sure
limits construct the actual probability pushforward.

Native fast subsequence selection and previously constructed optimal W1 plans
apply this result to any Cauchy sequence in the original finite-first-moment
W1 metric. The original starting moment and a finite actual coupling cost
derive the limit's finite first moment. Native Cauchy/subsequence convergence
gives convergence of the entire sequence and a genuine complete-space instance
when the underlying second-countable Borel metric state space is complete.
The original metric, probability projection and weak topology are unchanged.

The regression derives original same-noise adjacent couplings for N(2^(-n),1)
on the noncompact real line, computes their exact geometric tail costs, and
checks the constructed transport bound. A separate native-completeness check
identifies the actual W1 Cauchy limit as N(0,1), and the native Gaussian parameter
identity distinguishes it from every Dirac law. All three public contracts
are pinned. Entry 23.01 stays Partial and P2 counts are unchanged. W2
completeness is proved in milestone 22; reverse weak-plus-moment criteria,
general Wp geometry and corresponding flow applications remain separate.

## Milestone 22: actual quadratic limits and W2 completeness

[The W2 completeness guide](WASSERSTEIN_TWO_COMPLETENESS.md) records two folklore
headlines and two exposed supporting contracts. Original adjacent probability
couplings with summable actual quadratic mean jumps construct a native limit
law with original W2 tail bounds and native weak convergence. No input moments,
optimal plan or limit witness is supplied. The original countable joint law and
probability L1/L2 comparison reuse milestone 21's measurable path-limit proof.
Native finite path triangles, L2 Minkowski and Fatou retain the quadratic bound.
The earlier L2 cost identity is exposed for direct reuse without reproving it.

Native fast Cauchy subsequences and actual attained original quadratic plans
then prove completeness of the existing finite-second-moment W2 metric on
complete second-countable Borel metric states. Finite coupling cost and the
original starting moment derive the limit's second moment through the existing
moment-transfer theorem. Native Cauchy/subsequence convergence recovers the
entire original sequence. No measure-space metric or weak topology is changed,
and no probability-metric completeness theorem is supplied as a hypothesis.

The regression computes original same-noise quadratic mean jumps for
N(2^(-n),1), their exact geometric tails, and the constructed transport estimate
on the noncompact real line. A separate native-completeness check constructs
the actual W2 Cauchy limit and independently identifies it as N(0,1), distinct
from every Dirac law. Gaussian second moments follow from native MemLp.
All four contracts are pinned and every previous contract is retained. Entry
23.01 remains Partial; P2 counts are unchanged. Completeness is discharged for
both original W1/W2 metric domains under the stated complete-state hypotheses.
Reverse weak-plus-moment criteria, general Wp theory and continuum-flow
applications with discharged energy, epigraph and slope hypotheses remain.

## Milestone 23: actual discrete law-dependent dynamics

[The McKean–Vlasov guide](MCKEAN_VLASOV.md) records five folklore headlines and
the eighteen pinned original-data and construction contracts. Original point
updates on complete second-countable Borel metric states depend on both the
state and its actual current P1 law. Original mixed state/law sensitivities and
one reference noise-displacement moment derive the actual next law's finite
moment and its combined W1 Lipschitz constant. No output-moment, law-map,
contraction or stationary-law certificate is supplied.

The native Ionescu–Tulcea engine constructs the infinite path from original
law-dependent history transitions. Its full-history prefix/next-state identity
and derived marginal recurrence identify every sampled coordinate law with the
actual nonlinear law iterate used in that same update. Strict combined
sensitivity and the earlier proved W1 completeness construct a unique nonlinear
stationary P1 law, geometric W1 convergence and native weak convergence of actual
sampled marginals. The original kernel, coupling, metric and Banach APIs are reused.

A noncompact real mean-feedback regression derives the point sensitivities from
the existing easy KR bound and input first-moment integrability. It computes
actual Gaussian first marginals, distinguishes population-dependent rows at the
same state, and checks the actual second point-started marginal 3/2 against the
initially frozen row 5/4. The stationary law is independently identified as δ2.
At combined sensitivity one, a second original model has two distinct stationary
Dirac laws. The unit-rate failure is an actual model, not an omitted hypothesis.

Entry 20.02 advances Open→Partial; 20.01 and 20.03 gain actual native probability
and law-dependent transition evidence. P2 counts become 2 Checked, 35 Partial,
27 Open. These are discrete dynamics; continuous-time SDEs/PDEs, controlled game
equilibria and social optima, particles/propagation estimates, Lions calculus
and general nonlinear conditional common-noise population laws remain separate gaps.

## Milestone 24: concrete whole-space Sobolev elliptic control

[The Sobolev control guide](SOBOLEV_ELLIPTIC_CONTROL.md) records five folklore
headlines. The native distributional Laplacian identifies the concrete operator
`A = I-(2π)⁻²Δ` with the native order-two Bessel potential on every finite-dimensional
real inner-product space. Original complex L² loads construct native H² states,
and the native inverse proves uniqueness among all tempered distributions.
Injectivity of the native L² embedding gives a unique Bessel coordinate for
every H² state, both inverse identities and actual state-error subtraction.

For the original controlled PDE `Ay=f+Bu`, the cost tracks the physical H²
state error and a quadratic real Hilbert control penalty. Equality for every
original feasible H² state identifies the exact existing quadratic objective.
The proof derives the actual H²-coordinate state derivative, the actuator-norm
stability bound, the scalar reduced derivative and a necessary and sufficient
control variational inequality. Positive regularization constructs a unique
control on every nonempty closed convex admissible set, with its actual unique
physical state. No solution, inverse, optimizer or derivative is an input.

An original real-line interval indicator has its unit L² norm derived from
Lebesgue measure. Independent evaluation computes its scalar distributed-control
cost, unconstrained optimum one, active constrained optimum zero and nonzero
boundary derivative. The actual constructed physical states are proved distinct.
The source reuses native Fourier/Bessel/Sobolev machinery and the existing
quadratic-control and VI foundations; all prior statement pins are retained.

Entry 24.01 advances Open→Partial; P2 counts become 2 Checked, 36 Partial,
26 Open. This is a whole-space, complex-state, real-control formulation with
canonical Bessel H² tracking. Bounded domains, traces and boundary controls,
physical L² tracking and PDE adjoint identification, evolution, state constraints,
concrete finite elements and shape/topology problems remain explicit gaps.
Remote upstream `3b124ebb34fdeb9b64ac4c6ab4b04deabdb1097d` was inspected during
this milestone; its separately reviewed integration is recorded below.

## Milestone 25: actual positive finite Sinkhorn convergence

[The Sinkhorn guide](SINKHORN.md) records four folklore headlines. Original
strictly positive finite kernels and equal-mass positive marginals construct
positive scaling factors by applying the existing native Brouwer interface to
the actual normalized scaling map. Original mass equality forces its eigenvalue
to one, giving both prescribed marginal equations. For the original finite-cost
Gibbs kernel, the proved log-potential identity and existing entropy-gap theorem
identify the matrix with the existing unique entropic optimizer. Its positivity
and additive log potentials are derived, rather than supplied as certificates.

The actual algorithm repeatedly computes original row factors and then column
factors from any positive start. Its row and column intermediate matrices have
their respective exact marginals at every iteration. A derived common positive
row weight contracts the spread of actual ratios to the constructed scaling,
while the minimum ratio stays positive. Both actual plan sequences have derived
entrywise geometric bounds and converge in the native finite matrix topology to
the original entropic optimum. No contraction, limit, scaling or optimizer is
an input to the original-data convergence theorem.

The nonstationary two-state regression computes distinct actual row and column
matrices, their different marginal errors, the next row entry, the independently
identified original entropic optimizer and an explicit all-iterate geometric
bound. A zero start stays zero and fails positive prescribed rows. Existing
finite entropy, transport, simplex, fixed-point and native limit foundations are
reused. The original coupling and optimizer definitions and all prior pins remain.

Entry 23.07 advances Open→Partial; P2 counts become 2 Checked, 37 Partial,
25 Open. Marginal masses may be arbitrary equal positive finite masses, and
costs may be signed. Zero-support or zero-mass scaling, general measure kernels,
inexact or stabilized numerical updates, sharper kernel-only constants and
Schrödinger path-space bridges remain explicit gaps. Upstream
`e61b1940d4d73d6afabf8628d91c37f6e51eb4ca` was inspected during this milestone;
its separately reviewed self-normalized integration is recorded below.

## Milestone 26: original law-dependent finite mean-field equilibria

[The law-dependent game guide](LAW_DEPENDENT_MFG.md) records three folklore
headlines for original continuous finite population-dependent costs and
stochastic transition rows with a common strict discount. The actual optimal
Bellman value is proved continuous from original finite action minima and the
native contraction residual bound. Original flow and optimal-cost equality give
a closed optimal-occupancy graph; its fibers are nonempty, convex and contained
in a common compact occupancy box. The existing audited Kakutani theorem
constructs a genuine self-consistent optimum, without a supplied response,
value-continuity, optimizer or fixed-point certificate.

The probability population is the normalized discounted occupancy marginal.
Original flow proves its mass one. Native occupancy reconstruction supplies an
actual stationary randomized policy, and original MDP history optimality proves
its guarantee against every frozen-population randomized full-history deviation.
The older unnormalized population API and all its contracts are unchanged.
The original family is defined and continuous on all real population vectors,
with stochastic rows throughout; this extension hypothesis is explicit.

An original two-state game checks both law and action dependence of transition
rows. Distinct randomized and state-switching deterministic policies realize
the same equilibrium population `(3/4,1/4)`, but have time-one true-state laws
`1/2` and `5/8`. Self-consistent constant policies have actual frozen deviation
improvements `1/8` and `1/24`. A discontinuous stochastic family with continuous
zero costs has no equilibrium at all. These guard the distinction between
consistency and optimality and between aggregate discounted laws and time
marginals. All seven new public contracts are appended to the existing pins.

Entries 20.03 and 20.05–20.08 gain evidence; the P2 snapshot remains 2 Checked,
37 Partial, 25 Open. General measurable and continuous-time/PDE games, dynamic
population paths, finite-player approximation, propagation of chaos, common
noise, law-dependent potential/planner identities and learning remain separate.
New upstream `8632900dd1188becf53f03adc8fefbcdd278400c` was observed during
this work; its separately reviewed native irreducibility/powered-mixing
integration is recorded below.

## Milestone 27: actual real law lifts and coherent Lions calculus

[The law-derivative guide](LIONS_DERIVATIVES.md) records nine folklore headlines.
Native square-integrable real variables construct original P2 push-forward laws;
the actual joint sampled coupling proves a one-Lipschitz law map into the existing
W2 metric. Every original real P2 law has a constructed canonical identity L²
realization with exactly that law, deriving its actual moment integrability.

A coherent derivative records the actual native Fréchet derivative in every L²
realization over sample spaces in `Type`. The canonical realization makes this
contract nonvacuous and derives square integrability and almost-everywhere law
uniqueness. Original mean, second-moment and variance integrals have constructed
gradients `1`, `2x` and `2(x-mean μ)`. Native mean bounds prove actual variance
nonnegative on the entire original domain. Sum and scalar postcomposition rules
reuse actual native calculus.

For every native L² displacement, the constructed transport path has exactly the
original map `μ.map(id+tV)`, retains its finite second moment and moves at most
`|t|‖V‖₂` in the original W2 metric. The coherent derivative gives its actual
scalar directional derivative `∫gV dμ`. No transport, gradient or moment closure
certificate is supplied to the original functional examples.

An original equal-weight law at `1` and `3` has mean `2`, second moment `5` and
variance `1`. Independent dilation/translation laws and energy polynomials check
actual derivative values `2`, `10` and `0`, centering, a W2 displacement bound,
sum and nonlinear chain instances, and zero Dirac variance. The test rejects a
probability-weight first variation as a Lions spatial derivative at a positive-
mass atom. Existing probability, Lp, coupling, metric and scalar calculus engines
are preserved and all prior pins retained.

Entries 20.20 and 20.21 advance Open→Partial; P2 becomes 2 Checked, 39 Partial,
23 Open. Vector/Hilbert states, higher and intrinsic Wasserstein calculus, a fixed
atomless-reference equivalence, nonlinear law-evolution derivatives and master/
common-noise PDE systems remain. No finite-particle/PDE credit is taken. Upstream
`99d48f761b1cd415dcced3ac0fb8785a9b6e68b7` was observed during this milestone;
its separately reviewed integration with its original Poisson parent
`5b8d28eca5dbf2396834fd529d63548750029220` is recorded below.

## Milestone 28: actual weak and Sobolev PDE Nash games

[The PDE Nash guide](PDE_NASH_GAMES.md) records constructed finite-player
state–adjoint systems for original bounded coercive weak equations. Separate
player targets, common observation and common positive regularization give an
attained exact-potential minimum on original nonempty closed convex Hilbert
control sets. Controls may be infinite dimensional and the sets unbounded.
Native unilateral derivatives and the transposed actual weak adjoints give
necessary and sufficient player VIs for nonnegative regularization.

The concrete whole-space realization retains native complex L² distributed
loads, the original Laplacian equation `(I-(2π)⁻²Δ)y=f+ΣᵢBᵢuᵢ`, actual H²
states and physical H² tracking costs. Equality of the original cost for every
feasible H² state makes native Nash optimality equivalent to comparison with
all original unilateral feasible state/control pairs. Native actuator gradients
and their player VIs are computed from the original loads.

Regressions separate a constrained Nash profile from a social optimum, compute
different player adjoints at one shared state, and refute Nash existence with a
negative penalty despite coercive state well-posedness. A discontinuous interval
actuator and nonzero forcing give an actual physical H² Nash state, explicit
losses, a nonzero active-control derivative and a guarantee against every native
H² solution of each tested original deviating PDE.

Eighteen public theorems have folklore provenance and permanent registry
identities; ten headlines are indexed and twenty-five public contracts are
pinned. Existing mathematical definitions, theorems and pins are retained.
Entry 24.13 advances Open→Partial: P2 has 2 Checked, 40 Partial, 22 Open.
General observations, nonpotential coupling, shared/state constraints,
nonlinear/evolution equations, physical L² tracking, spatial PDE adjoints and
Nash uniqueness remain. No mathematical originality claim is made.

## Milestone 29: attained native finite Wasserstein robust optimization

[The robust-optimization guide](WASSERSTEIN_ROBUST.md) proves optimization over
all original native probabilities in the actual finite-space W1 ball. Every
original finite native coupling is represented by its actual atom masses;
original native and finite transport infima agree exactly. Existing compact
transport attainment derives all needed feasibility, including zero atoms.

The existing Sion theorem constructs an original row plan and multiplier.
Finite payoff data derive a Lipschitz bound; repairing any over-budget plan by
mixing with the original diagonal makes the bounded multiplier interval exact.
Primal feasibility and complementary slackness follow from the actual saddle
inequalities. Finite row maxima construct the attaining potential. Native
identification transfers every original law, preserving all payoff integrals,
both global optimization comparisons and actual W1 complementary slackness.
Radius zero is included; no optimizer or dual certificate is assumed.

Original two-point regressions calculate exact native distances for both a
Dirac source with a zero atom and a nonuniform source. At radius `1/4`, an
explicit adversary attains payoff `1/4`; comparison with every original law
forces the constructed worst-case value to be `1/4` and its multiplier to be
`1`. The original zero-radius ball contains only its source law.

Eleven public theorems retain folklore attribution and permanent IDs; two
headlines are indexed and twelve public contracts are appended after all 1,291
earlier pins. Existing mathematical results and permanent IDs are preserved.
Entry 23.23 advances Open→Partial; P2 becomes 2 Checked, 41 Partial, 21 Open.
Continuous-state/noncompact cases, unbounded payoffs, other Wasserstein orders,
statistical calibration and numerical guarantees remain. No mathematical
originality claim is made.

## Milestone 30: constructed native finite path Schrödinger bridges

[The finite path-bridge guide](SCHRODINGER_BRIDGES.md) proves an actual unique
minimizer of native measure KL divergence with original native endpoint
push-forwards. Paths include a finite interior history. Positive reference
and endpoint data construct endpoint factors, a full-path probability and its
actual native density. Native absolute continuity and Radon–Nikodym identities
identify finite KL; the existing positive finite scaling theorem constructs
factors from the actual reference endpoint masses. Derived native KL Pythagoras
gives global minimality and uniqueness against every original feasible law,
including zero-atom and non-Markov competitors. Conditional interior weights
are preserved with proved positive denominators.

Original positive initial and transition rows give an actual native two-step
Markov reference using the existing PMF/kernel conversion and native composition
products. Constructed backward expectations give positive stochastic Doob rows.
Their native path law is identified with the unique original entropy minimizer;
no optimizer, density, scaling or Markov-factorization certificate is supplied.

Independent two-state regressions compute nonuniform endpoint targets and
explicit inhomogeneous Doob rows, then force the constructed optimizer to equal
that independently calculated native law. Conditional interior mass `9/10` is
retained. A feasible positive perturbation has the same endpoint joint law,
is proved non-Markov and has strictly larger native KL. Another feasible law
has zero interior atoms and finite native KL.

Sixteen public proofs retain folklore provenance; three headlines are indexed
and twenty-five public contracts are appended after all 1,303 earlier pins.
Existing mathematical results, identities and publication records are preserved.
Entry 23.22 advances Open→Partial; P2 becomes 2 Checked, 42 Partial, 20 Open.
Infinite/general path spaces, zero-support reference or endpoints, continuous-time
diffusion bridges, general multi-step Markov presentations and bridge algorithms
remain. No mathematical originality claim is made.

## Milestone 31: native compact probability variational inequalities

[The native measure-VI guide](MEASURE_VARIATIONAL_INEQUALITIES.md) treats every
original native probability on a nonempty compact Hausdorff Borel state space,
including infinite state spaces. Original continuous potential and finite
continuous feature data define an actual quadratic moment energy and continuous
first variation. Native weak continuity and native probability compactness
construct a minimum, with all continuous-function integrability derived.

Actual native probability mixtures have a proved exact quadratic energy
expansion. Its first variation gives necessity of the original measure-valued
VI; the exact native energy gap proves sufficiency. Every original probability
remains a competitor. Original Dirac laws derive a global pointwise lower bound
for the first variation, and a zero integral gives equality almost everywhere.
The actual native monotonicity pairing equals the squared feature-moment
difference. All solution feature expectations are unique.

Independent calculations on the entire interval `[-1,1]` characterize all
native zero-potential solutions by their mean. A Dirac law and a distinct
endpoint mixture have the same optimal mean and different second moments;
an endpoint Dirac fails the VI. For the nonconstant original potential `-x²`,
the endpoint mixture has calculated energy `-1`, the zero Dirac fails, and the
original-data construction has derived mean zero and energy `-1`.

Twelve public proofs retain folklore provenance; two headlines and sixteen
public contracts extend the earlier theorem index and all 1,328 statement pins.
New introduction scans exclude nested Lean comments and string literals before
matching declaration tokens; regression histories exercise theorem, lemma and
named proposition-instance declarations. Existing records and proof histories
remain unchanged. Entry 23.11 advances Open→Partial; P2 becomes 2 Checked,
43 Partial, 19 Open. General monotone fields beyond this finite-feature
potential form, further measure constraints, noncompact states, unbounded or
nonsmooth energies and quantitative algorithms remain. Feature-moment
uniqueness alone gives no full-law uniqueness. No mathematical originality
claim is made.

## Milestone 32: general native continuous-field probability VIs

[General native probability VIs](GENERAL_MEASURE_VARIATIONAL_INEQUALITIES.md)
construct an actual solution for every weak-to-uniform continuous original
state-cost field over every native probability on a nonempty compact metric
Borel state space. The domain can be infinite. Every original native probability
remains a competitor. A potential, finite-feature representation, monotonicity,
optimizer or VI certificate is absent from the existence hypotheses.

The construction embeds native probabilities by all their actual continuous
integrals into a real product space. Native weak compactness and integral
extensionality give a homeomorphism onto the original image; actual native
mixtures derive convexity. Continuous recovery of the original native law and
native parametric integration discharge the existing topological Ky Fan VI
hypotheses. The resulting coordinate solution is an actual original native law
with the original native competitor pairings.

Original continuous state potentials and interaction kernels additionally derive
weak-to-uniform field continuity through native integration and currying.
Native Dirac comparisons give pointwise minimum-cost bounds, almost-everywhere
equality and an original state attaining the frozen minimum. Strict monotonicity
of the actual native measure pairing constructs a unique full probability law.
The prior moment-energy definitions and their exact gap theorems are preserved.

Independent interval calculations use the original nonsymmetric polynomial
interaction `xy²+2x²y`, reciprocal costs `1` and `-1`, a negative native monotonicity
pairing and two proved distinct native solutions. A state-continuous threshold
field has no native VI solution because its population dependence is discontinuous.
Original two-state diagonal interactions identify the actual native field with
singleton masses. The native pairing is a squared atom-weight difference;
reconstruction proves strictness and the actual unique-solution constructor is
forced to return the original uniform law with masses `1/2` and `1/2`.

Nine public folklore proofs and three indexed headlines have eleven public
contracts appended after all 1,344 earlier pins. Original theorem identities,
proof revisions and publication metadata are preserved. Entry 23.11 advances
Partial→Checked at the compact metric continuous-field scope; P2 becomes
3 Checked, 42 Partial, 19 Open. Noncompact states with coercivity or moment
constraints, further feasible measure constraints, weaker field regularity and
quantitative algorithms remain separate scope. No mathematical originality
claim is made.

## Milestone 33: original native finite populations and approximate Nash

[Native finite-population approximation](FINITE_POPULATION_APPROXIMATION.md)
constructs actual empirical probabilities and independent mixed product laws for
original continuous state costs and pairwise empirical interactions on nonempty
compact metric Borel states, including infinite state spaces. The actual
self-inclusive empirical map is weakly continuous. Native marginal and distinct
coordinate-pair integration derive the original mixed-game unilateral-deviation
loss, including its exact diagonal correction. The game retains every native
mixed strategy and uses the existing `Game` equilibrium definitions.

The original continuous-kernel VI constructs a single native population law,
independent of the number of players. Its actual homogeneous mixed profiles
satisfy the original finite-player Nash inequalities with error `4‖k‖/N`, tending
to zero. No finite-player equilibrium, payoff gap, symmetry, monotonicity,
potential or Lipschitz hypothesis is supplied. Deviations are independent mixed
actions chosen before observing opponents' actions.

For every original continuous observable, actual empirical integration has the
original population expectation, native variance and mean squared error exactly
`Varμ(f)/N`, and squared error at most `‖f‖²/N`. Native Chebyshev gives actual
finite-population deviation bounds and convergence of the event probabilities
to zero as population size increases. The finite sample spaces can vary; no
fixed-space almost-sure convergence is asserted.

An original weighted two-state diagonal kernel has a native mean-field law with
masses `1/3` and `2/3` and constant frozen cost `2/3`. Native atomic calculations
give original homogeneous and pure-deviation costs, with a strictly profitable
gap `1/(3N)`: `1/6` for two players and `1/9` for three. This refutes an exact-Nash
overclaim and checks the diagonal correction. The original state indicator has
nonzero native variance `2/9` and exact empirical error `2/(9N)`. Zero interaction
gives an actual exact Nash equilibrium.

Twenty-one public folklore proofs, four indexed headlines and five definitions
have 26 contracts appended after all 1,355 earlier pins. Permanent IDs, proof
revisions, previous mathematical sources and publication metadata are retained.
Entries 20.18 and 20.19 advance Open→Partial, making P2
3 Checked, 44 Partial, 17 Open. The scope is static one-period pairwise empirical
games and continuous-observable approximation. Dynamic/controlled or nonlinear
population games, interacting-particle evolution, common noise, stronger metric
concentration and SDE/PDE limits remain. No propagation-of-chaos or interacting
particle credit is assigned. These are classical formalizations without a
mathematical originality claim.

## Milestone 34: original native real Gaussian Brenier transport

[Gaussian Brenier transport](GAUSSIAN_BRENIER.md) starts with given native real
Gaussian source and target laws, original means and standard deviations. A
positive source deviation derives native absolute continuity. Actual native
Gaussian affine mapping identifies the given target. The continuous map is the
native `HasGradientAt` gradient of a constructed convex quadratic potential on
the whole real line. A zero-variance target is allowed.

Every original native competing coupling has derived native square-integrable
coordinates and actual quadratic-cost, signed-potential and defect integrability.
No joint-Gaussian, affine, optimizer or finite-cost assumption is imposed.
Original native marginal integration yields the exact cost gap above
`(m₁−m₂)²+(s−t)²`: for positive target deviation it is `(s/t)` times the original
coupling's squared affine-graph defect. Equality forces that same native joint
law onto the graph; its original first marginal identifies the full law. The
zero-target case follows from the original Dirac second marginal.

The proof identifies actual real and original extended integrals and computes
the original quadratic transport infimum over every original native coupling.
It constructs the unique original optimal joint law, proves actual Monge and
Kantorovich attainment, and gives almost-everywhere uniqueness among all original
measurable optimal maps. No map, potential, target-map identity, cost gap or
optimizer is supplied to the original-data constructor.

Independent given endpoints `N(1,4)` and `N(-2,9)` have actual convex-gradient,
reflected-graph and native independent-product costs `10`, `34` and `22`. Both
graphs have the same given target, distinguishing optimality from feasibility.
The actual constructor's returned map is forced to equal the independently
computed positive map almost everywhere. A Dirac target at `5` has actual cost
`20` and a constant returned map. A Dirac source cannot map to a nondegenerate
Gaussian target, by native singleton masses.

Thirty-three public folklore proofs, four indexed headlines and four definitions
have 37 contracts appended after all 1,381 earlier pins. Existing mathematical
sources, permanent theorem IDs, immutable revisions and publication metadata are
preserved. Entry 23.05 advances Open→Partial; P2 becomes
3 Checked, 45 Partial, 16 Open. The scope is real Gaussian endpoints with a
nondegenerate source, including a degenerate target. General absolutely continuous
sources, arbitrary target laws, higher-dimensional Gaussian matrix transport and
general multidimensional Brenier existence remain. No mathematical originality
claim is made.

## Native material sensitivities for original transmission states

[The physical material guide](TWO_CELL_MATERIAL_DESIGN.md) now includes
[native sensitivity](../../OptimizationDynamics/OptimalControl/MaterialDesign/Sensitivity.lean)
with fixed geometry and varying left conductivity. Native parameter calculus
constructs the physical state derivative, its differentiated cell equations,
zero outer boundary values, matched interface traces and the original
nonhomogeneous conductive-flux derivative. A derived constant modified physical
flux, native integrability and singleton nullity give the actual linearized
weak Poisson equation for every declared classical Dirichlet test and original
feasible state source.

Original transmission uniqueness derives native parameter differentiability
for every original feasible positive-parameter family, without a parameter
regularity or derivative certificate. The actual compliance derivative is the
negative original left-cell gradient energy. Both conductivity cost derivatives
and the declared linear-density chain rule are computed. A material-preserving
transfer has its actual derivative, zero at equal density, while unconstrained
density partials there are negative. Native physical tests compute nonzero
state, interface, cost and weak-source derivatives, reject a homogeneous
interface-flux linearization and distinguish admissible interior transfers
from inadmissible endpoint-budget transfers.

Entry 24.15 remains Partial; P2 stays 3 Checked, 56 Partial and 5 Open. The new
scope concerns the existing positive two-cell piecewise classical model. General
material/topology function spaces, weak states and traces, nonlinear phase laws,
moving geometry or interfaces, arbitrary cell families and true void limits
remain. The classical results use folklore provenance with no originality claim.

## Actual physical binary and density material optima

[The two-cell material guide](TWO_CELL_MATERIAL_DESIGN.md) records original
positive-coefficient Poisson transmission on `(0,2l)`. Original cell equations,
zero endpoints, state continuity and conductive-flux continuity determine the
interface value and every physical feasible state. The existing interval Poisson
uniqueness is reused after scaling and an affine boundary lift. Native calculus,
Lebesgue-null interface handling and integration by parts derive the actual
physical weak equation. Native integration computes the original compliance.

The original material densities determine the physical coefficient by declared
linear interpolation between distinct positive phases. Native physical volume
integration identifies the original budget. An exact nonnegative compliance gap
constructs a global equal-density optimum and proves density uniqueness against
every original feasible design-state pair. At budget one, exactly two reflected
binary placements minimize; an exact strict gap separates their actual physical
cost from the density optimum. Native checks distinguish the reflected states,
compute the physical cost, flux and volume, and include arbitrary original states,
endpoint budgets, non-unit domains and the weak equation.

Only entry 24.15 advances Open→Partial; current P2 coverage is
3 Checked, 56 Partial and 5 Open. All earlier mathematical modules, theorem IDs,
proof revisions and publication metadata are preserved. This is a finite-cell
box extension of binary designs with positive phases and linear interpolation,
not a homogenized or continuum relaxation theorem. General material/topology
spaces, weak states and traces, general material sensitivity, nonlinear phase laws,
arbitrary cell families, true void/topology limits and algorithms remain.
The classical calculations use folklore provenance with no originality claim.

## A constructed original common-noise mean-field equilibrium

[The common-noise guide](COMMON_NOISE_MEAN_FIELD_GAMES.md) records the original
canonical Wiener × arbitrary native real P2 initial probability. Native L²
variables construct the actual noisy population laws. Native Fubini derives
their conditional-expectation identities for every bounded Borel test, given
the full common-history natural filtration. Borel-set measurability constructs
actual native Markov kernels; native P2 and Wiener moments derive the unbounded
conditional mean and its actual nondegenerate Gaussian common-noise law.

The original controls have actual strongly progressive time representatives;
the original progressive states solve the additive controlled Wiener integral
equation throughout the horizon. The constructed native control classes and
continuous physical paths satisfy those original conditions, with the initial
state and population derived almost surely. Their finite-variation drift is
native absolutely continuous and has the original time-control derivative.

The derived terminal conditional mean cancels common noise from the original
terminal tracking error. The existing all-L² control gap proves attained
expected optimality against every original progressive feasible finite-cost
deviation. Equality characterizes the actual native control classes almost
surely, and the original state at every horizon time on one event of probability
one, for that fixed constructed population. A coupled existence theorem
constructs the actual conditional population and its original best responses.

Native two-atom tests compute random conditional laws, variances, a Gaussian
conditional mean, a distinct unconditional mean, original expected costs and a
strictly worse feasible competitor. Borel-indicator conditional expectations,
zero noise/weight/duration and a rejected false pointwise initial law test the
scope. Only entry 20.23 advances Open→Partial; at that revision P2 coverage was
3 Checked, 55 Partial and 6 Open. General stochastic HJB/forward SPDEs,
common-noise master equations, higher measure calculus, idiosyncratic diffusion,
nonlinear or multidimensional games, additional private randomization, general
equilibrium uniqueness and finite-player limits remain.

## An actual moving-domain Poisson shape optimum

[The interval shape guide](INTERVAL_SHAPE_OPTIMIZATION.md) records the actual
physical domains `(0,l)`, `l∈[3/2,3]`, with original classical Dirichlet equation
`-y″=1`. Native FTC derives every original feasible state and proves uniqueness
on the physical domain. Native integration computes the original open-domain
squared tracking error and volume penalty. An exact global cost gap constructs
the actual optimum at length two, with cost `2/15`, and compares against every
original classical feasible shape-state pair. Only the optimal length and the
state inside its physical domain are unique.

Actual reference-domain bijections and native domain Jacobian/velocity give the
pulled-state material derivative and fixed-coordinate Eulerian state derivative.
Their native relation and the differentiated physical PDE include the nonzero
moving Dirichlet boundary datum. Native differentiation gives the original
domain-integral cost derivative. Tests check nonstationary competitor domains,
original physical integrals, different material/Eulerian boundary derivatives,
a cheaper excluded interval and feasible extensions that differ outside the PDE
domain. Entry 24.14 advances Open→Partial; at that revision P2 had
3 Checked, 54 Partial and 7 Open entries. General shapes, Sobolev/traces,
multidimensional or nonlinear PDE domains, adjoint/Hadamard sensitivity,
shape algorithms and topology/material design remain.

## Constructed first-order real mean-field games and master values

[The first-order mean-field guide](FIRST_ORDER_MEAN_FIELD_GAMES.md) records
original real dynamics with every native L² time control, actual absolutely
continuous states, native almost-everywhere ODEs and original state uniqueness.
Kinetic and terminal population-mean costs have a derived exact tracking gap,
a unique constructed native control and an attained original value. The
original action Hamiltonian minimum and the actual value's HJB are computed.

An arbitrary native real P2 initial law constructs the actual optimal-state
population, its preserved mean and W2 Lipschitz continuity. The original
current-law feedback and native differentiation under the initial-law integral
identify the weak zero-diffusion Fokker–Planck equation for every Schwartz test.
A coupled existence theorem constructs the value, population and own-law
optimal controls with verification against every original admissible control
and physical state. The attained remaining-horizon value has a computed coherent
native Lions derivative and solves the first-order master equation for every
current native P2 law. Actual continuation controls are optimal along the flow.

Native two-atom calculations identify the moving law, second moments, actual
controls and costs, time/space/Lions derivatives and a nonzero Schwartz-test
forward derivative. A nonconstant native ramp control has the optimal terminal
state but a strictly larger integrated kinetic cost. Native derivative uniqueness
rejects an extra spatial factor in the master derivative. Zero weight and zero
duration are checked. Entries 20.11, 20.22 and 23.17 advance Open→Partial, at
this finite-horizon, real, terminal-mean and zero-diffusion scope. At that
revision, P2 had 3 Checked, 53 Partial and 8 Open entries. The common-noise
extension above now constructs actual conditional populations and a progressive
equilibrium at the terminal-mean scope. General diffusion and stochastic PDEs,
nonlinear or multidimensional games, higher Lions calculus, master uniqueness,
finite-player approximation and stochastic learning remain.

## Constructed physical Sobolev state constraints

[The physical state-moment guide](SOBOLEV_STATE_CONSTRAINTS.md) records actual
constraints on the tempered H² state solving `I-(2π)⁻²Δ`, with its original
complex L² load and distributed actuator. Native inverse-Bessel observations
are computed from the original Schwartz tests, and uniqueness proves their
value for every original feasible state. An arbitrary family defines a derived
closed convex feasible control set. Positive control regularization constructs
a unique original feasible-pair optimum whenever a physical feasible control
exists. For finite families, an original strictly feasible control constructs
nonnegative complementary state multipliers and the actual Lagrangian VI.
The converse, unrestricted-control derivative identity and physical feasible-
pair quadratic growth are proved with the existing Sobolev, quadratic-control
and Slater foundations.

The native real-line regression constructs a smooth bump test and computes its
state moment for the actual interval load. Active and inactive thresholds,
a nonzero reduced gradient and multiplier, infeasible original data, empty
families and redundant constraints check existence and uniqueness scope.
Entry 24.10 advances Open→Partial. Together with the actual Gaussian Gibbs,
interacting-particle and discounted mirror-learning results in the primary
coverage ledger, the P2 counts at that revision were 3 Checked, 50 Partial and 11 Open.
Pointwise state bounds, boundary traces, physical L² tracking, PDE adjoint
multipliers and infinite constraint-space multipliers remain.

## Incorporated upstream foundation

This branch incorporates upstream `5a39225424281a8e1bbfc128fa26a03b661b1469`,
which constructs measurable-time Carathéodory solutions and Hilbert linear
adjoints using native absolute-continuity calculus. The [Carathéodory guide](CARATHEODORY.md)
records the exact integrable Lipschitz hypotheses, interval uniqueness, perturbation
bounds, provenance and source revision. Its original 22 new statement pins and
all P2 pins are retained together. The integrated branch runs the complete gates
before the merge commit. This supplies reusable evolution foundations; controlled
SDEs, McKean–Vlasov dynamics and general parabolic PDE control remain open.

Upstream `145d132b2d67a938b7859dc01fb850517093d361` adds actual bounded
Carathéodory–Peano paths on proper real normed spaces, shared superposition
measurability and continuous-map compactness, coupled L² feedback bounds, and
signed L¹ comparisons. Its 19 new pins are retained alongside the P2 milestones;
the imported proof and regression sources are unchanged. The global field
envelope and proper-space compactness assumptions remain explicit. This does
not establish local growth/continuation, controlled stochastic dynamics or a
general evolution PDE. The complete gates are rerun before the integration commit.

Upstream `6439171a1fd3310b3ce8a80992b71f844e6591d0` adds Poincaré recurrence
for standard real-time flows and nonnegative-time semiflows from finite invariant
measures at one positive step, including an actual recurrent-point constructor.
Its eight new statement pins and exact proof/regression sources are retained.
The upstream recurrence coverage row is incorporated without changing P2 labels.
Recurrence alone supplies neither distribution-dependent dynamics nor sampling
or equilibrium approximation rates. The integrated branch runs the complete gates.

Upstream `ac4fddde8fd5fa396f18688fe53b0601009e7ce4` constructs whole-line
Carathéodory evolution from locally integrable coefficients, including arbitrary
initial times, exact restart/inverse laws, all-parameter joint continuity and
actual evolution homeomorphisms. Its 14 new pins and exact proof/regression
sources are retained. The source branch remains untouched. These are evolution
foundations; distribution-dependent dynamics, controlled stochastic systems and
general evolution PDE control remain separate P2 objectives. The complete gates
are rerun before the integration commit.

Upstream `91332abe7bb2efcb6c18d66f7de320d62372c079` derives scalar barrier
preservation, forward invariance of actual Hilbert-space evolution in arbitrary
centered closed balls, quadratic dissipativity envelopes, and constructed driven
trajectories with explicit additive input gains. Its nine pins and exact source
and regression files are retained. The field assumptions, forward time and
positive-damping restrictions remain explicit in the
[invariance and input guide](INVARIANCE_AND_INPUTS.md). The two upstream coverage
updates do not change P2 labels. No distribution-dependent dynamics or general
PDE control conclusion is inferred. The integrated sources pass the complete quality gates.

Upstream `04a40edd7036bab44a84229210be2899761aae84` constructs actual
finite-interval and global forward autonomous differential-inclusion trajectories
from native upper-hemicontinuous, nonempty closed convex correspondence data with
bounded or globally linearly growing velocities. Its twelve pins and exact four
proof modules and regression source are retained. The
[inclusion guide](DIFFERENTIAL_INCLUSIONS.md) records the finite-dimensional scope,
derived trapping/envelope bounds and genuine nonconvex nonexistence counterexample.
The two upstream coverage updates leave P2 labels unchanged. Raw nonautonomous,
infinite-dimensional, controlled stochastic and general PDE existence remain
separate. The integrated sources pass the complete quality gates.

Upstream `c540723aeeea3fe76b4ec0057e1f1f6848b8615d` constructs actual global
forward Filippov trajectories from original a.e. linear-growth data under a
positive-open measure, using the proved raw Marchaud engine. Its thirteen pins
and exact three proof modules and regression source are retained. The
[Filippov guide](FILIPPOV.md) records the finite-dimensional autonomous scope,
null-modification calculus and the distinction between spatial a.e. agreement
and an ODE along a sliding trajectory. The upstream coverage update leaves P2
labels unchanged. Controlled stochastic laws, McKean–Vlasov dynamics and general
PDE control are not inferred. The integrated sources pass the complete quality gates.

Upstream `a643f51e15e2c3432271f54e5aeaab0e689ef2e7` adds the exact native
positive-contingent-cone criterion for closed-set forward invariance under the
actual constructed globally Lipschitz flow on proper real normed states, with a
frontier-only version. Its scalar lower-right Dini comparison and nonlinear
nearest-point argument reuse the existing cone and flow. Necessity retains
arbitrary real Banach states without closedness or properness. The original
proof, regression and source attribution are preserved, and all seven upstream
pins are retained alongside the P2 pins. Tests include a nonstationary sine
orbit in a disconnected nonconvex closed set and the failure of backward or
open-set invariance. The full integrated gates precede the merge commit.
General inclusion viability and broader infinite-dimensional sufficiency remain.

Upstream `cc8939fe692b00e979a9ff2dd51f959035974103` constructs actual projected
trajectories from continuous monotone fields and nonempty closed convex
constraints. Existing normal-cone maximality, monotone sums and implicit-Euler
evolution supply the path; native feasible derivatives and normal orthogonality
identify its tangent-cone projection equation a.e. in finite dimensions. Hilbert
feasibility, restart, contraction and VI stationarity retain arbitrary dimension.
The original proof and cubic boundary regressions are preserved, and all nine
upstream pins are retained alongside the P2 pins. No global field Lipschitz bound
or supplied path is an input. General nonmonotone projected fields and
infinite-dimensional a.e. strong equations remain. The full integrated gates
precede the merge commit.

Upstream `7f81e755e3a93265592c42faf94d34f868c6488f` constructs integrable
velocities for arbitrary Hilbert-valued real-parameter Lipschitz curves using
native weak L² compactness and indicator tests. Integral representation precedes
native a.e. differentiation, with no finite dimension, target separability or
supplied velocity. The existing actual maximal-monotone evolution from graph-domain
points and projected dynamics consequently satisfy their strong equations on
arbitrary real Hilbert spaces. Earlier finite-dimensional contracts are preserved.
The original three proof modules and new `ℓ²` corner/exponential regressions are
unchanged; all seven upstream pins are retained. The integrated branch runs the
complete gates before the merge commit. Initial points merely in the graph-domain
closure retain the earlier continuous integral-solution scope.

Upstream `d60827b99e0dab4bb554cef8c08cd6785a0399c5` constructs actual finite
and global forward nonautonomous inclusion trajectories on finite-dimensional
real normed states. Original closed space-time graphs, nonempty convex fibers
and linear state growth uniform on each compact time interval suffice. A proved
clock reduction and the existing autonomous and continuation engines derive
native local absolute continuity and the original a.e. inclusion. The selected
path is identified for x′=t*x and a genuinely multivalued time-dependent inward
fiber. Merely measurable time dependence and general infinite-dimensional
existence remain outside this construction. The original source and regression
are preserved exactly, and its three pins follow all P2 pins. No P2 label changes
or distribution-dependent stochastic/PDE conclusions are inferred. The full
integrated quality gates pass.

Upstream `0b3882dbf7722b67bc591c6acedb762887f55bb8`,
`9dbff2f68ead48b8b6ecc4ea8697366b151e48d0` and
`c028eb4b1dda41239b541ccfb80ddfa587743dfe` add native complex Banach
spectral stability, local nonlinear stability from original derivative data, and
time-uniform maximal-monotone Euler convergence with an actual native contraction
semiflow. Spectral results control operator-norm powers and actual iterates,
including large nonnormal transients and infinite-dimensional complex states.
The nonlinear power criterion needs only differentiability at the fixed point;
its trapping neighborhood, intermediate-iterate bounds and local asymptotic
stability are derived. It also applies directly over real normed states.
The constructed Hilbert monotone evolution converges uniformly on bounded
forward time intervals from closure-domain points and is bundled in native
`Flow NNReal`, preserving the existing topology and metric. Regressions derive
the stopped half-line path and prove a positive-time map can merge distinct
states. All three source modules and three regression files are preserved
exactly, and their seventeen pins follow all P2 pins. Three P0 entries advance
to Partial; P2 labels are unchanged. Real spectral complexification, continuous
time indirect stability and general Banach accretive generation remain explicit
gaps in the respective guides. The integrated sources pass all quality gates.

Upstream `a9626ba57b4dd1d8981613571b8d9ca29bf220f2` constructs actual
discrete chain laws from original Markov kernels and initial probabilities, using
native Ionescu–Tulcea trajectories. Deterministic conditional distributions and
the tower property give every bounded measurable finite-horizon test expectation.
A native stopped-sigma-algebra transfer theorem then proves the same identity at
any almost surely finite stopping time, without a deterministic time bound, on
nonempty standard Borel states. Actual stationary randomized controlled laws
are identified with the chain of their induced kernel and inherit this property.
The original two proof modules and regression are preserved byte-for-byte; all
twelve pins follow the existing P2 contracts. Tests compute one- and two-step
probabilities at a nonconstant stopping time, including a randomized controlled
model, and refute an anticipating stopping rule. Entry 4.06 advances to Partial;
P2 labels are unchanged. Continuous-time strong Markov theory, broader test
integrability and distribution-dependent dynamics remain separate. The full
integrated quality gates pass with unchanged dependency pins.

Upstream `a8ca33b26164da6645e7ff77609e8d07304e1268` constructs native
invariant probabilities from original weakly continuous Markov rows and a
continuous nonnegative function with compact sublevels and additive geometric
drift coefficient below one. Actual marginal and Cesàro moment bounds derive
tightness; a telescoping transition defect, native Prokhorov compactness and
Portmanteau construct the invariant law and its finite moment. The shared
Krylov–Bogoliubov theorem also supplies a subsequence of the actual averages;
compact states require only original row continuity and an initial state.
The separable metric Borel state space need not be complete or locally compact.
The original two proof modules and regression are retained byte-for-byte and
all sixteen upstream pins follow the existing P2 contracts. Noncompact real-line
regressions identify the selected laws for an affine contraction and a Gaussian
kernel and refute integrable invariance of translation at coefficient one.
Entry 4.12 advances to Partial and 4.07 gains precise general-state evidence;
P2 labels are unchanged. Harris recurrence, non-Feller criteria, general
uniqueness, mixing and distribution-dependent dynamics remain separate. Full
integrated quality gates pass with unchanged dependency pins.

Upstream `c2c00da967c60a0b57993f4e3adb2d1f40e5a5b1` constructs original
joint-kernel and same-noise random-map couplings and proves contraction of
actual marginal-law iterates in the original extended W1 cost. Strict
contraction gives weak convergence at finite initial cost and uniqueness in
each finite-distance invariant class. Original measurable contractive random
updates on proper second-countable Borel metric states construct an invariant
law from one finite noise-displacement moment, with a derived first moment and
geometric mixing from every finite-first-moment initial law. Gaussian
autoregressive, zero-rate and unit-rate regressions check the actual laws.
The weak bridge additionally handles vanishing unbundled extended W1 cost
along countably generated filters without finite-moment assumptions.

This integration preserves the existing broader canonical unbundled
`ProbabilityTheory.wassersteinOneEDist_eq_zero_iff` and its old statement pin.
The incoming native-probability statement is exposed as
`MeasureTheory.ProbabilityMeasure.wassersteinOneEDist_eq_zero_iff`, with its
proof replaced by an application of the existing theorem. The mixing uniqueness
proof calls that wrapper; all other upstream kernel, random-map, weak-convergence
and mixing proofs retain their original mathematics. Both regression files and
taxonomy extensions are preserved exactly. All twenty-two incoming contracts
are retained, with this one explicit namespace adaptation, after the existing
991 pins. Entries 4.11 and 4.13 advance to Partial; P2 labels are unchanged.
Measurable coupling selection, infinite-mass gluing, noncontractive mixing and
invariant-law construction on nonproper complete states remain separate.
The integrated sources pass every quality gate with unchanged dependency pins.

Upstream `0949bee67dc788d4d4b1cb917e75997d30c6c59e` identifies actual sampled
Markov and stationary controlled coordinate laws with original kernel-law
iterates, then transfers the existing transport and native weak mixing bounds.
The marginal, mixing and sampled-coordinate regression files are preserved
exactly. Its explicit conditional-product gluing is retained separately in
`Wasserstein.ConditionalGluing`; the earlier broader finite-mass gluing source
and its canonical triangle remain unchanged. The incoming probability triangle
is namespaced as `MeasureTheory.ProbabilityMeasure.wassersteinOneEDist_triangle`
and proved directly from the existing unbundled theorem. The gluing regression
changes only this call and its import. The wrapper is supporting folklore,
without a duplicate headline or P2 coverage credit.

Its successor `055671a9d22d064324fe4c3038fd82f61587d29d` proves arithmetic
Kronecker convergence from ordered weighted partial sums, native martingale
strong laws from weighted second moments or bounded differences, and actual
Markov-path empirical limits from a bounded Poisson bias. Original finite
common-minorization rows construct both the invariant law and Poisson bias.
All three source modules and both regression files are retained exactly.
Persistent random transitions, a transient absorbing state, periodic paths and
conditionally convergent alternating harmonic weights test the stated scope.
The finite ergodic result records its adapted relation to Norris, Section 1.10;
the other new headlines are folklore. This reuses the existing martingale-series,
trajectory, Poisson and invariant-law foundations instead of duplicating them.

All twenty incoming contracts follow the existing 1,018 pins, with the single
namespace adaptation above. Entry 4.09 gains exact pathwise evidence; 4.11 and
4.13 gain actual-coordinate and conditional-product evidence. P2 labels and
counts are unchanged. Full integrated quality gates pass with unchanged
dependency pins. General Harris and
unbounded-observable laws, measurable coupling selection, infinite-mass
gluing remain separate. W2 completeness is proved in milestone 22.

Upstream `6144c2c3684f071e3b012d4b2fa2b448ace25129` derives actual-path Azuma
concentration from original future adaptedness, conditional centering and
bounded increments, reusing the existing conditional Hoeffding and native MGF
sum and tail theorems. Original finite common-minorization rows construct the
invariant law and Green-series Poisson bias with a derived norm bound, then give
sampled empirical-average tails from every initial probability. The existing
strong-law proof is factored through shared original Poisson innovations without
changing its statements.

Its successor `a378cd82331154b26009a51d94feb511a55bc815` derives conservative
one- and two-sided Bernstein bounds from the original bounded increments and
time-varying deterministic conditional second-moment bounds on arbitrary native
probability spaces. Native exponential remainders, conditional pull-out and the
tower property derive the restricted MGF estimate; native Chernoff gives the tail.
The actual chain's conditional innovation variance is derived from the original
Poisson row variance. Shared endpoint-event identities give variance-sensitive
actual sampled-average bounds and raw finite Doeblin corollaries. Persistent,
transient and zero-variance regressions compute the actual row variances and
tails, including full minorization and degenerate denominators.

All eight affected source modules and both regression files are retained exactly
from these canonical upstream revisions. All eighteen incoming contracts follow
the existing 1,060 pins, with every prior P2 contract unchanged. Entries 4.16 and
4.18 advance Unassessed→Partial; P2 counts stay 2 Checked, 35 Partial, 27 Open.
Sharper constants, unbounded increments and new applications to actual interacting
particle or nonlinear mean-field laws still need their own proofs. No P2
approximation or sampling claim follows just from these shared bounds. Full
integrated quality gates pass with unchanged dependency pins.

Upstream `3b124ebb34fdeb9b64ac4c6ab4b04deabdb1097d` extends the same original
conditional exponential estimate to its actual random conditional square. It
constructs a native nonnegative exponential supermartingale compensated by the
original predictable variance. Native bounded hitting times and optional stopping
give Ville's inequality, extended to all discrete times by native continuity
from below. One- and two-sided Freedman bounds control all-time crossings while
the actual conditional-variance sum stays within the given budget. Native actual
Poisson conditional variances identify that budget from the original kernel rows
at every horizon almost surely. A two-state regression has different row variances,
so the sampled budget genuinely depends on the state path.

All five affected source modules and the regression are retained exactly, and
all eleven incoming contracts follow all 1,107 existing pins. The deterministic
Bernstein statements, native transport metrics and general gluing are preserved.
Entries 4.16 and 4.18 gain this reviewed scope with unchanged labels. P2 counts
stay 2 Checked, 36 Partial, 26 Open. Constants are conservative and increments
have an absolute bound; sharper constants, one-sided bounds, unbounded increments
and applications to actual interacting particles or nonlinear mean-field sampling
remain separate. Full integrated quality gates pass with unchanged dependency pins.

Upstream `e61b1940d4d73d6afabf8628d91c37f6e51eb4ca` calibrates actual
predictable-variance Freedman events with an explicit square-root/log radius.
A proved summable failure allocation controls every dyadic variance level and
every horizon simultaneously. Native power approximation constructs a level
from the observed original variance, with its covering bound within twice the
larger of that variance and a positive regularization. Original bounded
martingale differences therefore give all-time variance-adaptive confidence
without a supplied variance budget or level-selection certificate. Actual
Poisson row-variance sums give empirical confidence for every initial law.
The state-dependent two-row regression checks the actual data-selected radius.

Both proof modules and the regression are retained exactly; all ten incoming
contracts follow all 1,144 earlier pins. Existing Freedman, native gluing and
W1/W2 contracts remain unchanged. Entry 4.17 advances Unassessed→Partial and
4.18 gains this evidence; P2 stays 2 Checked, 37 Partial, 25 Open. Positive
regularization and an absolute increment bound remain explicit. Vector/matrix,
unbounded-increment and sharper-mixture extensions, and applications to actual
interacting particles or nonlinear mean-field sampling remain separate. Full
integrated quality gates pass with unchanged dependency pins.

## Incorporated native irreducibility and powered mixing

Canonical upstream `8632900dd1188becf53f03adc8fefbcdd278400c` follows exact
parent `e61b1940d4d73d6afabf8628d91c37f6e51eb4ca`. Its
[native finite-chain guide](FINITE_PRIMITIVE_MIXING.md) records the exact
matrix/kernel power and graph/counting-measure irreducibility equivalences.
Original graph irreducibility and positive holding entries construct a positive
power; native primitivity also supplies such a power directly. A finite column
minimum then constructs a positive common component. Existing finite invariant
existence, Doeblin contraction and original one-step nonexpansion give a unique
original invariant law, every-horizon geometric block bound and actual limit.
No invariant law, exponent, minorization or mixing certificate is supplied to
the raw-data theorems.

All five proof modules and the regression were read in full and are byte-exact
canonical source. A sparse lazy three-cycle has no positive one-step common
component, but has a checked two-step rate, including odd horizons; original
invariant equations identify the constructed uniform law. A periodic toggle
checks irreducibility without positive holding. All 18 new contracts are
appended after the 1,161 existing pins, and the complete integrated gates run
before the merge commit. Entry 4.08 advances Unassessed→Partial; P2 remains
2 Checked, 37 Partial, 25 Open. General period/gcd and aperiodicity theory and
general-state mixing remain. No finite-particle or propagation conclusion is
credited. Dependency pins are unchanged.

## Incorporated original irreducible Poisson solutions and confidence

Canonical upstream `5b8d28eca5dbf2396834fd529d63548750029220` follows
`8632900dd1188becf53f03adc8fefbcdd278400c`; its direct child is
`99d48f761b1cd415dcced3ac0fb8785a9b6e68b7`. The
[original-chain Poisson guide](FINITE_IRREDUCIBLE_POISSON.md) records constructed
unique invariant probabilities, centered original one-step Poisson solutions
and uniform bias constants from finite native graph irreducibility, including
periodic chains. A finite orbit of the existing powered Green-series solver,
internal lazification and exact one-half rescaling recover the original equation.
The existing native sampled-path martingale law then gives actual original
empirical limits from every initial probability.

The [confidence extension](IRREDUCIBLE_MARKOV_CONFIDENCE.md) derives native
original row variances and their finite maximum, bounded by the squared bias
norm. Constructed original biases give empirical exponential/Bernstein tails,
all-time Freedman bounds and self-normalized confidence from original graph
data. Every conclusion uses the original trajectory measure and original row
variances. Periodic three-cycle tests compute the selected bias and refute
summability of the original centered Green series; asymmetric two-state tests
compute the selected bias and different row variances `1/3` and `4/9`. A periodic
toggle has nonzero bias norm but zero original row variances.

All six new proof modules, the matrix-to-kernel instance extension and both
regressions were reviewed in full and retain exact canonical source. Both
canonical objects reproduce their published hashes and pass `git fsck`. All
37 new contracts follow the 1,210 prior names and statements, and complete
integrated gates precede the merge commit. Entries 4.07, 4.09, 4.14 and 4.18 gain
evidence; P2 stays 2 Checked, 39 Partial, 23 Open. General-state/unbounded theory,
sharper constants and actual interacting-particle approximations remain.
Dependency pins are preserved.

## Incorporated bounded martingale and finite irreducible Gaussian limits

Canonical revisions `1f72e347d777cbca14c69e1ceef9a4c907c0e921` and
`5e24787ec7f140d992ef211d9e9f411a93daafc5` derive actual normalized Gaussian
limits from original bounded martingale differences. The stronger result uses
convergence in probability of the actual averaged native conditional-square
sum. Its characteristic compensation and vanishing Taylor error are derived;
no characteristic approximation or alternative variance process is supplied.

For original finite irreducible stochastic rows, the existing invariant and
centered-bias construction and actual sampled strong law discharge the variance
criterion for every observable and every initial law. Native Slutsky removes
the bounded original Poisson endpoint correction. A periodic five-state chain
has common variance and unequal fourth moments; asymmetric binary rows have
unequal native row variances and computed Gaussian variance `10/27`; a periodic
deterministic toggle gives a zero-variance Gaussian limit.

The earlier common-variance APIs, all 1,272 earlier statement pins, native weak
and Sobolev PDE Nash results and permanent theorem identities are retained.
Nineteen contracts were appended. At those revisions, entry 4.15 advanced
Unassessed→Partial while P2 had 2 Checked, 40 Partial, 22 Open. Particle approximation, propagation of
chaos, nonlinear mean-field sampling, unbounded increments and general
Lindeberg or triangular-array results are separate scope.

## Existing P2 foundations, without inflated coverage

- Finite discounted MFGs already construct occupancies, consistent equilibria,
  actual stationary policies optimal against full-history deviations, and unique
  populations under strict finite-vector Lasry–Lions monotonicity. The original
  population has mass `1/(1-discount)`, not one. Milestone 26 separately constructs
  equilibria for continuous law-dependent transitions, using a probability-valued
  normalized discounted population and preserving frozen full-history optimality.
  These do not prove a continuous-state PDE MFG.
- `Wasserstein.Basic` and `Wasserstein.Two` define coupling infima and prove
  symmetry, self-cost, moment finiteness and coupling bounds. `Wasserstein.Gluing`
  now constructs finite measure gluing and the extended W1 triangle. `Separation`
  and `One` prove separation and construct a genuine finite-first-moment W1 metric.
  `TwoTriangle` proves the extended W2 triangle, W1 comparison, probability
  separation and exact quadratic Dirac optima. `TwoMetric` constructs its actual
  finite-second-moment metric and W1 inclusion, and the metric JKO bridge preserves
  the original feasible set and penalty. Milestones 21–22 prove W1 and W2 completeness; reverse convergence criteria remain; `toReal` has checked false triangle
  and separation claims when its relevant extended costs are infinite.
- `Wasserstein.Real` constructs the quantile coupling and proves optimal W1 cost
  on the real line. `Game.Transport.Finite` proves optimal sorted equal-weight
  quadratic matching. General probability/Polish attainment is proved separately
  in `Wasserstein.Compact`, using actual weak cost semicontinuity and native Prokhorov.
- The easy Kantorovich–Rubinstein inequality bounds Lipschitz expectation
  differences. Milestone 18 proves finite strong duality separately; general
  measure-space strong transport duality remains.
- `IsJKOStep` is the original minimizer predicate with dissipation and total-cost
  bounds. Milestone 12 constructs unique actual steps for continuous nonnegative
  convex potentials with a quadratic upper bound. General entropy/interaction,
  signed and noncompact JKO minimizers beyond the actual convex potential
  class of milestone 13, compact-state class of milestone 14, and noncompact
  weakly compact energy-sublevel class of milestone 15 remain.
- The metric minimizing-movement development constructs proximal steps and EVI
  limits on complete compatible anchored geometries, for finite energies with
  closed epigraphs, lower bounds, nonnegative curvature and finite initial slope.
  The compatible Hilbert Wasserstein geometry and original-step discrete EVI are
  constructed in milestone 11; W2 completeness in milestone 22. Broader Wasserstein minimizers, continuum limits and
  diffusion identification remain.
- Synchronous Langevin contraction is a pathwise same-noise estimate. Separately, [Langevin and MFRL](LANGEVIN_AND_MFRL.md) now constructs the continuous-time 1D overdamped Langevin diffusion over `wienerMeasure` with proved Gibbs invariance and exponential `W2` convergence (`23.18`), and constructs the discrete ULA Markov kernel with its exact biased Gaussian stationary law, `O(h)` Gibbs bias, positive bias lower bound, and `O(√h)` continuous-time `W2` discretization error (`23.19`); nonquadratic and multidimensional diffusions remain.

## Independent development order

| Next development | Roadmap entries | Required foundations and remaining proof |
| --- | --- | --- |
| General potential MFG and control | 20.03 (`Checked`), 20.05–20.10 (`Checked`), 20.12–20.14 (`Checked`) | [General MFG guide](MFG_GENERAL_CHECKED.md) discharges `20.09`, `20.10`, and `20.12`, [Continuous MFG guide](MFG_EXISTENCE_CONTROL_CHECKED.md) discharges `20.05`–`20.08`, `20.13`, and `20.14`, and [MFG dynamics & learning guide](MFG_DYNAMICS_LEARNING_CHECKED.md) now discharges `20.03` (non-additive feature interactions, uniform-Lipschitz `N`-particle well-posedness, and `O(1/√N)` Sznitman propagation of chaos) to `Checked`. |
| Finite transport duality and scaling | 23.04 (`Checked`), 23.06 (`Checked`), 23.07 (`Checked`) | Compactness, finite attainment/gluing and unique entropic minima are proved in milestones 3–4; full finite dual attainment and complementary slackness in milestone 18; finite Sinkhorn scaling in milestone 25; [General Wasserstein](WASSERSTEIN_GENERAL.md) discharges `23.04` to `Checked`. [General entropic & DRO](GENERAL_ENTROPIC_DRO.md) now discharges `23.06` (general-space KL Pythagoras, unique EOT, Fenchel–Rockafellar strong duality, and Polish `ε → 0⁺` convergence/cluster optimality) and `23.07` (general measurable-space Birkhoff/Hilbert Sinkhorn contraction, fixed-point potentials, and geometric TV/KL decay) to `Checked`. |
| Brenier transport maps | 23.05 (`Checked`) | Milestone 34 constructs 1D Gaussian Brenier maps; [Wasserstein flows](WASSERSTEIN_FLOWS_CHECKED.md) (`MultidimBrenier.lean`) now discharges `23.05` to `Checked` with multidimensional Brenier–McCann existence and `μ`-a.e. uniqueness on `EuclideanSpace ℝ (Fin d)` (`μ ≪ volume`) and positive-definite matrix Gaussian transport with the Bures–Wasserstein trace formula. |
| Wasserstein completeness, geometry and attainment | 23.01 (`Checked`), 23.03 (`Checked`), 23.08 (`Checked`) | Gluing and W1/W2 completeness are proved in milestones 5–8 and 20–22; Polish optimal plans in milestone 9. [General Wasserstein](WASSERSTEIN_GENERAL.md) now discharges `23.01` (`MetricSpace`/`CompleteSpace` `WassersteinPProbability p o` for `1 ≤ p < ∞` and weak-plus-moment equivalence) and `23.08` (KRN measurable geodesic selection on proper midpoint spaces and Polish/Banach `W_p` geodesics) to `Checked`. |
| Wasserstein barycenters | 23.10 (`Checked`) | Milestone 19 proves compact-state barycenter existence; [Wasserstein flows](WASSERSTEIN_FLOWS_CHECKED.md) (`GeneralBarycenters.lean`, `MultidimBrenier.lean`) now discharges `23.10` to `Checked` with proper-space existence, Agueh–Carlier multimarginal equivalence, unconditional Hilbert-space existence, and uniqueness under deterministic plans or an absolutely continuous Euclidean marginal. |
| General measure optimization and JKO | 23.09 (`Checked`), 23.10 (`Checked`), 23.11, 23.12–23.16 (`Checked`) | Weak potential semicontinuity, anchored Hilbert EVI, extended-potential JKO, and compact/noncompact minimizers are proved in milestones 9–15. [General Wasserstein](WASSERSTEIN_GENERAL.md) discharges `23.09`, [Wasserstein flows](WASSERSTEIN_FLOWS_CHECKED.md) discharges `23.10` and `23.14`–`23.16`, and [Free energy & Fokker–Planck](FREE_ENERGY_FOKKER_PLANCK.md) (`ExtendedFreeEnergy.lean`, `FreeEnergyJKO.lean`) now discharges `23.12` (Polish extended free energy, Donsker–Varadhan duality, strict KL convexity, weak LSC/compactness/`P₂` coercivity) and `23.13` (unconditional Polish free-energy JKO existence, coercive JKO existence, infinite-horizon `W₂²` dissipation, KL uniqueness, and Brenier–McCann Euclidean uniqueness) to `Checked`. Entry `23.11` remains Partial. |
| Wasserstein robust optimization | 23.23 (`Checked`) | [General entropic & DRO](GENERAL_ENTROPIC_DRO.md) discharges `23.23` to `Checked` with arbitrary metric Borel weak duality, separable/Polish Blanchet–Murthy / Gao–Kleywegt strong duality without compactness or finite moment bounds, compact worst-case ball attainment, and `W₁` Kantorovich–Lipschitz regularization (extending milestone 29 finite Wasserstein robust duality). |
| Measure-valued variational inequalities | 23.11 | Milestone 32 constructs native solutions for arbitrary weak-to-uniform continuous fields on compact metric Borel states, with derived original continuous-kernel fields, pointwise/ae/attained-state optimality and strict measure-monotonicity full-law uniqueness. Milestone 31 retains exact potential-energy gaps. Extend to noncompact coercive/moment settings, further feasible measure constraints, weaker field regularity and quantitative algorithms. |
| Mean-field approximation and learning | 20.15–20.19 (`Checked`), 23.21 (`Checked`) | [Sampling & chaos guide](SAMPLING_AND_CHAOS_CHECKED.md) discharges `20.18`, `20.19`, and `23.21`, [MFG dynamics & learning guide](MFG_DYNAMICS_LEARNING_CHECKED.md) discharges `20.16` and `20.17`, and [Multidimensional HJB–FP, MFRL, master equations, and common-noise guide](MFG_HJB_MASTER_CHECKED.md) (`GeneralMFRL.lean`, `ContinuousSoftMFRL.lean`) now discharges `20.15` (unconditional Kakutani regularized MFE existence, vanishing-temperature convergence, Hilbert Robbins–Monro MFRL, and compact Polish continuous-state soft-Bellman MFEs) to `Checked`. |
| Measure differentiation and MFG PDEs | 20.01–20.02 (`Checked`), 20.04 (`Checked`), 20.11 (`Checked`), 20.20–20.23 (`Checked`) | [General MFG guide](MFG_GENERAL_CHECKED.md) discharges `20.20` and `20.21`, [Sampling & chaos guide](SAMPLING_AND_CHAOS_CHECKED.md) discharges `20.04`, [MFG dynamics & learning guide](MFG_DYNAMICS_LEARNING_CHECKED.md) discharges `20.01` and `20.02`, and [Multidimensional HJB–FP, MFRL, master equations, and common-noise guide](MFG_HJB_MASTER_CHECKED.md) (`CoupledHJBFokkerPlanck.lean`, `MultidimColeHopf.lean`, `GeneralMasterEquation.lean`, `GeneralCommonNoiseMFG.lean`) now discharges `20.11` (multidimensional viscous HJB–FP uniqueness, LQ existence, and Cole–Hopf heat-kernel existence), `20.22` (second-order viscous + common-noise master equations), and `20.23` (canonical `m`-dim common-noise Wiener MFGs, conditional uniqueness, and constructive `d`-dim LQ equilibrium) to `Checked`, completing all of Section 20. |
| Elliptic realizations and discretized controls | 24.01–24.03 (`Checked`), 24.06–24.09 (`Checked`), 24.11–24.13 (`Checked`), 24.16–24.18 (`Checked`) | [Sobolev & P1 FEM guide](SOBOLEV_FEM_CONTROL.md) discharges `24.01`–`24.03`, `24.06`–`24.09`, and `24.16`–`24.18`, and [Section 24 PDE-constrained control frontier](PDE_FRONTIER_CHECKED.md) (`PointwiseStateConstrainedPDE.lean`, `SemilinearEvolutionNash.lean`) now discharges `24.11` (1D semilinear pointwise Radon KKT, Casas 1986), `24.12` (semilinear parabolic reduced derivative and backward adjoint VI), and `24.13` (nonpotential PDE Nash existence/uniqueness and semilinear 1D coupled adjoints) to `Checked`. |
| Evolution, constrained and geometric PDE control | 24.04–24.05 (`Checked`), 24.10 (`Checked`), 24.14–24.15 (`Checked`) | [Section 24 PDE-constrained control frontier](PDE_FRONTIER_CHECKED.md) (`PDE/Parabolic/Semilinear.lean`, `SobolevEvolution.lean`, `PointwiseStateConstrainedPDE.lean`, `ShapeSobolev.lean`, `Homogenization1D.lean`, `ContinuumTopology.lean`) now discharges `24.04`–`24.05` (`(n+1)`-dim Dirichlet/Robin heat and wave control + semilinear parabolic mild/weak/adjoint duality), `24.10` (Banach Slater Riesz–Markov Radon multipliers + 1D linear/bilateral pointwise state constraints, Casas 1986), `24.14` (abstract Hilbert `C¹` shape optimization + moving `(n+1)`-dim boxes), and `24.15` (`(n+1)`-dim `L^∞` conductivity sensitivity + Helmholtz-filtered 1D SIMP + 1D `H`-convergence) to `Checked`, completing all 18 entries of Section 24. |
| Diffusions, free energies, bridges and sampling | 23.12 (`Checked`), 23.17–23.22 (`Checked`) | [General entropic & DRO](GENERAL_ENTROPIC_DRO.md) discharges `23.22`, [Free energy & Fokker–Planck](FREE_ENERGY_FOKKER_PLANCK.md) discharges `23.12` and `23.17`, [Sampling & chaos](SAMPLING_AND_CHAOS_CHECKED.md) discharges `23.20` and `23.21`, and [Multidimensional nonquadratic Langevin guide](MULTIDIM_LANGEVIN_CHECKED.md) (`MultidimWiener.lean`, `MultidimLangevinSDE.lean`, `MultidimLangevinDiffusion.lean`, `MultidimLangevinBias.lean`, `MultidimLangevinInvariance.lean`) now discharges `23.18` (multidimensional `C¹` `m`-strongly convex `L`-smooth Langevin SDE, Chapman–Kolmogorov semigroup, Bakry–Émery `W₂` contraction, exact Gibbs invariance, and uniqueness in `P₂(ℝ^d)`) and `23.19` (time-uniform `O(√(d h))` ULA `W₂` discretization error, vanishing stationary bias, and sharp `√(d m) h / 4` Gaussian bias lower bound) to `Checked` — **completing all 64/64 P2 entries (Sections 20, 23, and 24).** |

Every remaining entry has its exact current evidence or gap in
[the primary coverage ledger](../RESEARCH_PROGRAM.md). A reusable theorem may advance
several entries, but no entry is completed merely by adding a definition, assuming
its requested conclusion, or applying a finite-state result outside its scope.
