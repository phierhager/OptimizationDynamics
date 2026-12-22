# Actual JKO minimizers from original energy coercivity

[CoerciveJKO](../../OptimizationDynamics/Dynamics/OptimalTransport/CoerciveJKO.lean)
constructs actual finite extended JKO minimizers on complete second-countable Borel
metric state spaces. The state space may be noncompact. The original energy is a
nonnegative extended functional on measures, weakly lower semicontinuous on native
probabilities. Each of its **finite** sublevels must be weakly compact. The input
is any original finite-second-moment probability; one such probability with finite
energy supplies a competitor. The timestep is positive.

## Derived penalized compactness

The proof reuses the actual `jkoCouplingObjective` and its weak lower
semicontinuity from [compact-state JKO](COMPACT_JKO.md). It fixes only the second
marginal to the original input; the first marginal remains free. In a lifted
objective sublevel of finite height M, the first marginal has original energy at
most M. Weak compactness of this unpenalized energy sublevel gives uniform
marginal tightness by native Prokhorov. The fixed second marginal is tight, too.
Product tightness makes the joint sublevel relatively compact. Its closedness
follows from the already proved lifted lower semicontinuity and continuity of
marginal push-forward. Thus penalized sublevel compactness is a conclusion, not
an assumed optimizer or compactness certificate for the requested JKO problem.

`isCompact_jkoCouplingObjective_sublevel` exposes this result for the actual
set of native joint probabilities. It requires compactness only at finite
energy levels; compactness of all probabilities or of the infinite sublevel is
not a hypothesis. No probability topology or metric instance is replaced.

## Finite attained original measure-space objectives

The proved Polish optimal-transport constructor supplies an actual quadratic
coupling between the finite-energy competitor and the original input. Their
second moments give a finite lifted comparison value M. The corresponding
nonempty compact sublevel has an actual minimum. This minimum compares globally:
inside the sublevel use its minimality, and outside it the objective exceeds M.

The positive timestep gives a strictly positive finite penalty coefficient.
Finite attained lifted value therefore derives a finite actual quadratic plan
integral. The reusable `IsCoupling.secondMoment_lt_top_left` then proves the
output marginal's second moment is finite: integrate the actual pointwise
squared-distance triangle bound and identify both original marginal integrals.
The output moment is not an assumption or a consequence of state compactness.
This lemma applies to raw couplings without a probability hypothesis.

Each original feasible competing measure has an actual optimal plan against the
fixed input. Comparing these plans proves the chosen first marginal minimizes
`extendedJKOObjective` on exactly the original `secondMomentProbabilities o` set.
`exists_finite_isExtendedJKOStep_of_compact_energy_sublevels` returns an actual
measure-space JKO step with finite energy and finite attained objective. All
infinite-energy competitors remain in the comparison set. No convexity, finite
input energy, supplied measure minimizer or W2 completeness is required.

## Independent noncompact regression

[CoerciveJKO](../../OptimizationDynamicsTest/Dynamics/CoerciveJKO.lean) works on the native
real line. Its energy is zero only at the two Dirac laws at zero and one and
infinite at every other measure. The test derives weak lower semicontinuity and
compactness of every finite energy sublevel as an actual finite set of native
probabilities. This nonconvex hard functional is not a potential integral: it
excludes mixtures of its two finite-energy measures.

The input is the Dirac law at one half, with its finite second moment derived by
the existing Dirac constructor and its energy separately proved infinite. The
general coercive theorem constructs a finite minimizer on the entire original
measure domain. Every minimizer is independently classified as one of the two
endpoint laws; exact original Dirac transport calculations give attained
objective 1/8 at timestep one. No compact-space instance is installed on the real
line, and no minimizer is supplied to the existence theorem.

The two standard headlines have reviewed `@[folklore]` titles. They and the
coupling moment-transfer contract are pinned; every earlier statement pin is
retained. The proof reuses the native weak probability topology, Prokhorov,
existing weak integral lower semicontinuity and constructed Polish optimal plans.
No new axiom or `sorry` is introduced.

## Remaining scope

Entry 23.13 stays Partial. Weak compactness of finite original energy sublevels
is explicit; this theorem does not derive that condition for a new entropy or
interaction functional. Signed energies and coercivity criteria that use the
transport penalty without compact unpenalized energy sublevels remain.
[W2 completeness](WASSERSTEIN_TWO_COMPLETENESS.md) is proved separately.
Continuum limits and diffusion/PDE identification remain in the
[P2 plan](P2_FORMALIZATION.md).
