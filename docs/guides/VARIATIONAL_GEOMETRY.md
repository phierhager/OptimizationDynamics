# Subgradients and variational tangent and normal geometry

[VariationalGeometry](../../OptimizationDynamics/Foundations/Analysis/Calculus/VariationalGeometry.lean)
works in `OptimizationDynamics.VariationalAnalysis`. Regular normals and regular subgradients
use neighborhood inequalities in arbitrary real seminormed spaces. Norm-limiting normal
closedness, convex exactness, and the epigraph characterization use real normed spaces.
No finite-dimensionality or completeness is imposed on these general results.

## Regular and norm-limiting normals

`frechetNormalCone S x` contains the continuous dual functionals `ξ` with `x ∈ S` and

```text
ξ (y - x) ≤ ε * ‖y - x‖
```

eventually for `y → x` within `S`, for every `ε > 0`. It is empty outside `S`. Its values
are closed and convex, closed under addition and nonnegative scalar multiplication.
Every regular normal pairs nonpositively with the existing mathlib Bouligand contingent
cone `tangentConeAt ℝ≥0 S x`; the tangent cone is not redefined.

`limitingNormalCone S x` consists of norm limits of regular normals along norm-convergent
feasible sequences approaching `x`. It is norm closed and closed under nonnegative scaling,
but need not be convex. Nonemptiness implies `x ∈ closure S`; for closed `S`, this gives
feasibility. On nonclosed sets, a limiting normal can exist at an exterior boundary point
even though the regular normal there is empty.

This is explicitly a **norm-limiting** construction. Weak-star limiting normals in general
Banach spaces are not identified with it. Open sets have only the zero normal at feasible
points. At each feasible point of any convex set, regular and norm-limiting normals agree;
closedness of that convex set is not needed.

[VariationalNormals](../../OptimizationDynamics/VI/VariationalNormals.lean) identifies both
cones with the existing `OptimizationDynamics.normalCone S x` at feasible convex points.
The existing cone is a global polar defined even outside `S`, so the bridge retains
feasibility explicitly. The existing Hilbert normal-cone operator and its projection
resolvent therefore remain the canonical convex interfaces.

## Contingent and Clarke tangent cones

[TangentCone](../../OptimizationDynamics/Foundations/Analysis/Calculus/TangentCone.lean) develops
mathlib's existing `tangentConeAt ℝ≥0 S x`, also abbreviated upstream as `posTangentConeAt`.
No second contingent-cone definition is introduced. The port proves closedness, nonnegative
scaling, translation invariance, positive-step sequential characterizations, the exact binary
union rule, intersection and product inclusions, and continuous linear transport. Interval
and finite-box directions have exactly the expected active-boundary signs, including empty
coordinate types. For a convex set at a feasible point, the cone is the closure of the
nonnegative feasible chords; continuous linear images retain the necessary closure. A closed
subspace meeting the interior of the convex set satisfies the qualified intersection rule.

[ClarkeGeometry](../../OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeGeometry.lean)
defines `distClarkeTangentCone S x` by closure membership and

```text
clarkeDirDeriv (fun y ↦ Metric.infDist y S) x v = 0.
```

The closure guard is essential because mathlib defines `Metric.infDist x ∅ = 0`.
The cone is empty outside the closure, closed, convex, and closed under nonnegative scaling.
A vanishing positive-time distance ratio constructs actual nearby points in `S` and hence
membership in the existing contingent cone. Clarke tangent directions satisfy that ratio
condition. The inclusion into the contingent cone can be strict: a dyadic set at zero has
contingent direction `1`, while its gaps exclude that Clarke direction. On convex sets at
feasible points the Clarke and contingent cones agree. A tangent descent direction on a
convex set also supplies one feasible chord that remains a descent direction at nearby
feasible points.

`dualClarkeNormalCone S x` requires `x ∈ closure S` and pairs nonpositively with every
Clarke tangent direction. Its values are convex and weak-star closed, using the existing
weak dual and direct pairing inequalities. Every regular normal is a Clarke normal.
At feasible convex points it satisfies the global supporting inequality; the higher-layer
[VI bridge](../../OptimizationDynamics/VI/VariationalNormals.lean) identifies it with the
existing normal cone. Thus all three normal constructions agree there, with feasibility
retained explicitly. No weak-star limiting normal identification is asserted.

For any locally Lipschitz real objective and constrained local minimum at `x ∈ S`, exact
distance penalization and the actual Clarke sum decomposition construct `ξ ∈ clarkeSubdiff f x`
and `η ∈ dualClarkeNormalCone S x` with `ξ + η = 0`. Closedness, completeness, finite
dimension, and a supplied stationarity witness are unnecessary. Strictly inactive continuous
inequalities may be dropped locally from the Clarke normal constraint.

[ClarkeConstraints](../../OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeConstraints.lean)
proves the Hiriart-Urruty normal-intersection inclusion for a locally Lipschitz inequality
`G ≤ 0` under a strict Clarke tangent descent direction for `G` in the base set. Its weak-star
closed-sum proof bounds multipliers locally using that direction; it does not assume the
normal sum is closed. Evaluation separation and direct bipolar inequalities use existing
weak-dual machinery. The base set may be nonconvex or nonclosed.

Combining this rule with constrained Fermat constructs actual objective and constraint
gradients, a base-set normal, and a nonnegative multiplier with complementarity `r * G x = 0`
and stationarity `ξ + ν + r • η = 0`. Strict descent is required only when `G x = 0`.
[Constraint regressions](../../OptimizationDynamicsTest/Convex/ClarkeConstraints.lean) force the active
linear multiplier to equal one and the strictly inactive constant multiplier to equal zero.
The smooth constraint `G x = x²` at zero has no Slater direction, and its actual normal
violates the unqualified intersection inclusion.

The finite-family extension constructs one actual branch gradient and nonnegative multiplier
for each inequality, with individual complementarity and summed stationarity. One common
Clarke tangent direction must decrease every active branch; inactive branches need no sign
condition, and an empty constraint family is permitted. The proof reduces a nonempty family
to its actual finite maximum and decomposes the maximum's constructed generalized gradient.
Its multiplier times each active-branch weight gives the corresponding constraint multiplier.

[Local smooth KKT](../../OptimizationDynamics/VI/KKT/Local.lean) connects strict derivatives and
common contingent active descent to the existing `IsInequalityKKT` and Lagrangian VI objects
on a convex base set. The objective and inequality functions may be nonconvex. No global
Slater point, supplied multiplier, closedness, finite dimension, or completeness is needed.
[Finite-family regressions](../../OptimizationDynamicsTest/Convex/FiniteClarkeKKT.lean) use two active
linear inequalities and an inactive inequality increasing along the common descent direction.
The actual active multipliers obey their stationarity identity, the inactive multiplier is
zero, and a nonsmooth norm objective permits an empty constraint type.


[Tangent regressions](../../OptimizationDynamicsTest/Geometry/TangentGeometry.lean) check finite-box
signs and interiors, qualified diagonal intersection, an empty coordinate type, outward
normal signs, empty-set and exterior-point guards, strict Clarke/contingent inclusion,
and a nonsmooth boundary minimum whose constructed gradient and normal are both nonzero.

## Extended-real regular subgradients

`frechetSubdiff f x`, for `f : E → EReal`, is empty when `f x` is either infinity. At a
finite base value, it consists of functionals satisfying

```text
(f x).toReal + ξ (y - x) - ε * ‖y - x‖ ≤ f y
```

eventually near `x`, for every `ε > 0`. The inequality retains the extended-real value on
the right. An infinite base value is never replaced by the real default of `toReal`.

The regular subdifferential is closed and convex. At a finite-valued local minimum it
contains zero. A smooth constrained local minimum has the negative derivative in the
regular normal cone, even for nonconvex or nonclosed feasible sets. For functions never
taking negative infinity, adding regular subgradients gives a regular subgradient of the
sum. Adding a differentiable real function shifts the regular subdifferential exactly
by its actual derivative at the base point.

For `f x = r` real, membership is equivalent to regular-normal membership of
`(u,t) ↦ ξ u - t` in the real epigraph at `(x,r)`. If this epigraph is convex, the regular
subgradient inequality is equivalent to the global continuous-dual supporting inequality,
with base finiteness retained.

[FrechetConvex](../../OptimizationDynamics/Prox/FrechetConvex.lean) connects this directly to
the existing Hilbert `subdifferentialOn f s` graph for a real convex objective on an arbitrary
convex effective domain. It uses the objective's real values on `s` and `+∞` elsewhere.
Membership outside `s` is empty on both sides. The bridge requires no continuity, closedness,
completeness, or nonempty-domain assumption.

[Clarke](../../OptimizationDynamics/Foundations/Analysis/Calculus/Clarke.lean) proves that every
regular subgradient of a real function belongs to its existing Clarke generalized gradient,
without requiring local Lipschitz continuity. The inclusion can be strict.
[ClarkeGraph](../../OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeGraph.lean) also
includes norm-limiting subgradients of every real function in this same Clarke gradient,
using its weak-star closed graph without any local Lipschitz assumption. It proves the
exact closed dual unit-ball limiting subdifferential of the norm at zero.

## Norm-limiting subgradients

[LimitingSubdiff](../../OptimizationDynamics/Foundations/Analysis/Calculus/LimitingSubdiff.lean)
defines `limitingSubdiff f x` using actual sequences `u n → x` and regular subgradients
`η n ∈ frechetSubdiff f (u n)` with both

```text
(f (u n)).toReal → (f x).toReal    and    η n → ξ in dual norm.
```

The base value must be finite. This is a norm-sequential construction; equivalence with
weak-star limiting subdifferentials in arbitrary Banach spaces is not claimed. Every regular
subgradient is limiting. Values are norm closed, and the graph is closed along sequences
converging in point, energy, and dual norm. The proof constructs diagonal regular witnesses.
Finite-valued local minima contain zero, also for minima on a neighborhood.

Binary and finite dependent products combine separable subgradients, including an empty
index type. These rules prove inclusion, not a general sum equality. Pullback under any
continuous linear equivalence is exact, including maps that distort norms. No finite
dimensionality, completeness, or global properness hypothesis is added to these rules.

The standard `Set.indicator` represents a set's zero/infinity indicator as
`Sᶜ.indicator (fun _ ↦ (⊤ : EReal))`; no second indicator object is defined. Its regular
subdifferential equals the regular normal cone at every point. Its limiting subdifferential
equals the limiting normal cone at feasible points. The equality at **every** point is
proved for closed sets; a nonclosed set can have a limiting normal at an infeasible boundary
where its indicator subdifferential is empty.

Adding a real smooth function shifts the limiting subdifferential exactly when the function
is differentiable throughout a neighborhood and its derivative is continuous at the base
point. A `ContDiffAt ℝ 1` wrapper supplies those hypotheses. Ordinary differentiability at
just the base point is not the hypothesis of this limiting rule. C¹ real functions have the
singleton limiting subdifferential consisting of their derivative.

For a convex real epigraph, limiting and regular subdifferentials agree, including infinite
base values. The proof passes the global dual inequalities to the limit using energy
convergence. No lower semicontinuity or completeness is required. The existing Hilbert
`subdifferentialOn` graph therefore also agrees with limiting subgradients of the real
objective extended by infinity outside its convex effective domain.

[SeparableSubdiff](../../OptimizationDynamics/Foundations/Analysis/Calculus/SeparableSubdiff.lean)
strengthens the finite-product inclusions to exact coordinate factorizations. The regular
rule assumes each extended-real coordinate value is finite at the base point. The limiting
rule here assumes continuous real summands, ensuring convergence of each coordinate energy.
It does not assert the same converse for arbitrary extended-real functions.

Continuous linear equivalences transfer the factorizations to finite `PiLp p` spaces for
`1 ≤ p`. Euclidean versions express dual functionals through Riesz coordinates. For a C¹
smooth term `G` and continuous separable costs `f i`, stationarity is equivalent to

```text
(-(∇ G x).ofLp i) • id ∈ limitingSubdiff (fun t ↦ (f i t : EReal)) (x.ofLp i)
```

for every coordinate `i`. A second wrapper uses an explicit derivative together with
neighborhood differentiability and derivative continuity. No candidate stationary point is
assumed to satisfy the conclusion. The criterion is an equivalence, not a global optimality
claim for a nonconvex smooth term.

General fuzzy sum and chain rules, weak-star limiting geometry, Clarke normal cones, and
further tangent-cone calculus remain to be integrated.

## Counterexamples and validation

The library proves exact normal formulas for the union of two coordinate axes in the
Euclidean plane. At the origin its regular normal is `{0}`, while its norm-limiting normal
consists of functionals annihilating one coordinate axis or the other. Explicit coordinate
functionals belong, but their midpoint does not. Thus this closed set is not normally
regular there, and its limiting normal is not convex.

[Tests](../../OptimizationDynamicsTest/Geometry/VariationalGeometry.lean) also check a nonclosed half-line's
exterior limiting normal, the constrained Fermat sign, and an indicator's one-sided boundary
gradient and empty exterior value. The concave cusp has an empty regular subdifferential and
a nonempty Clarke gradient; a smooth quadratic perturbation preserves that empty regular
value. Positive and negative infinite base values remain infeasible.

[Limiting regressions](../../OptimizationDynamicsTest/Convex/LimitingSubdiff.lean) use the finite jump
`f 0 = 1`, `f x = 0` for `x ≠ 0`. Nearby zero regular gradients converge in point and dual norm,
but the limiting subdifferential at zero is empty: their energies converge to the wrong value.
The coordinate-axes indicator has two limiting gradients whose midpoint is excluded. Other
checks cover nonclosed exterior boundaries, convex graph agreement and exterior emptiness,
a quadratic boundary perturbation, an empty product, and a nonisometric linear dilation.

The normal-geometry source at exact formal-papers revision
`6fbdced1be1cb1154052f19f5ca64052e32dc819` was read in full (910 lines) before selecting its
Apache-2.0 proofs. The local modules preserve source, revision, license, and modification
notes and compile on pinned Lean/mathlib v4.34.1. The newer project, its separate evaluation
pairing, and its convex-subdifferential definition are not imported. The bridges use the
library's existing convex objects.

The limiting-subdifferential source at the same exact revision was also read in full
(1001 lines). Selected core proofs use the shared geometry and standard set indicators.
Its separate convex duality dependencies are omitted. The independently selected
[intrinsic KL layer](SUBDIFF_KL.md) now reuses this same norm-limiting subdifferential,
constructs compact uniformization, and connects it to the existing trajectory theorem.

[Separable regressions](../../OptimizationDynamicsTest/Convex/SeparableSubdiff.lean) prove the exact dual
box for the Euclidean coordinate L¹ cost at zero, including fractional members and an
oversized-coordinate rejection. They check the same separable cost in the `PiLp 1` norm and
construct stationarity after computing the derivative of a coupled smooth perturbation.
The full 445-line upstream separable-calculus module was read before selecting the regular
and limiting rules. Its separate Fenchel subdifferential and evaluation pairing are omitted.
