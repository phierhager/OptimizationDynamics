# Clarke generalized gradients

[Clarke](../../OptimizationDynamics/Foundations/Analysis/Calculus/Clarke.lean) develops the
Clarke generalized directional derivative and generalized gradient in the
`OptimizationDynamics.VariationalAnalysis` namespace. The base space is a real seminormed
space; the mean value and convex-agreement theorems use a real normed space. Neither
completeness nor finite-dimensionality is required.

## Primitives and local Lipschitz continuity

`clarkeDirDeriv f x v` is the extended-real upper limit of

```text
(f (y + t • v) - f y) / t
```

as `y → x` and `t → 0` through positive values. Using `EReal` keeps possible infinite values
visible outside the local Lipschitz case. `clarkeSubdiff f x` consists of continuous real
linear functionals `ξ` satisfying `ξ v ≤ clarkeDirDeriv f x v` in every direction.

`IsLocallyLipschitzWithAt K f x` asserts `0 ≤ K` and a neighborhood of `x` where the usual
two-point `K`-Lipschitz inequality holds. `IsLocallyLipschitzAt` quantifies over such a
constant. These pointwise predicates are connected to mathlib's existing `LipschitzOnWith`
and global `LocallyLipschitz` interfaces. No separate global Lipschitz predicate is added.

Under the pointwise bound, the derivative is finite, positively homogeneous, subadditive,
and `K`-Lipschitz as a real function of its direction. The proof uses actual neighboring
difference quotients and extended-real upper-limit calculus.

## Constructed dual support and compactness

For every direction `v`, Hahn–Banach constructs a continuous dual functional `ξ` in the
generalized gradient with

```text
(ξ v : EReal) = clarkeDirDeriv f x v.
```

In particular the gradient is nonempty, and its support formula is an attained supremum,
with no supplied subgradient or support certificate. Every member has dual norm at most
the local Lipschitz constant. The gradient is norm closed and convex.

It is compact in mathlib's existing `WeakDual ℝ E` topology: the theorem states compactness
of `WeakDual.toStrongDual ⁻¹' clarkeSubdiff f x`. Weak-star closedness follows directly from
the defining evaluation inequalities; the norm bound and Banach–Alaoglu give compactness.
This does not require a reflexive base space or a new weak topology and does not assert
norm compactness in an infinite-dimensional dual.

## Calculus and mean values

The port proves reflection of directional derivatives under negation and exact gradient
negation and scalar rules, including negative and zero real scalars in the locally Lipschitz
case. Directional derivatives of sums satisfy the corresponding upper bound if at least
one summand is locally Lipschitz at the base point; both finite real derivatives satisfy
the real sum bound. This is not a Minkowski-sum rule for the gradient sets.

A local minimum or maximum gives zero membership in the generalized gradient. These Fermat
rules do not assume local Lipschitz continuity. A strict Fréchet derivative makes the entire
generalized gradient equal its singleton. The strict hypothesis controls neighboring
two-point difference quotients; an ordinary pointwise derivative is not substituted for it.

Lebourg's theorem assumes local Lipschitz continuity at every point of the segment joining
distinct `x` and `y`. It constructs an actual `z` in the open segment and an actual
`ξ ∈ clarkeSubdiff f z` with `f y - f x = ξ (y - x)`. No open-set parametrization,
intermediate point, or dual witness is supplied by the caller.

## Existing convex subdifferentials

For a globally convex real function continuous at the base point, Clarke membership is
equivalent to the global continuous-dual subgradient inequality. This is stated directly
as an inequality rather than defining another convex subdifferential.

[ClarkeConvex](../../OptimizationDynamics/Prox/ClarkeConvex.lean) identifies this set with the
existing Hilbert-space `subdifferentialOn f univ x` through `innerSL ℝ`. It preserves the
existing effective-domain operator and its proximal/resolvent calculus. The bridge needs
no completeness assumption.

Regular subgradients of a real function are included in its Clarke gradient without a
local Lipschitz assumption. This uses the shared [regular subdifferential](VARIATIONAL_GEOMETRY.md),
and the concave cusp proves that the inclusion can be strict. The shared norm-limiting
subdifferential of every real function is also included, without a local Lipschitz assumption.

## Weak-star graph stability

[ClarkeGraph](../../OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeGraph.lean) proves
membership stability along any nontrivial filter when points converge and the continuous
dual functionals converge pointwise. Membership need hold only eventually. Norm-convergent
and weak-star convergent wrappers use the existing dual types and topologies.

The graph is closed in point × weak-star topology for **every real function** in this
extended Clarke model. The proof keeps directional bounds in `EReal`, rather than requiring
finite directional derivatives. It needs no local Lipschitz continuity, finite dimension,
completeness, or reflexivity. This does not assert nonemptiness or compactness without the
hypotheses of the earlier theorems.

Applying graph stability to actual regular witness sequences gives limiting-to-Clarke
inclusion for arbitrary real functions. The norm-limiting subdifferential still has its
finite-base and energy-convergence guards. Local Lipschitz constants bound its members;
the norm at zero has exactly the closed dual unit ball as its limiting subdifferential.

## Sum, maximum, and parameter calculus

[ClarkeCalculus](../../OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeCalculus.lean)
works on arbitrary real seminormed spaces. If both summands are locally Lipschitz at the
base point, every gradient of their sum decomposes as an actual sum of their gradients.
A finite-sum form constructs one gradient for each summand, including the empty sum.
These are inclusions: the norm and its negative give a strict counterexample to equality.

For a finite nonempty maximum of locally Lipschitz branches, every generalized gradient
has a constructed representation `∑ i, w i • z i`, with nonnegative weights summing to one,
`z i` in the corresponding branch gradient, and

```text
w i * (f i x - max_j f j x) = 0.
```

Thus inactive branches receive zero weight. The proof uses weak-star compactness and
separation; the compact weight set is the image of mathlib's existing `StdSimplex`.
It assumes neither finite dimension, completeness, nor reflexivity.

Pointwise local Lipschitz continuity also gives joint upper semicontinuity of the shared
extended-real directional derivative in the point and direction variables, expressed with
mathlib's `UpperSemicontinuousAt`. The generalized-gradient correspondence is upper
hemicontinuous at that point in the existing weak dual. A shared closed-graph theorem with
a common local compact bound proves this using a compact tube, without a sequential
compactness or weak-star metrizability assumption. The nearby bound is the actual dual
ball provided by the same local Lipschitz neighborhood.

[WeakDualSeparation](../../OptimizationDynamics/Foundations/Analysis/LocallyConvex/WeakDualSeparation.lean)
states evaluation separation directly on the existing weak dual. Its proof uses mathlib's
weak representation theorem and Hahn–Banach; no alternate weak-star closure, cone,
evaluation pairing, or generalized-gradient object is introduced.

General nonsmooth vector-inner generalized Jacobians and further parameter calculus remain
to be integrated.

## Regressions and provenance

[Tests](../../OptimizationDynamicsTest/Convex/Clarke.lean) check that the concave cusp `-|x|` has a full
interval of Clarke dual slopes while its existing convex subdifferential is empty. A segment
crossing the nonsmooth norm's origin supplies an attained mean-value functional of slope
`1/3`. In the plane with its supremum norm, a functional actually attains value `4` at
`(3,-4)`. An infinite-dimensional dual distinguishes weak-star compactness from norm
compactness. The square function has its expected singleton derivative, the convex norm
uses the existing graph bridge, and nontrivial norms cannot be strictly differentiable at
zero. A continuous square-root norm fails the local Lipschitz hypothesis.

The selected proofs are adapted from the Apache-2.0 formal-papers Clarke calculus file at
`6fbdced1be1cb1154052f19f5ca64052e32dc819`, read in full before porting. The source path,
revision, license, and modification notes are retained. The local proof compiles on pinned
Lean/mathlib v4.34.1 without importing the newer project. Its normal-geometry dependency is
replaced by the separately audited local port described in the variational-geometry guide.
Weak-star compactness and the bridge to the existing convex graph are local extensions.

[Graph regressions](../../OptimizationDynamicsTest/Convex/ClarkeGraph.lean) construct coordinate
evaluations on the infinite-dimensional Banach space ℓ¹. They converge weak-star to zero
while every dual norm is one, so norm convergence to zero is false. Each is an actual
limiting subgradient of the norm, and the weak-star graph theorem applies to their limit.
A square-root norm fails local Lipschitz continuity but still satisfies the graph theorem.

The full 1191-line upstream generalized-Jacobian module at the same exact revision was read
before selecting its scalar graph argument. The local proof strengthens that argument to
pointwise nets, eventual membership, seminormed spaces, and arbitrary real functions by
retaining extended-real bounds. Its Rademacher, generalized-Jacobian, Goldstein, matrix,
and Frobenius dependencies are not imported.

[Calculus regressions](../../OptimizationDynamicsTest/Convex/ClarkeCalculus.lean) prove strict sum
inclusion for the norm and its negative, construct attaining sum witnesses on arbitrary
seminormed spaces, and force the inactive weight of a three-branch maximum to vanish.
At the real norm cusp, the joint directional derivative is upper semicontinuous and
fails continuity; its weak-star gradient is upper hemicontinuous and fails lower
hemicontinuity.

## Chain calculus

[ClarkeChain](../../OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeChain.lean) uses the
same extended-real derivative and continuous-dual gradient throughout. A continuous linear
inner map gives the directional chain upper bound for every real outer function, even with
infinite derivatives. Continuous linear equivalences give exact directional equality and
actual gradient pullback equality without a local Lipschitz hypothesis.

For a strictly differentiable vector-valued inner map `g` with derivative `L` at `x`, and a
real outer function `f` locally Lipschitz at `g x`, the chain inclusion constructs an actual
`η ∈ clarkeSubdiff f (g x)` for every composition gradient `ξ`, with `ξ = η.comp L`.
The proof controls neighboring two-point remainders, takes the weak-star compact image of
the outer gradient, and applies evaluation separation and directional attainment. It needs
no finite dimension, completeness or reflexivity. The composition is also locally Lipschitz.

A strictly differentiable scalar outer map has an exact multiplier rule on arbitrary real
seminormed source spaces: `clarkeSubdiff (F ∘ φ) x = F' • clarkeSubdiff φ x`. Negative and zero
derivatives are included. The directional statement compares directly to `F' • φ`, retaining
correct negation behavior of the generalized directional derivative.

[Chain regressions](../../OptimizationDynamicsTest/Convex/ClarkeChain.lean) construct an outer witness
for an inner map from infinite-dimensional ℓ¹. Cancellation of two absolute values along a
diagonal proves strict chain inclusion. Composing a square root with the strict square map
produces the norm and disproves the inclusion when outer local Lipschitz continuity is
omitted. Nonlinear scalar outer maps test negative and zero derivatives at a cusp.

## Constrained stationarity and geometric normals

[ClarkeGeometry](../../OptimizationDynamics/Foundations/Analysis/Calculus/ClarkeGeometry.lean)
uses the same directional derivative for a guarded distance tangent and its dual normal.
It connects to the existing contingent cone and convex normal, and constructs actual
gradient and normal witnesses at a locally Lipschitz constrained minimum through exact
distance penalization. The Slater-qualified intersection rule then constructs KKT gradients,
base-set normals, and nonnegative complementary multipliers, with strict descent required
only for active inequalities. Finite families construct a gradient and multiplier for each
branch, including the empty family, using common active descent and the actual finite-maximum
decomposition. The strict-derivative case connects to the existing differentiable KKT system. See the [variational-geometry guide](VARIATIONAL_GEOMETRY.md) for
the closure guard, convex agreement, and strict nonconvex tangent distinction.
