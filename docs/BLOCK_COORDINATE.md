# Constructed exact block-coordinate minimization

```lean
import OptimizationDynamics.Convergence.BlockCoordinate.Basic
import OptimizationDynamics.Convergence.BlockCoordinate.Cluster
import OptimizationDynamics.Convergence.BlockCoordinate.CyclicBasic
import OptimizationDynamics.Convergence.BlockCoordinate.CyclicCluster
```

The [update predicate](../OptimizationDynamics/Dynamics/BlockCoordinate.lean) uses the
existing `IsMinOn` to record successive global minima of a real objective's two slices:

```text
x⁺ ∈ argmin_u Q(u,y),
y⁺ ∈ argmin_v Q(x⁺,v).
```

The second coordinate uses the new first coordinate. These exact minima have no
quadratic proximal penalty.

## Minima and whole paths are constructed

For Hausdorff topological blocks, a jointly lower-semicontinuous real objective and a
compact initial sublevel construct both full-slice global minima and an infinite path.
Neither block minima nor selection functions are supplied. No norm, finite dimension,
ambient completeness, convexity, or compactness of every sublevel is required.

Fixing one coordinate gives a nonempty compact fiber of the initial sublevel. Its
attained minimum is global on the full slice: every competitor outside that sublevel
has a larger value. The two constructed updates preserve the compact sublevel, including
the intermediate pair. Their objective values decrease monotonically.

## Cluster points and criticality

For metric blocks and a continuous objective, compact containment of intermediate pairs
gives both coordinate minimum properties at a cluster point when the first-block minimum
there is unique. This is uniqueness if minima exist, rather than an assumed
existence-and-uniqueness witness. No second-block uniqueness is required.

The proof extracts one convergent midpoint subsequence. Continuity and monotone energies
show that its first coordinate and the cluster point's first coordinate attain the same
minimum. First-block uniqueness identifies them. The second-block minimum property then
follows directly by passing its comparison inequalities to the limit.

On ordinary real normed products, differentiability makes both partial derivatives
vanish, hence the full continuous-linear derivative is zero. The
[critical-path theorem](../OptimizationDynamics/Convergence/BlockCoordinate/Cluster.lean)
constructs a path with a nonempty compact **existing `trajectoryLimitSet`** whose every
point is critical. It assumes one compact initial sublevel and global first-block
uniqueness if minima exist. It supplies no cluster point in advance.

If that initial sublevel has at most one critical point, the limit-set theorem constructs
that point and proves convergence of the whole path to it. A critical point or limit is
not an input. This uses mathlib's compact unique-cluster convergence theorem.

## Finite constrained cyclic paths

The finite interface uses heterogeneous blocks `E : Fin (m+1) → Type*`, coordinate
constraints `X i`, and an extended-real objective. `cyclicBlockPrefix p q r` combines
the first `r` new coordinates of `q` with the remaining old coordinates of `p`.
`IsCyclicBlockCoordinateSequence X Φ x` records feasibility and actual successive
`IsMinOn` conditions at those prefixes. It does not supply a minimizer oracle.

Joint lower semicontinuity and one compact **feasible initial sublevel** construct
every coordinate minimum, each whole sweep, and an infinite cyclic trajectory. All
prefixes stay in the same sublevel. A compact fixed-coordinate fiber attains its minimum;
feasible competitors outside the initial level have larger value. This needs only
Hausdorff topological blocks, without boundedness or closedness of each whole constraint.

## Nonsmooth cluster optimality and stationarity

For `Φ(z) = (f(z) : EReal) + ∑ i, g i (z i)`, the cluster theorem assumes a continuous
real coupling, lower-semicontinuous coordinate terms avoiding `⊥`, closed coordinate
constraints, a finite starting value, and compact coordinate range closures. Metric
blocks suffice; finite-dimensionality and ambient completeness are unnecessary.

Slice uniqueness at the cluster point gives coordinatewise global optimality and a
finite cluster value. The two-block theorem needs **no slice uniqueness**. Comparison
with the cluster coordinate in the preceding sweep derives convergence of each nonsmooth
coordinate value along the cluster subsequence; nonsmooth continuity and energy
continuity are not supplied.

On real normed blocks, differentiability of the coupling at a finite feasible coordinate
minimum yields zero in the **shared regular subdifferential** of
`Φ + (pi univ X)ᶜ.indicator (fun _ ↦ ⊤)`. Hence it also yields zero in the shared
norm-limiting subdifferential. The proof uses coordinate Fermat rules, finite-product
regular calculus, standard continuous-linear `single`/`proj`, and standard set indicators.
It requires neither a separate indicator object nor continuous differentiability.

The constructed-path theorem obtains a nonempty compact stationary limit set from one
compact initial feasible sublevel and slice uniqueness there. For two blocks no uniqueness
is required. At-most-one limiting stationary point in that sublevel constructs full
trajectory convergence and the stationary limit; a limit or stationary point is not an input.

## Scope and regressions

The [regressions](../OptimizationDynamicsTest/BlockCoordinate.lean) use the coupled
quadratic `x²-xy+y²`. Its constructed path from `(0,2)` has first pair `(1,1/2)` and
converges to zero after critical uniqueness is proved from its actual derivative.

A second objective, `(x²-1)²+y²`, has a compact initial sublevel consisting of two
points. The explicit path `((-1)^n,0)` satisfies both exact minimum conditions and has
constant energy, yet has no limit. This prevents a convergence claim from compactness
and monotone objective values alone.

The [finite-cycle regressions](../OptimizationDynamicsTest/CyclicBlockCoordinate.lean)
construct a coupled three-block path from `(1,1,1)` and identify its first sweep as
`(1/2,3/5,16/25)`, testing sequential use of the new coordinates. Disconnected finite-domain
penalties exercise nonsmooth path construction and regular stationary cluster points.
A smooth three-block tie cycle has compact containment and exact minima at every update,
yet one cluster point fails a coordinate minimum condition. Uniqueness cannot simply be
removed from the general finite-cycle theorem.

Unrestricted convex-cycle convergence without slice uniqueness, nonseparable nonsmooth
extensions, and coordinate-specific rates remain outstanding in the research ledger.
[Proximal alternating minimization](PROXIMAL_ALTERNATING.md)
has its separate constructed descent and KL convergence results.

The selected cluster argument was adapted from the fully read Apache-2.0 PaperLib
alternating-minimization source at revision `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
The local result constructs the minima and weakens the source's uniqueness and
compactness hypotheses. See the [compatibility audit](UPSTREAM_COMPATIBILITY.md).

The finite-cycle nonsmooth proofs adapt the fully read Apache-2.0 PaperLib
`Optimization/BlockCoordinateDescent/Convergence.lean` at that same revision. Local
adaptations construct the paths, remove finite-dimensionality, and strengthen limiting
stationarity to regular stationarity under pointwise differentiability.
