# Constructed exact block-coordinate minimization

```lean
import OptimizationDynamics.Convergence.BlockCoordinate.Basic
import OptimizationDynamics.Convergence.BlockCoordinate.Cluster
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

## Scope and regressions

The [regressions](../OptimizationDynamicsTest/BlockCoordinate.lean) use the coupled
quadratic `x²-xy+y²`. Its constructed path from `(0,2)` has first pair `(1,1/2)` and
converges to zero after critical uniqueness is proved from its actual derivative.

A second objective, `(x²-1)²+y²`, has a compact initial sublevel consisting of two
points. The explicit path `((-1)^n,0)` satisfies both exact minimum conditions and has
constant energy, yet has no limit. This prevents a convergence claim from compactness
and monotone objective values alone.

This is the two-block construction and its cluster theory. General finite-block
cycles, broader nonsmooth stationarity, and block-coordinate rates remain outstanding
in the research ledger. [Proximal alternating minimization](PROXIMAL_ALTERNATING.md)
has its separate constructed descent and KL convergence results.

The selected cluster argument was adapted from the fully read Apache-2.0 PaperLib
alternating-minimization source at revision `6fbdced1be1cb1154052f19f5ca64052e32dc819`.
The local result constructs the minima and weakens the source's uniqueness and
compactness hypotheses. See the [compatibility audit](UPSTREAM_COMPATIBILITY.md).
