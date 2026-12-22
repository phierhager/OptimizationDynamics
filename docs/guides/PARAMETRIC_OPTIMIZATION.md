# Parametric optimization and Berge's theorem

Import `OptimizationDynamics.Foundations.Topology.Order.Berge` and open
`OptimizationDynamics.ParametricOptimization`. The parameter and choice spaces `X` and `Y`
are arbitrary topological spaces. A feasible correspondence `K : X → Set Y` has nonempty
compact values and is both upper and lower hemicontinuous. The real objective
`f : X × Y → ℝ` must be continuous on its feasible graph `{p | p.2 ∈ K p.1}`.
Continuity outside that graph is not required.

| Declaration | Result |
| --- | --- |
| `exists_minimumValue`, `exists_maximumValue` | Every feasible fiber attains its real extremum. |
| `berge_continuous_minimumValue`, `berge_continuous_maximumValue` | The minimum and maximum value functions are continuous. |
| `berge_upperHemicontinuous_minimizers`, `berge_upperHemicontinuous_maximizers` | Optimizer correspondences are upper hemicontinuous. |
| `minimizers_nonempty`, `maximizers_nonempty` | Every optimizer fiber is nonempty. |
| `isCompact_minimizers`, `isCompact_maximizers` | Optimizer fibers are compact. |
| `exists_continuous_minimizer` | Subsingleton minimizer fibers give an actual continuous minimizing selection; existence is constructed by compactness. |
| `maximumValue_eq_sSup` | The maximum defined by order duality agrees with the conditionally complete supremum. |

The lower- and upper-semicontinuous halves of the value theorem are separate. The proof uses
compact tubes around individual feasible fibers. It requires no separation axioms, metric
structure, finite dimensionality, or common compact set containing all feasible choices.
The classical source is Berge, *Topological Spaces* (1963), Chapter VI, Section 3; the
[bibliography](../references.bib) links the 1997 Dover reprint by its verified ISBN.

Import `OptimizationDynamics.Foundations.Topology.SetValued` for
`OptimizationDynamics.Correspondence.parametricImage`. A continuous map `g : X × Z → Y`
sends a fixed set `C` to a lower hemicontinuous correspondence. If `C` is compact, the images
are compact and the correspondence is also upper hemicontinuous.

[The checked examples](../../OptimizationDynamicsTest/Convex/ParametricOptimization.lean) include moving
intervals `[t,t+1]` with minimum `2t` and maximum `2t+1`, graph-only objective continuity, and a
linear objective on `[-1,1]` whose value is continuous while no continuous optimizer selection
exists. The last example verifies why upper hemicontinuity alone does not supply a continuous
selection when optimizers are not unique.
