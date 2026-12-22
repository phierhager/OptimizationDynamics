# Nonlinear inverses and VI solution maps

The interfaces use the existing continuous dual, normal cone, strong monotonicity,
hemicontinuity, and reflexivity definitions. They construct solutions from those hypotheses.

| Targeted module under `OptimizationDynamics` | Result and assumptions |
| --- | --- |
| `Operator.BrowderMinty` | `browder_minty_surjective`: a monotone hemicontinuous field from a reflexive real normed space to its continuous dual is onto when its normalized radial pairing is coercive. |
| `Operator.BrowderMinty` | `exists_lipschitz_inverse_of_isStronglyMonotoneOn`: positive strong monotonicity and hemicontinuity give an actual two-sided inverse with Lipschitz constant `1/μ`. |
| `VI.StrongMonotone` | `existsUnique_isVISolution_of_isStronglyMonotoneOn`: a hemicontinuous `μ`-strongly monotone field, `μ > 0`, has a unique VI solution on every nonempty closed convex domain in a reflexive real normed space. |
| `VI.StrongMonotone` | `exists_lipschitz_solutionMap`: constructs the unique solution for every constant dual load on that fixed domain, with global load Lipschitz constant `1/μ`. |
| `Operator.BrowderMinty` | `SetValuedOperator.isMaximallyMonotone_of_hemicontinuous`: an everywhere-defined monotone hemicontinuous map on a real Hilbert space has a maximal monotone graph. |

No global Lipschitz bound on the field is assumed in these results. The normed space may be
infinite-dimensional. Reflexivity supplies weak compactness, and entails completeness through
the existing `NormedSpace.IsReflexive.completeSpace` theorem. Hilbert spaces obtain reflexivity
from the existing Riesz representation instance.

For `F : E → StrongDual ℝ E`, a load `p`, and feasible domain `s`, the solution map `g` satisfies
`g p ∈ s` and `0 ≤ (F (g p) - p) (y - g p)` for every `y ∈ s`. By the existing normal-cone
characterization, this is the generalized equation `p - F (g p) ∈ normalCone s (g p)`.
The theorem constructs `g`; no minimizing point, solver, or inverse is an input.

The same module proves the quantitative estimates

* `‖g p - g q‖ ≤ μ⁻¹ * ‖p - q‖`;
* `‖x - g p‖ ≤ μ⁻¹ * ‖F x - p‖` for every feasible trial point;
* `‖x - g p‖ ≤ μ⁻¹ * ‖F x - p + n‖` for every feasible trial point and every
  `n ∈ normalCone s x`.

The normal-cone residual includes constrained boundary solutions, where the bare dual residual
need not vanish. General set-valued calmness and moving-domain sensitivity remain outside
these interfaces' scope.

The proof first bounds the radial pairing below by `μ * dist x a - ‖F a‖` after normalization.
Strong monotonicity therefore gives coercivity. Constant dual loads preserve monotonicity,
hemicontinuity, and coercivity. The [coercive VI foundation](MINIMAX.md) constructs each solution,
and the two VI comparisons give uniqueness and the load bound. On the whole space, a VI is a
zero of its field; this yields Browder–Minty surjectivity. In the strongly monotone case,
the solution map is both a left and a right inverse. For a monotone Hilbert-space map `T`,
the augmented field `Id + T` is strongly monotone, so its surjectivity proves graph maximality.

[Checked regressions](../../OptimizationDynamicsTest/Convex/NonlinearInverse.lean) include surjectivity of
the cubic field, a Lipschitz inverse for `x ↦ x³ + x`, a proof that its coefficient has no finite
global Lipschitz bound, and a constructed resolvent for the cubic graph. A half-line example
uses a boundary normal to cancel a nonzero dual residual. A cubic rank-one perturbation of
the Riesz map exercises the inverse theorem in an arbitrary real Hilbert space.

The existing uniqueness theorem `VI.IsVISolution.eq_of_isStronglyMonotoneOn` now lives in
`VI.StrongMonotone`. Its Lean name, type, and explicit binder order are preserved, and the
previous `Game.VariationalStability` import re-exports it. A targeted
[compatibility regression](../../OptimizationDynamicsTest/VI/VICompatibility.lean) checks that contract.

The surjectivity result uses the modern predicate presentation of Minty's 1963 monotonicity
method, recorded as an adapted citation. Its paper metadata is cross-checked, and no numerical
theorem locator is claimed. The proof uses the repository's existing weak compactness and KKM
results; no further external source or dependency is added.
