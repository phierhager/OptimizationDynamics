# Variational Foundations (`2.01`, `2.02`, `2.08`, `2.16`, `2.20`)

This document summarizes the infinite-dimensional topological, functional-analytic, set-valued, and variational theorems formalized for Section 2 entries `2.01`, `2.02`, `2.08`, `2.16`, and `2.20`.

## Modules and Main Theorems

### 1. Weak & Weak-Star Compactness Calculus (`2.08`)
- **Module**: [EberleinConverse.lean](../../OptimizationDynamics/Foundations/Analysis/Normed/Module/EberleinConverse.lean)
- **Main results**:
  - `WeakSpace.isCompact_of_isSeqCompact`: proves that every weakly sequentially compact subset of a real normed space is weakly compact, using Whitley's finite-norming construction (`Submodule.exists_finset_norming`), Mazur's theorem (`Convex.isClosed_toWeakSpace_image`), and `NormedSpace.isCompact_closure_of_isBounded`.
  - `WeakSpace.isCompact_iff_isSeqCompact`: full Eberlein–Šmulian equivalence in `WeakSpace ℝ E`.
  - `WeakDual.isClosed_of_isClosed_inter_closedBall`: Krein–Šmulian theorem in arbitrary real Banach spaces (`[CompleteSpace E]`), proved via the `c₀` subspace in `BoundedContinuousFunction ℕ ℝ`, strict Hahn–Banach separation (`geometric_hahn_banach_open`), and `Nat.unpair`-indexed norm-null sequences.

### 2. General Set-Valued Continuity Calculus & Berge's Theorem (`2.02`)
- **Module**: [SetValuedCalculus.lean](../../OptimizationDynamics/Foundations/Topology/SetValuedCalculus.lean)
- **Main results**:
  - `upperHemicontinuousAt_bind`, `lowerHemicontinuousAt_bind`: composition (`bind`) stability of upper and lower hemicontinuity.
  - `upperHemicontinuousAt_image`, `lowerHemicontinuousAt_image`, `lowerHemicontinuousAt_iUnion`, `upperHemicontinuousAt_biUnion_finset`, `lowerHemicontinuousAt_prod`, `upperHemicontinuousAt_prod`: algebraic correspondence operations.
  - `upperHemicontinuousAt_inter_isClosed_graph`, `lowerHemicontinuousAt_inter_isOpen_graph`, `upperHemicontinuousAt_inv_of_isClosed_graph`, `upperHemicontinuous_iff_isClosed_graph_of_compactSpace`, `upperHemicontinuous_constraintPullback`: closed-graph intersections, inverses, and constraint pullbacks.
  - `berge_maximum`: continuity of `marginalMinValue` and nonemptiness, compactness, and upper hemicontinuity of `marginalArgmin` on arbitrary topological spaces.

### 3. Robinson–Ursescu Theory & Generalized Equation Stability (`2.01`)
- **Module**: [RobinsonUrsescu.lean](../../OptimizationDynamics/Prox/RobinsonUrsescu.lean)
- **Main results**:
  - `robinson_ursescu_open_mapping`: for closed-graph convex multifunctions `F : X → Set Y` between real Banach spaces, if `y₀ ∈ F x₀` lies in `IsAlgebraicInterior (⋃ x, F x) y₀`, then `y₀ ∈ interior (⋃ x ∈ closedBall x₀ δ, F x)` for every `δ > 0`.
  - `robinson_ursescu_metric_regularity`: quantitative distance-to-solution error bound `‖x - x'‖ ≤ (2 * (‖x - x₀‖ + δ) / r) * ‖y - y'‖`.
  - `robinson_generalized_equation_stability`: local existence and Lipschitz stability for perturbed nonlinear generalized equations `p - f x ∈ G x` via contraction-style Picard iteration (`Nat.rec`) when `f` is strictly Fréchet differentiable at `x₀` and the linearized Robinson CQ holds.

### 4. Metric Regularity, Aubin Property, Calmness & Hoffman Error Bound (`2.16`)
- **Module**: [CalmnessAndErrorBounds.lean](../../OptimizationDynamics/Prox/CalmnessAndErrorBounds.lean)
- **Main results**:
  - `hasMetricRegularityAt_iff_hasAubinPropertyAt_inv` & `hasMetricSubregularityAt_iff_isCalmAt_inv`: exact equivalences (with the same modulus `κ > 0`) on general pseudometric spaces, avoiding empty-set `infDist` vacuity by explicitly requiring `(setInv F y).Nonempty` or quantifying over `y' ∈ F x`.
  - `hoffman_linear_inequality_error_bound`: global error bound `‖x - x'‖ ≤ κ * ∑ i, max 0 (a i x - b i)` for finite systems of continuous linear inequalities `a i x ≤ b i` on arbitrary real normed spaces, proved by finite-rank quotient lifting to `EuclideanSpace ℝ (Fin k)` combined with `farkas_lemma_eq`, minimal-support Carathéodory linear-independence reduction, and sphere coercivity.
  - `robinson_generalized_equation_hasAubinPropertyAt_inv` & `robinson_generalized_equation_hasMetricRegularityAt`: bridges connecting `2.01` to `2.16`.

### 5. Infinite-Dimensional Lagrange Multiplier Theory (`2.20`)
- **Module**: [InfiniteLagrangeMultipliers.lean](../../OptimizationDynamics/Prox/InfiniteLagrangeMultipliers.lean)
- **Main results**:
  - `zowe_kurcyusz_lagrange_multipliers`: Zowe–Kurcyusz / Robinson Lagrange multiplier theorem in arbitrary real Banach spaces for minimizing `f` over `{x ∈ C | g x ∈ K}` (`C` closed convex, `K` closed convex cone, `g` strictly Fréchet differentiable at `xStar`) under the algebraic-core regularity condition `0 ∈ core (⋃ x ∈ C, ⋃ k ∈ K, {g xStar + Dg (x - xStar) - k})`. Produces `lam : StrongDual ℝ Y` with `∀ k ∈ K, 0 ≤ lam k`, `lam (g xStar) = 0`, and `-(Df - lam.comp Dg) ∈ OptimizationDynamics.VI.normalCone C xStar`.
  - `zowe_kurcyusz_hilbert_adjoint_kkt`: specialization to real Hilbert spaces using Riesz representation (`InnerProductSpace.toDual`) and Hilbert adjoints (`Dg.adjoint`).

## Maximal Generality & Mathematical Boundaries

- **`2.08` (`EberleinConverse.lean`)**: `WeakSpace.isCompact_of_isSeqCompact` and `WeakSpace.isCompact_iff_isSeqCompact` hold on arbitrary `[NormedAddCommGroup E] [NormedSpace ℝ E]` without `[CompleteSpace E]` or separability; only Krein–Šmulian (`WeakDual.isClosed_of_isClosed_inter_closedBall`) assumes `[CompleteSpace E]`, which is mathematically tight (Krein–Šmulian fails in incomplete normed spaces).
- **`2.02` (`SetValuedCalculus.lean`)**: All composition, product, image, union, inverse, and Berge maximum theorem results hold on arbitrary `[TopologicalSpace]` instances without metrizability or Hausdorffness (except `[RegularSpace Y]` where closed-graph requires separation of points from closed sets, matching standard general topology).
- **`2.01` (`RobinsonUrsescu.lean`) & `2.20` (`InfiniteLagrangeMultipliers.lean`)**: All theorems hold on arbitrary real Banach spaces (`[CompleteSpace X]`, `[CompleteSpace Y]`), without finite-dimensionality or Hilbert structure; completeness of both spaces is genuinely required for Baire category in Robinson–Ursescu and Picard completeness. In `2.20`, `HasStrictFDerivAt` on `g` is used cleanly with Robinson stability, while `f` requires only `HasFDerivAt`.
- **`2.16` (`CalmnessAndErrorBounds.lean`)**: The metric regularity ↔ Aubin and subregularity ↔ calmness equivalences hold on arbitrary `[PseudoMetricSpace]` types (`0 < κ` prevents the `κ = 0` outer-`y'` counterexample). `hoffman_linear_inequality_error_bound` holds on arbitrary `[NormedAddCommGroup E] [NormedSpace ℝ E]` without `[FiniteDimensional ℝ E]` or `[CompleteSpace E]`, for any finite nonempty polyhedron `{x | ∀ i, a i x ≤ b i}`.

## Regression Tests

- [EberleinSetValued.lean](../../OptimizationDynamicsTest/Core/EberleinSetValued.lean)
- [RobinsonCalmnessKKT.lean](../../OptimizationDynamicsTest/Prox/RobinsonCalmnessKKT.lean)
