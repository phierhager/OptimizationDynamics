# General Infinite-Dimensional Variational Inequalities (`7.02`, `7.03`, `7.13`, `7.14`)

This guide documents the new modules deepening Section 7 (`7.02`, `7.03`, `7.13`, `7.14`) of the
research program to full `Checked` generality on arbitrary reflexive real Banach spaces and real
Hilbert spaces.

## Modules

1. **`OptimizationDynamics/VI/BrezisPseudomonotone.lean`** (`7.02`, `7.03`)
   - Operator classes: `IsBrezisPseudomonotoneOn` (classical weak-sequential Brézis `limsup ≤ 0`
     pseudomonotonicity), `IsLiminfPseudomonotoneOn` (stronger `liminf ≤ 0` hypothesis variant),
     `IsNetBrezisPseudomonotoneOn` (weak-filter/net pseudomonotonicity for arbitrary, possibly
     non-separable reflexive Banach spaces), `IsDemicontinuousOn`, `IsCompletelyContinuousOn`,
     and `IsWeakNetCompletelyContinuousOn`.
   - Algebraic & structural theory: `liminf_self_nonneg` and stability under addition
     (`IsBrezisPseudomonotoneOn.add`, `IsNetBrezisPseudomonotoneOn.add`), monotone hemicontinuous
     operators are net-Brézis pseudomonotone without boundedness or separability
     (`IsNetBrezisPseudomonotoneOn.of_isMonotoneOn_of_isHemicontinuousOn`), and compact linear
     operators are weak-net completely continuous and net-Brézis pseudomonotone
     (`IsNetBrezisPseudomonotoneOn.of_isCompactOperator`,
     `isNetBrezisPseudomonotoneOn_monotone_add_compact`).
   - Existence:
     - Net-Brézis existence on bounded, single-sphere coercive, and pairing-coercive closed convex
       domains in arbitrary reflexive real Banach spaces (`exists_isVISolution_of_netBrezis_bounded`,
       `exists_isVISolution_of_netBrezis_coercive`,
       `exists_isVISolution_of_netBrezis_pairingCoercive`), plus monotone + compact perturbation
       coercive existence (`exists_isVISolution_of_monotone_add_compact_coercive`).
     - Classical weak-sequential Brézis existence on bounded, single-sphere coercive, and
       pairing-coercive separable closed convex domains in arbitrary reflexive real Banach spaces
       (`exists_isVISolution_of_brezis_bounded_separable`,
       `exists_isVISolution_of_brezis_coercive_separable`,
       `exists_isVISolution_of_brezis_pairingCoercive_separable`), via Eberlein–Šmulian weak
       sequential compactness.

2. **`OptimizationDynamics/VI/Perturbation.lean`** (`7.13`)
   - Operator & moving-set stability:
     - `IsVISolution.norm_sub_le_operator_perturbation`, `norm_sub_le_operator_sup`,
       `norm_sub_le_operator_and_load`: pointwise/uniform operator and dual-load sensitivity on
       arbitrary real normed spaces.
     - `IsVISolution.norm_sub_le_operator_and_set` and `IsVISolution.norm_sub_le_hausdorffDist`:
       combined operator + feasible-set perturbation and Hölder-`1/2` Hausdorff stability.
     - `IsVISolution.norm_sub_le_translation`: sharp global Lipschitz translation sensitivity
       `(1 + L / μ) * ‖w‖`.
     - `IsVISolution.norm_sub_le_projection_perturbation`: sharp Lipschitz projection-perturbation
       sensitivity on real Hilbert spaces.
   - Mosco convergence (`[mosco1969]`):
     - `IsMoscoConvergent` and `isMoscoConvergent_of_tendsto_hausdorffDist`.
     - `mosco_vi_solution_weak_limit`: weak stability of monotone VIs under Mosco convergence.
     - `mosco_vi_strong_convergence_of_stronglyMonotone`: norm convergence of solutions under
       strong monotonicity and Mosco convergence in reflexive real Banach spaces.
   - Robinson strong regularity & metric regularity:
     - `IsStronglyRegularVIAt` and `robinson_strong_regularity_vi` (`[robinson1980]`, Theorem 2.1):
       local existence, uniqueness, and explicit Lipschitz parameter dependence for nonlinear
       parametric VIs on arbitrary closed convex subsets of real Banach spaces.
     - `robinson_vi_metric_regularity_of_convex_graph` (`[robinson1976]`): metric regularity and
       Aubin property bridge for convex-graph generalized equations via
       `ConvexAnalysis.robinson_generalized_equation_stability`.

3. **`OptimizationDynamics/VI/ErrorBounds.lean`** (`7.14`)
   - Natural-residual error bound: `IsVISolution.norm_sub_le_naturalResidual_of_stronglyMonotone`
     and `gapLE_proj_of_naturalResidual`.
   - Hölder / weak / monotone growth error bounds: `HasGapGrowthOn`,
     `HasGapGrowthOn.infDist_le_rpow`, `hasGapGrowthOn_of_isStronglyMonotoneOn`, `IsWeakSharpVI`,
     `hasGapGrowthOn_of_weakSharp`, and `infDist_le_naturalResidual_rpow_of_hasGapGrowthOn`.
   - Luo–Tseng polyhedral error bound (`[luo1993]`): `luoTsengOp`, `polyhedronSet`,
     `luoTseng_solutionSet_eq_polyhedron`, `luoTseng_polyhedral_error_bound_local`, and
     `luoTseng_polyhedral_error_bound_global_of_bounded` on arbitrary (possibly
     infinite-dimensional) real Hilbert spaces, proved via
     `ConvexAnalysis.hoffman_linear_inequality_error_bound`.

## Verification

- `OptimizationDynamicsTest/VI/VIGeneralChecked.lean` exercises Brézis existence for a
  nonmonotone operator plus compact perturbation on an arbitrary separable/general Hilbert space,
  operator/translation/Hausdorff/Mosco/Robinson strong-regularity sensitivity, Hölder and
  weak-sharp gap/residual error bounds, and a degenerate Luo–Tseng polyhedral VI with nontrivial
  kernel, plus `#print axioms` checks for all headline theorems.
