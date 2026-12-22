# Quasi-Variational Inequalities, Generalized Variational Inequalities, and Generalized Nash–QVI Equivalence (`7.04`, `7.05`, `7.12`)

This note documents the Lean 4 formalization upgrading roadmap entries **`7.04`**, **`7.05`**,
and **`7.12`** to **`Checked`** at infinite-dimensional Banach/Hilbert/TVS generality, reusing
existing repository abstractions (`Game.IsQVISolution`, `Game.GeneralizedGame`,
`Game.SharedConstraintGame`, `VI.IsMoscoConvergent`, `VI.normalCone`, `fan_glicksberg_fixedPoint`,
`Minimax.kyFan_inequality`, `Minimax.sion_minimax`, `KKM.IsKKMMap`, `metricProjection`) without
duplication.

## Modules

1. **`OptimizationDynamics/VI/QuasiVI.lean` (`7.04`, 4 `@[main_result]`)**
   - `qvi_exists_compact_tvs` (`[chan1982]`): QVI existence on arbitrary locally convex Hausdorff
     real TVS (no finite dimension, completeness, metrizability, or monotonicity).
   - `qvi_exists_mosco_reflexive` (`[mosco1976]`): Mosco–QVI existence on arbitrary reflexive real
     Banach spaces for monotone norm-continuous operators via Minty + weak Fan–Glicksberg.
   - `qvi_exists_unique_projection_lipschitz_hilbert` (`[harker1991]`): Existence and uniqueness on
     arbitrary complete real Hilbert spaces for moving closed convex sets with projection-Lipschitz
     sensitivity `‖P_{K x} z - P_{K y} z‖ ≤ κ ‖x - y‖`.
   - `qvi_solution_weak_limit_of_mosco` (`[mosco1969]`): Weak-limit stability for moving QVI sets
     `K n (x n)` Mosco-converging to `K₀ x₀`, reusing `isBounded_range_of_tendsto_toWeakSpace`.

2. **`OptimizationDynamics/VI/GeneralizedVI.lean` (`7.05`, 7 `@[main_result]`)**
   - Core definitions: `IsGVISolution`, `IsMintyGVISolution`, `IsSetMonotoneOn`,
     `IsSetStronglyMonotoneOn`, `IsSetUpperHemicontinuousLineOn`, `banachConvexSubdiff`.
   - `gvi_minty_iff_stampacchia` (`[browder1968]`): Set-valued Minty–Stampacchia equivalence via
     Sion's minimax theorem.
   - `gvi_unique_of_strongly_monotone` (`folklore`): Uniqueness under set-valued strong monotonicity.
   - `gvi_solution_set_convex_of_monotone` (`folklore`): Convexity of the monotone GVI solution set.
   - `gvi_exists_compact_tvs_kyfan` (`[browder1968]`): Browder / Ky Fan–Sion set-valued GVI
     existence on compact convex sets in arbitrary real Banach spaces (no monotonicity, finite
     dimension, or separability), using Banach–Steinhaus to establish lower semicontinuity of the
     support-gap functional.
   - `gvi_exists_monotone_reflexive_bounded` (`[browder1968]`): Existence on bounded closed convex
     sets in arbitrary reflexive real Banach spaces via `KKM.IsKKMMap` on `WeakSpace ℝ E`.
   - `gvi_exists_monotone_coercive_reflexive` (`[browder1968]`): Unbounded reflexive existence via
     ball truncation and coercivity.
   - `gvi_convex_subdiff_implies_is_min_on` (`folklore`): Rockafellar–Moreau subdifferential GVI
     optimality implication.

3. **`OptimizationDynamics/Game/GNEQVIEquivalence.lean` (`7.12`, 7 `@[main_result]`)**
   - `gne_iff_qvi_banach` (`[harker1991]`): Exact bidirectional GNE ↔ smooth QVI equivalence on
     arbitrary real normed spaces.
   - `gne_iff_nonsmooth_qvi_banach` (`[facchinei2007]`): Exact bidirectional GNE ↔ Nikaido–Isoda
     QVI equivalence without convexity or differentiability.
   - `gne_iff_normal_cone_inclusion` (`[facchinei2007]`): Generalized equation / normal-cone
     inclusion characterization.
   - `SharedConstraintGame.IsNormalizedGNE` & `normalized_gne_iff_weighted_ve_of_slater`
     (`[rosen1965]`): Exact bidirectional equivalence between Rosen `r`-normalized GNEs and
     weighted variational equilibria under Slater's condition on arbitrary real normed spaces.
   - `exists_normalized_gne_reflexive` (`[rosen1965]`): Reflexive Banach existence of `r`-normalized
     GNEs.
   - `exists_unique_normalized_gne_strongly_monotone_hilbert` (`[rosen1965]`): Existence and
     uniqueness on complete real Hilbert spaces under strong monotonicity and Lipschitz continuity.
   - `exists_gne_reflexive_coupled_mosco` (`[harker1991]`): Infinite-dimensional reflexive Banach
     coupled-constraint GNE existence via `qvi_exists_mosco_reflexive` and `gne_iff_qvi_banach`.

## Regression Tests & Axioms

`OptimizationDynamicsTest/VI/QVIGVIGNEChecked.lean` provides non-vacuous regression witnesses
(including an infinite-dimensional `ℓ²(ℕ)` projection-Lipschitz moving-ball QVI with contraction
modulus `κ = 1/4`, a set-valued GVI on `ℝ` with non-singleton subdifferential `∂|·|(0) = [-1, 1]`,
and a two-player Rosen normalized GNE with distinct weights `r = (1, 2)`) and verifies
`#print axioms` on all 18 `@[main_result]` declarations.

## New Bibliography Entries

- `browder1968` (`doi:10.1007/BF01350721`)
- `chan1982` (`doi:10.1287/moor.7.2.211`)
- `mosco1976` (`doi:10.1007/BFb0079943`)
