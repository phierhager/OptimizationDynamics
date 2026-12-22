# Section 7.15–7.17: Bregman Resolvents, Variable-Metric Splitting, and Hypomonotone Operators

This guide documents the three new library modules closing roadmap entries **`7.15`**, **`7.16`**,
and **`7.17`** on branch `work/p0-sec7-bregman-hypo-checked` (base `b5ce7f3`).

## New Modules

1. **`OptimizationDynamics/Operator/BregmanResolvent.lean`** (`7.15`, 4 `@[main_result]`)
   - Arbitrary real normed spaces `E` with set-relative Bregman regularizers
     `BregmanRegularizerOn E s t` and Legendre potentials `IsLegendreOn U f`.
   - `bregman_resolvent_firmly_nonexpansive` (`[bregman1967]`): `D`-firm nonexpansiveness of the
     Bregman resolvent `(∇ψ + γ A)⁻¹ ∘ ∇ψ` for monotone `A : E → 2^{E*}`.
   - `bregman_resolvent_single_valued_and_fixed_points` (`[bregman1967]`): single-valuedness for
     Legendre potentials and fixed-point characterization `x ∈ R_{γA}^ψ x ↔ x ∈ A.zeros`.
   - `bregman_prox_eq_subdiff_resolvent` (`[bregman1967]`): equivalence between Bregman prox
     minimization and the Fréchet-derivative Bregman resolvent, plus the three-point descent bound.
   - `bregman_proximal_point_fejer_and_sublinear` (`[bregman1967]`): Bregman Fejér monotonicity,
     `O(1 / ∑ γ_k)` proximal minimization gap bound, and exact Hilbert-space reduction to
     `SetValuedOperator.resolvent`.

2. **`OptimizationDynamics/Operator/VariableMetricSplitting.lean`** (`7.16`, 4 `@[main_result]`)
   - Arbitrary real Hilbert spaces `H` with uniformly SPD bounded linear metrics
     `IsSPDMetric (M k) αlo αhi` and Combettes–Vũ summable metric drift `HasSummableMetricDrift M η`.
   - `variable_metric_resolvent_firmly_nonexpansive` (`[combettes2004]`): `M`-firm
     nonexpansiveness, single-valuedness, and fixed-point equivalence.
   - `variable_metric_quasi_fejer_convergence` (`[combettes2004]`): convergence of
     `metricNormSq (M k) (x k - z)`, boundedness, and summable squared step differences.
   - `variable_metric_ppa_convergence` (`[rockafellar1976]`): variable-metric proximal point
     algorithm convergence with summable drift.
   - `variable_metric_forward_backward_rate` (`[combettes2004]`): variable-metric forward-backward
     splitting for monotone `A` and `β`-cocoercive `B` (primal inclusion form without metric
     inversion), proving convergence and summable step and operator differences.

3. **`OptimizationDynamics/Dynamics/ProjectedFlow/HypomonotoneResolvent.lean`** (`7.17`, 4 `@[main_result]`)
   - Arbitrary real Hilbert spaces `H`, extending `SetValuedOperator.resolvent`,
     `IsCohypomonotoneOn`, and `IsHypomonotoneOn`.
   - `cohypomonotone_iff_inv_hypomonotone` (`[bauschke2017]`): exact inverse duality
     `A.IsCohypomonotone ρ ↔ A.inv.IsHypomonotone ρ`, shift reduction `A + ρ Id` monotone, and
     single-valued compatibility bridges.
   - `cohypomonotone_resolvent_averaged` (`[bauschke2017]`): Bauschke–Moursi–Wang conical
     nonexpansiveness for `γ > ρ`, single-valuedness, literal `γ / (2 (γ - ρ))`-averagedness and
     `1`-Lipschitz nonexpansiveness for `γ > 2 ρ`, and proximal-point Fejér descent.
   - `hypomonotone_resolvent_lipschitz` (`[rockafellar1976]`): sharp `(1 - γ ρ)⁻¹`-Lipschitz
     continuity and single-valuedness for `γ ρ < 1`.
   - `cohypomonotone_sharp_nonexpansive_witness` (`[bauschke2017]`): exact sharpness certificate
     via `A x = {-μ x}` hitting `-Id` at `γ = 2 / μ` and failing `1`-Lipschitzness on
     `(1 / μ, 2 / μ)`.

4. **`OptimizationDynamicsTest/Geometry/BregmanHypoChecked.lean`**
   - Concrete witnesses on `ℝ` (exponential Legendre potential, non-constant drift metric
     `M k = (1 + (k + 1)⁻²) id`, sharp `-id` cohypomonotone operator) plus `#print axioms` on all
     12 `@[main_result]` declarations.

All cited keys (`bauschke2017`, `bregman1967`, `combettes2004`, `rockafellar1976`) reuse existing
canonical entries in `docs/references.bib`.
