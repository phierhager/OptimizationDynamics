# General Wasserstein Metrics, Polish Kantorovich Duality, Geodesics, and Displacement Convexity

This note documents the `Checked`-depth formalization of four Section 23 optimal-transport
entries (`23.01`, `23.04`, `23.08`, `23.09`) across six library modules and one regression suite.

## Modules and Entry Mapping

| Entry | Modules | Headline Formalizations |
| :--- | :--- | :--- |
| **`23.01`** General `W_p` metric & convergence | [LpMetric.lean](../../OptimizationDynamics/Foundations/Probability/Wasserstein/LpMetric.lean), [LpConvergence.lean](../../OptimizationDynamics/Game/Transport/LpConvergence.lean) | `WassersteinPProbability p o` metric space & completeness (`1 ≤ p < ∞`), optimal coupling attainment, weak-plus-`p`-th-moment convergence equivalence (`wassersteinP_tendsto_iff_weak_and_moment`). |
| **`23.04`** Kantorovich duality | [KantorovichDuality.lean](../../OptimizationDynamics/Game/Transport/KantorovichDuality.lean), [PolishKantorovich.lean](../../OptimizationDynamics/Game/Transport/PolishKantorovich.lean) | Attained `1`-Lipschitz dual potential for `W_1`, bounded Lipschitz duality, and general Polish Kantorovich strong duality over `C_b(X) × C_b(Y)` for arbitrary nonnegative l.s.c. costs (`kantorovich_strong_duality_lsc`). |
| **`23.08`** Wasserstein geodesics | [PolishGeodesic.lean](../../OptimizationDynamics/Foundations/Probability/Wasserstein/PolishGeodesic.lean) | `HasMetricMidpoints`, Kuratowski–Ryll–Nardzewski measurable midpoint & geodesic selection on proper metric spaces, constant-speed `W_p` geodesics for selector-equipped Polish spaces (`exists_wassersteinP_geodesic_of_selector`), proper midpoint spaces, and arbitrary separable Borel normed spaces. |
| **`23.09`** Displacement convexity | [DisplacementConvexity.lean](../../OptimizationDynamics/Foundations/Probability/Wasserstein/DisplacementConvexity.lean) | Metric-geodesic & Hilbert `κ`-convex potential energy, interaction energy on separable Borel normed spaces (`interactionEnergy_lintegral_displacement_convex`), McCann differential entropy convexity (`differentialEntropy_displacement_convex`), and Bakry–Émery / Otto–Villani `κ`-displacement convexity of `klDiv` against `κ`-log-concave Gibbs measures (`klDiv_gibbs_kappa_displacement_convex`). |

## Mathematical Highlights

- **`23.01` (`LpMetric`, `LpConvergence`)**: For any `1 ≤ p < ∞` on a second-countable Borel metric
  space `X` (and `[CompleteSpace X]` for completeness), `WassersteinPProbability p o` carries a
  genuine `MetricSpace` and `CompleteSpace` structure built from Prokhorov tightness + countable
  coupling gluing (`exists_measure_chain_coupling`) and Minkowski's `L^p` triangle inequality. The
  convergence theorem `wassersteinP_tendsto_iff_weak_and_moment` proves full equivalence between `W_p`
  convergence and simultaneous weak convergence plus convergence of the `p`-th moment
  `∫ dist x o ^ p dμ_i → ∫ dist x o ^ p dμ`, via Skorokhod-free uniform bounded `1`-Lipschitz
  cutoff approximation and Vitali uniform integrability.
- **`23.04` (`KantorovichDuality`, `PolishKantorovich`)**: On separable finite-first-moment metric
  spaces, `exists_optimal_lipschitz_potential` constructs an attained `1`-Lipschitz potential `φ*`
  achieving `dist μ ν = ∫ φ* dμ - ∫ φ* dν` via finite-support Kantorovich–Rubinstein restriction,
  weak sequential compactness of bounded `1`-Lipschitz functions, and Arzelà–Ascoli extraction on
  countable dense sets. On general Polish spaces `X`, `Y` and arbitrary `c : X × Y → ℝ≥0∞`
  (`LowerSemicontinuous c`), `kantorovich_strong_duality_lsc` constructs a Monge–Kantorovich dual
  via bounded continuous supremum (`C_b(X) × C_b(Y)`), passing from compact metric subspaces and
  bounded Lipschitz approximations (`inf_convolution`) to global Polish tightness.
- **`23.08` (`PolishGeodesic`)**: Using measurable selection (`exists_measurable_selection` via
  Kuratowski–Ryll–Nardzewski), `exists_measurable_midpoint_of_proper` and
  `exists_measurable_geodesicSelector_of_proper` build a Borel-measurable constant-speed geodesic
  selector on any second-countable `[ProperSpace X]` `[HasMetricMidpoints X]` by dyadic midpoint
  refinement and uniform extension. Pushforward of any optimal `W_p` coupling along the selector
  yields constant-speed `W_p` geodesics (`exists_wassersteinP_geodesic_of_selector`). Separate
  normed-space specialization covers arbitrary complete second-countable real normed spaces
  without local compactness (`exists_wassersteinP_geodesic_normed`).
- **`23.09` (`DisplacementConvexity`)**: Covers all three canonical McCann displacement functionals:
  1. Geodesic potential energy (both `ℝ≥0∞` and `ℝ`, plus Hilbert `κ`-displacement convexity
     with the `(κ/2) t(1-t) W_2^2` defect along optimal plans);
  2. Interaction energy `∬ W(x - y) dρ dρ` on arbitrary separable Borel normed spaces;
  3. Differential entropy `∫ log(ρ_t) dμ_t` and Gibbs relative entropy `klDiv μ_t γ` on
     finite-dimensional real inner-product spaces with Haar measure `ref` (`log_det_convexComb_ge`
     via `eigenvectorBasis` log-concavity + `lintegral_image_eq_lintegral_abs_det_fderiv_mul`).

## Generality & Mathematical Boundaries

- **Polish & Infinite-Dimensional Scope**: `23.01` (`W_p` metric & convergence equivalence) and
  `23.04` (`kantorovich_strong_duality_lsc`, `exists_optimal_lipschitz_potential`) require only
  Polish / separable Borel metric structure, with no compactness or Euclidean assumptions. `23.08`
  assumes `[ProperSpace X]` when selecting geodesics from arbitrary metric midpoints (to obtain a
  compact midpoint fiber for Kuratowski–Ryll–Nardzewski), while offering an explicit selector
  interface for general Polish geodesic spaces and a direct affine constructor for arbitrary
  infinite-dimensional Banach spaces.
- **Smooth Transport Scope in Entropy (`23.09`)**: `differentialEntropy_displacement_convex` and
  `klDiv_gibbs_kappa_displacement_convex` hold on arbitrary finite-dimensional real inner-product
  spaces wrt any `IsAddHaarMeasure` reference `ref`, assuming an everywhere-differentiable transport
  map `φ` with symmetric positive-definite Fréchet derivative `φ'` (so that Jacobian change of
  variables holds globally via Mathlib's `lintegral_image_eq_lintegral_abs_det_fderiv_mul` without
  assuming Brenier polar factorization on singular measures).

## Regression Tests & Verification

- [WassersteinGeneral.lean](../../OptimizationDynamicsTest/Transport/WassersteinGeneral.lean) verifies:
  - `W_3` completeness on `ℝ`, `W_2` convergence `δ_{1/(n+1)} → δ_0`, and an explicit escaping-mass
    counterexample (`(1 - (n+1)^{-2}) δ_0 + (n+1)^{-2} δ_{n+1}`) showing weak convergence without
    second-moment convergence fails `W_2` convergence;
  - Attained `1`-Lipschitz KR potential between `δ_2` and `δ_0` and Polish l.s.c. duality with
    bounded metric cost;
  - Constant-speed `W_3` normed geodesics and `W_2` proper-metric geodesics;
  - `2`-convex quadratic potential energy, quadratic interaction energy, and `1`-displacement
    convexity of `klDiv` against `gaussianReal 0 1` along `φ x = 2 • x`.
- `#print axioms` checks confirm all ten `@[main_result]` theorems depend solely on standard Lean
  axioms `[propext, Classical.choice, Quot.sound]`.
