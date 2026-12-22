# Multidimensional Stochastic Replicator Dynamics & Weak–Strong Equivalence (`11.20`, `16.05`)

Extension modules closing roadmap entries `11.20` (`Partial` → `Checked`, completing Section 11)
and `16.05` (`Partial` → `Checked`) without modifying any existing modules on `65eb6a9`:

## `11.20` — `OptimizationDynamics/Convergence/Game/StochasticReplicatorMulti.lean`
Upgrades the 2-strategy scalar log-odds stochastic replicator analysis in
`Convergence/Game/EvolutionaryDynamics.lean` to arbitrary `d`-strategy simplex dynamics on
`Δ^{d-1}` driven by `m`-dimensional orthogonal filtered Brownian motion (`MultiState d` logit
coordinates `Y_t` with strategy shares `X_t = multiSoftmax Y_t`):
* `multiSoftmax`, `multiLogit`, `lipschitzWith_multiSoftmax`, `multiSoftmax_mem_positiveSimplex`.
* `sigmoidLinearSmoothData` and `klSoftmaxSmoothData` (valid for both interior and boundary
  `p ∈ simplex (Fin d)` with uniform derivative bound `2`), plus exact generator identity
  `multiGenerator_klSoftmax`.
* `multi_stochastic_replicator_exists_unique` (`[imhof2005]`): global `[0, ∞)` strong existence,
  uniqueness, a.s. continuity, and strict `positiveSimplex (Fin d)` invariance.
* `multi_stochastic_replicator_dominated_exit_prob` (`[fudenberg1992]`): finite-horizon `[0, T]`
  invasion/exit probability bound for any strategy dominated by any `q ∈ simplex (Fin d)` with
  denominator `sigmoid (α * Real.log θ)`.
* `multi_stochastic_replicator_dominated_extinction` (`[imhof2005]`): continuous-time almost-sure
  extinction on `Δ^{d-1}` via `scalarDriftMod_eq_setIntegral_all`, `itoContinuousMod_stepCellL2`,
  and linear-growth Brownian SLLN.
* `multi_stochastic_replicator_kl_ess_decay` (`[imhof2005]`): exact KL-divergence Lyapunov
  exponential decay for interior and boundary ESS / strongly stable games (zero offset under common
  strategy noise).

## `16.05` — `OptimizationDynamics/OptimalControl/Stochastic/WeakStrongEquivalence.lean`
Upgrades `OptimalControl/Stochastic/WeakStrongMultidim.lean` with genuine uniqueness in law,
weak–strong feedback value equivalence, Prokhorov tightness/compactness, and SDE-coupled Bolza cost
stability:
* `IsIndepFilteredBrownian`, `multiEulerStateMap`, `hasLaw_brownian_increment_matrix`,
  `multi_sde_euler_map_law_eq`, `measure_eq_of_forall_integral_lipschitz` (via inf-convolution and
  `ext_of_forall_integral_eq_of_IsFiniteMeasure`).
* `multi_sde_unique_in_law_of_indep_brownian` (`[yongzhou1999]`): identical Lipschitz expectations
  and identical terminal probability laws `μ₁.map (X₁ T) = μ₂.map (X₂ T)` across arbitrary
  independent-Brownian filtered probability spaces.
* `multi_weak_feedback_value_eq_strong_feedback_value` (`[yongzhou1999]`): every weak feedback
  realization attains the exact same finite-horizon Bolza cost as the strong feedback solution on a
  fixed independent-Brownian space.
* `controlled_sde_laws_tight_prokhorov` (`[elkaroui1987]`): uniform `L²`-bounded state marginals and
  joint state–control laws on `MultiState d × U` (compact Hausdorff Borel `U`) are tight and have
  compact closure in `ProbabilityMeasure (MultiState d × U)` attaining any bounded continuous weak
  objective.
* `controlled_sde_bolza_cost_stability` (`[yongzhou1999]`): quantitative `L²`-control-to-cost
  stability bound coupling running and terminal Bolza costs through
  `controlled_multi_sde_control_stability`.
* `ciInf_eq_of_dense_subset`: infimum preservation across dense subsets.

## Verification
`OptimizationDynamicsTest/Game/ReplicatorWeakChecked.lean` provides concrete witnesses (`d = 3` softmax–
logit round-trip, boundary KL identity, common-noise Itô cancellation, `Fin 2` Prokhorov attainment
on `MultiState 2 × Bool`, dense rational infimum) and `#print axioms` checks for all 8
`@[main_result]` declarations.
