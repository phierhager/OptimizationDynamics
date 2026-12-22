# Section 16.04–16.06 Controlled SDEs & Existence

This guide documents the Lean 4 formalization covering roadmap entries **`16.04`** (`Checked`),
**`16.05`** (`Partial`), and **`16.06`** (`Checked`).

## Modules

| Roadmap | Status | Module | Key definitions & results |
| :--- | :--- | :--- | :--- |
| `16.04` | `Checked` | `OptimizationDynamics.OptimalControl.Stochastic.MultidimControlledSDE` | `radialRetract`, `lipschitzWith_radialRetract`, `LocallyLipschitzControlledSDEData`, `LocallyLipschitzControlledSDEData.truncate`, `exists_unique_truncated_locally_lipschitz_multi_sde`, `truncated_multi_sde_uniform_l2_bound`, `controlled_multi_sde_control_stability` |
| `16.04` | `Checked` | `OptimizationDynamics.OptimalControl.Stochastic.MultidimLocallyLipschitzGlobal` | `multiItoIntegralAt_stopKernel`, `scalarDriftMod_stopKernel`, `multiDriftProcess_stopKernel`, `firstExitTime`, `firstExitTime_isStop`, `norm_le_of_le_firstExitTime`, `norm_eq_of_firstExitTime_lt`, `truncated_multi_sde_stopped_eq`, `truncated_multi_sde_stopped_l2_bound`, `truncated_multi_sde_nonexplosion`, `exists_global_locally_lipschitz_multi_sde` |
| `16.04` | `Checked` | `OptimizationDynamics.OptimalControl.Stochastic.MultidimJumpDiffusion` | `ControlledJumpDiffusionData`, `isStronglyPredictable_jumpTerm`, `jumpStepProcess`, `isStronglyPredictable_jumpStepProcess`, `memLp_jumpStepProcess`, `jumpStepProcess_coord_eq_simple`, `jumpStepProcess_l2_le`, `ControlledJumpDiffusionData.shiftData`, `controlled_jump_diffusion_l2_bound`, `existsUnique_controlled_jump_diffusion_sde` |
| `16.05` | `Partial` | `OptimizationDynamics.OptimalControl.Stochastic.WeakStrongMultidim` | `MultiStochasticControlProblem`, `multiExpectedHorizonCost`, `MultiStrongControlledSystem`, `MultiWeakControlledSystem`, `MultiStrongControlledSystem.toWeak`, `multi_weak_value_le_strong_value`, plus plain helper lemmas `isMinOn_continuous_probabilityMeasure_compact`, `isMinOn_integral_bcf_probabilityMeasure_compact` |
| `16.06` | `Checked` | `OptimizationDynamics.OptimalControl.Stochastic.NonlinearExistence` | `exists_optimal_nonlinear_control_hilbert` (l.s.c. direct method), `isClosed_sublevel_bochner_lp` (Fatou), `truncateControlLp`, `LinearControlledMultiSDEData`, `exists_optimal_nonlinear_sde_bolza_control`, `expTimeMeasure`, `expTimeMeasure_univ`, `DiscountedL2`, `exists_optimal_discounted_infinite_horizon_control`, plus plain helper lemma `isMinOn_nonconvex_relaxed_young_compact` |

## Honest Status Note (`16.05`)

Roadmap entry **`16.05`** is intentionally kept at **`Partial`**: `WeakStrongMultidim.lean` proves
the genuine multidimensional strong-to-weak embedding (`multi_weak_value_le_strong_value`) and
compactness helper lemmas for relaxed Young measures, while full weak-vs-strong value equality via
canonical path-space Prokhorov tightness / Yamada–Watanabe realization remains future work.

## Tests

- `OptimizationDynamicsTest/OptimalControl/Section16SDEExistenceChecked.lean`: concrete instantiations for
  radial retraction in `MultiState 2`, `firstExitTime` horizon bound, `jumpStepProcess_zero`,
  compact Young-measure helper attainment on `Bool`, `expTimeMeasure_univ`, non-quadratic convex
  coercive l.s.c. attainment (`u⁴ + u² + (1 + u)²` on `[-2, 2]`), and `#print axioms` checks on
  all 11 `@[main_result]` declarations.

## Key References

- `[elkaroui1987]`: N. El Karoui, D. H. Nguyen, and M. Jeanblanc-Picqué, *Compactification methods
  in the control of degenerate diffusions: existence of an optimal control*, Stochastics 20(3),
  169–219, 1987.
- `[yongzhou1999]`: J. Yong and X. Y. Zhou, *Stochastic Controls*, Springer, 1999.
