# Multidimensional Relaxed Controls, Feedback SDEs, and Viscosity DPP (`16.07`–`16.09`)

This document summarizes the Lean 4 formalization upgrading roadmap entries **`16.07`** (relaxed stochastic controls), **`16.08`** (Markovian feedback controls), and **`16.09`** (stochastic dynamic programming) from `Partial` to `Checked` at full multidimensional (`ℝ^d` / `MultiState d`, `m`-dimensional driving Brownian motion) generality.

## Scope & Modules

All 13 library modules live under `OptimizationDynamics/OptimalControl/Stochastic/Multidim*.lean`:

### `16.07` — Relaxed Stochastic Controls (`yongzhou1999`)
- `MultidimRelaxedAvg.lean`: `MultidimRelaxedControl`, `diracRelaxedControl`, shifted cell-averaging `L²` convergence (`shiftedCellAvg_l2_tendsto`), and `multidim_integral_gronwall_le`.
- `MultidimCyclingControl.lean`: finite Borel partitions of compact control sets and predictable cycling strict controls (`cyclingControl`, `cyclingAdmissibleControl`).
- `MultidimRelaxedChattering.lean`: Banach-valued chattering averaging lemma (`chattering_integral_l2_bound`) via Heine–Cantor uniform continuity, tail truncation, cell averaging, and uniform cycling cancellation.
- `MultidimRelaxedValue.lean`:
  - `multidim_nonlinear_sde_chattering_l2`: strong `L²` chattering approximation for nonlinear drift-controlled SDEs `dX_t = b(t, X_t, u_t) dt + ∑_j σ_j(t, X_t) dW^j_t`.
  - `multidim_relaxed_value_eq_strict_inf`: zero relaxation gap between strict and relaxed Bolza cost functionals for continuous Lipschitz running and terminal costs.

### `16.08` — Markovian Feedback Controls (`karatzasshreve1991`)
- `MultidimIndepBrownian.lean`: `IsIndepCexpFilteredBrownian`, `multiWienerMeasure`, `isIndepFilteredBrownian_of_cexp`, and `isIndepFilteredBrownian_multiWiener`.
- `MultidimGirsanovStep.lean`: radial ball clamping, Doléans–Dade definitions (`doleansDadeExp`, `girsanovMeasure`, `girsanovDriftW`), complex exponential step identities, and `L¹`-from-`L²` bounded convergence (`tendsto_integral_norm_sub_of_l2_bound`).
- `MultidimGirsanovMartingale.lean`: `GridPredictableStep` approximation, exact finite-sum evaluations, and `multidim_doleans_dade_martingale` (`𝔼[Z_T] = 1`, `L²` bound `exp(M² T)`, martingale property).
- `MultidimGirsanov.lean`: `multidim_girsanov_brownian` (multidimensional Cameron–Martin–Girsanov theorem with mutual absolute continuity and shifted `m`-dimensional Brownian motion `W̃`).
- `MultidimWienerLaw.lean`: `map_brownian_eq_multiWienerMeasure` (uniqueness of canonical `d`-dimensional product Wiener path law) and `itoContinuousMod_comp_brownianPath_ae` (Itô-integral pullback invariance).
- `MultidimWeakFeedbackHelpers.lean`: `radialFourthCutoff`, `sde_fourth_moment_bound` (uniform fourth-moment estimate via Itô–Dynkin, Grönwall, and Fatou), and `girsanov_ito_shift_ae` (dominated Girsanov transformation of Itô integrals).
- `MultidimWeakFeedback.lean`:
  - `exists_weak_solution_measurable_feedback`: weak existence for arbitrary jointly Borel-measurable bounded (possibly discontinuous) feedback drifts `dX_t = b(t, X_t) dt + dW_t`.
  - `exists_weak_solution_measurable_feedback_diffusion`: weak existence for invertible Lipschitz diffusions `σ(t, x)` with uniformly bounded `σ⁻¹ b`, using a fourth-moment radial cutoff Itô–Dynkin estimate and dominated Girsanov stochastic integral transformation.
  - `unique_law_measurable_feedback`: uniqueness in law for bounded Borel-measurable additive-noise feedback SDEs via inverse Girsanov reduction to canonical `d`-dimensional Wiener measure.

### `16.09` — Stochastic Dynamic Programming (`flemingrishel1975`, `yongzhou1999`, `crandallishii1992`)
- `MultidimDynkin.lean`: `multidimControlledGenerator` and `multidim_controlled_dynkin_td` (time-dependent multidimensional controlled Itô–Dynkin formula for `MultiItoSmoothData`).
- `MultidimViscosityDPP.lean`:
  - `multidim_dpp_implies_viscosity_subsolution`
  - `multidim_dpp_implies_viscosity_supersolution`
  - `multidim_dpp_implies_viscosity_solution`

## Verification

- Test suite: `OptimizationDynamicsTest/OptimalControl/MultidimStochasticControlChecked.lean` provides concrete non-vacuous witnesses for `16.07`, `16.08` (including a genuinely discontinuous sign feedback drift `b(t, x) = (if x 0 ≥ 0 then 1 else -1) e₁`), and `16.09` (2D viscosity HJB verification), plus `#print axioms` checks confirming all 11 `@[main_result]` declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
- Citations reuse existing verified entries in `docs/references.bib`: `crandallishii1992`, `flemingrishel1975`, `karatzasshreve1991`, and `yongzhou1999`.
