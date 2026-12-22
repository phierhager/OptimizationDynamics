# Multidimensional Coupled HJB–FP, General MFRL, Master Equations, and Common-Noise MFGs

This guide documents the Lean 4 formalization upgrading Section 20 entries `20.11`, `20.15`,
`20.22`, and `20.23` to general multidimensional, viscous, continuous-state, Hilbert-space, and
common-noise formulations.

## Modules

| Roadmap | Module | Key theorems |
| --- | --- | --- |
| `20.11` | `OptimizationDynamics/Game/MeanField/CoupledHJBFokkerPlanck.lean` | `coupled_hjb_fp_uniqueness`, `multidim_viscous_lq_mfg_exists` |
| `20.11` | `OptimizationDynamics/Game/MeanField/MultidimColeHopf.lean` | `cole_hopf_nonlinear_viscous_hjb`, `cole_hopf_heat_kernel_existence` |
| `20.15` | `OptimizationDynamics/Convergence/MeanField/GeneralMFRL.lean` | `exists_reg_mfe_unconditional`, `vanishing_reg_mfrl_converges_to_mfg`, `stochastic_linear_mfrl_convergence` |
| `20.15` | `OptimizationDynamics/Convergence/MeanField/ContinuousSoftMFRL.lean` | `exists_continuous_soft_bellman_mfg`, `vanishing_continuous_soft_bellman_converges` |
| `20.22` | `OptimizationDynamics/Game/MeanField/GeneralMasterEquation.lean` | `master_equation_induces_coupled_hjb_fp`, `master_equation_uniqueness_of_monotone`, `multidim_viscous_common_noise_master_exists`, `nonlinear_potential_master_solution` |
| `20.23` | `OptimizationDynamics/Game/MeanField/GeneralCommonNoiseMFG.lean` | `common_noise_mfg_unique_of_monotone`, `exists_multidim_common_noise_lq_mfg`, `exists_nonlinear_common_noise_mfg_contraction`, `common_noise_conditional_propagation_of_chaos` |

## Tests

- `OptimizationDynamicsTest/OptimalControl/MFGHJBMasterChecked.lean` provides concrete non-vacuous checks across
  `20.11`, `20.15`, `20.22`, and `20.23` and prints axioms for all 17 `@[main_result]` theorems.

## Mathematical Overview

### 1. Multidimensional viscous coupled HJB–Fokker–Planck (`20.11`)

- `IsCoupledHJBFokkerPlanck` captures coupled backward viscous (`ν ≥ 0`) Hamilton–Jacobi–Bellman
  and forward weak Fokker–Planck PDEs on `E := EuclideanSpace ℝ (Fin d)`.
- `coupled_hjb_fp_uniqueness` proves Lasry–Lions uniqueness via exact cancellation of `ν Δ` in the
  weak duality pairing for `TimeBoundedC2Test` differences.
- `multidim_viscous_lq_mfg_exists` constructs the exact multidimensional viscous LQ solution for
  all `d : ℕ`, `ν ≥ 0`, `c ≥ 0`, `T ≥ 0`, and arbitrary `P₂(E)` initial law `μ₀`.
- `cole_hopf_nonlinear_viscous_hjb` and `cole_hopf_heat_kernel_existence` establish nonlinear
  bounded-coupling viscous HJB existence on `EuclideanSpace ℝ (Fin d)` via multidimensional
  heat-kernel smoothing and Gaussian Stein integration by parts.

### 2. General non-contractive, continuous-state, and Hilbert-space MFRL (`20.15`)

- `exists_reg_mfe_unconditional` uses `kakutani_fan_glicksberg` on a compact convex Q-table cube
  to construct entropy-regularized finite MFEs for any continuous coupling and any `τ > 0` without
  contraction hypotheses.
- `vanishing_reg_mfrl_converges_to_mfg` proves subsequential occupancy convergence to exact
  unregularized equilibria as `τ_n → 0⁺`, and full population convergence under strict Lasry–Lions
  monotonicity.
- `stochastic_linear_mfrl_convergence` proves almost-sure convergence of biased Robbins–Monro
  MFRL updates in an arbitrary real Hilbert space `H` with summable tracking bias `∑ α_n β_n < ∞`.
- `exists_continuous_soft_bellman_mfg` and `vanishing_continuous_soft_bellman_converges` lift
  soft-Bellman Gibbs–Boltzmann MFEs and vanishing-temperature convergence to arbitrary nonempty
  compact Polish state-action spaces `(X, A)` with full-support reference measure `ρ`.

### 3. Multidimensional viscous and common-noise master equations (`20.22`)

- `IsMasterEquationSolution` encodes the full second-order Cardaliaguet–Delarue–Lasry–Lions
  master equation with idiosyncratic viscosity `ν ≥ 0`, common-noise viscosity `ν₀ ≥ 0`, coherent
  Hilbert–Lions measure derivative `HasHilbertLionsDerivativeAt`, measure-variable divergence
  `div_y (D_μ U)`, mixed trace `tr(D_x D_μ U)`, and second-order measure trace `tr(D²_{μμ} U)`.
- `master_equation_induces_coupled_hjb_fp` and `master_equation_uniqueness_of_monotone` connect
  master-equation solutions directly to `IsCoupledHJBFokkerPlanck` and `coupled_hjb_fp_uniqueness`.
- `multidim_viscous_common_noise_master_exists` constructs exact closed-form solutions for all
  `d : ℕ`, `ν ≥ 0`, `ν₀ ≥ 0`, `c ≥ 0`, `T ≥ 0`, and mean sensitivity `α ≤ 1` (covering pure
  flocking `α = 1`, partial flocking `0 < α < 1`, pure stochastic LQR `α = 0`, and anti-flocking
  `α < 0`), verifying exact cancellation of `ν₀` at `α = 1` and exact non-degenerate `ν₀` terms
  when `α < 1`.
- `nonlinear_potential_master_solution` couples `cole_hopf_heat_kernel_existence` with
  `hasHilbertLionsDerivativeAt_interactionEnergy` for any bounded `C²` non-quadratic terminal cost
  and any `C^{1,1}` pairwise interaction kernel `W`.

### 4. Multidimensional and Hilbert-space common-noise MFGs (`20.23`)

- Canonical `m`-dimensional product Wiener measure `multiCommonWiener m` and natural product
  filtration `commonFiltration m` on `MultiPath m := Fin m → C(ℝ≥0, ℝ)`.
- `common_noise_mfg_unique_of_monotone` proves conditional Lasry–Lions uniqueness in expectation
  over any common-noise probability space `(Ω₀, ℙ₀)`.
- `exists_multidim_common_noise_lq_mfg` constructs exact `d`-dimensional common-noise plus
  idiosyncratic-noise LQ equilibria with exact conditional mean cancellation, adaptedness, and
  all-`L²` quadratic-gap optimality verification.
- `exists_nonlinear_common_noise_mfg_contraction` establishes existence, uniqueness, and geometric
  Picard convergence for contractive nonlinear conditional best-response maps on complete metric
  spaces of conditional flows.
- `common_noise_conditional_propagation_of_chaos` derives non-asymptotic exponential conditional
  `L²` chaos bounds for `N`-particle systems sharing common noise in arbitrary real Hilbert spaces.
