# Multidimensional Wiener Calculus, Nonautonomous SDEs, and Euler–Maruyama (`4.20`, `4.21`, `4.23`–`4.25`)

This guide documents the Lean 4 formalization under
`OptimizationDynamics/Probability/Multidim/` extending the scalar 1D Wiener calculus in
`OptimizationDynamics/Probability/Wiener*.lean` to multidimensional state spaces
`MultiState d := EuclideanSpace ℝ (Fin d)` driven by `m`-dimensional orthogonal filtered
Brownian systems `IsOrthogonalFilteredBrownian W ℱ μ` (instantiated canonically by
`multiWienerMeasure m` on `MultiWienerPath m := Fin m → C(ℝ≥0, ℝ)`), with arbitrary
`ℱ₀`-measurable `L²` initial states `X₀`.

## Scope and Generality

| Roadmap ID | Topic | Generality |
| :--- | :--- | :--- |
| `4.20` | Multidimensional Itô integral & `C^{1,2}_b` Itô formula | `d`-dim state, `m`-dim orthogonal Brownian system, general `PredictableL2` drift `b : Fin d → PredictableL2` and diffusion `H : Fin d → Fin m → PredictableL2`, `ℱ₀`-measurable `X₀`, simultaneous a.s. identity + trace form `½ ∫₀^t Tr(D²f (σ σᵀ)) ds`. |
| `4.21` | Nonautonomous Lipschitz SDEs (`[0, T]` and `[0, ∞)`) | Random predictable time-dependent uniformly Lipschitz coefficients (`NonautonomousMultiSDEData`), `ℱ₀`-measurable `L²` initial states `X₀`, finite-horizon & global existence + pathwise uniqueness up to indistinguishability, `L²` moment bounds, `L²` Lipschitz dependence on `X₀`. |
| `4.23` | Generator, Dynkin identity & stochastic Lyapunov stability | Multidimensional Dynkin identity, stopped Dynkin identity for bounded stopping times, exponential Lyapunov decay, exit probability bound via optional stopping / Markov inequality. |
| `4.24` | Weak Fokker–Planck / Kolmogorov forward equation | Marginal laws `μ_t = (X_t)_# μ` from general `L²` initial law `μ₀ = (X₀)_# μ`, coordinate and covariance-Hessian trace forms. |
| `4.25` | Strong `L²` convergence of Euler–Maruyama | `O(h)` squared error (`O(√h)` in `L²`) uniformly on `[0, N h]` for continuous interpolation, discrete grid states, and uniform mesh `h = T / N`, assuming Lipschitz spatial dependence and Hölder-`1/2` time continuity (`MultiSDEEulerTimeData.timeHolder`). |

## Modules (`15` library files, `16,017` lines total)

1. `OptimizationDynamics/Probability/Multidim/BrownianSystem.lean` (405 lines): `IsOrthogonalFilteredBrownian`, `multiWienerMeasure`, `multiWienerFiltration`, `multiWienerCoord`, `isOrthogonalFilteredBrownian_multiWiener`.
2. `OptimizationDynamics/Probability/Multidim/ItoIntegral.lean` (1,480 lines): `multiItoIntegralAt`, `multiDriftProcess`, `multiItoProcess`, multidimensional Itô isometry (`multiItoIntegralAt_isometry`), inner-product isometry, past-orthogonality.
3. `OptimizationDynamics/Probability/Multidim/StepGrid.lean` (422 lines): step-grid decompositions and simple predictable approximations.
4. `OptimizationDynamics/Probability/Multidim/ItoFormulaSimple.lean` (1,223 lines): `MultiItoSmoothData` and Taylor estimates for bounded simple coefficients.
5. `OptimizationDynamics/Probability/Multidim/ItoFormulaAlgebra.lean` (847 lines): algebraic and quadratic-variation reductions.
6. `OptimizationDynamics/Probability/Multidim/ItoFormulaCore.lean` (1,399 lines): core cell-wise Itô formula estimates.
7. `OptimizationDynamics/Probability/Multidim/ItoFormulaGridError.lean` (1,310 lines): mesh-refinement error bounds.
8. `OptimizationDynamics/Probability/Multidim/ItoFormulaMain.lean` (865 lines): simple-coefficient multidimensional Itô formula.
9. `OptimizationDynamics/Probability/Multidim/ItoFormulaLift.lean` (1,460 lines): `L²` density lift helpers.
10. `OptimizationDynamics/Probability/Multidim/ItoFormula.lean` (914 lines): `multi_ito_formula`, `multi_ito_formula_expectation`, `multi_ito_formula_expectation_of_memLp`, `multi_ito_formula_trace`.
11. `OptimizationDynamics/Probability/Multidim/NonautonomousSDE.lean` (1,053 lines): `NonautonomousMultiSDEData` (including `.ofDeterministic`), `IsMultiSDESolution`, `existsUnique_multi_nonautonomous_sde`.
12. `OptimizationDynamics/Probability/Multidim/GlobalMultiSDE.lean` (1,198 lines): horizon gluing (`existsUnique_global_multi_nonautonomous_sde`), `multi_sde_l2_moment_bound`, `multi_sde_l2_diff_le`.
13. `OptimizationDynamics/Probability/Multidim/LyapunovFokkerPlanck.lean` (1,271 lines): `multi_sde_dynkin`, `multi_sde_dynkin_stopped`, `multi_sde_lyapunov_exp_decay`, `multi_sde_lyapunov_exit_prob`, `multi_sde_weak_fokker_planck`, `multi_sde_weak_fokker_planck_trace`.
14. `OptimizationDynamics/Probability/Multidim/EulerGrid.lean` (926 lines): `MultiSDEEulerTimeData` (`.toSDEData`, `.ofAutonomous`), `multiEulerTime`, `multiEulerState`, `multiEulerContinuous`, predictable cell representations (`stepCellL2`).
15. `OptimizationDynamics/Probability/Multidim/EulerConvergence.lean` (1,244 lines): `multi_sde_increment_second_moment_le`, `multi_sde_euler_strong_l2_error`, `multi_sde_euler_grid_l2_error`, `multi_sde_euler_uniform_grid_error`.

## Tests

- `OptimizationDynamicsTest/Probability/MultidimWienerCalculus.lean`: concrete 2D/2-noise Itô trace formula (`sin ⟪v, x⟫`), damped nonautonomous SDE existence/uniqueness/global gluing/`L²` stability, and `#print axioms`.
- `OptimizationDynamicsTest/Probability/MultidimSDELyapunovEuler.lean`: concrete 2D/2-noise Dynkin, stopped Dynkin, weak Fokker–Planck, increment second-moment bound, continuous/grid/uniform Euler–Maruyama convergence, and `#print axioms`.

## Verification Commands

```bash
lake build --wfail \
  OptimizationDynamics.Probability.Multidim.BrownianSystem \
  OptimizationDynamics.Probability.Multidim.ItoIntegral \
  OptimizationDynamics.Probability.Multidim.StepGrid \
  OptimizationDynamics.Probability.Multidim.ItoFormulaSimple \
  OptimizationDynamics.Probability.Multidim.ItoFormulaAlgebra \
  OptimizationDynamics.Probability.Multidim.ItoFormulaCore \
  OptimizationDynamics.Probability.Multidim.ItoFormulaGridError \
  OptimizationDynamics.Probability.Multidim.ItoFormulaMain \
  OptimizationDynamics.Probability.Multidim.ItoFormulaLift \
  OptimizationDynamics.Probability.Multidim.ItoFormula \
  OptimizationDynamics.Probability.Multidim.NonautonomousSDE \
  OptimizationDynamics.Probability.Multidim.GlobalMultiSDE \
  OptimizationDynamics.Probability.Multidim.LyapunovFokkerPlanck \
  OptimizationDynamics.Probability.Multidim.EulerGrid \
  OptimizationDynamics.Probability.Multidim.EulerConvergence \
  OptimizationDynamicsTest.MultidimWienerCalculus \
  OptimizationDynamicsTest.MultidimSDELyapunovEuler
```
