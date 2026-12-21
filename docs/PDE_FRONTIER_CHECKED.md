# Section 24 PDE-Constrained Control Frontier (`Checked`)

This note summarizes the seven new Lean modules deepening all remaining Section 24 `Partial`
entries (`24.04`, `24.05`, `24.10`–`24.15`) directly to `Checked`:

| Roadmap ID | Topic | Module(s) | Headline theorems |
| --- | --- | --- | --- |
| `24.04` | Parabolic PDE control | `PDE/Parabolic/Semilinear.lean`, `OptimalControl/SobolevEvolution.lean` | `semilinearMildSolution_isWeakParabolicSolution`, `semilinearMildSolution_unique`, `semilinear_linearized_adjoint_duality`, `hasFDerivAt_semilinearStateBCF`, `denseRange_h1ZeroVal`, `h1Val_injective`, `existsUnique_boxDirichletHeat_optimal_control`, `isMinOn_boxDirichletHeat_iff`, `boxSemilinearDirichletHeat_isWeakParabolicSolution`, `existsUnique_boxRobinHeat_optimal_control` |
| `24.05` | Hyperbolic PDE control | `OptimalControl/SobolevEvolution.lean` | `existsUnique_boxDirichletWave_optimal_control`, `existsUnique_boxRobinWave_optimal_control` |
| `24.10` | State constraints (linear) | `OptimalControl/PointwiseStateConstrainedPDE.lean` | `exists_radonMultiplier_slater`, `existsUnique_linear1D_pointwise_optimal_control`, `exists_linear1D_pointwise_radon_kkt`, `exists_linear1D_bilateral_radon_kkt` (`[casasm1986]`) |
| `24.11` | State constraints (semilinear) | `OptimalControl/PointwiseStateConstrainedPDE.lean` | `exists_semilinear1D_pointwise_radon_kkt` (`[casasm1986]`) |
| `24.12` | Nonlinear / semilinear dynamical control | `OptimalControl/SemilinearEvolutionNash.lean` | `hasFDerivAt_semilinearParabolicObjective`, `semilinearParabolic_optimal_control_vi` |
| `24.13` | Nonpotential PDE Nash games | `OptimalControl/SemilinearEvolutionNash.lean` | `existsUnique_nonpotential_nash`, `existsUnique_boxDirichlet_nonpotential_nash`, `semilinear1DNash_adjoint_system` |
| `24.14` | Multidimensional Sobolev shape optimization | `OptimalControl/ShapeSobolev.lean` | `hasFDerivAt_paramState`, `exists_optimal_paramShape`, `hasFDerivAt_paramReducedObjective`, `exists_optimal_boxShape`, `hasFDerivAt_boxPulledBackState` |
| `24.15` | Continuum topology optimization & 1D homogenization | `OptimalControl/ContinuumTopology.lean`, `OptimalControl/Homogenization1D.lean` | `hasFDerivAt_densityState`, `hasFDerivAt_densityCompliance`, `hasFDerivAt_densityTracking`, `exists_optimal_filtered_simp_1d`, `state1D_is_weak_solution`, `homogenization_1d_h_convergence`, `exists_optimal_relaxed_homogenized_1d` |

## Mathematical scope

- **Parabolic & hyperbolic spatial Sobolev control (`24.04`, `24.05`)**: connects
  `(n + 1)`-dimensional bounded-box `BoxH1Zero a b` and `BoxH1 a b` Sobolev spaces to
  abstract variational parabolic, semilinear monotone parabolic (Picard mild solutions,
  Fréchet state derivative, backward linear parabolic adjoint), and damped/undamped
  energy-space wave optimal control.
- **Pointwise `C([α₀, β₀])` Radon-measure state constraints (`24.10`, `24.11`)**: establishes
  an abstract Banach-space Slater multiplier theorem via Riesz–Markov–Kakutani
  (`RealRMK.rieszMeasure`) returning a finite regular Borel measure with complementary
  slackness, and specializes it to one-sided linear, bilateral signed-measure
  (`Bool × Icc α₀ β₀`), and linearized-Slater `C¹` monotone semilinear 1D Dirichlet
  elliptic PDE optimal control (`[casasm1986]`).
- **Semilinear parabolic control & nonpotential PDE Nash games (`24.12`, `24.13`)**:
  connects `hasFDerivAt_semilinearStateBCF` and `semilinear_linearized_adjoint_duality`
  to the space–time + terminal tracking objective and backward semilinear adjoint VI;
  proves strong monotonicity, existence, and uniqueness for nonpotential
  separate-observation PDE Nash games under explicit off-diagonal coupling dominance
  (abstract and concrete `BoxH1Zero a b`), plus coupled per-player adjoint systems for
  multi-player monotone semilinear 1D elliptic Nash games.
- **Multidimensional Sobolev shape optimization (`24.14`)**: treats `C¹` parametric weak
  elliptic pullback problems on arbitrary Hilbert spaces and specializes to moving
  `(n + 1)`-dimensional boxes `Ω(ℓ) = ∏ (0, ℓ_j)` pulled back to `(0, 1)^{n+1}`, proving
  optimal domain existence, weak material differentiability, and adjoint reduced shape
  derivatives.
- **Continuum topology optimization & 1D `H`-convergence (`24.15`)**: proves `L^∞(Ω)`
  Fréchet differentiability of the heterogeneous conductivity state, compliance, and
  tracking adjoint sensitivity on arbitrary `(n + 1)`-dimensional `BoxH1Zero a b`; global
  existence of filtered 1D continuum SIMP designs via the elliptic Helmholtz PDE filter
  and compact embedding `H¹₀(α₀, β₀) ↪ C([α₀, β₀])`; and 1D weak-* Murat–Tartar
  `H`-convergence (weak Sobolev equivalence via Fubini, uniform flux/state convergence,
  compliance convergence, and relaxed composite design attainment via `L²` weak
  compactness and `L²`-in-`L¹` truncation density).

## Notes on adapted statements and citations

- `casasm1986` is added to `docs/references.bib` for the Riesz–Markov Radon-measure
  Lagrange multiplier KKT systems in `PointwiseStateConstrainedPDE.lean`; each theorem
  docstring records how it specializes Casas (1986) Theorem 5.2.
- Operator-norm Fréchet differentiability of the bilinear-form family `a : P → V →L[ℝ] V →L[ℝ] ℝ`
  in `ShapeSobolev.lean` and `ContinuumTopology.lean` is stated directly via
  `Asymptotics.IsLittleO` and an explicit operator-norm bound on `a'` to avoid the
  Mathlib topological-space diamond between `ContinuousLinearMap.topologicalSpace` and
  `ContinuousLinearMap.toNormedAddCommGroup`.
