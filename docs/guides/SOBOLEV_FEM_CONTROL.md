# Bounded-Domain Sobolev Elliptic PDEs, P1 Finite Elements, and Optimal Control

This guide documents the Lean 4 formalization covering bounded-domain Sobolev theory (`H¹(Ω)` and
`H¹₀(Ω)` with boundary traces), monotone semilinear elliptic PDEs, 1D continuous piecewise-linear
(`P1`) finite elements with optimal `H¹` and `L²` convergence rates, and their associated
infinite-dimensional optimal control and projected-gradient convergence theorems.

## Module Architecture

### PDE Theory (`OptimizationDynamics/PDE/Elliptic/`)

1. **[BoxSobolev.lean](../../OptimizationDynamics/PDE/Elliptic/BoxSobolev.lean)** (`24.01`–`24.03`)
   - Defines multidimensional bounded open box domains `Ω = ∏ i, (a i, b i)` (`boxDomain`,
     `boxMeasure`), weak Sobolev spaces `BoxH1 a b` (`H¹(Ω)`) and `BoxH1Zero a b` (`H¹₀(Ω)`) via
     graph-norm completions of smooth `C¹_c` test functions, and bounded `L²` trace operators
     `traceLeft` / `traceRight`.
   - Proves `poincare_boxH1Zero`, `trace_boxH1Zero_eq_zero`, `boxH1_green_identity`,
     `friedrichs_trace_poincare`, `ellipticDirichletForm_isCoercive`, and
     `ellipticRobinForm_isCoercive`.

2. **[BoxSobolev1D.lean](../../OptimizationDynamics/PDE/Elliptic/BoxSobolev1D.lean)** (`24.01`, `24.02`, `24.16`)
   - Specializes to 1D open intervals `(α, β)` with isometric `L²` equivalence
     `boxToIntervalL2`, canonical continuous representative `contRep1D`, and `1/2`-Hölder
     Sobolev embedding `contRep1D_abs_le`.
   - Proves the Rellich–Kondrachov compact embedding `boxH1Zero1D_compact_embedding` via
     Arzelà–Ascoli, `du_bois_reymond_1d`, 1D `H²` regularity `dirichlet1D_h2_regularity` for
     uniformly elliptic `-κ y'' + c₀ y = f`, and weak `H¹₀` membership for continuous
     piecewise-linear antiderivatives `mem_boxH1Zero1D_of_piecewiseAntideriv`.

3. **[Semilinear.lean](../../OptimizationDynamics/PDE/Elliptic/Semilinear.lean)** (`24.08`, `24.09`)
   - Develops abstract monotone coercive hemicontinuous operators `a + N` solved via
     Minty–Browder (`semilinearSolution_spec`) and differentiable via the inverse/implicit function
     theorem (`hasFDerivAt_semilinearSolution`).
   - Instantiates box and 1D Nemytskii nonlinearities `φ(y)` with `φ ∈ C¹`, `φ' ≥ 0`
     (`boxSemilinearDirichletSolution_spec`, `box1DSemilinearSolution_spec`), establishing Fréchet
     differentiability in 1D (`hasFDerivAt_nemytskii1DDual`,
     `hasFDerivAt_box1DSemilinearSolution`) using the `H¹₀ ↪ C⁰` embedding.

4. **[P1FEM.lean](../../OptimizationDynamics/PDE/Elliptic/P1FEM.lean)** (`24.16`)
   - Constructs uniform grids `p1Node`, hat functions `p1Hat`, continuous piecewise-linear trial
     subspaces `p1Space α₀ β₀ hαβ N ⊂ BoxH1Zero1D α₀ β₀`, and nodal interpolants `p1Interpolant`.
   - Proves dyadic nestedness `p1Space_dyadic_nested`, optimal interpolation errors
     (`p1Interpolant_deriv_err_le`, `p1Interpolant_val_err_le`, `p1Interpolant_h1_err_le`), `O(h)`
     Galerkin `H¹` convergence `p1_galerkin_h1_error_le`, and `O(h²)` Aubin–Nitsche `L²`
     convergence `p1_galerkin_l2_error_le`.

### Optimal Control & Projected Gradient (`OptimizationDynamics/OptimalControl/` & `Convergence/`)

5. **[SobolevElliptic.lean](../../OptimizationDynamics/OptimalControl/SobolevElliptic.lean)** (`24.03`, `24.06`, `24.07`, `24.09`)
   - **Dirichlet `L²` Control**: weak state `dirichletState`, adjoint PDE
     `dirichlet_adjoint_spec`, unique optimal control `exists_unique_dirichlet_optimal_control`, and
     variational inequality `isMinOn_dirichlet_optimal_control_iff`.
   - **Robin Boundary Trace Control**: boundary trace control `robinBoundaryState`, adjoint PDE
     `robin_boundary_adjoint_spec`, `exists_unique_robin_boundary_optimal_control`, and trace VI
     `isMinOn_robin_boundary_optimal_control_iff`.
   - **Semilinear 1D Optimal Control**: Fréchet derivative `hasFDerivAt_semilinear1DObjective`,
     linearized adjoint optimality `semilinear1D_optimal_control_vi`, and global existence
     `exists_semilinear1D_optimal_control` on closed convex Hilbert sets via bounded minimizing
     sequences, weak compactness, and Rellich–Kondrachov compact embedding.

6. **[P1FEMControl.lean](../../OptimizationDynamics/OptimalControl/P1FEMControl.lean)** (`24.17`)
   - Couples continuous and P1 discrete 1D Dirichlet tracking problems with explicit PDE adjoint
     gradients (`p1ContinuousGradient_eq_adjoint`, `p1DiscreteGradient_eq_adjoint`).
   - Proves well-posedness (`p1_optimal_control_existence_uniqueness`), optimal `O(h²)` control
     convergence `p1_optimal_control_l2_error_le` (`‖u* - u_N*‖ ≤ C_ctrl h_N²`), and optimal
     `O(h²)` state convergence `p1_optimal_state_l2_error_le`.

7. **[Convergence/OptimalControl/P1FEM.lean](../../OptimizationDynamics/Convergence/OptimalControl/P1FEM.lean)** (`24.18`)
   - Proves `p1_dyadic_projected_gradient_uniform_convergence`, establishing a mesh-independent
     geometric contraction factor `ρ < 1`, nested dyadic subspaces `V_{h_k} ≤ V_{h_{k+1}}`,
     and combined iteration-plus-discretization error `‖x_k n - u*‖ ≤ ρ^n E₀ + C_ctrl h_k²`.

## Regression Suites & Verification

- **[SobolevEllipticControl.lean](../../OptimizationDynamicsTest/OptimalControl/SobolevEllipticControl.lean)**:
  Concrete `(0, 1)` Dirichlet `L²`, Robin boundary, and cubic (`φ(y) = y³`) semilinear control
  witnesses plus `#print axioms` checks for all 26 Sobolev/Semilinear/Control main results.
- **[P1FEMControl.lean](../../OptimizationDynamicsTest/OptimalControl/P1FEMControl.lean)**:
  Concrete `(0, 1)` dyadic P1 hat/mesh checks (`h_0 = 1/2`, `h_1 = 1/4`), nestedness, uniform
  projected-gradient convergence, and `#print axioms` checks for all 12 FEM/control main results.

All `@[main_result]` and `@[convergence]` theorems are `sorry`-free, depend strictly on the
standard Lean axioms `[propext, Classical.choice, Quot.sound]`, build cleanly under `lake build
--wfail`, and pass `lake lint`.
