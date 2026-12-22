# Nonconvex Optimization Theory: Second-Order Stationarity, DCA/MM, Weakly Convex, Second-Order, Quasi-Newton, Strict-Saddle Avoidance, Oracle Lower Bounds, and Bilevel Optimization

This note documents the formalization of Section 6 (`6.02`, `6.09`–`6.24`) nonconvex optimization theory across constrained/unconstrained second-order optimality, difference-of-convex (DCA) and majorization–minimization (MM) methods, weakly convex composite optimization with the Moreau envelope and prox-linear algorithm, second-order trust-region and cubic-regularized Newton methods, BFGS / L-BFGS quasi-Newton and damped Newton globalization, strict-saddle avoidance and perturbed gradient descent, smooth nonconvex first-order oracle lower bounds, and bilevel optimization / implicit differentiation / AID hypergradient convergence.

## Modules

- `OptimizationDynamics.Nonconvex.SecondOrderStationarity` (`6.02`):
  - Integral remainder quadratic Taylor bounds `taylor_second_order_lower` and `taylor_second_order_upper`,
  - Unconstrained optimality conditions: `secondOrder_necessary_unconstrained` (`g x* = 0`, `0 ≤ ⟪B x* d, d⟫`), `secondOrder_sufficient_unconstrained` (`⟪B x* d, d⟫ ≥ m ‖d‖²`),
  - Critical cone `kktCriticalCone`, constrained second-order necessary condition `secondOrder_kkt_necessary` (from smooth equality/inequality KKT multipliers with LICQ active-constraint full rank), and constrained second-order sufficient condition `secondOrder_kkt_sufficient`.
- `OptimizationDynamics.Nonconvex.DCAAndMajorization` (`6.09`, `6.10`):
  - Strongly convex subdifferential inequality `subdifferentialOn_strongConvex_ineq`,
  - Difference-of-convex algorithm `IsDCASequence`: `dca_monotone_descent`, `dca_sufficient_decrease`, `dca_summable_sq_steps`, `dca_cluster_stationarity` (`[FiniteDimensional ℝ H]`),
  - Majorization–minimization `IsMajorantOn` and `IsMMSequence`: `mm_monotone_descent`, `mm_sufficient_decrease`, `mm_residual_rate` (`O(1/N)` squared step decay), `mm_cluster_stationarity`, and KL finite-length critical convergence `mm_kl_finite_length` (bridging to `subdiffKL_critical_convergence_of_local_compact`).
- `OptimizationDynamics.Nonconvex.WeaklyConvexAndMoreau` (`6.11`–`6.14`):
  - Weak convexity `IsWeaklyConvexOn` and weak subdifferential `weakSubdifferentialOn` (characterized via `isWeaklyConvexOn_iff_strongConvexOn` and `weakSubdifferentialOn_iff_subdifferentialOn`),
  - Smooth–convex composition `composite_isWeaklyConvexOn` (`Lf * Lc`-weakly convex when `f` is `Lf`-Lipschitz convex and `Dc` is `Lc`-Lipschitz),
  - Moreau envelope smoothing `hasGradientAt_moreauEnvelope_weaklyConvex` (`∇M_{λf}(x) = λ⁻¹(x - prox_{λf}(x))` for `λρ < 1`),
  - Near-stationarity `proximalPoint_near_stationary`, subgradient descent `subgradient_weakly_convex_moreau_one_step` and `subgradient_weakly_convex_moreau_rate` (`O(N^{-1/2})` Moreau gradient norm),
  - Prox-linear composite optimization `proxLinearModel`: `proxLinear_quadratic_upper`, `proxLinear_sufficient_decrease`, and `proxLinear_step_mapping_rate` (`O(1/N)` squared step-mapping decay).
- `OptimizationDynamics.Convergence.Nonconvex.TrustRegionAndCubicNewton` (`6.15`, `6.16`):
  - Trust-region model `trModel`, `trustRegion_cauchy_decrease` (`(1/2)‖g‖ min(Δ, ‖g‖/M)`), `trustRegion_eigenvalue_decrease` (`(1/2)κΔ²`), and adaptive trust-region global first-order convergence `trustRegion_gradient_convergence`,
  - Cubic-regularized Newton model `cubicModel`, `cubicNewton_model_majorization` (`(L₂/6)‖s‖³`), global subproblem optimality `cubicNewton_subproblem_optimality` (`g + B s + (σ/2)‖s‖ s = 0` and `(B + (σ/2)‖s‖ I) ⪰ 0`), `cubicNewton_sufficient_decrease` (`(σ/12)‖s‖³`), `cubicNewton_second_order_step_bound`, and `O(N^{-2/3})` second-order complexity `cubicNewton_second_order_complexity`.
- `OptimizationDynamics.Convergence.Nonconvex.QuasiNewtonAndDampedNewton` (`6.17`, `6.18`):
  - BFGS rank-two update `bfgsUpdate` with exact secant identity `bfgsUpdate_secant`, symmetry `bfgsUpdate_symm`, curvature positive-definiteness `bfgsUpdate_posdef`, and Dennis–Moré Q-superlinear convergence `dennisMore_superlinear_convergence`,
  - Inverse BFGS operator recursion `invBfgsUpdate` / `lbfgsInvOperator` with uniform condition-number spectral bounds `lbfgs_uniform_posdef` and global linear convergence `lbfgs_linear_convergence` on smooth Polyak–Łojasiewicz objectives,
  - Damped Newton globalization with Armijo backtracking `dampedNewton_armijo_phase_decrease`, eventual unit-step Armijo acceptance `dampedNewton_unit_step_armijo`, and global-to-local quadratic convergence `dampedNewton_global_to_quadratic` (bridging to `newton_local_quadratic_convergence`).
- `OptimizationDynamics.Nonconvex.QuasiNewtonPotential` (`6.17`):
  - Structural secant/curvature bounds `secant_pair_bounds`, `lbfgsBarzilaiBorwein_scale_bounds`, constructive Wolfe line search `exists_wolfe_stepSize` / `wolfeStepSize`, and constructive Wolfe BFGS trajectory `bfgsTrajectory_spd_and_wolfe` with the Byrd–Nocedal trace-determinant potential `Ψ(B) = tr(B) - log det(B)` (`trace_bfgsUpdate`, `det_bfgsUpdate`, `bfgsPotential_step`).
- `OptimizationDynamics.Convergence.Nonconvex.QuasiNewtonTrajectory` (`6.17`):
  - Constructive L-BFGS trajectory `lbfgsTrajectory` wired to `lbfgsInvOperator` with global R-linear convergence `lbfgsTrajectory_linear_convergence` on arbitrary `[InnerProductSpace ℝ H]`.
- `OptimizationDynamics.Convergence.Nonconvex.BFGSSuperlinear` (`6.17`):
  - Global R-linear convergence `bfgsTrajectory_linear_convergence`, direct trajectory-level Dennis–Moré criterion `bfgsTrajectory_dennis_more`, eventual unit-step acceptance, and Q-superlinear convergence `bfgsTrajectory_superlinear_convergence`.
- `OptimizationDynamics.Convergence.Nonconvex.DampedNewtonTrajectory` (`6.18`):
  - Constructive Armijo backtracking Newton recursion `armijoBacktrackingStep` / `dampedNewtonTrajectory`, end-to-end global-to-quadratic convergence `dampedNewtonBacktracking_global_to_quadratic`, and complete-space theorem `dampedNewtonBacktracking_complete` deriving the unique minimizer automatically.
- `OptimizationDynamics.Convergence.Nonconvex.StrictSaddleAndPGD` (`6.19`, `6.20`):
  - Gradient-map local diffeomorphism `gradientMap_local_diffeomorph` (`0 < η < 1/L` in arbitrary real Banach/complete normed spaces), inverse-function Lindelöf Haar-null pullback `addHaar_preimage_eq_zero_of_local_diffeomorph`, unstable-cone 1-Lipschitz McShane–Whitney graph reduction `strictSaddle_local_stable_measure_zero`, and almost-everywhere strict-saddle avoidance `strictSaddle_avoidance_ae`,
  - Perturbed gradient descent: large-gradient step decrease `pgd_large_gradient_descent`, two-point coupling negative-curvature escape `pgd_two_point_coupling_escape` (proved via symmetric PSD operator Cauchy–Schwarz in arbitrary real inner product spaces without finite dimensionality), Fubini slice-width `O(√d δ₀ / r)` stuck-region measure bound `pgd_ball_stuck_measure_le`, and polynomial second-order complexity `pgd_second_order_complexity`.
- `OptimizationDynamics.Convergence.Nonconvex.StrictSaddleGlobal` (`6.19`):
  - Lindelöf extension of strict-saddle avoidance to arbitrary (possibly uncountable) sets of strict saddles `strictSaddle_global_avoidance_ae`, and `C²` global avoidance `strictSaddle_c2_global_avoidance_ae` with automatic Hessian symmetry.
- `OptimizationDynamics.Convergence.Nonconvex.PerturbedGDPAC` (`6.20`):
  - Normalized uniform-ball probability measure `uniformBallMeasure`, single-epoch escape probability bound `pgd_epoch_escape_prob` (`≤ √(finrank ℝ E + 1) * δ₀ / r`), and multi-epoch stochastic PGD complexity `pgd_second_order_complexity_whp` on the product space `(Fin M → E, Measure.pi (uniformBallMeasure μ r))` with probability `≥ 1 - δ`.
- `OptimizationDynamics.LowerBound.Nonconvex.ZeroChain` (`6.21`):
  - Smooth Carmon–Duchi–Hinder–Sidford nonconvex zero chain `zeroChainPsi`, `zeroChainPhi`, `nonconvexZeroChain`, and gradient `nonconvexZeroChainGrad` with 58-Lipschitz gradient, bounded suboptimality gap, zero-chain invariance against `IsLinearSpanTrajectory`, and rescaled `Ω(Δ L ε⁻²)` first-order lower bound `nonconvexZeroChain_first_order_lower_bound`.
- `OptimizationDynamics.Nonconvex.BilevelAndImplicitDiff` (`6.22`–`6.24`):
  - Strongly convex lower-level uniqueness `bilevel_lowerLevel_unique`, `L_xy / μ`-Lipschitz solution sensitivity `bilevel_lowerLevel_lipschitz`, and hyperobjective continuity `bilevel_hyperobjective_lipschitz`,
  - Implicit differentiation `bilevel_lowerLevel_hasFDerivAt`, adjoint hypergradient chain rule `bilevel_hypergradient_eq`, and global hypergradient smoothness `bilevel_hypergradient_lipschitz`,
  - Approximate Implicit Differentiation (AID) error bound `aid_hypergradient_error_bound` and `O(1/N + (1/N) ∑ δ_k²)` inexact hypergradient descent stationary rate `bilevel_hypergradient_convergence`.

## Generality Boundaries

- `QuasiNewtonAndDampedNewton` (`6.17`, `6.18`), `lbfgsTrajectory_linear_convergence` (`6.17`), `dampedNewtonBacktracking_global_to_quadratic` (`6.18`), `BilevelAndImplicitDiff` (`6.22`–`6.24`), `gradientMap_local_diffeomorph`, `pgd_large_gradient_descent`, `pgd_two_point_coupling_escape`, and `pgd_second_order_complexity` hold on arbitrary real inner product / Banach spaces without `FiniteDimensional` assumptions (`[CompleteSpace]` appears only where continuous adjoints via Riesz representation, Neumann-series inversion, or Lax–Milgram minimizer existence in `dampedNewtonBacktracking_complete` are formed).
- Finite dimensionality (`[FiniteDimensional ℝ E]` / `[FiniteDimensional ℝ H]`) is retained only where mathematically essential: `bfgsTrajectory_linear_convergence`, `bfgsTrajectory_dennis_more`, and `bfgsTrajectory_superlinear_convergence` (whose Byrd–Nocedal potential `tr(B) - log det(B)` and finite-rank Dennis–Moré criterion require finite dimension, cf. Griewank 1987 for infinite-dimensional caveats); `addHaar_preimage_eq_zero_of_local_diffeomorph`, `strictSaddle_local_stable_measure_zero`, `strictSaddle_avoidance_ae`, `strictSaddle_global_avoidance_ae`, `strictSaddle_c2_global_avoidance_ae`, `pgd_ball_stuck_measure_le`, `pgd_epoch_escape_prob`, and `pgd_second_order_complexity_whp` (where `[μ.IsAddHaarMeasure]` is needed because infinite-dimensional Hilbert spaces admit no nontrivial translation-invariant σ-finite Haar measure); and `nonconvexZeroChain_first_order_lower_bound` (`EuclideanSpace ℝ (Fin T)` with `T = ⌊Δ L / (46400 ε²)⌋` as the witness adversarial space).

## Regression Tests

- `OptimizationDynamicsTest.SecondOrderStationarity`
- `OptimizationDynamicsTest.DCAAndMajorization`
- `OptimizationDynamicsTest.WeaklyConvexMoreau`
- `OptimizationDynamicsTest.TrustRegionCubicNewton`
- `OptimizationDynamicsTest.QuasiNewtonDampedNewton`
- `OptimizationDynamicsTest.QuasiNewtonTrajectory`
- `OptimizationDynamicsTest.DampedNewtonTrajectory`
- `OptimizationDynamicsTest.StrictSaddlePGD`
- `OptimizationDynamicsTest.StrictSaddleGlobal`
- `OptimizationDynamicsTest.PerturbedGDPAC`
- `OptimizationDynamicsTest.NonconvexZeroChain`
- `OptimizationDynamicsTest.BilevelImplicitDiff`

## Primary References

- Nocedal & Wright (2006, *Numerical Optimization*) for unconstrained/KKT second-order optimality, BFGS / L-BFGS quasi-Newton methods, Dennis–Moré superlinear convergence, and damped Newton globalization.
- Pham Dinh Tao & Le Thi Hoai An (1997) for DCA descent and critical convergence.
- Hunter & Lange (2004), Razaviyayn, Hong, & Luo (2013), and Attouch, Bolte, & Svaiter (2013) for MM descent, cluster stationarity, and KL finite-length convergence.
- Davis & Drusvyatskiy (2019) and Drusvyatskiy & Paquette (2019) for weakly convex functions, Moreau envelope smoothing, near-stationarity, subgradient complexity, and the prox-linear method.
- Conn, Gould, & Toint (2000) for trust-region Cauchy/eigenstep decrease and global first-order convergence.
- Nesterov & Polyak (2006) for cubic regularization of Newton's method and `O(N^{-2/3})` second-order complexity.
- Lee, Simchowitz, Jordan, & Recht (2016) for local diffeomorphism / unstable-cone almost-everywhere strict-saddle avoidance.
- Jin, Ge, Netrapalli, Kakade, & Jordan (2017) for perturbed gradient descent, two-point coupling escape, stuck-region measure bounds, and second-order stationary complexity.
- Carmon, Duchi, Hinder, & Sidford (2020) for the `Ω(Δ L ε⁻²)` deterministic nonconvex first-order zero-chain lower bound.
- Ghadimi & Wang (2018) for strongly convex bilevel optimization, implicit differentiation, AID error bounds, and hypergradient convergence.
