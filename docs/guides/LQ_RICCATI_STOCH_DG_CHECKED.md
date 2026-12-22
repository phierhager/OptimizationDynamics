# Linear-Quadratic Differential Games, Coupled Riccati, and Stochastic Isaacs (`19.13`–`19.16`)

This note summarizes the formalization upgrading Section 19 entries **`19.13`–`19.16`** from
`Unassessed` to `Checked`:

## `19.13`–`19.14` (`OptimizationDynamics/Game/Differential/LQDifferentialGames.lean`)
Formalized on arbitrary complete real Hilbert spaces `H, U, W` (and player-indexed Hilbert spaces
`U : ι → Type*`), reusing `IsPSD`, `IsCoerciveOp`, `coercive_selfAdjoint_inv`, and
`IsAlgebraicRiccati`:
- `lq_dg_completion_of_squares` (`[bardi1997]`): exact zero-sum Hilbert-space Riccati completion of
  squares along differentiable game trajectories.
- `lq_dg_feedback_saddle_point` (`[bardi1997]`): global saddle-point optimality of linear feedback
  controls `u* = -R₁⁻¹ B₁† P x`, `w* = R₂⁻¹ B₂† P x` with exact value `⟪x₀, P a x₀⟫`, proved
  directly via `lq_dg_completion_of_squares`.
- `lq_dg_player_best_response_strict_convex` (`[yongzhou1999]`): coercive `L²` optimality-gap
  displacement bounds for both players directly via `lq_dg_completion_of_squares`.
- `lq_dg_finite_horizon_value_psd_and_monotonicity` (`[bardi1997]`): Loewner-order payoff
  monotonicity `Q₁ ⪯ Q₂`, `Qf₁ ⪯ Qf₂` ⇒ `payoff₁ ≤ payoff₂`.
- `coupled_riccati_feedback_nash_verification` (`[bardi1997]`): exact `N`-player coupled
  Differential Riccati completion-of-squares verification of global feedback Nash equilibria.
- `coupled_riccati_zero_sum_reduction` (`[yongzhou1999]`): exact `-P₀ S₁ P₀` discrepancy for
  `IsCoupledDifferentialRiccati` and exact collapse of the closed-loop zero-sum feedback Nash
  Riccati equation (`P₁ = -P₀`) to the single sign-indefinite zero-sum game Riccati ODE.
- `coupled_algebraic_riccati_infinite_horizon_nash` (`[yongzhou1999]`): stationary coupled ARE
  finite-horizon cost identity and single-player reduction to `IsAlgebraicRiccati`.
- `coupled_riccati_symmetric_psd_and_monotone_value` (`[bardi1997]`): PSDness of coupled Riccati
  Nash values `0 ≤ ⟪x₀, P i a x₀⟫` when `Q i, Q_f i` are PSD.

## `19.15`–`19.16` (`OptimizationDynamics/Game/Differential/StochasticDiffGamesAndIsaacs.lean`)
Formalized on `MultiState d = EuclideanSpace ℝ (Fin d)` driven by `m`-dimensional orthogonal
Brownian systems, reusing `controlled_multi_dynkin_trace`, `trace_mul_self_transpose_mono`,
`HasParabolicTaylorAt`, `multi_viscosity_subsolution_touch_test`, and
`multi_viscosity_supersolution_touch_test`:
- `stoch_dg_lower_le_upper_value` (`[bardi1997]`): weak minimax ordering `V⁻ ≤ V⁺` and zero-gap
  saddle-point value equality.
- `stoch_dg_dynkin_saddle_verification` (`[flemingrishel1975]`): global `C^{1,2}` Dynkin
  verification inequalities for stochastic differential games along `IsMultiSDESolution`.
- `stoch_lq_dg_schur_completion` (`[wonham1968]`): exact multidimensional Schur-complement
  completion of squares for zero-sum stochastic LQ differential games with multiplicative state-
  and control-dependent diffusion noise.
- `stoch_isaacs_hamiltonian_ordering_and_cond` (`[bardi1997]`): pointwise ordering `H⁻ ≤ H⁺` and
  exact equality under the Isaacs saddle condition.
- `stoch_isaacs_degenerate_elliptic` (`[flemingrishel1975]`): Loewner-order degenerate ellipticity
  of both lower and upper stochastic Isaacs Hamiltonians.
- `stoch_isaacs_viscosity_touch_and_verification` (`[yongzhou1999]`): Crandall–Ishii–Lions
  second-order parabolic viscosity subsolution/supersolution touch-test characterization.
