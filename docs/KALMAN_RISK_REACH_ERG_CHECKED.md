# Kalman–Bucy Filtering, Separation, Risk-Sensitive, Reachability, and Ergodic Control (`16.21`–`16.25`)

This note summarizes the formalization upgrading Section 16 entries **`16.21`–`16.25`** from
`Unassessed` to `Checked` on arbitrary complete real Hilbert spaces `H, U, Y` and general filtered
probability spaces (zero unnecessary finite-dimensionality caps):

## `16.21`–`16.22` (`OptimizationDynamics/OptimalControl/Stochastic/KalmanSeparation.lean`)
- `kalman_gain_minimizes_error_covariance` (`[yongzhou1999]`): exact Joseph-form completion of
  squares, Loewner-order optimality of `K⋆ = P C† (C P C† + R)⁻¹`, and Schur-complement identity.
- `kalman_filter_discrete_riccati_and_mmse` (`[yongzhou1999]`): discrete Kalman Riccati `IsPSD`
  preservation and Hilbert-space `L²`-MMSE optimality of `μ[x | 𝒢]`.
- `kalman_bucy_filter_riccati_existence_duality` (`[yongzhou1999]`): global existence and
  uniqueness of the forward Kalman–Bucy Riccati curve `Σ` on `[0, T]` via time-reversal duality
  with `existsUnique_differentialRiccati`.
- `lqg_cost_orthogonal_decomposition` (`[yongzhou1999]`): exact conditional Pythagorean
  decoupling of the LQG quadratic cost.
- `lqg_separation_principle_discrete` (`[yongzhou1999]`): finite-horizon discrete-time LQG
  separation theorem proving optimality of `u_k⋆ = -K_k x̂_k`.
- `lqg_separation_principle_continuous_dual` (`[flemingrishel1975]`): coupled backward LQR and
  forward Kalman–Bucy Riccati pair on arbitrary complete real Hilbert spaces.

## `16.23`–`16.24` (`OptimizationDynamics/OptimalControl/Stochastic/RiskSensitiveReachability.lean`)
- `entropic_risk_variational_representation` (`[dupuis1993]`): exact Gibbs / Donsker–Varadhan
  variational representation for entropic risk `ρ_θ(Z)`.
- `entropic_risk_properties_and_small_risk_expansion` (`[dupuis1993]`): monotonicity, translation
  equivariance, risk-neutral lower bound, and risk-aversion monotonicity in `θ`.
- `risk_sensitive_bellman_verification_discrete` (`[flemingrishel1975]`): multiplicative
  risk-sensitive dynamic programming verification on arbitrary filtered probability spaces.
- `stochastic_reach_avoid_bellman_characterization` (`[kushner2003]`): finite-horizon stochastic
  reach-avoid probability verification bound.
- `stochastic_viability_barrier_invariance_bound` (`[kushner2003]`): Ville / Kushner–Dupuis
  supermartingale barrier-certificate exit probability bound.

## `16.25` (`OptimizationDynamics/OptimalControl/Stochastic/ErgodicControl.lean`)
- `ergodic_control_acoe_verification` (`[borkar1997]`): discrete ACOE verification with sublinear
  bias transversality.
- `ergodic_control_vanishing_discount_limit` (`[borkar1997]`): vanishing-discount Abelian limit
  under uniform span boundedness.
- `ergodic_control_continuous_hjb_verification` (`[yongzhou1999]`): continuous-time ergodic HJB
  submartingale verification.
- `ergodic_lqg_are_optimal_cost` (`[borkar1997]`): exact infinite-horizon ergodic LQG average cost
  optimality via the discrete Algebraic Riccati Equation on arbitrary complete real Hilbert spaces.
