# Adaptive Proximal/Primal–Dual, Robust SDP/AARC, and General Wasserstein DRO (`5.15`, `5.19`, `5.23`, `5.24`)

This guide documents the upgrade of Section 5 entries `5.15`, `5.19`, `5.23`, and `5.24` from
`Partial` to `Checked` at Hilbert, matrix/SDP, and non-compact separable Borel/Polish generality.

## Modules

1. [`AdaptiveGeneral.lean`](../../OptimizationDynamics/Convergence/ProximalGradient/AdaptiveGeneral.lean)
   (`5.15`, `5.19`):
   - `proximalGradient_adaptive_nonconvex_stationary_le`: arbitrary real Hilbert space `H`, possibly nonconvex
     `f` with local descent majorant and proper convex `g` on `s`; proves strict monotone composite
     descent and explicit `O(1 / ∑ λ_k)` best-iterate squared proximal-gradient stationarity residual
     without any global Lipschitz constant (`[attouch2013]`).
   - `proximalGradient_adaptive_ergodic_le`: uniform lower bound and explicit
     `O(1 / (N * min(λ₀, 1 / (2 L))))` ergodic objective-gap rate without oracle knowledge of `L`
     (`[malitsky2020]`).
   - `proximalGradient_adaptive_pl_le`: explicit geometric linear convergence under proximal-PL
     without global `L` or `μ` (`[malitsky2020]`).
   - `chambollePock_backtracking_gap_le`: finite termination of geometric backtracking PDHG for
     arbitrary bounded linear `K : X →L[ℝ] Y` between real Hilbert spaces, uniform step lower bound,
     and explicit `O(1 / N)` ergodic saddle-gap rate without knowing `‖K‖` (`[malitsky2018]`).
   - `chambollePock_nonlinear_adaptive_gap_le`: explicit `O(1 / ∑ τ_k)` ergodic variational saddle-gap
     bound for nonlinear monotone coupling operators `T = (Tx, -Ty)` on arbitrary real Hilbert spaces
     (`[malitsky2018]`).

2. [`RobustSDPAndAARC.lean`](../../OptimizationDynamics/Convex/RobustSDPAndAARC.lean) (`5.23`):
   - `s_lemma_homogeneous`: Yakubovich's homogeneous S-lemma on `Fin n → ℝ` for arbitrary dimension
     `n` and real symmetric matrices `A, B` under strict Slater feasibility, proved self-containedly
     via equal-diagonal Givens rotations and 2D geometric Hahn–Banach separation on the PSD trace
     cone (`[bental1998]`).
   - `s_lemma_inhomogeneous`: affine-quadratic inhomogeneous S-lemma via homogenization blocks
     `homogBlock` (`[bental1998]`).
   - `robust_quadratic_ellipsoid_sdp_counterpart`: exact SDP robust counterpart for quadratic
     constraints under ellipsoidal uncertainty `uᵀ u ≤ ρ²` (`ρ > 0`, `[bental1998]`).
   - `aarc_ellipsoidal_socp_reformulation`: exact SOCP reformulation of two-stage affinely
     adjustable robust optimization (AARC) over arbitrary real Hilbert spaces `E, F, G` with
     ellipsoidal uncertainty `‖ζ‖ ≤ ρ` via adjoint operators (`[bental1998]`).
   - `aarc_polyhedral_dual_reformulation`: exact LP dual reformulation of two-stage AARC over any
     nonempty polyhedral uncertainty set `{ζ | D ζ ≤ h}` (`[bental1998]`).

3. [`GeneralWassersteinDRO.lean`](../../OptimizationDynamics/Convex/GeneralWassersteinDRO.lean)
   (`5.24`):
   - `wassersteinPCost`: `p`-th power of the Wasserstein-`p` transport cost in `ℝ≥0∞` for arbitrary
     `1 ≤ p < ∞`, agreeing with `wassersteinOneEDist` at `p = 1` and `wassersteinTwoCost` at
     `p = 2`.
   - `wasserstein_p_dro_weak_duality`: weak duality on arbitrary pseudo-metric measurable spaces `X`
     with no compactness, continuity, or finite-support assumptions (`[esfahani2018]`).
   - `wasserstein_p_dro_strong_duality_polish`: full strong duality on arbitrary non-compact
     separable Borel (hence all Polish) metric spaces for all `1 ≤ p < ∞`, `ρ > 0`, finite `p`-th
     moment `P`, and continuous `ℓ` with `p`-growth, proved elementarily via countable dense
     discretization, finite-support convex minimization with directional derivatives, two-selector
     mixture couplings, Bolzano–Weierstrass multiplier extraction, Fatou's lemma, and Hölder shift
     regularization (`[esfahani2018]`).
   - `wasserstein_two_dro_lipschitz_regularization`: Hilbert-space `W₂` gradient-norm regularization
     bound `∫ ℓ dQ ≤ ∫ ℓ dP + ρ √(∫ ‖∇ℓ‖² dP) + (L / 2) ρ²` for `L`-smooth losses (`[esfahani2018]`).
   - `empirical_dro_hoeffding_out_of_sample` & `tv_dro_out_of_sample_finite`: finite-sample
     statistical out-of-sample guarantees via Hoeffding's inequality (`[hoeffding1963]`), including
     uniform simultaneous coverage over all loss functions on finite spaces.

## Verification

Regression tests and `#print axioms` checks for all 15 `@[main_result]` declarations live in
[`RobustAdaptiveChecked.lean`](../../OptimizationDynamicsTest/Optimization/RobustAdaptiveChecked.lean).
