# Section 11 Checked Extensions: `11.01`, `11.07`, `11.09`

This document summarizes the extension modules upgrading Section 11 entries `11.01`, `11.07`, and
`11.09` from `Partial` to `Checked` without modifying any pre-existing Lean modules or shared index
files.

## Modules Added

1. **`OptimizationDynamics/Convergence/Game/NonconvexBestResponseInclusion.lean` (`11.01`)**
   - `krasovskii_reg_is_marchaud` (`[filippov1988]`): Krasovskii convexification
     `⋂ ε > 0, closure (convexHull ℝ (f '' closedBall x ε))` yields an `ODE.IsMarchaudMap` for
     every globally bounded (possibly discontinuous) field on a finite-dimensional real normed
     space.
   - `exists_krasovskii_best_response_inclusion` (`[filippov1988]`): Global locally absolutely
     continuous forward-invariant solutions to the Krasovskii-convexified best-response inclusion
     on arbitrary compact (possibly nonconvex) action sets.
   - `mixed_nonconvex_br_closed_graph_and_nash` (`[aubin1984]`): Nonempty, convex, weak-* closed
     (and compact) mixed best responses and Nash equilibrium characterization on arbitrary nonempty
     compact metric spaces via `Measure.pi` and Fubini.
   - `banach_br_forward_invariance_and_nash` (`[aubin1984]`): Hahn–Banach forward invariance and
     Nash stationarity equivalence in arbitrary real normed spaces (without `FiniteDimensional`).

2. **`OptimizationDynamics/Convergence/Game/FastSwapRegret.lean` (`11.07`)**
   - `blum_mansour_hedge_swap_regret_le` (`[blum2007]`): Self-contained Hoeffding-lemma proof that
     Blum–Mansour coupled with `|α|` Hedge base learners achieves swap regret at most
     `D * √(|α| * T * log |α| / 2)`.
   - `blum_mansour_hedge_approx_correlated_equilibrium` (`[blum2007]`): Direct uncoupled self-play
     convergence to `D * √(N * log N / (2 * T))`-approximate correlated equilibria.
   - `blum_mansour_blackbox_swap_regret_le` (`[blum2007]`): Variance-sensitive Cauchy–Schwarz
     lifting from `C * √(∑_{t < T} x_t(i))` base-learner regret bounds to `C * √(|α| * T)`.
   - `approx_fixed_point_swap_regret_le` (`[blum2007]`): Sharp `D / 2` midpoint-centered `L¹`
     fixed-point perturbation bound for approximate stationary distributions.
   - `multi_epoch_blum_mansour_hedge_swap_regret_le` (`[dagan2024]`): Restarted multi-epoch
     Blum–Mansour + Hedge local-range swap-regret bound
     `(∑_{b < M} D_b) * √(|α| * m * log |α| / 2)`.

3. **`OptimizationDynamics/Convergence/Game/CFRPlus.lean` (`11.09`)**
   - `cfr_plus_regret_matching_rate` (`[tammelin2014]`): Exact `∑ u, 2M * √(|A i u| * T)`
     cumulative behavioral regret bound for CFR+ with positive-regret thresholding.
   - `cfr_plus_linear_avg_nash_gap_rate` (`[tammelin2014]`): Exact `O(1/√T)` two-player zero-sum
     behavioral Nash gap for reach-weighted linearly averaged CFR+ (`w(r) = r + 1`), using the
     sharp RM+ nonnegativity Abel summation bound `∑_{r < T} (r + 1) r_r ≤ T * R_T^+` and the
     triangular repetition sequence `triIdx`.

4. **`OptimizationDynamics/Convergence/Game/MCCFR.lean` (`11.09`)**
   - `mccfr_unbiased_cf_estimator` (`[lanctot2009]`): Conditional unbiasedness and conditional
     variance bound for importance-sampled counterfactual loss estimators over any finite sample
     space `S` with `ℱ`-measurable positive sampling kernel `q`.
   - `mccfr_zero_sum_nash_gap_high_prob` (`[lanctot2009]`): Finite-time high-probability two-player
     zero-sum behavioral Nash gap for MCCFR using `one_sided_freedman_sharp` (exact classical
     constant `1/3`) and a union bound over all information-set / action pairs.

## Test Module

- `OptimizationDynamicsTest/Game/BRSwapCFRChecked.lean`: Concrete non-vacuous instantiations for all
  four modules plus `#print axioms` checks on all 13 `@[main_result]` declarations.

## References

- `[aubin1984]` Aubin–Cellina, *Differential Inclusions*, 1984.
- `[blum2007]` Blum–Mansour, *From External to Internal Regret*, JMLR 2007.
- `[dagan2024]` Dagan–Daskalakis–Fishelson–Golowich, *From External to Swap Regret 2.0*, STOC 2024.
- `[filippov1988]` Filippov, *Differential Equations with Discontinuous Righthand Sides*, 1988.
- `[lanctot2009]` Lanctot–Waugh–Zinkevich–Bowling, *Monte Carlo Sampling for Regret Minimization in
  Extensive Games*, NeurIPS 2009.
- `[tammelin2014]` Tammelin, *Solving Large Imperfect Information Games Using CFR+*, 2014.
