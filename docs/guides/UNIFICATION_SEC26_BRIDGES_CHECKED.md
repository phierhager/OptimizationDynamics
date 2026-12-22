# Section 26 Cross-Field Unification Bridges (`26.09`, `26.13–26.17`)

This guide documents the two unification modules closing roadmap items `26.09`, `26.13`, `26.14`,
`26.15`, `26.16`, and `26.17` under `OptimizationDynamics/Unification/`:

- `OptimizationDynamics/Unification/ControlPMDAndFisherBridges.lean` (`26.09`, `26.13`, `26.14`)
- `OptimizationDynamics/Unification/ReplicatorSANoRegretBridges.lean` (`26.15`, `26.16`, `26.17`)

Verification tests and `#print axioms` checks live in
`OptimizationDynamicsTest/Unification/UnificationSec26BridgesChecked.lean`.

## Summary of Bridges

1. **`26.09` — Optimal control ↔ trajectory-space optimization** (`[bellman1957]`, `[yongzhou1999]`):
   - `finite_horizon_control_eq_trajectory_opt`: exact `IsLeast` equality between closed-loop
     feedback dynamic programming (`FiniteHorizonControl.value`) and open-loop trajectory-space
     optimization over feasible rollouts `(x, u)`.
   - `finite_horizon_optimal_feedback_matches_trajectory_min`: `optimalFeedback` generates a
     global trajectory minimizer, and a feasible trajectory achieves `C.value` iff it satisfies
     stagewise Bellman optimality.
   - `continuous_control_eq_reduced_trajectory_opt`: exact set and `IsLeast` equality between
     `reducedBolzaCost` and constrained state–control `bolzaCost` on arbitrary complete real
     Banach spaces `E`.

2. **`26.13` — Policy mirror descent ↔ Bregman proximal methods** (`[xiao2022]`, `[beck2003]`):
   - `pmd_step_iff_bregman_proximal_subproblem`: exact `iff` derived from any directionally
     differentiable Bregman generator `φ` on `Δ(A)` via the exact three-point identity and
     directional derivative along simplex segments `[0, 1]`.
   - `pmd_kl_step_eq_softmax_proximal_min`: unites `ma_pmd_kl_multiplicative_weights_step`,
     `klSimplexBregman`, `mirrorStep`, and the exact KL proximal optimality gap identity.
   - `pmd_bregman_proximal_descent_and_improvement`: derives `IsPMDStep` from the Bregman proximal
     subproblem and composes `GeneralMDP.pmd_monotone_policy_improvement` on arbitrary `S`.

3. **`26.14` — Natural policy gradient ↔ Fisher geometry** (`[amari1998]`, `[kakade2001]`,
   `[mertikopoulos2016]`):
   - `npg_fisher_natural_gradient_iff_replicator`: exact `iff` characterizing `replicator p (-adv)`
     as the unique Fisher–Rao steepest-descent tangent vector.
   - `npg_trust_region_eq_kl_second_order_step`: unites `RL.npg_fisher_steepest_descent` on
     arbitrary real inner-product spaces `Θ` with the exact simplex Fisher-norm variance identity.
   - `npg_continuous_flow_is_fisher_replicator`: unites `RL.npg_exact_softmax_is_mirror_descent`
     and `softmax_hasReplicatorVelocity`.

4. **`26.15` — Replicator dynamics ↔ entropic mirror flows** (`[mertikopoulos2016]`,
   `[hofbauer2002]`, `[legacci2024]`):
   - `replicator_eq_entropic_mirror_flow`: score-space mirror flow induces exact replicator ODE
     and exact KL Lyapunov dissipation.
   - `entropic_mirror_flow_log_score_bridge`: converse log-score derivative and `softmax_log`
     primal recovery.
   - `replicator_vs_fenchel_coupling_dissipation`: pairs `IsMirrorFlow.fenchelCoupling_
     lyapunovIdentity` with exact Fisher payoff-variance dissipation.

5. **`26.16` — Stochastic approximation ↔ perturbed dynamical systems** (`[benaim1999]`,
   `[benaim2005]`):
   - `sa_interpolation_is_perturbed_ode`: chains `eq_robbinsMonro`,
     `finite_window_flow_tracking_bound`, and `isDifferentialInclusionPerturbedSolution`.
   - `sa_perturbed_system_apt_and_ict_bridge`: combines `isAsymptoticPseudoTrajectory` and
     `nonempty_compact_internallyChainTransitive_limitSet`.
   - `sa_martingale_noise_to_apt_bridge`: end-to-end almost-sure APT and ICT limit sets directly
     from martingale-difference noise via `stochasticApproximation_isPerturbedSolution_ae`.

6. **`26.17` — No-regret learning ↔ correlated equilibria** (`[aumann1974]`, `[hart2000]`,
   `[blum2007]`):
   - `no_external_regret_iff_average_cce`: mixed average and pure empirical `ε`-CCE iff bounded
     cumulative external regret.
   - `no_swap_regret_iff_average_ce`: mixed average and pure empirical `ε`-CE iff bounded
     cumulative swap regret, bridged to `internalRegret_eq_swapRegret`.
   - `no_regret_hierarchy_ce_cce_nash_bridge`: `ε`-CE ⇒ `ε`-CCE, product `CE ↔ CCE ↔ Nash`, and
     pairwise internal regret `≤ ε T` ⇒ swap regret `≤ |A i| ε T`.
