# McKean–Vlasov Dynamics, Propagation of Chaos and Continuous-State Mean-Field Learning (`20.01`–`20.03`, `20.16`, `20.17`)

This document summarizes the modules, theorems, scope, and mathematical boundaries for the
deepening of Section 20 entries `20.01`, `20.02`, `20.03`, `20.16`, and `20.17` from `Partial`
to `Checked`.

## Modules

### `OptimizationDynamics/Game/MeanField/` (`20.01`, `20.02`, `20.03`)

1. **`McKeanVlasovFlow.lean`** (global `L²` well-posedness and Picard–Volterra contraction):
   - General `LipschitzDrift E` on arbitrary separable real Banach spaces `E` with joint
     state–`W₂(E)` Lipschitz continuity and time continuity.
   - `mckeanVlasov_existsUnique` (`[sznitman1991]`): global existence and uniqueness of
     continuous `L²(P; E)` trajectories solving `X_t = ξ + ∫₀ᵗ b(s, X_s, law X_s) ds + N_t`
     for arbitrary continuous `L²` forcing `N`.
   - `brownian_mckeanVlasov_existsUnique` (`[sznitman1991]`): additive Brownian forcing on the
     constructed product Wiener space `μ₀ ⊗ wienerMeasure`.
   - `picard_volterra_existsUnique` and `mckeanVlasov_picard_contraction` (`[sznitman1991]`):
     iterated Volterra–Picard contraction of the frozen-law map in `L²` and `W₂`.
   - Also provides `solution_norm_sub_le`, `solution_law_dist_le`,
     `solution_drift_perturb_norm_sub_le`, and `solution_congr`.

2. **`McKeanVlasovStability.lean`** (`W₂` stability, dissipativity, stationary laws, Feller
   semigroups):
   - Canonical deterministic and Brownian measure flows `mvFlow` and `brownianMvFlow`, weak
     continuity `continuous_toProbabilityMeasure_mvFlow`, and law uniqueness
     `mckeanVlasov_law_eq_mvFlow`.
   - `mvFlow_dist_le` and `brownianMvFlow_dist_le` (`[sznitman1991]`): two-sided initial-law
     `W₂` Grönwall stability via optimal `W₂` coupling (and synchronous Wiener coupling for
     additive Brownian noise).
   - `IsDissipativeDrift` (`0 ≤ β < α`) on arbitrary separable real Hilbert spaces `H`,
     `mvFlow_dissipative_dist_le` and `mvFlow_existsUnique_stationary` (`[carmona2018]`):
     exponential `W₂` contraction and unique globally attractive stationary distribution
     `μ* ∈ P₂(H)` via Banach's fixed-point theorem.
   - `MarkovSemigroup` on general pseudo-metrizable Borel spaces `X` and
     `MarkovSemigroup.markovSemigroup_ergodic_weak` (`[kallenberg2021]`): invariance and weak
     ergodic convergence of measure evolutions `μ · κ_t`.

3. **`MeanFieldInteractions.lean`** (Lions chain rule, weak Vlasov PDE, non-additive
   interactions, and `N`-particle well-posedness):
   - `mckeanVlasov_lions_chain_rule` (`[carmona2018]`): chain rule for Lions-differentiable
     functionals along McKean–Vlasov flows on arbitrary separable real Hilbert spaces `H`.
   - `mckeanVlasov_vlasov_continuity_pde` (`[carmona2018]`): weak nonlocal Vlasov continuity
     equation for `C^{1,1}` test functions.
   - `nonadditiveFeatureDrift` (`F(t, x, ∫ Φ(x, y) dμ(y))`), `pairwiseInteractionDrift`
     (`∫ k(t, x, y) dμ(y)`), and `nonlinearInteraction_mckeanVlasov_existsUnique`
     (`[sznitman1991]`): global well-posedness and `W₂` stability for non-additive Banach
     feature interactions.
   - `empiricalMeasure`, `empiricalW2`, `dist_empiricalW2_sq_le`, `particleField`,
     `particleSolution`, and `particleSystem_existsUnique` (`[sznitman1991]`): global
     well-posedness of interacting `N`-particle systems in `PiLp 2` with uniform-in-`N`
     Lipschitz constant `2 L`.

4. **`McKeanVlasovChaos.lean`** (`O(1/√N)` Sznitman propagation of chaos):
   - `piProbabilityMeasure`, `coordPullbackₗᵢ`, `coordPullback`, `iidParticleLift`, and
     exact `1/N` Hilbert empirical variance identity `iid_hilbert_empirical_variance` (plus
     mean-variance optimality `iid_hilbert_empirical_variance_le`).
   - `sznitman_propagation_of_chaos_rate` (`[sznitman1991]`): explicit `O(1/√N)` collective
     RMS, single-particle `L²`, and marginal `W₂` propagation-of-chaos bounds for non-additive
     Hilbert-feature interactions `F(t, x, ∫ Φ(y) dμ(y))` on arbitrary separable real Banach
     state spaces `E` under arbitrary continuous `L²` forcing.

### `OptimizationDynamics/Convergence/MeanField/` (`20.16`, `20.17`)

5. **`ContinuousFictitiousPlay.lean`** (`20.16`, `[cardaliaguet2017]`):
   - Continuous-state discounted potential mean-field games on compact metric spaces with
     weights `2/(n+2)` and `1/(n+1)`:
     - `continuousFictitiousPlay_potential_le_two_div` (`O(1/n)`) and
       `continuousFictitiousPlay_potential_le_inv_succ` (`O(log n / n)`).
     - `continuousFictitiousPlay_exists_exploitability_le_two_div` and
       `continuousFictitiousPlay_exists_exploitability_le_inv_succ` (best-iterate
       exploitability and full-history deviation bounds).
     - `continuousFictitiousPlay_tendsto_equilibrium_two_div` and
       `continuousFictitiousPlay_tendsto_equilibrium_inv_succ` (potential convergence and
       subsequential weak equilibrium convergence).

6. **`MeasureMirrorDescent.lean`** (`20.17`, `[beck2003]`, `[perolat2022]`, `[lu2018]`):
   - Entropic / KL online mirror descent on probability measures over arbitrary measurable
     spaces (no finite-state restriction):
     - `mirrorDescent_regret_le`, `mirrorDescent_averaged_potential_gap_le`,
       `mirrorDescent_averaged_potential_gap_sqrt_le`,
       `mirrorDescent_best_iterate_potential_gap_le`, and
       `mirrorDescent_best_iterate_potential_gap_sqrt_le` (`O(1/√N)` potential rates).
     - `mirrorDescent_averaged_vi_gap_le` and `mirrorDescent_averaged_vi_gap_sqrt_le`
       (`O(1/√N)` ergodic monotone variational-inequality gap rates).
     - `mirrorDescent_relative_smooth_last_iterate_le` and
       `quadraticMoment_mirror_descent_last_iterate_le` (`O(1/n)` last-iterate rates for
       relatively smooth convex potentials).

## Regression Tests

- `OptimizationDynamicsTest/Game/McKeanVlasovInteractions.lean`: concrete non-additive
  `kuramotoModulatedDrift` (`-2 x + sin(∫ y dμ(y))`) verifying dissipativity, unique
  stationary law, exponential `W₂` contraction, deterministic Feller semigroup weak
  convergence to `δ₀`, `O(1/√N)` propagation of chaos on `ℝ`, and `#print axioms` checks for
  all 14 `@[main_result]` theorems across `McKeanVlasovFlow`, `McKeanVlasovStability`,
  `MeanFieldInteractions`, and `McKeanVlasovChaos`.
- `OptimizationDynamicsTest/Transport/ContinuousMeanFieldLearning.lean`: concrete continuous-state
  discounted potential MFG on `[0, 1] × [0, 1]` and atomless uniform-reference entropic
  mirror descent on `ℝ`, with `#print axioms` checks for all headline theorems in
  `ContinuousFictitiousPlay` and `MeasureMirrorDescent`.

## Scope and Boundaries

- **Multiplicative noise / McKean–Vlasov Itô SDEs**: `brownian_mckeanVlasov_existsUnique`
  and `brownianMvFlow_dist_le` cover additive Brownian forcing `σ W_t`; state- or
  law-dependent diffusion matrices `σ(t, x, μ)` require coupling `LipschitzDrift` with the
  multidimensional Itô SDE layer.
- **Non-additive propagation of chaos**: `nonadditiveFeatureDrift` handles `F(t, x, ∫ Φ(x, y) dμ(y))`,
  while `sznitman_propagation_of_chaos_rate` specializes the inner feature map to `Φ : E → K`
  into a separable real Hilbert space `K` so that i.i.d. single-coordinate variance cancellation
  applies directly.
- **Stationary measures**: `mvFlow_existsUnique_stationary` covers autonomous deterministic
  dissipative flows; extending stationary measure existence to stochastic additive-noise
  dissipative flows requires the corresponding Brownian shift cocycle.
