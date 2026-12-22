# Learning in Games (`11.01`–`11.27`)

This guide documents the Lean 4 formalizations of Section 11 (Learning in games) from
`docs/RESEARCH_PROGRAM.md`, covering both Batch 1 (`11.01`–`11.12`) and Batch 2 (`11.13`–`11.27`),
built on top of `OptimizationDynamics.Game`, `OptimizationDynamics.Dynamics`,
`OptimizationDynamics.Probability`, and `OptimizationDynamics.ODE`.

## Overview of Modules and Program Coverage

| Program IDs | Topic | Library Module(s) | Regression Tests |
| :--- | :--- | :--- | :--- |
| `11.01` | Best-response differential inclusions (Marchaud existence & Nash stationarity) | [`OptimizationDynamics/Convergence/Game/BestResponseInclusion.lean`](../../OptimizationDynamics/Convergence/Game/BestResponseInclusion.lean) | [`OptimizationDynamicsTest/Dynamics/BestResponseInclusion.lean`](../../OptimizationDynamicsTest/Dynamics/BestResponseInclusion.lean) |
| `11.02`–`11.04` | Quantitative, smooth/logit QRE, and stochastic fictitious play | [`OptimizationDynamics/Game/Learning/FictitiousPlay.lean`](../../OptimizationDynamics/Game/Learning/FictitiousPlay.lean)<br>[`OptimizationDynamics/Convergence/Game/QuantitativeFictitiousPlay.lean`](../../OptimizationDynamics/Convergence/Game/QuantitativeFictitiousPlay.lean) | [`OptimizationDynamicsTest/Game/QuantitativeFictitiousPlay.lean`](../../OptimizationDynamicsTest/Game/QuantitativeFictitiousPlay.lean) |
| `11.05`–`11.08` | Regret matching, RM+, Blum–Mansour swap regret, Hart–Mas-Colell internal regret & CCE/CE | [`OptimizationDynamics/Game/Learning/RegretMatching.lean`](../../OptimizationDynamics/Game/Learning/RegretMatching.lean)<br>[`OptimizationDynamics/Convergence/Game/RegretMatching.lean`](../../OptimizationDynamics/Convergence/Game/RegretMatching.lean) | [`OptimizationDynamicsTest/OnlineLearning/RegretMatching.lean`](../../OptimizationDynamicsTest/OnlineLearning/RegretMatching.lean) |
| `11.09` | Counterfactual regret minimization (CFR) in perfect-recall extensive-form games | [`OptimizationDynamics/Game/Learning/CounterfactualRegret.lean`](../../OptimizationDynamics/Game/Learning/CounterfactualRegret.lean)<br>[`OptimizationDynamics/Convergence/Game/CounterfactualRegret.lean`](../../OptimizationDynamics/Convergence/Game/CounterfactualRegret.lean) | [`OptimizationDynamicsTest/OnlineLearning/CounterfactualRegret.lean`](../../OptimizationDynamicsTest/OnlineLearning/CounterfactualRegret.lean) |
| `11.10`–`11.12` | General FTRL, optimistic FTRL (RVU & `O(1/T)` bilinear games), anytime dual averaging | [`OptimizationDynamics/Game/Learning/GeneralFTRL.lean`](../../OptimizationDynamics/Game/Learning/GeneralFTRL.lean)<br>[`OptimizationDynamics/Convergence/Game/GeneralFTRL.lean`](../../OptimizationDynamics/Convergence/Game/GeneralFTRL.lean) | [`OptimizationDynamicsTest/OnlineLearning/GeneralFTRL.lean`](../../OptimizationDynamicsTest/OnlineLearning/GeneralFTRL.lean) |
| `11.13`–`11.16` | Classical population dynamics: potential best-response, BNN, Smith pairwise-comparison, projection dynamics | [`OptimizationDynamics/Game/Learning/ClassicalPopulationDynamics.lean`](../../OptimizationDynamics/Game/Learning/ClassicalPopulationDynamics.lean)<br>[`OptimizationDynamics/Convergence/Game/ClassicalPopulationDynamics.lean`](../../OptimizationDynamics/Convergence/Game/ClassicalPopulationDynamics.lean) | [`OptimizationDynamicsTest/Game/ClassicalPopulationDynamics.lean`](../../OptimizationDynamicsTest/Game/ClassicalPopulationDynamics.lean) |
| `11.17`–`11.21` | Evolutionary folk theorems, ESS stability, replicator–mutator, stochastic replicator SDEs, harmonic Poincaré recurrence | [`OptimizationDynamics/Game/Learning/EvolutionaryDynamics.lean`](../../OptimizationDynamics/Game/Learning/EvolutionaryDynamics.lean)<br>[`OptimizationDynamics/Convergence/Game/EvolutionaryDynamics.lean`](../../OptimizationDynamics/Convergence/Game/EvolutionaryDynamics.lean) | [`OptimizationDynamicsTest/Game/EvolutionaryDynamics.lean`](../../OptimizationDynamicsTest/Game/EvolutionaryDynamics.lean) |
| `11.22`–`11.23` | Last-iterate convergence in bilinear/monotone zero-sum (Popov & mirror-prox) and smooth potential games | [`OptimizationDynamics/Game/Learning/LastIterateGames.lean`](../../OptimizationDynamics/Game/Learning/LastIterateGames.lean)<br>[`OptimizationDynamics/Convergence/Game/LastIterateGames.lean`](../../OptimizationDynamics/Convergence/Game/LastIterateGames.lean) | [`OptimizationDynamicsTest/Game/LastIterateGames.lean`](../../OptimizationDynamicsTest/Game/LastIterateGames.lean) |
| `11.24`–`11.25` | Bandit feedback (`EXP3` tuned `O(B √(T K log K))` & CCE) and adversarial/constant-delay FTRL (`[quanrud2015]`) | [`OptimizationDynamics/Game/Learning/BanditAndDelayedGames.lean`](../../OptimizationDynamics/Game/Learning/BanditAndDelayedGames.lean)<br>[`OptimizationDynamics/Convergence/Game/BanditAndDelayedGames.lean`](../../OptimizationDynamics/Convergence/Game/BanditAndDelayedGames.lean) | [`OptimizationDynamicsTest/Game/BanditAndDelayedGames.lean`](../../OptimizationDynamicsTest/Game/BanditAndDelayedGames.lean) |
| `11.26`–`11.27` | Heterogeneous timescales (weighted energy, asymmetric optimistic FTRL, two-timescale GDA), Bailey–Piliouras divergence, RPS cycling, logistic chaos | [`OptimizationDynamics/Game/Learning/TimescaleAndNonconvergence.lean`](../../OptimizationDynamics/Game/Learning/TimescaleAndNonconvergence.lean)<br>[`OptimizationDynamics/Convergence/Game/TimescaleAndNonconvergence.lean`](../../OptimizationDynamics/Convergence/Game/TimescaleAndNonconvergence.lean) | [`OptimizationDynamicsTest/Game/TimescaleAndNonconvergence.lean`](../../OptimizationDynamicsTest/Game/TimescaleAndNonconvergence.lean) |

---

## 1. General Best-Response Differential Inclusion (`11.01`)

[`OptimizationDynamics/Convergence/Game/BestResponseInclusion.lean`](../../OptimizationDynamics/Convergence/Game/BestResponseInclusion.lean) establishes global existence and Nash equivalence for set-valued best-response flows `x'(t) ∈ BR(x(t)) - x(t)`:

* `isMarchaudMap_best_response_velocity` & `exists_best_response_inclusion_solution`: proves the mixed-extension best-response velocity is a Marchaud map (upper semicontinuous, compact convex values, bounded) and admits absolutely continuous global solutions staying in the product simplex for all `t ≥ 0` (`[benaim2005]`).
* `isNashEquilibrium_iff_zero_mem_best_response_velocity`: characterizes mixed Nash equilibria as the zero-velocity rest points `0 ∈ bestResponseVelocity ℓ x`.
* `exists_best_response_inclusion_solution_of_convex`: extends best-response inclusion existence to general compact convex continuous games with own-strategy convex losses.

## 2. Quantitative, Smooth, and Stochastic Fictitious Play (`11.02`–`11.04`)

[`OptimizationDynamics/Game/Learning/FictitiousPlay.lean`](../../OptimizationDynamics/Game/Learning/FictitiousPlay.lean) and [`OptimizationDynamics/Convergence/Game/QuantitativeFictitiousPlay.lean`](../../OptimizationDynamics/Convergence/Game/QuantitativeFictitiousPlay.lean) formalize three complementary regimes:

* `zeroSumFictitiousPlay_continuous_inv_time_rate`: exact `dualityGap(0) / (1 + t)` decay for continuous-time zero-sum matrix fictitious play (`[hofbauer2009]`).
* `isLogitQRE_approx_nash`, `dampedLogitFictitiousPlay_converges_to_qre`, and `dampedLogitFictitiousPlay_nash_gap_rate`: proves `τ * log |A_i|` Nash-approximation for logit quantal response equilibria (`[mckelvey1995]`), geometric/summable-step contraction of damped discrete logit fictitious play when `τ > 2K` (`[fudenberg1998]`), and finite-time Nash-gap rates.
* `smoothFictitiousPlay_continuous_reg_gap_decay`: `O(e^{-t})` exponential decay of the entropy-regularized zero-sum duality gap `entropyRegGap` and bounded unregularized duality gap.
* `stochasticFictitiousPlay_duality_gap_tendsto_zero` & `stochasticFictitiousPlay_almost_sure_convergence`: deterministic pathwise Robbins–Monro convergence via weak invariance of ω-limit sets (`[benaim1999]`, `[benaim2005]`) and `L²` martingale-difference almost-sure convergence for noisy discrete stochastic fictitious play.

## 3. Regret Matching, Swap Regret, and Correlated Equilibria (`11.05`–`11.08`)

[`OptimizationDynamics/Game/Learning/RegretMatching.lean`](../../OptimizationDynamics/Game/Learning/RegretMatching.lean) and [`OptimizationDynamics/Convergence/Game/RegretMatching.lean`](../../OptimizationDynamics/Convergence/Game/RegretMatching.lean) unify online no-regret play on the simplex and decoupled multi-agent equilibrium convergence:

* `regretMatching_external_regret_le` & `regretMatchingPlus_external_regret_le`: Blackwell quadratic-potential proofs giving `D * √(|A| * T)` external regret for Hart–Mas-Colell regret matching (`11.05`) and Tammelin's Regret Matching+ (`11.06`).
* `exists_stationary_simplex`, `blumMansour_swap_regret_eq_sum`, and `blumMansourRM_swap_regret_le`: Brouwer/Kakutani stationary distribution existence for row-stochastic matrices, Blum–Mansour swap-to-external reduction, and `|A| * D * √T` swap regret (`11.07`).
* `hartMasColell_internal_and_swap_regret_le`: direct Blackwell potential bound on pairwise internal regret `D * √(|A| * T)` and induced swap regret `|A| * D * √T` (`11.08`, `[hart2000]`).
* `regretMatching_approx_coarse_correlated_equilibrium` & `swapRegret_approx_correlated_equilibrium`: `O(1/√T)` convergence of empirical product-law averages to approximate coarse correlated equilibria (external regret) and correlated equilibria (swap regret).

## 4. Counterfactual Regret Minimization (`11.09`)

[`OptimizationDynamics/Game/Learning/CounterfactualRegret.lean`](../../OptimizationDynamics/Game/Learning/CounterfactualRegret.lean) and [`OptimizationDynamics/Convergence/Game/CounterfactualRegret.lean`](../../OptimizationDynamics/Convergence/Game/CounterfactualRegret.lean) lift regret matching to perfect-recall extensive-form `GameTree`s (`[zinkevich2008]`):

* `cfr_regret_decomposition`: proves that full-game behavioral regret is bounded by the sum of immediate counterfactual regrets across information sets.
* `cfr_regret_matching_rate`: applies `regretMatching_external_regret_le` independently at every information set `u : I i`, yielding `∑ u, 2 * M * √(|A i u| * T)` overall regret.
* `cfr_zero_sum_nash_gap_rate`: derives an explicit `O(1/√T)` behavioral Nash-gap guarantee for `cfrAverageBehavioral` in two-player zero-sum perfect-recall trees.

## 5. General FTRL, Optimistic FTRL, and Dual Averaging (`11.10`–`11.12`)

[`OptimizationDynamics/Game/Learning/GeneralFTRL.lean`](../../OptimizationDynamics/Game/Learning/GeneralFTRL.lean) and [`OptimizationDynamics/Convergence/Game/GeneralFTRL.lean`](../../OptimizationDynamics/Convergence/Game/GeneralFTRL.lean) establish general mirror-map and dual-averaging guarantees:

* `followTheLeader_regret_le`, `generalFTRL_regret_le`, `linearizedFTRL_regret_le`, and `linearizedFTRL_sqrt_regret_le`: Be-The-Leader lemma, McMahan's general FTRL telescoping bound for nondecreasing regularizers `R_t ≤ R_{t+1}`, and `O(√T)` regret for `linearizedFTRL` (`11.10`, `[mcmahan2011]`).
* `optimisticFTRL_rvu_regret_le`, `optimisticFTRL_regret_le`, and `optimisticFTRL_variation_regret_le`: RVU bound with explicit `-c/(4η) ∑ ‖x_{t+1} - x_t‖²` stability and gradient-variation bounds for `optimisticFTRL` (`11.11`, `[rakhlin2013]`).
* `optimisticFTRL_bilinear_ergodic_rate`: proves `O(1/T)` ergodic duality-gap convergence for constructive two-player simultaneous optimistic FTRL self-play (`optimisticBilinearX`, `optimisticBilinearY`) in continuous bilinear zero-sum games via path-variation cancellation.
* `dualAveraging_regret_le`, `dualAveraging_anytime_sqrt_regret_le`, and `simplexEntropyDualAveraging_regret_le`: proves anytime `O(√T)` and `O(√(T log |ι|))` regret bounds for `anytimeDualAveraging` with nonincreasing step sizes `η_t = α / √(t + 1)` (`11.12`, `[xiao2010]`, `[nesterov2013]`).

---

## 6. Classical Population Dynamics (`11.13`–`11.16`)

[`OptimizationDynamics/Game/Learning/ClassicalPopulationDynamics.lean`](../../OptimizationDynamics/Game/Learning/ClassicalPopulationDynamics.lean) and [`OptimizationDynamics/Convergence/Game/ClassicalPopulationDynamics.lean`](../../OptimizationDynamics/Convergence/Game/ClassicalPopulationDynamics.lean) cover the four classical evolutionary population dynamics:

* `bestResponse_potential_lyapunov_nonincreasing` & `bestResponse_potential_nash_gap_rate`: Lyapunov monotonicity and `O(1/T)` Nash-gap rate for continuous-time potential best-response flows (`11.13`, `[hofbauer2009]`).
* `bnn_rest_iff_is_population_nash`, `bnn_lyapunov_nonincreasing`, and `bnn_excess_payoff_rate`: Nash rest-point equivalence, quadratic excess-payoff Lyapunov descent, and `O(1/T)` excess-payoff rate for Brown–von Neumann–Nash dynamics (`11.14`, `[hofbauer2009]`).
* `smith_rest_iff_is_population_nash`, `smith_lyapunov_nonincreasing`, and `smith_pairwise_gap_rate`: Nash equivalence, cubic pairwise-comparison Lyapunov descent, and `O(1/T)` pairwise-gap rate for Smith dynamics (`11.15`, `[smith1984]`).
* `projectionDynamics_exists_of_monotone`, `projectionDynamics_rest_iff_is_population_nash`, and `projectionDynamics_stable_contraction`: maximal-monotone projected evolution existence, rest-point Nash equivalence, and nonexpansive contraction on the simplex (`11.16`, `[brezis1973]`, `[hofbauer2009]`).

## 7. Evolutionary & Stochastic Replicator Dynamics, and Harmonic Recurrence (`11.17`–`11.21`)

[`OptimizationDynamics/Game/Learning/EvolutionaryDynamics.lean`](../../OptimizationDynamics/Game/Learning/EvolutionaryDynamics.lean) and [`OptimizationDynamics/Convergence/Game/EvolutionaryDynamics.lean`](../../OptimizationDynamics/Convergence/Game/EvolutionaryDynamics.lean) formalize:

* `payoffMonotone_nash_is_rest`, `payoffMonotone_interior_rest_is_nash`, `payoffMonotone_interior_limit_is_nash`, and `payoffPositive_convergent_interior_is_nash`: the four evolutionary folk theorems connecting Nash equilibria, rest points, and interior convergence (`11.17`, `[hofbauer1998]`).
* `ess_implies_uniform_invasion_barrier` & `ess_replicator_local_asymptotic_stability`: uniform invasion barrier and KL-Lyapunov local asymptotic stability for evolutionarily stable strategies (`11.18`, `[maynard1973]`, `[hofbauer1998]`).
* `replicatorMutator_stationary_exists_and_interior` & `replicatorMutator_stable_converges`: Brouwer stationary existence and global KL convergence of replicator–mutator dynamics in stable population games (`11.19`, `[komarova2004]`).
* `stochasticReplicator_dominance_invasion_bound` & `stochasticReplicator_equilibrium_almost_sure_convergence`: constructed global Wiener SDE invasion-probability and almost-sure attraction theorems for the stochastic replicator equation (`11.20`, `[fudenberg1992]`, `[imhof2005]`).
* `skewHarmonic_flow_poincare_recurrence` & `harmonicFTRL_kl_sublevel_poincare_recurrence`: Poincaré recurrence for general finite-dimensional inner-product skew-linear flows and KL-sublevel harmonic FTRL trajectories (`11.21`, `[legacci2024]`).

## 8. Last-Iterate Convergence in Zero-Sum and Potential Games (`11.22`–`11.23`)

[`OptimizationDynamics/Game/Learning/LastIterateGames.lean`](../../OptimizationDynamics/Game/Learning/LastIterateGames.lean) and [`OptimizationDynamics/Convergence/Game/LastIterateGames.lean`](../../OptimizationDynamics/Convergence/Game/LastIterateGames.lean) prove:

* `hilbertBilinear_popov_last_iterate_convergence` & `zeroSumMatrix_popov_last_iterate_convergence`: norm last-iterate convergence of projected Popov for arbitrary bounded linear saddle operators `M : H₁ →L[ℝ] H₂` on proper Hilbert spaces and finite matrix games (`11.22`, `[wei2021]`, `[daskalakis2018]`).
* `mirrorProx_strong_minty_last_iterate_convergence`: norm last-iterate convergence of Banach-space mirror-prox for arbitrary strongly convex exact mirror maps under strong Minty stability (`11.22`, `[mertikopoulos2019]`).
* `projectedGradient_smooth_potential_descent` & `mirrorDescent_smooth_potential_descent`: strict potential descent, `O(1/√T)` Nash-VI residual rate, and Banach-space Bregman mirror-descent potential decrease (`11.23`, `[palaiopanos2017]`, `[cohen2017]`).

## 9. Bandit and Delayed Feedback Learning (`11.24`–`11.25`)

[`OptimizationDynamics/Game/Learning/BanditAndDelayedGames.lean`](../../OptimizationDynamics/Game/Learning/BanditAndDelayedGames.lean) and [`OptimizationDynamics/Convergence/Game/BanditAndDelayedGames.lean`](../../OptimizationDynamics/Convergence/Game/BanditAndDelayedGames.lean) prove:

* `importanceWeighted_unbiased_secondMoment`, `exp3_bounded_sqrt_expected_regret_le`, and `multiPlayerBandit_approx_coarse_correlated_equilibrium`: unbiasedness/second-moment bounds, tuned `O(B √(T K log K))` EXP3 expected regret for arbitrary `[a, a + B]` bounded losses, and `O(√(K_max log K_max / T))` CCE convergence (`11.24`, `[auer2002]`, `[bubeck2012]`).
* `delayedFTRL_adversarial_delay_regret_le`, `delayedFTRL_adversarial_delay_sqrt_regret_le`, `constDelayedFTRL_sqrt_regret_le`, and `delayedFTRL_approx_coarse_correlated_equilibrium`: Banach-space `O(G √(D (T + ∑ d_s) / c))` regret under arbitrary time-varying delays, `O(G √((τ + 1) D T / c))` constant-delay regret, and `O(√((τ + 1) / T))` CCE convergence (`11.25`, `[quanrud2015]`).

## 10. Heterogeneous Timescales, Nonconvergence, and Chaos (`11.26`–`11.27`)

[`OptimizationDynamics/Game/Learning/TimescaleAndNonconvergence.lean`](../../OptimizationDynamics/Game/Learning/TimescaleAndNonconvergence.lean) and [`OptimizationDynamics/Convergence/Game/TimescaleAndNonconvergence.lean`](../../OptimizationDynamics/Convergence/Game/TimescaleAndNonconvergence.lean) establish:

* `heterogeneousFTRL_weighted_energy_conserved`, `asymOptimisticFTRL_bilinear_ergodic_rate`, and `twoTimescaleGDA_strongly_monotone_convergence`: conserved inverse-rate weighted Fenchel energy on arbitrary normed spaces, `O(1/T)` asymmetric-timescale `(η₁, η₂)` optimistic FTRL in bilinear games (`2 η₁ η₂ ‖B‖² ≤ c₁ c₂`), and geometric two-timescale `(η₁, η₂)` GDA contraction on arbitrary Hilbert spaces (`11.26`, `[legacci2024]`, `[rakhlin2013]`, `[lin2020]`).
* `fenchelCoupling_zerosum_step_expansion`, `simultaneousFTRL_zerosum_fenchel_divergence`, `rpsContinuousFTRL_nonconvergence`, and `logisticMap_period_three_and_sensitive_dependence`: Banach-space Bailey–Piliouras monotonic Fenchel divergence, Rock–Paper–Scissors continuous-time FTRL separation from equilibrium, and an explicit period-3 orbit (`sin²(π/7)`) with `δ = 1/2` sensitive dependence for the chaotic 2-strategy logistic map (`11.27`, `[bailey2018]`, `[mertikopoulos2018]`, `[palaiopanos2017]`).

## Generality and Mathematical Boundaries

* Arbitrary normed spaces `E` and arbitrary `IsQuadraticFenchelCoupling` mirror maps `M : MirrorMapOn E K` on general convex sets `K`: mirror-prox strong Minty convergence (`11.22`), Bregman mirror-descent potential descent (`11.23`), adversarial and constant-delay FTRL regret (`11.25`), heterogeneous weighted Fenchel conservation (`11.26`), asymmetric-timescale optimistic FTRL (`11.26`), and Bailey–Piliouras Fenchel divergence (`11.27`).
* Arbitrary real Hilbert spaces `H`, `H₁ × H₂`: projected Popov last-iterate convergence for bounded linear saddle operators `M : H₁ →L[ℝ] H₂` (`11.22`, `[ProperSpace]` for weak-to-strong compactness of bounded orbits), smooth potential projected gradient descent (`11.23`), and two-timescale GDA contraction (`11.26`).
* Inherently finite-type or finite-dimensional boundaries: normal-form population/evolutionary dynamics (`11.13`–`11.19`), EXP3 bandits (`11.24`), multi-player CCE (`11.24`–`11.25`), Rock–Paper–Scissors & 2-strategy logistic chaos (`11.27`), and Poincaré recurrence via finite-dimensional Haar/volume invariance (`11.21`, `[FiniteDimensional ℝ E]` because Lebesgue/Haar measure does not exist in infinite-dimensional Banach spaces).
