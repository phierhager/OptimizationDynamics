# Static Game Theory Modules (`10.02`, `10.05`–`10.26`)

This guide documents the Lean 4 formalizations of the Section 10 game theory entries in
`docs/RESEARCH_PROGRAM.md`, built on top of `OptimizationDynamics.Game.Basic`,
`OptimizationDynamics.Game.Equilibrium`, `OptimizationDynamics.Game.Potential`,
`OptimizationDynamics.Game.Rosen`, `OptimizationDynamics.Game.Bayesian.Subjective`, and
`OptimizationDynamics.VI`.

## Overview of Modules and Program Coverage

| Program IDs | Topic | Library Module | Regression Tests |
| :--- | :--- | :--- | :--- |
| `10.02` | Continuous convex & quasiconvex Nash existence (Debreu–Glicksberg–Fan) | [`OptimizationDynamics/Game/ContinuousExistence.lean`](../../OptimizationDynamics/Game/ContinuousExistence.lean) | [`OptimizationDynamicsTest/Game/ContinuousGames.lean`](../../OptimizationDynamicsTest/Game/ContinuousGames.lean) |
| `10.05` | Continuous-action & finite-action mixed Bayes–Nash existence | [`OptimizationDynamics/Game/Bayesian/Existence.lean`](../../OptimizationDynamics/Game/Bayesian/Existence.lean) | [`OptimizationDynamicsTest/Game/BayesianGamesExistence.lean`](../../OptimizationDynamicsTest/Game/BayesianGamesExistence.lean) |
| `10.06`–`10.08` | Generalized Nash, shared-constraint games, variational equilibria, Rosen KKT | [`OptimizationDynamics/Game/GeneralizedNash.lean`](../../OptimizationDynamics/Game/GeneralizedNash.lean) | [`OptimizationDynamicsTest/Game/GeneralizedNash.lean`](../../OptimizationDynamicsTest/Game/GeneralizedNash.lean) |
| `10.09`–`10.10` | Stackelberg equilibrium, optimistic/pessimistic bilevel programs, multi-follower games | [`OptimizationDynamics/Game/Stackelberg.lean`](../../OptimizationDynamics/Game/Stackelberg.lean) | [`OptimizationDynamicsTest/Game/StackelbergGames.lean`](../../OptimizationDynamicsTest/Game/StackelbergGames.lean) |
| `10.11`–`10.14` | Extensive-form game trees, behavioral/mixed equivalence, Kuhn's theorem, backward induction SPE | [`OptimizationDynamics/Game/ExtensiveForm.lean`](../../OptimizationDynamics/Game/ExtensiveForm.lean) | [`OptimizationDynamicsTest/Game/ExtensiveFormGames.lean`](../../OptimizationDynamicsTest/Game/ExtensiveFormGames.lean) |
| `10.15` | Perfect Bayesian equilibrium in perfect-recall extensive-form games | [`OptimizationDynamics/Game/PerfectBayesian.lean`](../../OptimizationDynamics/Game/PerfectBayesian.lean) | [`OptimizationDynamicsTest/Game/ExtensiveFormGames.lean`](../../OptimizationDynamicsTest/Game/ExtensiveFormGames.lean) |
| `10.16` | Trembling-hand perfection, perturbed Nash limits, elimination of weakly dominated actions | [`OptimizationDynamics/Game/TremblingHand.lean`](../../OptimizationDynamics/Game/TremblingHand.lean) | [`OptimizationDynamicsTest/Game/TremblingHandGames.lean`](../../OptimizationDynamicsTest/Game/TremblingHandGames.lean) |
| `10.17`–`10.18` | Supermodular games, Topkis monotonicity, Tarski equilibria, comparative statics | [`OptimizationDynamics/Game/Supermodular.lean`](../../OptimizationDynamics/Game/Supermodular.lean) | [`OptimizationDynamicsTest/Game/SupermodularGames.lean`](../../OptimizationDynamicsTest/Game/SupermodularGames.lean) |
| `10.19`–`10.23` | Congestion games, Wardrop equilibria, Beckmann potential, PoA / PoS / smoothness | [`OptimizationDynamics/Game/CongestionAndEfficiency.lean`](../../OptimizationDynamics/Game/CongestionAndEfficiency.lean) | [`OptimizationDynamicsTest/Game/CongestionAndEfficiency.lean`](../../OptimizationDynamicsTest/Game/CongestionAndEfficiency.lean) |
| `10.24`–`10.25` | Mechanism design, revelation principle, VCG/Clarke pivot, Myerson lemma & auctions | [`OptimizationDynamics/Game/MechanismAndAuction.lean`](../../OptimizationDynamics/Game/MechanismAndAuction.lean) | [`OptimizationDynamicsTest/Game/MechanismAndAuctions.lean`](../../OptimizationDynamicsTest/Game/MechanismAndAuctions.lean) |
| `10.26` | Parametric strongly monotone VI, Rosen weighted game & finite-game equilibrium sensitivity | [`OptimizationDynamics/Game/EquilibriumSensitivity.lean`](../../OptimizationDynamics/Game/EquilibriumSensitivity.lean) | [`OptimizationDynamicsTest/Game/EquilibriumSensitivity.lean`](../../OptimizationDynamicsTest/Game/EquilibriumSensitivity.lean) |

---

## 1. Continuous-Game Nash Existence (`10.02`)

[`OptimizationDynamics/Game/ContinuousExistence.lean`](../../OptimizationDynamics/Game/ContinuousExistence.lean) proves two complementary existence theorems:

* `Game.exists_isNashEquilibrium_of_convexOn`: applies Ky Fan's minimax inequality (`Minimax.kyFan_inequality_of_concaveOn`) to the Nikaido–Isoda function `ψ(x, y) = ∑ i, (loss i x - loss i (deviate x i y))` on nonempty compact convex strategy sets in an arbitrary locally convex / T2 topological vector space.
* `Game.exists_isNashEquilibrium_of_quasiconvexOn`: proves the finite-dimensional Debreu–Glicksberg–Fan theorem for *quasiconvex* own-strategy losses via Kakutani's fixed-point theorem (`kakutani_fixedPoint`) applied to the joint best-response correspondence `x ↦ ∏ i, argmin_{z ∈ S_i} loss i (deviate x i z)`.

## 2. Bayesian Nash Equilibrium Existence (`10.05`)

[`OptimizationDynamics/Game/Bayesian/Existence.lean`](../../OptimizationDynamics/Game/Bayesian/Existence.lean) builds directly on `SubjectiveBayesianGame` without requiring a common prior:

* `SubjectiveBayesianGame.exists_isBayesNashEquilibriumOn_of_convexOn`: lifts a finite-player, finite-type Bayesian game with arbitrary Markov belief kernels and convex compact action sets `K i` to the product agent game `continuousAgentGame K` indexed by player-type pairs `Σ i, S i`, yielding a pure Bayes–Nash equilibrium in `K i`.
* `SubjectiveBayesianGame.exists_isMixedBayesNashEquilibrium`: applies the continuous-action theorem to the multilinear mixed extension `mixedBayesianExtension` on `simplex (A i)`, yielding Harsanyi's behavioral mixed Bayes–Nash equilibrium existence (`IsMixedBayesNashEquilibrium.le_pure` then confirms optimality against every pure deviation).

## 3. Generalized Nash & Variational Equilibria (`10.06`–`10.08`)

[`OptimizationDynamics/Game/GeneralizedNash.lean`](../../OptimizationDynamics/Game/GeneralizedNash.lean) separates general coupled-constraint games (`GeneralizedGame`) from shared-constraint games (`SharedConstraintGame`):

* `isNonsmoothVariationalEquilibrium_isGNE` & `exists_isNonsmoothVariationalEquilibrium`: every Nikaido–Isoda / Ky Fan nonsmooth variational equilibrium over `S.feasibleProfiles` is a GNE (`IsGNE`), and exists whenever `S.feasibleProfiles` is nonempty, compact, and convex with continuous own-convex losses.
* `isVariationalEquilibrium_isGNE` & `exists_isVariationalEquilibrium_of_continuousOn`: every Stampacchia VI solution of `S.base.operator` over `S.feasibleProfiles` is a GNE.
* `rosen_unique_variationalEquilibrium`: extends `IsDiagonallyStrictlyConcave` uniqueness from `Rosen.lean` to shared-constraint variational equilibria.
* `rosen_common_kkt_multiplier_of_slater`: under Slater's condition on `S.base.profiles`, uses KKT separation (`VI.KKT`) to produce a **single shared multiplier vector** `μ : K → ℝ` (`μ k ≥ 0`, `μ k * g k x = 0`) explaining every player's equilibrium stationarity simultaneously.
* `exists_gne_not_variationalEquilibrium`: exhibits a concrete 2-player game where `(1, 0)` is a GNE that fails both smooth and nonsmooth VE conditions (whose unique VE is `(1/2, 1/2)`).

## 4. Supermodular Games & Comparative Statics (`10.17`–`10.18`)

[`OptimizationDynamics/Game/Supermodular.lean`](../../OptimizationDynamics/Game/Supermodular.lean) formalizes lattice-theoretic strategic complements:

* `topkis_bestResponse_strongSetOrder`: sublattice strategy sets, own-strategy submodular losses (`IsSubmodularInOwn`), and strategic complements (`HasIncreasingDifferences`) imply best responses increase in Veinott's strong set order (`a ⊓ b ∈ BR(x)` and `a ⊔ b ∈ BR(x')` when `x ≤ x'`).
* `exists_least_greatest_isNashEquilibrium` & `exists_least_greatest_isNashEquilibrium_of_finite_linearOrder`: apply Knaster–Tarski (`OrderHom.lfp` / `OrderHom.gfp`) to the monotone least and greatest best-response operators (`brInfHom` / `brSupHom`) to produce the least and greatest pure Nash equilibria `xMin ≤ xMax` bracketing all Nash equilibria.
* `twoPlayer_strategicSubstitutes_to_complements`: reverses the second player's order via `DualSecond` to convert any 2-player game with strategic substitutes (`HasDecreasingDifferences`) into one with strategic complements.
* `comparativeStatics_least_greatest`: proves monotone comparative statics `xMin θ₁ ≤ xMin θ₂` and `xMax θ₁ ≤ xMax θ₂` under increasing differences in `(x_i, θ)`.

## 5. Congestion Games, Wardrop Equilibria & PoA/PoS (`10.19`–`10.23`)

[`OptimizationDynamics/Game/CongestionAndEfficiency.lean`](../../OptimizationDynamics/Game/CongestionAndEfficiency.lean) unifies atomic congestion, nonatomic routing, and efficiency bounds:

* **Atomic congestion (`10.19`)**: `CongestionGame.isPotential_rosenthalPotential` proves Rosenthal's potential exactness, yielding `CongestionGame.exists_pureNashEquilibrium` and `CongestionGame.finite_improvement_property` via `OptimizationDynamics/Game/Potential.lean`.
* **Wardrop routing (`10.20`)**: `WardropModel.isWardropEquilibrium_iff_isVISolution` characterizes multi-commodity Wardrop equilibria via a Stampacchia VI, `WardropModel.exists_isWardropEquilibrium` establishes unconditional existence under continuous edge latencies, and `WardropModel.isWardropEquilibrium_iff_isMinOn_beckmannPotential` proves equivalence with global minimization of Beckmann's convex potential when latencies are nondecreasing.
* **Efficiency bounds (`10.21`–`10.23`)**: `poa_bound_of_isSmooth` proves Roughgarden's `λ / (1 - μ)` PoA bound; `exists_pureNash_pos_bound_of_potential_sandwich` proves PoS bounds from potential cost sandwiches; `affine_congestion_poa_and_pos` proves `(5/3, 1/3)`-smoothness (`PoA ≤ 5/2`) and Rosenthal `(1/2, 1)` sandwich (`PoS ≤ 2`) for affine congestion games; `wardrop_affine_poa_4_3` proves Roughgarden–Tardos's `4/3` PoA bound for general multi-commodity affine Wardrop networks.

## 6. Stackelberg & Bilevel Games (`10.09`–`10.10`)

[`OptimizationDynamics/Game/Stackelberg.lean`](../../OptimizationDynamics/Game/Stackelberg.lean) formalizes bilevel optimization and leader–follower games:

* `BilevelProblem.optimisticStackelberg_iff_valueFunction`: characterizes optimistic Stackelberg equilibria via the lower-level value function.
* `BilevelProblem.exists_isOptimisticStackelberg_of_compact_graph` & `BilevelProblem.exists_isOptimisticStackelberg`: establish optimistic Stackelberg existence under closed/compact graph and continuous joint losses.
* `BilevelProblem.optimistic_le_pessimistic` & `BilevelProblem.exists_isPessimisticStackelberg_of_unique_follower`: compare optimistic vs. pessimistic Stackelberg losses and prove pessimistic existence under unique follower responses.
* `stackelberg_le_nash_leaderLoss` & `exists_stackelbergNash_equilibrium`: prove Stackelberg first-mover advantage over Nash and multi-follower Stackelberg–Nash equilibrium existence via continuous value-function lower semicontinuity.

## 7. Extensive-Form Games, Kuhn's Theorem & PBE (`10.11`–`10.15`)

[`OptimizationDynamics/Game/ExtensiveForm.lean`](../../OptimizationDynamics/Game/ExtensiveForm.lean) and [`OptimizationDynamics/Game/PerfectBayesian.lean`](../../OptimizationDynamics/Game/PerfectBayesian.lean) cover sequential games:

* `PIGameTree.backwardInduction_isSubgamePerfect`: proves backward induction yields a subgame-perfect Nash equilibrium in finite perfect-information trees.
* `GameTree.evalMixed_behavioralToMixed_eq` & `GameTree.kuhn_behavioral_equivalence`: establish behavioral/mixed realization equivalence without repeated info sets and prove Kuhn's theorem under `IsPerfectRecall`.
* `GameTree.exists_behavioralNashEquilibrium`: proves existence of behavioral Nash equilibria in finite perfect-recall extensive-form games.
* `GameTree.exists_isPerfectBayesianEquilibrium`: proves existence of Perfect Bayesian Equilibrium `(b, β)` via trembling agent-normal-form VI perturbations and compactness.

## 8. Trembling-Hand Perfection (`10.16`)

[`OptimizationDynamics/Game/TremblingHand.lean`](../../OptimizationDynamics/Game/TremblingHand.lean) formalizes Selten's trembling-hand perfection:

* `exists_isPerturbedNashEquilibrium` & `exists_isTremblingHandPerfect`: prove existence of strictly mixed `d`-perturbed Nash equilibria on `lowerBoundSimplex` and extract trembling-hand perfect equilibria via vanishing-tremble limits.
* `isTremblingHandPerfect_isNashEquilibrium` & `isTremblingHandPerfect_zero_of_weaklyDominated`: prove every trembling-hand perfect equilibrium is a Nash equilibrium and assigns exact zero weight to every weakly dominated action.

## 9. Mechanism Design & Auction Theory (`10.24`–`10.25`)

[`OptimizationDynamics/Game/MechanismAndAuction.lean`](../../OptimizationDynamics/Game/MechanismAndAuction.lean) formalizes incentives and auctions:

* `revelationPrinciple_dsic` & `revelationPrinciple_bic`: establish the Revelation Principle for both dominant-strategy and Bayes–Nash equilibria.
* `groves_dsic`, `clarke_noPositiveTransfers`, & `clarke_individuallyRational`: prove DSIC for general Groves mechanisms and nonnegativity of payments plus individual rationality for the Clarke pivot rule.
* `myerson_ic_iff_monotone_and_integral` & `myerson_expectedPayment_eq_virtualSurplus`: characterize single-parameter IC mechanisms via monotone allocations and Myerson's integral payment identity, and derive the virtual-surplus expected revenue formula.
* `vickrey_dsic_efficient_ir`, `revenue_equivalence`, & `uniform_twoBidder_first_eq_second_revenue`: establish DSIC/efficiency/IR for second-price auctions, general revenue equivalence across IC mechanisms, and exact `1/3` expected revenue equivalence for two-bidder `Uniform[0, 1]` first-price vs. second-price auctions.

## 10. Equilibrium Sensitivity (`10.26`)

[`OptimizationDynamics/Game/EquilibriumSensitivity.lean`](../../OptimizationDynamics/Game/EquilibriumSensitivity.lean) provides parametric stability bounds:

* `isVISolution_norm_sub_le_operatorDiff` & `exists_parametric_lipschitz_solutionMap`: prove `μ⁻¹ * ‖F y - G y‖` perturbation bounds and parametric equilibrium map existence/Lipschitz continuity for strongly monotone VIs.
* `rosen_normalizedEquilibrium_norm_sub_le` & `game_nashEquilibrium_norm_sub_le`: lift operator sensitivity to Rosen weighted pseudo-gradients and strongly monotone differentiable Nash equilibria.
* `mixedExtension_approxNash_of_lossPerturbation`: proves `ε`-uniform pure loss perturbations map every `δ`-Nash equilibrium of a finite game to a `(δ + 2 * ε)`-Nash equilibrium.
