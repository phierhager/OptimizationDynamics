# General Measurable-State Discounted Markov Decision Processes (`14.02`, `14.09`, `14.19`, `14.20`)

This guide summarizes the modules establishing the general measurable-state / Polish-Borel
discounted Markov decision process (MDP) theory under `OptimizationDynamics/DecisionProcess/General/`.
The convention is cost minimization with strict discount `γ ∈ [0, 1)`.

## Modules

1. **`OptimizationDynamics/DecisionProcess/General/BoundedMeasurable.lean`**
   - `OptimizationDynamics.BoundedMeasurable S`: the Banach space of bounded measurable
     real-valued functions on an arbitrary measurable space `S` equipped with the supremum norm
     (realized via an isometric linear embedding into `DiscreteCopy S →ᵇ ℝ`).
   - `BoundedMeasurable.indicator`: bounded measurable indicator functions of measurable sets.
   - `BoundedMeasurable.ofBoundedContinuous`: embedding of `S →ᵇ ℝ` into `BoundedMeasurable S`
     when open sets are measurable.
   - `BoundedMeasurable.integrable` and `BoundedMeasurable.abs_integral_le_norm`.

2. **`OptimizationDynamics/DecisionProcess/General/Basic.lean`** (`14.02`, `14.09`)
   - `OptimizationDynamics.GeneralMDP S A`: general discounted MDP extending
     `ControlledMarkovProcess S A` with state-dependent nonempty compact Effros-measurable
     admissible action correspondence `admissible : S → Set A`, bounded jointly measurable stage
     cost `cost : S → A → ℝ`, controlled Markov kernel `transition : Kernel (S × A) S`, and
     discount factor `discount : NNReal` with `discount < 1`.
   - `GeneralMDP.ofCompactAction`: convenience constructor for a fixed compact nonempty action space.
   - `GeneralMDP.IsAdmissibleStationary` and `GeneralMDP.IsAdmissiblePolicy`: unit-mass
     admissibility predicates for stationary randomized kernels and full-history randomized
     `StateActionPolicy` objects.
   - `GeneralMDP.stationaryPolicy` and `GeneralMDP.deterministicPolicy`: embeddings into
     `ControlledMarkovProcess.StateActionPolicy`.
   - `GeneralMDP.discountedReturn`: infinite-horizon discounted expected cost defined directly from
     the Ionescu–Tulcea trajectory probability measure `M.stateActionTrajectoryMeasure π μ`.
   - `GeneralMDP.discountedReturn_eq_integral_tsum`: equality between the series of discounted
     expected stage costs and the expectation of the pathwise discounted cost series.
   - `GeneralMDP.stateMarginal_succ`: exact one-step marginal recursion
     `stateMarginal (n + 1) = M.transition ∘ₘ jointMarginal n`.
   - `GeneralMDP.ae_admissible_trajectoryMeasure`: almost-everywhere admissibility at every stage
     along any admissible full-history policy trajectory.
   - `GeneralMDP.integral_le_discountedReturn_of_bellman_le` and
     `GeneralMDP.discountedReturn_le_integral_of_bellman_ge`: Bellman verification inequalities
     against all admissible full-history randomized policies (`[puterman1994]`).
   - `GeneralMDP.discountedReturn_deterministicPolicy_eq_of_bellman_eq`: exact return identity for
     a measurable deterministic stationary policy solving the Bellman equation pointwise.

3. **`OptimizationDynamics/DecisionProcess/General/Bellman.lean`** (`14.19`)
   - `GeneralMDP.actionValue` and `GeneralMDP.bellmanFun`: pointwise one-step Q-function and
     Bellman optimality operator using `ParametricOptimization.minimumValue`.
   - **Carathéodory / setwise-continuous regime (`[schal1975]`)**: on an arbitrary measurable state
     space `S` and a Polish Borel action space `A`, with compact nonempty Effros-measurable
     admissible actions, Carathéodory cost, and transition kernel setwise continuous in the action:
     - `GeneralMDP.bellmanOperatorBM_contracting`: `discount`-contraction on `BoundedMeasurable S`.
     - `GeneralMDP.optimalValueBM`: unique bounded measurable Bellman fixed point.
     - `GeneralMDP.exists_optimal_stationary_policy_of_caratheodory`: constructs a measurable
       deterministic optimal stationary policy via measurable Berge selection (Castaing
       representations and Kuratowski–Ryll-Nardzewski) that attains `optimalValueBM` for every
       initial probability law and beats every admissible full-history randomized policy.
   - **Weakly continuous / Feller regime (`[maitra1968]`)**: on a topological state space `S` with
     measurable open sets and a Polish Borel action space `A`, with upper and lower hemicontinuous
     nonempty compact admissible correspondence, jointly continuous bounded cost, and weakly
     continuous (Feller) transition kernel:
     - `GeneralMDP.bellmanOperatorCB_contracting`: `discount`-contraction on `S →ᵇ ℝ` via Berge's
       maximum theorem (`berge_continuous_minimumValue`).
     - `GeneralMDP.optimalValueCB`: unique bounded continuous Bellman fixed point.
     - `GeneralMDP.exists_optimal_stationary_policy_of_feller`: constructs a measurable
       deterministic optimal stationary policy attaining `optimalValueCB` for every initial
       probability law and beating every admissible full-history randomized policy.

4. **`OptimizationDynamics/DecisionProcess/General/Sufficiency.lean`** (`14.20`)
   - `GeneralMDP.occupationMeasure` and `GeneralMDP.stateOccupationMeasure`: normalized discounted
     state-action and state occupation probability measures derived from the Ionescu–Tulcea
     trajectory marginals.
   - `GeneralMDP.stateOccupationMeasure_balance`: exact affine flow conservation equation.
   - `GeneralMDP.discounted_flow_unique`: uniqueness of discounted invariant probability flows via
     the contractive Markov operator on `BoundedMeasurable S`.
   - `GeneralMDP.discountedReturn_eq_integral_occupationMeasure`: discounted return as an integral
     against the normalized occupation measure.
   - `GeneralMDP.stationary_realization_of_history_policy`: on an arbitrary measurable state space
     `S` and Polish Standard-Borel action space `A` (with no continuity assumptions on cost or
     transition kernel), uses `Measure.condKernel` disintegration, measurable graph theory, and
     Kuratowski–Ryll-Nardzewski modification on null sets to construct an everywhere admissible
     stationary randomized Markov kernel reproducing both the exact discounted state-action
     occupation measure and the exact discounted expected cost of any admissible full-history
     randomized policy (`[puterman1994]`).

## Verification

- `OptimizationDynamicsTest/DecisionProcess/GeneralMDPTest.lean`: continuous-state (`ℝ`) and compact-action
  (`Set.Icc (0 : ℝ) 1`) discounted MDP tests exercising both the weakly continuous (Feller/Maitra)
  and Carathéodory / setwise-continuous (Schäl) theorems with state-dependent admissible sets,
  exact closed-form Bellman value verification, suboptimal history-dependent policy comparisons,
  stationary randomized occupation-measure reproduction, and `#print axioms` checks for all
  headline `@[main_result]` declarations.

## Action-Value Functions, Value Iteration, and Policy Iteration (`14.13`, `14.21`, `14.22`)

5. **`OptimizationDynamics/DecisionProcess/General/ActionValue.lean`** (`14.13`)
   - `OptimizationDynamics.BoundedCaratheodory S A`: Banach space of uniformly bounded Carathéodory
     action-value functions on arbitrary measurable `S` and topological `A`.
   - `GeneralMDP.qOperatorBM_contracting`, `optimalQBM`, `qStateValueBM_optimalQBM`,
     `optimalQBM_eq_actionValue`, `exists_measurable_qGreedyBM`, and
     `exists_qGreedyBM_suboptimality_le` (`≤ 2 ‖Q - Q*‖ / (1 - γ)` via measurable Berge / KRN;
     `[puterman1994]`).
   - Feller/Maitra regime on `(S × A) →ᵇ ℝ`: `qStateValueCB`, `qOperatorCB_contracting`,
     `optimalQCB`, `qStateValueCB_optimalQCB`, and `optimalQCB_eq_actionValue` (`[maitra1968]`).

6. **`OptimizationDynamics/DecisionProcess/General/ValueIteration.lean`** (`14.21`)
   - Carathéodory / setwise-continuous regime (`[puterman1994]`):
     `valueIterationBM_last_iterate_convergence`, `valueIterationBM_error_le`,
     `valueIterationBM_error_le_residual`, `exists_greedy_policy_suboptimality_le_BM`
     (`V^f(μ) ≤ ∫ v* dμ + 2 γ ‖T v - v‖ / (1 - γ)`), `qIterationBM_last_iterate_convergence`,
     `qIterationBM_error_le`, and `qIterationBM_error_le_residual`.
   - Feller / Maitra regime (`[maitra1968]`): `valueIterationCB_last_iterate_convergence`,
     `valueIterationCB_error_le`, `valueIterationCB_error_le_residual`,
     `qIterationCB_last_iterate_convergence`, and `qIterationCB_error_le`.

7. **`OptimizationDynamics/DecisionProcess/General/PolicyIteration.lean`** (`14.22`)
   - Exact Bellman policy evaluation on `BoundedMeasurable S`: `policyOperatorBM`,
     `policyOperatorBM_contracting`, `policyValueBM`, `policyValueBM_le_of_policyOperatorBM_le`,
     and `discountedReturn_stationary_eq_integral_policyValueBM`.
   - Measurable Howard policy improvement and iteration (`[puterman1994]`):
     `exists_measurable_improvement`, `improvePolicyBM`, `policyValueBM_improvePolicyBM_le`,
     `policyIterationBM_antitone`, `policyIterationBM_one_step_error_le`,
     `policyIterationBM_error_le`, `policyIterationBM_last_iterate_convergence`, and
     `policyIterationBM_finite_optimality` (exact finite-step termination when `S` and `A` are
     finite).

8. **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPAlgosTest.lean`**: tests `14.13`, `14.21`, and `14.22`
   on `jumpMDP` (exact `Q*(s, a) = (4/3) a`), `fellerMDP`, and `finiteBoolMDP`, plus `#print axioms`
   on all 16 `@[main_result]` theorems.

9. **`OptimizationDynamics/DecisionProcess/General/OccupancyFlow.lean`** (`14.25`, `14.26`)
   - Normalized and unnormalized discounted occupation measures (`unnormalizedOccupationMeasure`,
     `unnormalizedOccupationMeasure_univ`, `occupationMeasure_stationary_disintegrate`,
     `isUnnormalizedDiscountedFlow_iff_isDiscountedFlow`, `isDiscountedFlow_convex`).
   - General measurable marginal flows (`MarginalFlow`, `marginalFlowOfPolicy`,
     `MarginalFlow.isDiscountedFlow`, `MarginalFlow.exists_stationary_realization`).
   - Exact flow-constraint characterization via `Measure.condKernel` disintegration and
     Kuratowski–Ryll-Nardzewski null-set repair (`exists_stationary_of_isDiscountedFlow`,
     `isDiscountedFlow_iff_exists_stationary_policy`,
     `isDiscountedFlow_iff_exists_history_policy`; `[puterman1994]`).
   - Discounted potential, advantage, and weak LP duality identities (`potential_identity_of_balance`,
     `advantage_identity_of_balance`, `IsDiscountedFlow.weak_duality`).

10. **`OptimizationDynamics/DecisionProcess/General/PerformanceDifference.lean`** (`14.24`)
    - Exact policy advantage `policyAdvantageBM`, integrability, and zero on-policy expectation.
    - Full-history, stationary (state-occupation-disintegrated), unnormalized, and deterministic
      performance difference lemmas (`performance_difference_history`,
      `performance_difference_history_unnormalized`, `performance_difference_stationary`,
      `performance_difference_deterministic`), improvement/optimality corollaries, and the
      advantage-supremum bound `abs_discountedReturn_sub_le_advantage_sup` (`[puterman1994]`).

11. **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPOccupancyTest.lean`**: tests `14.24`, `14.25`, and `14.26`
    on `jumpMDP` (flow feasibility/roundtrip, nonstationary alternating `MarginalFlow` realization,
    and exact PDL value `2/3 - 2 = -4/3`), plus `#print axioms` on all 8 `@[main_result]` theorems.

12. **`OptimizationDynamics/DecisionProcess/General/LinearProgramming.lean`** (`14.27`, `14.28`)
    - Dual Bellman subsolutions (`IsBellmanSubsolutionBM`, `bellmanOperatorBM_mono`,
      `le_optimalValueBM_of_le_bellman`, `optimalValueBM_isBellmanSubsolutionBM`).
    - Primal occupancy LP attainment (`occupancy_linear_program_general`,
      `occupancy_linear_program_unnormalized`), strong LP duality with zero duality gap and
      attained primal–dual optima (`occupancy_strong_duality_general`), and complementary slackness
      characterization (`complementary_slackness_optimal`, `optimality_of_complementary_slackness`;
      `[puterman1994]`).

13. **`OptimizationDynamics/DecisionProcess/General/ApproxDP.lean`** (`14.29`, `14.30`)
    - Supremum-norm and weighted `L¹` Bellman residual bounds (`bellman_residual_state_error_le`,
      `q_bellman_residual_error_le`, `policy_residual_error_le`,
      `policy_value_l1_error_of_concentrability`; `[puterman1994]`, `[munos2008]`).
    - Hilbert-space `L²(μ)` projected Bellman operator and sharp Tsitsiklis–Van Roy error bound
      (`projected_contraction_pythagorean_bound`, `kernelL2CLM`, `policyOperatorL2_contracting`,
      `tsitsiklis_van_roy_l2_error_le`; `[tsitsiklis1997]`).
    - Approximate value iteration (`approx_value_iteration_error_le`,
      `approx_value_greedy_suboptimality_le`), approximate policy iteration
      (`approx_policy_iteration_error_le`), and fitted value iteration `L¹` error propagation
      (`fitted_value_iteration_l1_error_le`; `[puterman1994]`, `[munos2008]`).

14. **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPLPAndADPTest.lean`**: tests `14.27–14.30` on `jumpMDP`
    and `symBoolMDP`, plus `#print axioms` on all 11 `@[main_result]` theorems.

## Weighted Bellman Operators, Contraction, and Uniqueness (`14.15`–`14.18`)

Together with the bounded measurable (`BM`) and Feller continuous (`CB`) operators, contractions,
and fixed-point results in `Bellman.lean`, `ActionValue.lean`, `ValueIteration.lean`, and
`PolicyIteration.lean`, the following modules cover Puterman §6.10 unbounded `V`-weighted spaces:

15. **`OptimizationDynamics/DecisionProcess/General/WeightedBellman.lean`** (`14.15`–`14.18`)
    - `StateWeight S` and complete Banach space `WeightedMeasurable w` with exact weighted norm
      `‖f‖_w = sup_s |f(s)| / w(s)` transported isometrically from `BoundedMeasurable S`.
    - `WeightedMDP S A` (with `WeightedMDP.ofGeneralMDP` embedding any `GeneralMDP S A` via
      `w ≡ 1`, `α = 1`): unbounded cost `|c(s, a)| ≤ C w(s)`, transition drift
      `∫ w dP(s, a) ≤ α w(s)`, and `γ α < 1`.
    - Bellman expectation operator `weightedPolicyOperator` (`14.15`), Bellman optimality operator
      `weightedBellmanOperator` via measurable Berge/KRN (`14.16`), `(γ α)`-contractions
      `weightedPolicyOperator_contracting` and `weightedBellmanOperator_contracting` (`14.17`),
      and uniqueness/optimality results `weightedPolicyValue_unique`, `weightedOptimalValue_unique`,
      `weightedOptimalQ_unique`, `exists_optimal_stationary_policy_weighted`,
      `optimal_policy_of_bellman_fixed_point_weighted`, and
      `optimal_policy_of_bellman_fixed_point_general` (`14.18`; `[puterman1994]`, `[maitra1968]`).

16. **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPWeightedTest.lean`**: tests `WeightedMDP` on the
    unbounded continuous-state (`ℝ`) model `unboundedLinMDP` (`w(s) = 1 + |s|`, `c(s, a) = s + a`,
    `α = 2 > 1`, `γ = 1/4`, `γ α = 1/2 < 1`, exact `v*(s) = (8/7) s` and optimal `a* = 0`), plus
    `#print axioms` on all 8 `@[main_result]` declarations.

## Finite-Horizon Return, Value Functions, and Advantage Identities (`14.10`, `14.12`, `14.14`)

Together with the discounted return (`Basic.lean`), state/action values (`Bellman.lean`,
`ActionValue.lean`, `PolicyIteration.lean`, `WeightedBellman.lean`), and performance difference
lemma (`PerformanceDifference.lean`), the following modules complete `14.10`, `14.12`, and `14.14`:

17. **`OptimizationDynamics/DecisionProcess/General/FiniteHorizonValues.lean`**
    (`14.10`, `14.12`, `14.14`)
    - **Finite-horizon DP (`14.10`)**: `finiteHorizonReturn`, `nonstationaryDeterministicPolicy`,
      `finiteHorizon_advantage_telescoping`, `finiteHorizon_integral_le_return_of_bellman_le`,
      `finiteHorizon_return_eq_integral_of_bellman_eq`, `finiteHorizonOptimalValue`, and
      `finiteHorizon_backward_dp_optimal` (measurable optimal nonstationary deterministic Markov
      policy beating every admissible full-history randomized policy; `[puterman1994]`).
    - **Value functions & regularity (`14.12`)**: `finiteHorizonReturn_sub_discountedReturn_le`
      (`O(γ^N)` uniform truncation against all full-history policies),
      `finiteHorizonOptimalValue_sub_optimalValue_le` (`‖T^[N] g - v*‖ ≤ γ^N ‖g - v*‖`),
      `optimalValue_lipschitz_of_wasserstein` (`(L_c / (1 - γ L_P))`-Lipschitz regularity under
      `1`-Lipschitz dual transition Lipschitzness), and `WeightedMDP.weightedPolicyValue_eq_tsum`
      (exact absolutely summable Neumann series in Puterman §6.10 unbounded `V`-weighted spaces;
      `[puterman1994]`).
    - **Advantage identities & optimality (`14.14`)**: `optimalAdvantageBM`,
      `optimal_iff_policyAdvantage_nonneg` (`v^κ = v* ↔ ∀ s, ∀ a ∈ Γ(s), 0 ≤ A^κ(s, a)`),
      `optimal_policy_iff_optimalAdvantage_zero_ae` (`v^κ = v* ↔ ∀ s, ∫ A*(s, a) ∂κ(s) = 0`), and
      `one_step_policy_improvement_advantage_le` (`V^{κ'}(μ) - V^κ(μ) ≤ -(1 - γ)⁻¹ ε`;
      `[puterman1994]`).

18. **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPValuesTest.lean`**: tests `FiniteHorizonValues.lean` on
    `simpleMDP` (`finiteHorizonOptimalValue`, exact `v* ≡ 0`, and Lipschitz constant `0`), plus
    `#print axioms` on all 9 `@[main_result]` declarations.

## State-Dependent Actions, Distributional Kernels, and Randomized Policies (`14.03`–`14.05`)

19. **`OptimizationDynamics/DecisionProcess/General/KernelsAndPolicies.lean`**
    (`14.03`, `14.04`, `14.05`)
    - **State-dependent admissible actions (`14.03`)**: `admissibleFiber`,
      `exists_measurable_admissible_selector` (Kuratowski–Ryll-Nardzewski selection and admissible
      deterministic kernel), `GeneralMDP.measurableSet_admissible_graph`,
      `GeneralMDP.restrictAdmissible`, `isAdmissiblePolicy_of_restrictAdmissible`, and
      `optimalValueBM_le_restrictAdmissible` (`[bertsekas1978]`).
    - **Distributional reward/cost kernels (`14.04`)**: `DistributionalMDP S A` with joint
      `(cost, nextState)` Markov kernel `jointTransition`, marginal `costRewardKernel`, exact mean
      recovery `toGeneralMDP`, `secondMomentOperator_contracting` (`γ²`-contraction in
      `BoundedMeasurable S`), and pushforward `distributionalBellman_mean_eq` (`[bellemare2017]`).
    - **Unified measurable/Polish randomized policies (`14.05`)**: `convexMixtureKernel`,
      `policyOperatorBM_convexMixture`, `randomized_history_realization_invariance` (Kuhn-type
      stationary realization preserving occupation measure and return),
      `convex_achievable_discountedReturn` (via occupation-measure convexity and disintegration),
      and `optimal_deterministic_le_every_randomized` (`[bertsekas1978]`, `[puterman1994]`).

20. **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPKernelsTest.lean`**: tests `DistributionalMDP` on
    `coinDistMDP` (stochastic cost `(1/2) δ_0 + (1/2) δ_2`, exact mean recovery `1`), plus
    `#print axioms` on all 7 `@[main_result]` declarations.
## History-Dependent Policies, Stationary Sufficiency, and Trajectory Measures (`14.06`–`14.08`)

- **`OptimizationDynamics/DecisionProcess/General/HistoryAndTrajectory.lean`**
  (`14.06`, `14.07`, `14.08`)
  - **Policy-induced trajectory measures (`14.08`)**: `appendHistory`, `recursivePrefixLaw`,
    `trajMeasure_prefix_eq_recursivePrefixLaw` (exact measure equality between the Ionescu–Tulcea
    prefix pushforward and finite recursive `compProd` laws), and
    `stateMarginal_stationary_eq_iterate` (exact Markov transition-semigroup iterate consistency;
    `[puterman1994]`).
  - **Stationary Markov policy sufficiency (`14.07`)**:
    `discountedReturn_inf_stationary_eq_history` (equality of `IsLeast` / `sInf` across admissible
    full-history randomized, stationary randomized, and stationary deterministic policies on
    `GeneralMDP S A`) and `WeightedMDP.weighted_nonstationary_markov_sufficiency` (in Puterman §6.10
    unbounded `V`-weighted spaces; `[puterman1994]`).
  - **Partial-observation history-dependent policies (`14.06`)**: `pomdpDiscountedReturn`,
    `pomdp_stageCost_eq_belief_integral` (exact Bayesian posterior `beliefKernel` stage-cost
    reduction on standard Borel spaces), and `pomdp_return_ge_fullyObserved_optimal` (value of
    information lower bound against `∫ v* dμ`; `[bertsekas1978]`).

- **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPHistoryTest.lean`**: tests `HistoryAndTrajectory.lean` on
  `boolFlipMDP` (exact prefix law equality at `n = 2` and Markov semigroup iterate at `n = 3`),
  plus `#print axioms` on all 6 `@[main_result]` declarations.


## Policy Gradients, Domination, and Global Policy Optimization (`15.13`, `15.18`, `15.19`)

21. **`OptimizationDynamics/DecisionProcess/General/PolicyGradient.lean`** (`15.13`, 5
    `@[main_result]`):
    - **Discounted Banach-space Fréchet density & score-function policy gradient**:
      `policy_gradient_general_density`, `policy_gradient_general_score`,
      `policy_gradient_general_advantage_baseline` (state-dependent baseline invariance), and
      `policy_gradient_general_bochner` (Hilbert-space Bochner-integral representation;
      `[sutton1999]`).
    - **Average-cost Poisson differential policy gradient**:
      `average_cost_policy_gradient_general` via the invertible normalized Poisson operator
      `I - P_{κ₀} + 1 ⊗ ρ₀` (`[marbach2001]`).

22. **`OptimizationDynamics/DecisionProcess/General/PolicyGradientDomination.lean`** (`15.18`, 6
    `@[main_result]`):
    - **Distribution-mismatch & Bellman-residual domination**:
      `policyValue_sub_le_advantage_concentrability` and
      `policyValue_sub_optimal_le_bellman_residual`.
    - **Compatible function approximation & softmax gradient domination**:
      `compatible_fa_transfer_error_domination`, `compatible_fa_concentrability_domination`,
      `compatible_fa_stationary_subopt_le`, and `softmax_gradient_domination_general` on arbitrary
      measurable state spaces `S` and finite action spaces `A` (`[agarwal2021]`).

23. **`OptimizationDynamics/DecisionProcess/General/GlobalPolicyOptimization.lean`** (`15.19`, 5
    `@[main_result]`):
    - **Unregularized NPG / policy mirror descent**: `npg_mirror_descent_rate_inv_steps`
      (unconditional `O(1/T)` rate with no state-coverage assumption; `[agarwal2021]`).
    - **Entropy-regularized NPG**: `entropy_npg_linear_convergence` (exact
      `(1 - η τ (1 - γ))^t` Lyapunov contraction), `entropy_npg_exact_spi_rate` (exact `γ^t` rate
      at `η = 1 / τ`), and `unregularized_value_gap_of_entropy_npg`
      (`τ log |A| / (1 - γ) + (1 - η τ (1 - γ))^t Ψ₀`; `[cen2022]`).
    - **Smooth Łojasiewicz/PL descent recurrence**: `pg_smooth_pl_rate_inv_steps` (`O(1/T)` rate
      from `Δ (t + 1) ≤ Δ t - α (Δ t)^2`; `[agarwal2021]`).

24. **`OptimizationDynamicsTest/DecisionProcess/GeneralMDPPGTest.lean`**: tests `npg_mirror_descent_rate_inv_steps`,
    `entropy_npg_exact_spi_rate`, and `pg_smooth_pl_rate_inv_steps` on a concrete continuous-state
    (`ℝ`), two-action (`Bool`) `GeneralMDP`, plus `#print axioms` on all 16 `@[main_result]`
    declarations.
